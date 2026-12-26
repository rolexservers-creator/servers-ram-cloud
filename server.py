#!/usr/bin/env python3
"""
RAM Cloud & Online Chess Server (servers.ll.app)
- Zero external dependencies (Python standard library only)
- Supports local CMD heartbeat + Desktop config sync + Render.com hosting
"""

from __future__ import annotations

import argparse
import atexit
import hashlib
import hmac
import json
import os
import re
import secrets
import shutil
import signal
import socket
import subprocess
import sys
import threading
import time
import urllib.parse
import urllib.request
from dataclasses import dataclass
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Optional


@dataclass
class RamItem:
    data: bytes
    content_type: str
    created_at: float
    updated_at: float
    expires_at: Optional[float] = None

    @property
    def size(self) -> int:
        return len(self.data)


class RamStore:
    def __init__(self, max_bytes: int) -> None:
        self._lock = threading.RLock()
        self._items: dict[str, RamItem] = {}
        self._used_bytes: int = 0
        self._max_bytes: int = max_bytes
        self._started_at: float = time.time()

    def _purge_expired_locked(self, now: Optional[float] = None) -> int:
        now = time.time() if now is None else now
        expired_keys = [k for k, v in self._items.items() if v.expires_at is not None and v.expires_at <= now]
        for k in expired_keys:
            item = self._items.pop(k)
            self._used_bytes -= item.size
        return len(expired_keys)

    def purge_expired(self) -> int:
        with self._lock:
            return self._purge_expired_locked()

    def put(self, key: str, data: bytes, content_type: str, ttl: Optional[float] = None) -> tuple[bool, str]:
        now = time.time()
        expires_at = (now + ttl) if (ttl is not None and ttl > 0) else None
        with self._lock:
            self._purge_expired_locked(now)
            existing = self._items.get(key)
            old_size = existing.size if existing else 0
            new_total = self._used_bytes - old_size + len(data)
            if new_total > self._max_bytes:
                return False, "RAM limit exceeded"
            created_at = existing.created_at if existing else now
            self._items[key] = RamItem(data=data, content_type=content_type, created_at=created_at, updated_at=now, expires_at=expires_at)
            self._used_bytes = new_total
            return True, "ok"

    def get(self, key: str) -> Optional[RamItem]:
        now = time.time()
        with self._lock:
            item = self._items.get(key)
            if item is None:
                return None
            if item.expires_at is not None and item.expires_at <= now:
                self._items.pop(key, None)
                self._used_bytes -= item.size
                return None
            return item

    def delete(self, key: str) -> bool:
        with self._lock:
            item = self._items.pop(key, None)
            if item is None:
                return False
            self._used_bytes -= item.size
            return True

    def clear(self) -> int:
        with self._lock:
            count = len(self._items)
            self._items.clear()
            self._used_bytes = 0
            return count

    def list_items(self) -> list[dict]:
        now = time.time()
        with self._lock:
            self._purge_expired_locked(now)
            return [
                {
                    "key": k,
                    "size_bytes": v.size,
                    "content_type": v.content_type,
                    "created_at": round(v.created_at, 3),
                    "updated_at": round(v.updated_at, 3),
                    "expires_in": round(v.expires_at - now, 2) if v.expires_at is not None else None,
                }
                for k, v in self._items.items()
            ]

    def stats(self) -> dict:
        now = time.time()
        with self._lock:
            self._purge_expired_locked(now)
            return {
                "items": len(self._items),
                "used_bytes": self._used_bytes,
                "used_mb": round(self._used_bytes / (1024 * 1024), 4),
                "max_bytes": self._max_bytes,
                "max_mb": round(self._max_bytes / (1024 * 1024), 2),
                "uptime_seconds": round(now - self._started_at, 1),
            }


class AccountStore:
    """Thread-safe user accounts, ELO ratings, and match history."""

    def __init__(self) -> None:
        self._lock = threading.RLock()
        self.users: dict[str, dict] = {}
        self.match_logs: list[dict] = []
        self.version: int = 0

    @staticmethod
    def _hash_pw(password: str, salt: str) -> str:
        return hashlib.sha256((salt + ":" + password).encode("utf-8")).hexdigest()

    @staticmethod
    def _public_user(u: dict) -> dict:
        return {
            "username": u["username"],
            "elo": u["elo"],
            "wins": u["wins"],
            "losses": u["losses"],
            "draws": u.get("draws", 0),
        }

    def register(self, username: str, password: str) -> tuple[bool, str, Optional[dict]]:
        uname = username.strip()
        if not (2 <= len(uname) <= 20) or not re.match(r"^[a-zA-Z0-9_.-]+$", uname):
            return False, "Kullanici adi 2-20 karakter (harf, rakam, _.-) olmali", None
        if len(password) < 3 or len(password) > 64:
            return False, "Sifre en az 3 karakter olmali", None

        key = uname.lower()
        with self._lock:
            if key in self.users:
                return False, "Bu kullanici adi zaten alinmis", None
            salt = secrets.token_hex(8)
            user = {
                "username": uname,
                "salt": salt,
                "pw_hash": self._hash_pw(password, salt),
                "elo": 100,
                "wins": 0,
                "losses": 0,
                "draws": 0,
                "created_at": time.strftime("%Y-%m-%d %H:%M:%S"),
            }
            self.users[key] = user
            self.version += 1
            return True, "ok", self._public_user(user)

    def login(self, username: str, password: str) -> tuple[bool, str, Optional[dict]]:
        key = username.strip().lower()
        with self._lock:
            user = self.users.get(key)
            if not user:
                return False, "Kullanici bulunamadi", None
            expected = self._hash_pw(password, user["salt"])
            if not hmac.compare_digest(expected, user["pw_hash"]):
                return False, "Sifre yanlis", None
            return True, "ok", self._public_user(user)

    def get_public(self, username: str) -> Optional[dict]:
        with self._lock:
            u = self.users.get(username.strip().lower())
            return self._public_user(u) if u else None

    def get_elo(self, username: str) -> int:
        with self._lock:
            u = self.users.get(username.strip().lower())
            return u["elo"] if u else 100

    def record_match(self, white: str, black: str, winner: str, reason: str, time_control: str, move_count: int) -> dict:
        with self._lock:
            w_user = self.users.get(white.lower())
            b_user = self.users.get(black.lower())
            w_elo = w_user["elo"] if w_user else 100
            b_elo = b_user["elo"] if b_user else 100

            k = 32
            exp_w = 1.0 / (1.0 + 10.0 ** ((b_elo - w_elo) / 400.0))
            if winner == "Berabere":
                score_w = 0.5
                delta = round(k * (score_w - exp_w))
            else:
                score_w = 1.0 if winner == white else 0.0
                delta = round(k * (score_w - exp_w))
                if score_w == 1.0 and delta < 1:
                    delta = 1
                if score_w == 0.0 and delta > -1:
                    delta = -1

            new_w_elo = max(0, w_elo + delta)
            new_b_elo = max(0, b_elo - delta)

            if w_user:
                w_user["elo"] = new_w_elo
                if winner == "Berabere":
                    w_user["draws"] = w_user.get("draws", 0) + 1
                elif winner == white:
                    w_user["wins"] += 1
                else:
                    w_user["losses"] += 1
            if b_user:
                b_user["elo"] = new_b_elo
                if winner == "Berabere":
                    b_user["draws"] = b_user.get("draws", 0) + 1
                elif winner == black:
                    b_user["wins"] += 1
                else:
                    b_user["losses"] += 1

            entry = {
                "time": time.strftime("%Y-%m-%d %H:%M:%S"),
                "white": white,
                "black": black,
                "winner": winner,
                "reason": reason,
                "time_control": time_control,
                "moves": move_count,
                "white_elo_after": new_w_elo,
                "black_elo_after": new_b_elo,
                "elo_delta": abs(delta),
            }
            self.match_logs.append(entry)
            if len(self.match_logs) > 500:
                self.match_logs = self.match_logs[-500:]
            self.version += 1
            return entry

    def leaderboard(self) -> list[dict]:
        with self._lock:
            ranked = sorted(self.users.values(), key=lambda u: (-u["elo"], -u["wins"]))
            return [self._public_user(u) for u in ranked[:25]]

    def export_state(self) -> dict:
        with self._lock:
            return {
                "version": self.version,
                "users": self.users,
                "match_logs": self.match_logs,
            }

    def import_state(self, data: dict) -> None:
        with self._lock:
            users = data.get("users")
            if isinstance(users, dict):
                for k, v in users.items():
                    if k not in self.users:
                        self.users[k] = v
                    else:
                        # Keep whichever has more total games played
                        cur_games = self.users[k].get("wins", 0) + self.users[k].get("losses", 0)
                        new_games = v.get("wins", 0) + v.get("losses", 0)
                        if new_games > cur_games:
                            self.users[k] = v
            logs = data.get("match_logs")
            if isinstance(logs, list) and len(logs) > len(self.match_logs):
                self.match_logs = logs[-500:]
            self.version += 1


class ChessManager:
    """Thread-safe in-memory multiplayer chess with time controls, clocks & ELO."""

    INITIAL_BOARD = [
        ["r", "n", "b", "q", "k", "b", "n", "r"],
        ["p", "p", "p", "p", "p", "p", "p", "p"],
        ["", "", "", "", "", "", "", ""],
        ["", "", "", "", "", "", "", ""],
        ["", "", "", "", "", "", "", ""],
        ["", "", "", "", "", "", "", ""],
        ["P", "P", "P", "P", "P", "P", "P", "P"],
        ["R", "N", "B", "Q", "K", "B", "N", "R"],
    ]

    TIME_CONTROLS = {
        "1": 60 * 1000,    # Mermi (1 dk)
        "3": 180 * 1000,   # Yildirim (3 dk)
        "5": 300 * 1000,   # Yildirim (5 dk)
        "10": 600 * 1000,  # Hizli (10 dk)
    }

    def __init__(self, accounts: AccountStore) -> None:
        self._lock = threading.RLock()
        self._accounts = accounts
        self._waiting: dict[str, dict] = {}
        self._tickets: dict[str, dict] = {}
        self._games: dict[str, dict] = {}

    @staticmethod
    def _is_white(piece: str) -> bool:
        return bool(piece) and piece.isupper()

    @staticmethod
    def _is_black(piece: str) -> bool:
        return bool(piece) and piece.islower()

    def _tick_clock_locked(self, g: dict) -> None:
        if g["status"] != "active":
            return
        now = time.time()
        elapsed_ms = int((now - g["last_tick"]) * 1000)
        g["last_tick"] = now
        if g["turn"] == "w":
            g["white_ms"] = max(0, g["white_ms"] - elapsed_ms)
            if g["white_ms"] == 0:
                self._finish_game_locked(g, g["black"], "sure_bitti")
        else:
            g["black_ms"] = max(0, g["black_ms"] - elapsed_ms)
            if g["black_ms"] == 0:
                self._finish_game_locked(g, g["white"], "sure_bitti")

    def _finish_game_locked(self, g: dict, winner: str, reason: str) -> None:
        if g["status"] == "finished":
            return
        g["status"] = "finished"
        g["winner"] = winner
        g["reason"] = reason
        g["updated_at"] = time.time()
        entry = self._accounts.record_match(
            white=g["white"],
            black=g["black"],
            winner=winner,
            reason=reason,
            time_control=g["time_control"],
            move_count=len(g["moves"]),
        )
        g["white_elo"] = entry["white_elo_after"]
        g["black_elo"] = entry["black_elo_after"]
        g["elo_delta"] = entry["elo_delta"]

    def _new_game(self, white_nick: str, black_nick: str, tc: str) -> dict:
        gid = secrets.token_hex(4)
        ms = self.TIME_CONTROLS.get(tc, 300 * 1000)
        now = time.time()
        game = {
            "game_id": gid,
            "white": white_nick,
            "black": black_nick,
            "white_elo": self._accounts.get_elo(white_nick),
            "black_elo": self._accounts.get_elo(black_nick),
            "elo_delta": 0,
            "time_control": tc,
            "white_ms": ms,
            "black_ms": ms,
            "last_tick": now,
            "turn": "w",
            "board": [row[:] for row in self.INITIAL_BOARD],
            "moves": [],
            "chat": [],
            "draw_offer": None,       # 'w' or 'b'
            "rematch_offer": None,    # 'w' or 'b'
            "rematch_game_id": None,
            "last_move": None,
            "status": "active",
            "winner": None,
            "reason": None,
            "created_at": now,
            "updated_at": now,
        }
        self._games[gid] = game
        return game

    def matchmake(self, nick: str, time_control: str = "5") -> dict:
        nick = (nick or "Oyuncu").strip()[:24] or "Oyuncu"
        tc = time_control if time_control in self.TIME_CONTROLS else "5"
        now = time.time()
        with self._lock:
            waiter = self._waiting.get(tc)
            if waiter and (now - waiter["last_seen"] > 60):
                self._tickets.pop(waiter["ticket"], None)
                self._waiting.pop(tc, None)
                waiter = None

            if waiter is not None and waiter["nick"].lower() != nick.lower():
                self._waiting.pop(tc, None)
                game = self._new_game(waiter["nick"], nick, tc)
                self._tickets[waiter["ticket"]] = {
                    "status": "matched",
                    "game_id": game["game_id"],
                    "color": "w",
                    "opponent": nick,
                }
                return {
                    "status": "matched",
                    "game_id": game["game_id"],
                    "color": "b",
                    "opponent": waiter["nick"],
                }

            ticket = secrets.token_hex(6)
            self._waiting[tc] = {"ticket": ticket, "nick": nick, "last_seen": now}
            self._tickets[ticket] = {"status": "waiting", "ticket": ticket, "time_control": tc}
            return {"status": "waiting", "ticket": ticket, "time_control": tc}

    def poll_ticket(self, ticket: str) -> dict:
        now = time.time()
        with self._lock:
            for w in self._waiting.values():
                if w["ticket"] == ticket:
                    w["last_seen"] = now
            info = self._tickets.get(ticket)
            return dict(info) if info else {"status": "not_found"}

    def cancel_ticket(self, ticket: str) -> bool:
        with self._lock:
            for tc, w in list(self._waiting.items()):
                if w["ticket"] == ticket:
                    self._waiting.pop(tc, None)
            return self._tickets.pop(ticket, None) is not None

    def get_game(self, gid: str) -> Optional[dict]:
        with self._lock:
            g = self._games.get(gid)
            if not g:
                return None
            self._tick_clock_locked(g)
            return dict(g)

    def list_games(self) -> list[dict]:
        with self._lock:
            out = []
            for g in self._games.values():
                self._tick_clock_locked(g)
                out.append({
                    "game_id": g["game_id"],
                    "white": g["white"],
                    "black": g["black"],
                    "time_control": g["time_control"],
                    "turn": g["turn"],
                    "status": g["status"],
                    "winner": g["winner"],
                    "move_count": len(g["moves"]),
                })
            return out[-20:]

    BOT_PROFILES = {
        "easy": ("Kolay Bot", 250),
        "medium": ("Orta Bot", 600),
        "hard": ("Zor Bot", 1200),
    }

    PIECE_VAL = {"p": 10, "n": 30, "b": 32, "r": 50, "q": 90, "k": 900}

    def _legal_moves_for(self, board: list[list[str]], color: str) -> list[tuple[int, int, int, int]]:
        moves = []
        is_w = (color == "w")
        for r in range(8):
            for c in range(8):
                p = board[r][c]
                if not p or (is_w and not self._is_white(p)) or (not is_w and not self._is_black(p)):
                    continue
                t = p.lower()
                if t == "p":
                    d = -1 if is_w else 1
                    sr = 6 if is_w else 1
                    if 0 <= r + d < 8 and not board[r + d][c]:
                        moves.append((r, c, r + d, c))
                        if r == sr and not board[r + 2 * d][c]:
                            moves.append((r, c, r + 2 * d, c))
                    for dc in (-1, 1):
                        nr, nc = r + d, c + dc
                        if 0 <= nr < 8 and 0 <= nc < 8 and board[nr][nc]:
                            if (is_w and self._is_black(board[nr][nc])) or (not is_w and self._is_white(board[nr][nc])):
                                moves.append((r, c, nr, nc))
                elif t == "n":
                    for dr, dc in ((-2,-1),(-2,1),(-1,-2),(-1,2),(1,-2),(1,2),(2,-1),(2,1)):
                        nr, nc = r + dr, c + dc
                        if 0 <= nr < 8 and 0 <= nc < 8:
                            tgt = board[nr][nc]
                            if not tgt or (is_w and self._is_black(tgt)) or (not is_w and self._is_white(tgt)):
                                moves.append((r, c, nr, nc))
                elif t == "k":
                    for dr in (-1, 0, 1):
                        for dc in (-1, 0, 1):
                            if dr == 0 and dc == 0:
                                continue
                            nr, nc = r + dr, c + dc
                            if 0 <= nr < 8 and 0 <= nc < 8:
                                tgt = board[nr][nc]
                                if not tgt or (is_w and self._is_black(tgt)) or (not is_w and self._is_white(tgt)):
                                    moves.append((r, c, nr, nc))
                else:
                    dirs = []
                    if t in ("r", "q"):
                        dirs.extend([(-1,0),(1,0),(0,-1),(0,1)])
                    if t in ("b", "q"):
                        dirs.extend([(-1,-1),(-1,1),(1,-1),(1,1)])
                    for dr, dc in dirs:
                        nr, nc = r + dr, c + dc
                        while 0 <= nr < 8 and 0 <= nc < 8:
                            tgt = board[nr][nc]
                            if not tgt:
                                moves.append((r, c, nr, nc))
                            else:
                                if (is_w and self._is_black(tgt)) or (not is_w and self._is_white(tgt)):
                                    moves.append((r, c, nr, nc))
                                break
                            nr += dr
                            nc += dc
        return moves

    def _pick_bot_move(self, board: list[list[str]], level: str) -> Optional[tuple[int, int, int, int]]:
        import random
        moves = self._legal_moves_for(board, "b")
        if not moves:
            return None
        if level == "easy":
            caps = [m for m in moves if board[m[2]][m[3]]]
            if caps and random.random() < 0.45:
                return random.choice(caps)
            return random.choice(moves)

        def score_move(m: tuple[int, int, int, int]) -> float:
            fr, fc, tr, tc = m
            tgt = board[tr][tc]
            s = self.PIECE_VAL.get(tgt.lower(), 0) * 10 if tgt else 0
            # Center control bonus
            if 2 <= tr <= 5 and 2 <= tc <= 5:
                s += 3
            if level == "hard":
                # 1-ply opponent reply check (avoid hanging piece)
                saved_from, saved_to = board[fr][fc], board[tr][tc]
                board[tr][tc], board[fr][fc] = saved_from, ""
                opp_moves = self._legal_moves_for(board, "w")
                max_loss = 0
                for _, _, otr, otc in opp_moves:
                    otgt = board[otr][otc]
                    if otgt:
                        v = self.PIECE_VAL.get(otgt.lower(), 0) * 9
                        if v > max_loss:
                            max_loss = v
                board[fr][fc], board[tr][tc] = saved_from, saved_to
                s -= max_loss
            return s + random.random() * 1.5

        return max(moves, key=score_move)

    def start_bot_game(self, nick: str, level: str = "medium", time_control: str = "5") -> dict:
        nick = (nick or "Oyuncu").strip()[:24] or "Oyuncu"
        lvl = level if level in self.BOT_PROFILES else "medium"
        bot_name, bot_elo = self.BOT_PROFILES[lvl]
        tc = time_control if time_control in self.TIME_CONTROLS else "5"
        with self._lock:
            g = self._new_game(nick, bot_name, tc)
            g["black_elo"] = bot_elo
            g["bot_level"] = lvl
            return dict(g)

    def _schedule_bot_reply(self, gid: str) -> None:
        def _run() -> None:
            time.sleep(0.45)
            with self._lock:
                g = self._games.get(gid)
                if not g or g["status"] != "active" or g["turn"] != "b" or not g.get("bot_level"):
                    return
                m = self._pick_bot_move(g["board"], g["bot_level"])
                if not m:
                    self._finish_game_locked(g, g["white"], "mat")
                    return
                fr, fc, tr, tc = m
            self.make_move(gid, "b", fr, fc, tr, tc)

        threading.Thread(target=_run, daemon=True).start()

    def make_move(self, gid: str, color: str, fr: int, fc: int, tr: int, tc: int) -> tuple[bool, str, Optional[dict]]:
        with self._lock:
            g = self._games.get(gid)
            if not g:
                return False, "Oyun bulunamadi", None
            self._tick_clock_locked(g)
            if g["status"] != "active":
                return False, "Oyun bitti", dict(g)
            if g["turn"] != color:
                return False, "Sira sende degil", None
            if not (0 <= fr < 8 and 0 <= fc < 8 and 0 <= tr < 8 and 0 <= tc < 8) or (fr == tr and fc == tc):
                return False, "Gecersiz hamle", None

            board = g["board"]
            piece = board[fr][fc]
            target = board[tr][tc]
            if not piece:
                return False, "Secilen karede tas yok", None
            if color == "w" and (not self._is_white(piece) or self._is_white(target)):
                return False, "Gecersiz beyaz hamlesi", None
            if color == "b" and (not self._is_black(piece) or self._is_black(target)):
                return False, "Gecersiz siyah hamlesi", None

            board[tr][tc] = piece
            board[fr][fc] = ""
            if piece == "P" and tr == 0:
                board[tr][tc] = "Q"
            elif piece == "p" and tr == 7:
                board[tr][tc] = "q"

            cols = "abcdefgh"
            notation = f"{cols[fc]}{8-fr}->{cols[tc]}{8-tr}"
            cap_val = self.PIECE_VAL.get(target.lower(), 0) if target else 0
            center_bonus = 2 if (2 <= tr <= 5 and 2 <= tc <= 5) else 0
            g["moves"].append({
                "color": color,
                "move": notation,
                "piece": piece,
                "captured": target,
                "score": cap_val + center_bonus,
            })
            g["last_move"] = {"fr": fr, "fc": fc, "tr": tr, "tc": tc}
            g["draw_offer"] = None
            g["updated_at"] = time.time()

            if target.lower() == "k":
                winner = g["white"] if color == "w" else g["black"]
                self._finish_game_locked(g, winner, "sah_alindi")
            else:
                g["turn"] = "b" if color == "w" else "w"
                g["last_tick"] = time.time()
                if g.get("bot_level") and g["turn"] == "b":
                    self._schedule_bot_reply(gid)

            return True, "ok", dict(g)

    def resign(self, gid: str, color: str) -> tuple[bool, Optional[dict]]:
        with self._lock:
            g = self._games.get(gid)
            if not g or g["status"] != "active":
                return False, None
            winner = g["black"] if color == "w" else g["white"]
            self._finish_game_locked(g, winner, "teslim")
            return True, dict(g)

    def offer_draw(self, gid: str, color: str) -> tuple[bool, str, Optional[dict]]:
        with self._lock:
            g = self._games.get(gid)
            if not g or g["status"] != "active" or g.get("bot_level"):
                return False, "Berabere teklifi yapilamaz", None
            g["draw_offer"] = color
            g["updated_at"] = time.time()
            return True, "ok", dict(g)

    def respond_draw(self, gid: str, color: str, accept: bool) -> tuple[bool, Optional[dict]]:
        with self._lock:
            g = self._games.get(gid)
            if not g or g["status"] != "active" or not g.get("draw_offer") or g["draw_offer"] == color:
                return False, None
            g["draw_offer"] = None
            if accept:
                self._finish_game_locked(g, "Berabere", "berabere")
            g["updated_at"] = time.time()
            return True, dict(g)

    def add_chat(self, gid: str, sender: str, text: str) -> tuple[bool, Optional[dict]]:
        text = text.strip()[:160]
        if not text:
            return False, None
        with self._lock:
            g = self._games.get(gid)
            if not g or g.get("bot_level"):
                return False, None
            g["chat"].append({"sender": sender[:20], "text": text, "time": time.strftime("%H:%M")})
            if len(g["chat"]) > 60:
                g["chat"] = g["chat"][-60:]
            return True, dict(g)

    def offer_rematch(self, gid: str, color: str) -> tuple[bool, Optional[dict]]:
        with self._lock:
            g = self._games.get(gid)
            if not g or g["status"] != "finished" or g.get("bot_level"):
                return False, None
            g["rematch_offer"] = color
            g["updated_at"] = time.time()
            return True, dict(g)

    def respond_rematch(self, gid: str, color: str, accept: bool) -> tuple[bool, Optional[dict]]:
        with self._lock:
            g = self._games.get(gid)
            if not g or g["status"] != "finished" or not g.get("rematch_offer") or g["rematch_offer"] == color:
                return False, None
            g["rematch_offer"] = None
            if accept:
                # Swap colors for rematch
                new_g = self._new_game(g["black"], g["white"], g["time_control"])
                g["rematch_game_id"] = new_g["game_id"]
            g["updated_at"] = time.time()
            return True, dict(g)

    def analyze_game(self, gid: str) -> Optional[dict]:
        with self._lock:
            g = self._games.get(gid)
            if not g:
                return None
            annotated = []
            counts = {
                "w": {"brilliant": 0, "good": 0, "inaccuracy": 0, "blunder": 0, "score_sum": 0, "n": 0},
                "b": {"brilliant": 0, "good": 0, "inaccuracy": 0, "blunder": 0, "score_sum": 0, "n": 0},
            }
            moves = g["moves"]
            for idx, m in enumerate(moves):
                c = m["color"]
                sc = m.get("score", 0)
                next_cap = moves[idx + 1].get("score", 0) if idx + 1 < len(moves) else 0
                net = sc - next_cap
                if sc >= 30 and net >= 0:
                    label, tag, acc = "Çok İyi Hamle", "brilliant", 100
                elif net <= -30:
                    label, tag, acc = "Büyük Hata", "blunder", 20
                elif net <= -10:
                    label, tag, acc = "Hata", "inaccuracy", 55
                else:
                    label, tag, acc = "İyi Hamle", "good", 88
                counts[c][tag] += 1
                counts[c]["score_sum"] += acc
                counts[c]["n"] += 1
                annotated.append({"num": idx + 1, "color": c, "move": m["move"], "label": label, "tag": tag})

            w_acc = round(counts["w"]["score_sum"] / counts["w"]["n"]) if counts["w"]["n"] else 100
            b_acc = round(counts["b"]["score_sum"] / counts["b"]["n"]) if counts["b"]["n"] else 100
            return {
                "game_id": gid,
                "white": g["white"],
                "black": g["black"],
                "white_accuracy": w_acc,
                "black_accuracy": b_acc,
                "summary": counts,
                "moves": annotated,
            }


class RamCloudServer(ThreadingHTTPServer):
    allow_reuse_address = True
    daemon_threads = True

    def __init__(self, server_address, handler_cls, store: RamStore, api_key: str, max_item_bytes: int):
        super().__init__(server_address, handler_cls)
        self.store = store
        self.api_key = api_key
        self.max_item_bytes = max_item_bytes
        self.accounts = AccountStore()
        self.chess = ChessManager(self.accounts)
        self.require_heartbeat = bool(os.environ.get("RENDER"))
        self.last_heartbeat: float = 0.0

    def is_cmd_online(self) -> bool:
        if not self.require_heartbeat:
            return True
        return (time.time() - self.last_heartbeat) <= 15.0


class RamCloudHandler(BaseHTTPRequestHandler):
    server: RamCloudServer

    def log_message(self, format: str, *args) -> None:
        ts = time.strftime("%H:%M:%S")
        print(f"[{ts}] {self.client_address[0]} - {format % args}", flush=True)

    def _send_cors_headers(self) -> None:
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, PUT, DELETE, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Authorization, X-API-Key, Content-Type")

    def _send_json(self, status: int, payload: dict) -> None:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self._send_cors_headers()
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _check_auth(self, query: dict[str, list[str]]) -> bool:
        token = ""
        auth_header = self.headers.get("Authorization", "")
        if auth_header.lower().startswith("bearer "):
            token = auth_header[7:].strip()
        elif "X-API-Key" in self.headers:
            token = self.headers.get("X-API-Key", "").strip()
        elif "key" in query and query["key"]:
            token = query["key"][0].strip()
        return bool(token) and hmac.compare_digest(token, self.server.api_key)

    def _parse_url(self) -> tuple[str, dict[str, list[str]]]:
        parsed = urllib.parse.urlsplit(self.path)
        return parsed.path, urllib.parse.parse_qs(parsed.query)

    def _read_json_body(self) -> Optional[dict]:
        try:
            length = int(self.headers.get("Content-Length", "0"))
            if length <= 0 or length > 2 * 1024 * 1024:
                return {}
            return json.loads(self.rfile.read(length).decode("utf-8"))
        except Exception:
            return None

    def do_OPTIONS(self) -> None:
        self.send_response(HTTPStatus.NO_CONTENT)
        self._send_cors_headers()
        self.end_headers()

    def do_GET(self) -> None:
        path, query = self._parse_url()

        if path == "/health" or path == "/api/health":
            self._send_json(HTTPStatus.OK, {
                "status": "online" if self.server.is_cmd_online() else "offline",
                "cmd_online": self.server.is_cmd_online(),
                "service": "ram-cloud-api",
            })
            return

        if path == "/sync/pull":
            if not self._check_auth(query):
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid API key"})
                return
            self._send_json(HTTPStatus.OK, self.server.accounts.export_state())
            return

        if path == "/" or path == "/index.html":
            base_dir = os.path.dirname(os.path.abspath(__file__))
            index_path = os.path.join(base_dir, "web", "index.html")
            if not os.path.isfile(index_path):
                index_path = os.path.join(base_dir, "index.html")
            if os.path.isfile(index_path):
                with open(index_path, "rb") as f:
                    html = f.read()
                self.send_response(HTTPStatus.OK)
                self._send_cors_headers()
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(html)))
                self.end_headers()
                self.wfile.write(html)
                return

        if not self._check_auth(query):
            self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid or missing API key"})
            return

        if path == "/leaderboard":
            self._send_json(HTTPStatus.OK, {"players": self.server.accounts.leaderboard()})
            return

        if path == "/auth/profile":
            uname = (query.get("username") or [""])[0]
            u = self.server.accounts.get_public(uname)
            if not u:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Kullanici bulunamadi"})
                return
            self._send_json(HTTPStatus.OK, u)
            return

        if path == "/chess/games":
            self._send_json(HTTPStatus.OK, {"games": self.server.chess.list_games()})
            return

        if path == "/chess/matchmake":
            ticket = (query.get("ticket") or [""])[0]
            self._send_json(HTTPStatus.OK, self.server.chess.poll_ticket(ticket))
            return

        if path.startswith("/chess/game/") and path.endswith("/analyze"):
            gid = path[len("/chess/game/"):-len("/analyze")].strip("/")
            res = self.server.chess.analyze_game(gid)
            if not res:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Oyun bulunamadi"})
                return
            self._send_json(HTTPStatus.OK, res)
            return

        if path.startswith("/chess/game/"):
            gid = path[len("/chess/game/"):].strip("/")
            game = self.server.chess.get_game(gid)
            if not game:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Oyun bulunamadi"})
                return
            self._send_json(HTTPStatus.OK, game)
            return

        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Endpoint not found"})

    def do_POST(self) -> None:
        path, query = self._parse_url()

        if path == "/heartbeat":
            if not self._check_auth(query):
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid API key"})
                return
            self.server.last_heartbeat = time.time()
            self._send_json(HTTPStatus.OK, {"online": True, "version": self.server.accounts.version})
            return

        if path == "/heartbeat/stop":
            if not self._check_auth(query):
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid API key"})
                return
            self.server.last_heartbeat = 0.0
            self._send_json(HTTPStatus.OK, {"online": False})
            return

        if path == "/sync/push":
            if not self._check_auth(query):
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid API key"})
                return
            body = self._read_json_body()
            if body is None:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return
            self.server.accounts.import_state(body)
            self._send_json(HTTPStatus.OK, {"synced": True, "version": self.server.accounts.version})
            return

        if not self._check_auth(query):
            self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid or missing API key"})
            return

        body = self._read_json_body()
        if body is None:
            self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
            return

        if path in ("/chess/matchmake", "/chess/bot") and not self.server.is_cmd_online():
            self._send_json(HTTPStatus.SERVICE_UNAVAILABLE, {"error": "Eşleşme bulunamıyor — sunucu API key çevrimdışı"})
            return

        if path == "/auth/register":
            ok, msg, user = self.server.accounts.register(str(body.get("username", "")), str(body.get("password", "")))
            if not ok:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": msg})
                return
            self._send_json(HTTPStatus.OK, {"user": user})
            return

        if path == "/auth/login":
            ok, msg, user = self.server.accounts.login(str(body.get("username", "")), str(body.get("password", "")))
            if not ok:
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": msg})
                return
            self._send_json(HTTPStatus.OK, {"user": user})
            return

        if path == "/chess/matchmake":
            res = self.server.chess.matchmake(str(body.get("nick", "Oyuncu")), str(body.get("time_control", "5")))
            self._send_json(HTTPStatus.OK, res)
            return

        if path == "/chess/bot":
            g = self.server.chess.start_bot_game(
                str(body.get("nick", "Oyuncu")),
                str(body.get("level", "medium")),
                str(body.get("time_control", "5")),
            )
            self._send_json(HTTPStatus.OK, g)
            return

        if path == "/chess/cancel":
            ok = self.server.chess.cancel_ticket(str(body.get("ticket", "")))
            self._send_json(HTTPStatus.OK, {"cancelled": ok})
            return

        if path.startswith("/chess/game/") and path.endswith("/move"):
            gid = path[len("/chess/game/"):-len("/move")].strip("/")
            try:
                ok, msg, game = self.server.chess.make_move(
                    gid, str(body.get("color", "")), int(body["fr"]), int(body["fc"]), int(body["tr"]), int(body["tc"])
                )
            except (KeyError, ValueError, TypeError):
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Eksik hamle verisi"})
                return
            if not ok:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": msg})
                return
            self._send_json(HTTPStatus.OK, game)
            return

        if path.startswith("/chess/game/") and path.endswith("/resign"):
            gid = path[len("/chess/game/"):-len("/resign")].strip("/")
            ok, game = self.server.chess.resign(gid, str(body.get("color", "")))
            if not ok:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Oyun aktif degil"})
                return
            self._send_json(HTTPStatus.OK, game)
            return

        if path.startswith("/chess/game/") and path.endswith("/draw"):
            gid = path[len("/chess/game/"):-len("/draw")].strip("/")
            ok, msg, game = self.server.chess.offer_draw(gid, str(body.get("color", "")))
            if not ok:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": msg})
                return
            self._send_json(HTTPStatus.OK, game)
            return

        if path.startswith("/chess/game/") and path.endswith("/draw/respond"):
            gid = path[len("/chess/game/"):-len("/draw/respond")].strip("/")
            ok, game = self.server.chess.respond_draw(gid, str(body.get("color", "")), bool(body.get("accept", False)))
            if not ok:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Gecersiz berabere yaniti"})
                return
            self._send_json(HTTPStatus.OK, game)
            return

        if path.startswith("/chess/game/") and path.endswith("/chat"):
            gid = path[len("/chess/game/"):-len("/chat")].strip("/")
            ok, game = self.server.chess.add_chat(gid, str(body.get("sender", "Oyuncu")), str(body.get("text", "")))
            if not ok:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Mesaj gonderilemedi"})
                return
            self._send_json(HTTPStatus.OK, game)
            return

        if path.startswith("/chess/game/") and path.endswith("/rematch"):
            gid = path[len("/chess/game/"):-len("/rematch")].strip("/")
            ok, game = self.server.chess.offer_rematch(gid, str(body.get("color", "")))
            if not ok:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Tekrar oyna teklifi gonderilemedi"})
                return
            self._send_json(HTTPStatus.OK, game)
            return

        if path.startswith("/chess/game/") and path.endswith("/rematch/respond"):
            gid = path[len("/chess/game/"):-len("/rematch/respond")].strip("/")
            ok, game = self.server.chess.respond_rematch(gid, str(body.get("color", "")), bool(body.get("accept", False)))
            if not ok:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Gecersiz tekrar oyna yaniti"})
                return
            self._send_json(HTTPStatus.OK, game)
            return

        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Endpoint not found"})


def run_heartbeat_client(remote_url: str, api_key: str, config_dir: str) -> int:
    remote = remote_url.strip().rstrip("/")
    os.makedirs(config_dir, exist_ok=True)
    users_file = os.path.join(config_dir, "users.json")
    logs_file = os.path.join(config_dir, "match_logs.json")

    def _load_local() -> dict:
        users = {}
        logs = []
        if os.path.isfile(users_file):
            try:
                with open(users_file, "r", encoding="utf-8") as f:
                    users = json.load(f)
            except Exception:
                pass
        if os.path.isfile(logs_file):
            try:
                with open(logs_file, "r", encoding="utf-8") as f:
                    logs = json.load(f)
            except Exception:
                pass
        return {"users": users, "match_logs": logs}

    def _save_local(data: dict) -> None:
        try:
            users_txt = os.path.join(config_dir, "users.txt")
            logs_txt = os.path.join(config_dir, "match_logs.txt")
            if isinstance(data.get("users"), dict):
                with open(users_file, "w", encoding="utf-8") as f:
                    json.dump(data["users"], f, ensure_ascii=False, indent=2)
                with open(users_txt, "w", encoding="utf-8") as f:
                    f.write("KULLANICI | ELO | GALIBIYET | MAGLUBIYET | KAYIT\n")
                    f.write("-" * 64 + "\n")
                    for u in sorted(data["users"].values(), key=lambda x: -x.get("elo", 100)):
                        f.write(
                            f"{u.get('username','?')} | ELO: {u.get('elo',100)} | "
                            f"{u.get('wins',0)}G / {u.get('losses',0)}M | {u.get('created_at','')}\n"
                        )
            if isinstance(data.get("match_logs"), list):
                with open(logs_file, "w", encoding="utf-8") as f:
                    json.dump(data["match_logs"], f, ensure_ascii=False, indent=2)
                with open(logs_txt, "w", encoding="utf-8") as f:
                    for m in data["match_logs"]:
                        f.write(
                            f"[{m.get('time','')}] {m.get('white','?')} vs {m.get('black','?')} | "
                            f"{m.get('time_control','?')} dk | Kazanan: {m.get('winner','?')} "
                            f"(+{m.get('elo_delta',0)} ELO) | Sebep: {m.get('reason','')} | "
                            f"{m.get('moves',0)} hamle\n"
                        )
        except Exception:
            pass

    def _req(method: str, ep: str, payload: Optional[dict] = None) -> Optional[dict]:
        try:
            body = json.dumps(payload).encode("utf-8") if payload is not None else (b"{}" if method == "POST" else None)
            req = urllib.request.Request(
                f"{remote}{ep}",
                data=body,
                method=method,
                headers={"X-API-Key": api_key, "Content-Type": "application/json"},
            )
            with urllib.request.urlopen(req, timeout=10) as r:
                return json.loads(r.read().decode("utf-8"))
        except Exception:
            return None

    line = "=" * 68
    print(f"\n{line}")
    print("  Servers Satranc — CMD KONTROL PANELI")
    print(line)
    print(f"  SITE URL       : {remote}")
    print(f"  PUBLIC API KEY : {api_key}")
    print(f"  CONFIG KLASORU : {config_dir}")
    print(line)
    print("  Bu CMD acik oldugu surece site ACIK, kapattiginda KAPALI olur.\n", flush=True)

    stop_flag = threading.Event()
    is_online = False
    pushed_initial = False
    last_version = -1

    def _on_exit(*_a) -> None:
        stop_flag.set()
        pulled = _req("GET", "/sync/pull")
        if pulled:
            _save_local(pulled)
        _req("POST", "/heartbeat/stop")

    signal.signal(signal.SIGINT, _on_exit)
    signal.signal(signal.SIGTERM, _on_exit)
    atexit.register(lambda: _req("POST", "/heartbeat/stop"))

    while not stop_flag.is_set():
        res = _req("POST", "/heartbeat")
        if res and res.get("online"):
            if not is_online:
                is_online = True
                print("  [ONLINE] Site aktif! Oyuncular giris yapip satranc oynayabilir.", flush=True)
            if not pushed_initial:
                local_data = _load_local()
                if local_data["users"] or local_data["match_logs"]:
                    _req("POST", "/sync/push", local_data)
                pushed_initial = True
            ver = res.get("version", 0)
            if ver != last_version:
                pulled = _req("GET", "/sync/pull")
                if pulled:
                    _save_local(pulled)
                    last_version = ver
        else:
            if is_online:
                is_online = False
                print("  [BAGLANTI KESILDI] Yeniden baglaniliyor...", flush=True)
        stop_flag.wait(4.0)
    return 0


def find_available_port(preferred: int) -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        if s.connect_ex(("127.0.0.1", preferred)) != 0:
            return preferred
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def main() -> int:
    env_port = int(os.environ.get("PORT", "8787"))
    env_key = os.environ.get("RAMCLOUD_API_KEY", "")
    is_render = bool(os.environ.get("RENDER"))

    parser = argparse.ArgumentParser(description="servers.ll.app Chess & RAM Cloud")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=env_port)
    parser.add_argument("--max-mb", type=int, default=512)
    parser.add_argument("--max-item-mb", type=int, default=64)
    parser.add_argument("--direct", action="store_true")
    parser.add_argument("--api-key", default=env_key)
    parser.add_argument("--heartbeat-url", default="")
    parser.add_argument("--config-dir", default="")
    args = parser.parse_args()

    if args.heartbeat_url.strip():
        cfg = args.config_dir.strip() or os.path.join(os.path.dirname(os.path.abspath(__file__)), "config")
        key = args.api_key.strip() or "ramcloud_OTnWAwqdySZfCbhQ1lOi1ljYoG1tv3QC"
        return run_heartbeat_client(args.heartbeat_url.strip(), key, cfg)

    direct_mode = args.direct or is_render
    bind_host = "0.0.0.0" if direct_mode else args.host
    port = args.port if is_render else find_available_port(args.port)
    api_key = args.api_key.strip() if args.api_key.strip() else f"ramcloud_{secrets.token_urlsafe(24)}"
    store = RamStore(max_bytes=args.max_mb * 1024 * 1024)
    server = RamCloudServer((bind_host, port), RamCloudHandler, store=store, api_key=api_key, max_item_bytes=args.max_item_mb * 1024 * 1024)

    print(f"servers.ll.app listening on http://{bind_host}:{port}", flush=True)
    try:
        server.serve_forever()
    finally:
        server.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
