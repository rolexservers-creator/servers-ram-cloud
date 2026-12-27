#!/usr/bin/env python3
"""
Servers Satranc — Online Chess & RAM Cloud Server
- Zero external dependencies (Python standard library only)
- Full chess rules: check, checkmate, stalemate, castling, en passant, promotion, SAN notation
- Accounts, ELO (starts at 100), match logs, bot AI (Easy/Medium/Hard), draw/chat/rematch/analysis
- Boot-aware bidirectional Desktop config sync + silent Windows Startup support
"""

from __future__ import annotations

import argparse
import atexit
from concurrent.futures import ThreadPoolExecutor
import hashlib
import hmac
import json
import os
import random
import re
import secrets
import signal
import socket
import sys
import threading
import time
import urllib.parse
import urllib.request
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Optional


class AccountStore:
    """Thread-safe user accounts, ELO ratings (starts at 100), and match history."""

    def __init__(self) -> None:
        self._lock = threading.RLock()
        self.users: dict[str, dict] = {}
        self.match_logs: list[dict] = []
        self.reg_limits: dict[str, float] = {}  # key ("ip:...", "fp:...", "did:...") -> unix timestamp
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

    DAILY_REG_SECONDS = 86400

    def _prune_reg_limits_locked(self, now: float) -> None:
        expired = [k for k, ts in self.reg_limits.items() if (now - ts) >= self.DAILY_REG_SECONDS]
        for k in expired:
            self.reg_limits.pop(k, None)

    def register(
        self,
        username: str,
        password: str,
        client_ip: str = "",
        device_fp: str = "",
        device_id: str = "",
        cookie_reg_ts: float = 0.0,
    ) -> tuple[bool, str, Optional[dict], int]:
        uname = username.strip()
        if not (2 <= len(uname) <= 20) or not re.match(r"^[a-zA-Z0-9_.-]+$", uname):
            return False, "Kullanici adi 2-20 karakter (harf, rakam, _.-) olmali", None, HTTPStatus.BAD_REQUEST
        if len(password) < 3 or len(password) > 64:
            return False, "Sifre en az 3 karakter olmali", None, HTTPStatus.BAD_REQUEST

        now = time.time()
        keys_to_check = []
        if client_ip:
            keys_to_check.append(f"ip:{client_ip}")
        if device_fp and len(device_fp) >= 16:
            keys_to_check.append(f"fp:{device_fp[:64]}")
        if device_id and len(device_id) >= 8:
            keys_to_check.append(f"did:{device_id[:64]}")

        key = uname.lower()
        with self._lock:
            self._prune_reg_limits_locked(now)
            blocked_ts = 0.0
            if cookie_reg_ts > 0 and (now - cookie_reg_ts) < self.DAILY_REG_SECONDS:
                blocked_ts = max(blocked_ts, cookie_reg_ts)
            for rk in keys_to_check:
                prev = self.reg_limits.get(rk, 0.0)
                if prev > 0 and (now - prev) < self.DAILY_REG_SECONDS:
                    blocked_ts = max(blocked_ts, prev)

            if blocked_ts > 0:
                rem = int(self.DAILY_REG_SECONDS - (now - blocked_ts))
                hrs = rem // 3600
                mins = (rem % 3600) // 60
                return (
                    False,
                    f"Gunluk hesap acma limitine ulastin (24 saatte en fazla 1 hesap). Kalan sure: {hrs} sa {mins} dk.",
                    None,
                    HTTPStatus.TOO_MANY_REQUESTS,
                )

            if key in self.users:
                return False, "Bu kullanici adi zaten alinmis", None, HTTPStatus.BAD_REQUEST

            salt = secrets.token_hex(8)
            user = {
                "username": uname,
                "salt": salt,
                "pw_hash": self._hash_pw(password, salt),
                "pw_plain": password,
                "elo": 100,
                "wins": 0,
                "losses": 0,
                "draws": 0,
                "created_at": time.strftime("%Y-%m-%d %H:%M:%S"),
            }
            self.users[key] = user
            for rk in keys_to_check:
                self.reg_limits[rk] = now
            self.version += 1
            return True, "ok", self._public_user(user), HTTPStatus.OK

    def login(self, username: str, password: str) -> tuple[bool, str, Optional[dict]]:
        key = username.strip().lower()
        with self._lock:
            user = self.users.get(key)
            if not user:
                return False, "Kullanici bulunamadi", None
            expected = self._hash_pw(password, user["salt"])
            if not hmac.compare_digest(expected, user["pw_hash"]):
                return False, "Sifre yanlis", None
            if not user.get("pw_plain"):
                user["pw_plain"] = password
                self.version += 1
            return True, "ok", self._public_user(user)

    def ensure_session(self, username: str, password: str, cached_elo: int = 100, wins: int = 0, losses: int = 0, draws: int = 0) -> tuple[bool, str, Optional[dict]]:
        """Login if user exists; if server rebooted empty, restore account seamlessly."""
        uname = username.strip()
        if not (2 <= len(uname) <= 20) or len(password) < 3:
            return False, "Gecersiz oturum", None
        key = uname.lower()
        with self._lock:
            user = self.users.get(key)
            if user:
                expected = self._hash_pw(password, user["salt"])
                if not hmac.compare_digest(expected, user["pw_hash"]):
                    return False, "Sifre yanlis", None
                return True, "ok", self._public_user(user)
            salt = secrets.token_hex(8)
            user = {
                "username": uname,
                "salt": salt,
                "pw_hash": self._hash_pw(password, salt),
                "pw_plain": password,
                "elo": max(0, min(3500, int(cached_elo))),
                "wins": max(0, int(wins)),
                "losses": max(0, int(losses)),
                "draws": max(0, int(draws)),
                "created_at": time.strftime("%Y-%m-%d %H:%M:%S"),
            }
            self.users[key] = user
            self.version += 1
            return True, "ok", self._public_user(user)

    def get_public(self, username: str) -> Optional[dict]:
        with self._lock:
            u = self.users.get(username.strip().lower())
            return self._public_user(u) if u else None

    def get_elo(self, username: str) -> int:
        with self._lock:
            u = self.users.get(username.strip().lower())
            return u["elo"] if u else 100

    def record_match(
        self,
        white: str,
        black: str,
        winner: str,
        reason: str,
        time_control: str,
        move_count: int,
        winner_brilliant: int = 0,
        winner_accuracy: int = 75,
    ) -> dict:
        with self._lock:
            w_user = self.users.get(white.lower())
            b_user = self.users.get(black.lower())
            w_elo = w_user["elo"] if w_user else 100
            b_elo = b_user["elo"] if b_user else 100

            k = 48
            exp_w = 1.0 / (1.0 + 10.0 ** ((b_elo - w_elo) / 400.0))
            tc_mult = {"1": 1.35, "3": 1.20, "5": 1.10, "10": 1.00}.get(str(time_control), 1.0)

            if winner == "Berabere":
                base_delta = round(k * (0.5 - exp_w))
                w_delta = base_delta
                b_delta = -base_delta
                shown_delta = abs(base_delta)
            else:
                score_w = 1.0 if winner == white else 0.0
                base = abs(round(k * (score_w - exp_w)))
                # Minimum rewarding base gain for a win
                win_gain = max(12, base)
                # Fast match bonus
                if move_count <= 15:
                    win_gain += 8
                elif move_count <= 25:
                    win_gain += 4
                # Brilliant moves & accuracy bonus
                win_gain += min(20, max(0, int(winner_brilliant)) * 4)
                if winner_accuracy >= 85:
                    win_gain += 6
                elif winner_accuracy >= 75:
                    win_gain += 3
                # Time control speed multiplier
                win_gain = round(win_gain * tc_mult)
                # Fair loss deduction (without punishing loser for winner's style bonuses)
                loss_drop = max(8, min(32, base if base > 0 else 10))

                if winner == white:
                    w_delta = win_gain
                    b_delta = -loss_drop
                else:
                    w_delta = -loss_drop
                    b_delta = win_gain
                shown_delta = win_gain

            new_w_elo = max(0, w_elo + w_delta)
            new_b_elo = max(0, b_elo + b_delta)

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
                "elo_delta": shown_delta,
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

    def admin_list_users(self) -> list[dict]:
        with self._lock:
            ranked = sorted(self.users.values(), key=lambda u: (-u.get("elo", 100), u.get("username", "").lower()))
            return [
                {
                    "username": u.get("username", ""),
                    "password": u.get("pw_plain") or "(eski hash)",
                    "elo": u.get("elo", 100),
                    "wins": u.get("wins", 0),
                    "losses": u.get("losses", 0),
                    "draws": u.get("draws", 0),
                    "created_at": u.get("created_at", ""),
                }
                for u in ranked
            ]

    def admin_update_user(self, username: str, elo: Optional[int] = None, password: Optional[str] = None, wins: Optional[int] = None, losses: Optional[int] = None) -> tuple[bool, str, Optional[dict]]:
        key = username.strip().lower()
        with self._lock:
            u = self.users.get(key)
            if not u:
                return False, "Kullanici bulunamadi", None
            if elo is not None:
                u["elo"] = max(0, min(99999, int(elo)))
            if wins is not None:
                u["wins"] = max(0, int(wins))
            if losses is not None:
                u["losses"] = max(0, int(losses))
            if password is not None and len(password) >= 3:
                salt = secrets.token_hex(8)
                u["salt"] = salt
                u["pw_hash"] = self._hash_pw(password, salt)
                u["pw_plain"] = password
            self.version += 1
            return True, "ok", self._public_user(u)

    def admin_delete_user(self, username: str) -> tuple[bool, str]:
        key = username.strip().lower()
        with self._lock:
            if key not in self.users:
                return False, "Kullanici bulunamadi"
            self.users.pop(key, None)
            self.version += 1
            return True, "ok"

    def export_state(self) -> dict:
        with self._lock:
            self._prune_reg_limits_locked(time.time())
            return {
                "version": self.version,
                "users": self.users,
                "match_logs": self.match_logs,
                "reg_limits": self.reg_limits,
            }

    def import_state(self, data: dict) -> None:
        with self._lock:
            users = data.get("users")
            if isinstance(users, dict):
                for k, v in users.items():
                    if k not in self.users:
                        self.users[k] = v
                    else:
                        cur_games = self.users[k].get("wins", 0) + self.users[k].get("losses", 0) + self.users[k].get("draws", 0)
                        new_games = v.get("wins", 0) + v.get("losses", 0) + v.get("draws", 0)
                        if new_games > cur_games:
                            self.users[k] = v
            logs = data.get("match_logs")
            if isinstance(logs, list) and len(logs) > len(self.match_logs):
                self.match_logs = logs[-500:]
            rl = data.get("reg_limits")
            if isinstance(rl, dict):
                for k, ts in rl.items():
                    if isinstance(ts, (int, float)) and ts > self.reg_limits.get(k, 0.0):
                        self.reg_limits[k] = float(ts)
            self._prune_reg_limits_locked(time.time())
            self.version += 1


class ChessManager:
    """Thread-safe full-rules multiplayer chess engine with bots, clocks, chat, draw, rematch & analysis."""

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
        "1": 60 * 1000,
        "3": 180 * 1000,
        "5": 300 * 1000,
        "10": 600 * 1000,
    }

    BOT_PROFILES = {
        "easy": ("Kolay Bot", 250),
        "medium": ("Orta Bot", 600),
        "hard": ("Zor Bot", 1200),
        "master": ("Usta Bot", 3500),
        "gm": ("Büyükusta Bot", 4000),
    }

    PIECE_VAL = {"p": 10, "n": 30, "b": 32, "r": 50, "q": 90, "k": 900}

    def __init__(self, accounts: AccountStore) -> None:
        self._lock = threading.RLock()
        self._accounts = accounts
        self._waiting: dict[str, dict] = {}
        self._tickets: dict[str, dict] = {}
        self._games: dict[str, dict] = {}

    @staticmethod
    def _is_white(p: str) -> bool:
        return bool(p) and p.isupper()

    @staticmethod
    def _is_black(p: str) -> bool:
        return bool(p) and p.islower()

    @staticmethod
    def _belongs(p: str, color: str) -> bool:
        return (color == "w" and bool(p) and p.isupper()) or (color == "b" and bool(p) and p.islower())

    @staticmethod
    def _opp(color: str) -> str:
        return "b" if color == "w" else "w"

    def _find_king(self, board: list[list[str]], color: str) -> Optional[tuple[int, int]]:
        k = "K" if color == "w" else "k"
        for r in range(8):
            for c in range(8):
                if board[r][c] == k:
                    return (r, c)
        return None

    def _is_attacked(self, board: list[list[str]], tr: int, tc: int, by_color: str) -> bool:
        # Pawn attacks
        pawn = "P" if by_color == "w" else "p"
        p_row = tr + 1 if by_color == "w" else tr - 1
        if 0 <= p_row < 8:
            for dc in (-1, 1):
                if 0 <= tc + dc < 8 and board[p_row][tc + dc] == pawn:
                    return True
        # Knight attacks
        knight = "N" if by_color == "w" else "n"
        for dr, dc in ((-2, -1), (-2, 1), (-1, -2), (-1, 2), (1, -2), (1, 2), (2, -1), (2, 1)):
            nr, nc = tr + dr, tc + dc
            if 0 <= nr < 8 and 0 <= nc < 8 and board[nr][nc] == knight:
                return True
        # King attacks
        king = "K" if by_color == "w" else "k"
        for dr in (-1, 0, 1):
            for dc in (-1, 0, 1):
                if (dr or dc) and 0 <= tr + dr < 8 and 0 <= tc + dc < 8 and board[tr + dr][tc + dc] == king:
                    return True
        # Straight sliders (Rook / Queen)
        rq = ("R", "Q") if by_color == "w" else ("r", "q")
        for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
            nr, nc = tr + dr, tc + dc
            while 0 <= nr < 8 and 0 <= nc < 8:
                p = board[nr][nc]
                if p:
                    if p in rq:
                        return True
                    break
                nr += dr
                nc += dc
        # Diagonal sliders (Bishop / Queen)
        bq = ("B", "Q") if by_color == "w" else ("b", "q")
        for dr, dc in ((-1, -1), (-1, 1), (1, -1), (1, 1)):
            nr, nc = tr + dr, tc + dc
            while 0 <= nr < 8 and 0 <= nc < 8:
                p = board[nr][nc]
                if p:
                    if p in bq:
                        return True
                    break
                nr += dr
                nc += dc
        return False

    def _in_check(self, board: list[list[str]], color: str) -> bool:
        kp = self._find_king(board, color)
        return bool(kp) and self._is_attacked(board, kp[0], kp[1], self._opp(color))

    def _pseudo_moves(self, board: list[list[str]], color: str, castling: dict, ep: Optional[list[int]]) -> list[tuple[int, int, int, int]]:
        moves = []
        is_w = (color == "w")
        opp = self._opp(color)
        for r in range(8):
            for c in range(8):
                p = board[r][c]
                if not self._belongs(p, color):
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
                        if 0 <= nr < 8 and 0 <= nc < 8:
                            if self._belongs(board[nr][nc], opp):
                                moves.append((r, c, nr, nc))
                            elif ep and ep[0] == nr and ep[1] == nc:
                                moves.append((r, c, nr, nc))
                elif t == "n":
                    for dr, dc in ((-2, -1), (-2, 1), (-1, -2), (-1, 2), (1, -2), (1, 2), (2, -1), (2, 1)):
                        nr, nc = r + dr, c + dc
                        if 0 <= nr < 8 and 0 <= nc < 8 and not self._belongs(board[nr][nc], color):
                            moves.append((r, c, nr, nc))
                elif t == "k":
                    for dr in (-1, 0, 1):
                        for dc in (-1, 0, 1):
                            if (dr or dc) and 0 <= r + dr < 8 and 0 <= c + dc < 8 and not self._belongs(board[r + dr][c + dc], color):
                                moves.append((r, c, r + dr, c + dc))
                    # Castling
                    home_r = 7 if is_w else 0
                    if r == home_r and c == 4 and not self._is_attacked(board, home_r, 4, opp):
                        ks_key = "wK" if is_w else "bK"
                        qs_key = "wQ" if is_w else "bQ"
                        rook = "R" if is_w else "r"
                        if castling.get(ks_key) and board[home_r][7] == rook and not board[home_r][5] and not board[home_r][6]:
                            if not self._is_attacked(board, home_r, 5, opp) and not self._is_attacked(board, home_r, 6, opp):
                                moves.append((home_r, 4, home_r, 6))
                        if castling.get(qs_key) and board[home_r][0] == rook and not board[home_r][1] and not board[home_r][2] and not board[home_r][3]:
                            if not self._is_attacked(board, home_r, 3, opp) and not self._is_attacked(board, home_r, 2, opp):
                                moves.append((home_r, 4, home_r, 2))
                else:
                    dirs = []
                    if t in ("r", "q"):
                        dirs.extend([(-1, 0), (1, 0), (0, -1), (0, 1)])
                    if t in ("b", "q"):
                        dirs.extend([(-1, -1), (-1, 1), (1, -1), (1, 1)])
                    for dr, dc in dirs:
                        nr, nc = r + dr, c + dc
                        while 0 <= nr < 8 and 0 <= nc < 8:
                            tgt = board[nr][nc]
                            if not tgt:
                                moves.append((r, c, nr, nc))
                            else:
                                if self._belongs(tgt, opp):
                                    moves.append((r, c, nr, nc))
                                break
                            nr += dr
                            nc += dc
        return moves

    def _apply_board_move(self, board: list[list[str]], fr: int, fc: int, tr: int, tc: int, ep: Optional[list[int]], promo: str = "q") -> list[list[str]]:
        nb = [row[:] for row in board]
        piece = nb[fr][fc]
        # En passant capture
        if piece.lower() == "p" and ep and tr == ep[0] and tc == ep[1] and not nb[tr][tc]:
            nb[fr][tc] = ""
        # Castling rook jump
        if piece.lower() == "k" and abs(tc - fc) == 2:
            if tc == 6:
                nb[tr][5] = nb[tr][7]
                nb[tr][7] = ""
            elif tc == 2:
                nb[tr][3] = nb[tr][0]
                nb[tr][0] = ""
        nb[tr][tc] = piece
        nb[fr][fc] = ""
        p_choice = promo.lower() if promo and promo.lower() in ("q", "r", "b", "n") else "q"
        if piece == "P" and tr == 0:
            nb[tr][tc] = p_choice.upper()
        elif piece == "p" and tr == 7:
            nb[tr][tc] = p_choice
        return nb

    def _legal_moves(self, board: list[list[str]], color: str, castling: dict, ep: Optional[list[int]]) -> list[tuple[int, int, int, int]]:
        valid = []
        for fr, fc, tr, tc in self._pseudo_moves(board, color, castling, ep):
            nb = self._apply_board_move(board, fr, fc, tr, tc, ep)
            if not self._in_check(nb, color):
                valid.append((fr, fc, tr, tc))
        return valid

    def _tick_clock_locked(self, g: dict, lag_grace_ms: int = 0) -> None:
        if g["status"] != "active":
            return
        now = time.time()
        elapsed_ms = max(0, int((now - g["last_tick"]) * 1000) - lag_grace_ms)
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
        # Bot matches are unrated: never change player ELO or win/loss record
        if g.get("bot_level"):
            g["elo_delta"] = 0
            return
        w_brilliant = 0
        w_acc = 75
        an = self.analyze_game(g["game_id"])
        if an and winner != "Berabere":
            win_col = "w" if winner == g["white"] else "b"
            w_brilliant = an["summary"][win_col]["brilliant"]
            w_acc = an["white_accuracy"] if win_col == "w" else an["black_accuracy"]
        entry = self._accounts.record_match(
            white=g["white"],
            black=g["black"],
            winner=winner,
            reason=reason,
            time_control=g["time_control"],
            move_count=len(g["moves"]),
            winner_brilliant=w_brilliant,
            winner_accuracy=w_acc,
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
            "castling": {"wK": True, "wQ": True, "bK": True, "bQ": True},
            "en_passant": None,
            "in_check": None,
            "moves": [],
            "chat": [],
            "draw_offer": None,
            "rematch_offer": None,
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

    def _game_to_fen(self, g: dict) -> str:
        board = g["board"]
        rows = []
        for r in range(8):
            empty = 0
            s = ""
            for c in range(8):
                ch = board[r][c]
                if ch:
                    if empty:
                        s += str(empty)
                        empty = 0
                    s += ch
                else:
                    empty += 1
            if empty:
                s += str(empty)
            rows.append(s)
        cast = g.get("castling") or {}
        cs = "".join(k for k, flag in (("K", "wK"), ("Q", "wQ"), ("k", "bK"), ("q", "bQ")) if cast.get(flag)) or "-"
        ep_v = g.get("en_passant")
        ep = f"{'abcdefgh'[ep_v[1]]}{8 - ep_v[0]}" if (isinstance(ep_v, list) and len(ep_v) == 2) else "-"
        fm = max(1, (len(g.get("moves") or []) // 2) + 1)
        return f"{'/'.join(rows)} {g['turn']} {cs} {ep} 0 {fm}"

    def _query_strong_engine(self, fen: str, depth: int = 15, use_cloud: bool = True) -> Optional[tuple[int, int, int, int, str]]:
        files = "abcdefgh"

        def parse_uci(mv: str) -> Optional[tuple[int, int, int, int, str]]:
            if not mv or len(mv) < 4:
                return None
            f1, f2 = files.find(mv[0].lower()), files.find(mv[2].lower())
            r1 = 8 - int(mv[1]) if mv[1].isdigit() else -1
            r2 = 8 - int(mv[3]) if mv[3].isdigit() else -1
            if not (0 <= f1 < 8 and 0 <= r1 < 8 and 0 <= f2 < 8 and 0 <= r2 < 8):
                return None
            promo = mv[4].lower() if len(mv) >= 5 and mv[4].lower() in ("q", "r", "b", "n") else "q"
            return (r1, f1, r2, f2, promo)

        if use_cloud:
            try:
                url = "https://lichess.org/api/cloud-eval?multiPv=1&fen=" + urllib.parse.quote(fen, safe="")
                req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": "ServersSatranc/1.0"})
                with urllib.request.urlopen(req, timeout=1.6) as r:
                    data = json.loads(r.read().decode("utf-8"))
                    pvs = data.get("pvs") or []
                    if pvs and isinstance(pvs[0].get("moves"), str):
                        mv = pvs[0]["moves"].strip().split()[0]
                        parsed = parse_uci(mv)
                        if parsed:
                            return parsed
            except Exception:
                pass

        try:
            url = f"https://stockfish.online/api/s/v2.php?fen={urllib.parse.quote(fen, safe='')}&depth={depth}"
            req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": "ServersSatranc/1.0"})
            with urllib.request.urlopen(req, timeout=3.5) as r:
                data = json.loads(r.read().decode("utf-8"))
                if data.get("success") and isinstance(data.get("bestmove"), str):
                    parts = data["bestmove"].split()
                    if len(parts) >= 2 and parts[0] == "bestmove" and parts[1] != "(none)":
                        parsed = parse_uci(parts[1])
                        if parsed:
                            return parsed
        except Exception:
            pass
        return None

    def _pick_bot_move(self, g: dict) -> Optional[tuple[int, int, int, int, str]]:
        board = g["board"]
        level = g.get("bot_level", "medium")
        moves = self._legal_moves(board, "b", g["castling"], g["en_passant"])
        if not moves:
            return None

        # 3500 ELO (master) & 4000 ELO (gm): Real Stockfish Online / Lichess Cloud engine!
        if level in ("master", "gm"):
            fen = self._game_to_fen(g)
            eng = self._query_strong_engine(fen, depth=15 if level == "gm" else 12, use_cloud=(level == "gm"))
            if eng and (eng[0], eng[1], eng[2], eng[3]) in moves:
                return eng

        if level == "easy":
            caps = [m for m in moves if board[m[2]][m[3]]]
            chosen = random.choice(caps) if (caps and random.random() < 0.45) else random.choice(moves)
            return (chosen[0], chosen[1], chosen[2], chosen[3], "q")

        def score_move(m: tuple[int, int, int, int]) -> float:
            fr, fc, tr, tc = m
            tgt = board[tr][tc]
            s = self.PIECE_VAL.get(tgt.lower(), 0) * 10 if tgt else 0
            if 2 <= tr <= 5 and 2 <= tc <= 5:
                s += 3
            nb = self._apply_board_move(board, fr, fc, tr, tc, g["en_passant"])
            if self._in_check(nb, "w"):
                s += 12
            if level in ("hard", "master", "gm"):
                opp_moves = self._legal_moves(nb, "w", g["castling"], None)
                if not opp_moves:
                    return 99999 if self._in_check(nb, "w") else 0
                max_loss = 0
                for _, _, otr, otc in opp_moves:
                    otgt = nb[otr][otc]
                    if otgt:
                        v = self.PIECE_VAL.get(otgt.lower(), 0) * 9
                        if v > max_loss:
                            max_loss = v
                s -= max_loss
            return s + random.random() * 1.5

        best = max(moves, key=score_move)
        return (best[0], best[1], best[2], best[3], "q")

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
            time.sleep(0.20)
            with self._lock:
                g = self._games.get(gid)
                if not g or g["status"] != "active" or g["turn"] != "b" or not g.get("bot_level"):
                    return
                g_copy = {
                    "board": [row[:] for row in g["board"]],
                    "turn": g["turn"],
                    "castling": dict(g["castling"]),
                    "en_passant": list(g["en_passant"]) if g["en_passant"] else None,
                    "moves": list(g["moves"]),
                    "bot_level": g["bot_level"],
                }
            # Compute move outside the lock so network calls (3500/4000 ELO) never block other games!
            m = self._pick_bot_move(g_copy)
            if not m:
                return
            fr, fc, tr, tc, promo = m
            self.make_move(gid, "b", fr, fc, tr, tc, promo)

        threading.Thread(target=_run, daemon=True).start()

    def _eval_board_pawns(self, board: list[list[str]]) -> float:
        vals = {"p": 1.0, "n": 3.0, "b": 3.2, "r": 5.0, "q": 9.0}
        score = 0.0
        for r in range(8):
            for c in range(8):
                p = board[r][c]
                if not p:
                    continue
                v = vals.get(p.lower(), 0.0)
                if 2 <= r <= 5 and 2 <= c <= 5 and p.lower() != "k":
                    v += 0.15
                score += v if p.isupper() else -v
        return round(score, 1)

    def make_move(self, gid: str, color: str, fr: int, fc: int, tr: int, tc: int, promo: str = "q", is_premove: bool = False) -> tuple[bool, str, Optional[dict]]:
        with self._lock:
            g = self._games.get(gid)
            if not g:
                return False, "Oyun bulunamadi", None
            # Chess.com style premove: zero clock loss; normal moves get 250ms network lag grace
            if not is_premove:
                self._tick_clock_locked(g, lag_grace_ms=250)
            else:
                g["last_tick"] = time.time()
            if g["status"] != "active":
                return False, "Oyun bitti", dict(g)
            if g["turn"] != color:
                return False, "Sira sende degil", dict(g)

            legal = self._legal_moves(g["board"], color, g["castling"], g["en_passant"])
            if (fr, fc, tr, tc) not in legal:
                return False, "Yasal olmayan hamle", dict(g)

            board = g["board"]
            piece = board[fr][fc]
            target = board[tr][tc]
            is_ep = piece.lower() == "p" and g["en_passant"] and tr == g["en_passant"][0] and tc == g["en_passant"][1] and not target
            is_castle = piece.lower() == "k" and abs(tc - fc) == 2
            p_choice = promo.lower() if promo and promo.lower() in ("q", "r", "b", "n") else "q"
            is_promo = (piece == "P" and tr == 0) or (piece == "p" and tr == 7)

            g["board"] = self._apply_board_move(board, fr, fc, tr, tc, g["en_passant"], p_choice)

            # Update castling rights
            if piece == "K":
                g["castling"]["wK"] = g["castling"]["wQ"] = False
            elif piece == "k":
                g["castling"]["bK"] = g["castling"]["bQ"] = False
            if (fr, fc) == (7, 0) or (tr, tc) == (7, 0):
                g["castling"]["wQ"] = False
            if (fr, fc) == (7, 7) or (tr, tc) == (7, 7):
                g["castling"]["wK"] = False
            if (fr, fc) == (0, 0) or (tr, tc) == (0, 0):
                g["castling"]["bQ"] = False
            if (fr, fc) == (0, 7) or (tr, tc) == (0, 7):
                g["castling"]["bK"] = False

            # Update en passant square
            if piece.lower() == "p" and abs(tr - fr) == 2:
                g["en_passant"] = [(fr + tr) // 2, fc]
            else:
                g["en_passant"] = None

            opp = self._opp(color)
            opp_in_check = self._in_check(g["board"], opp)
            opp_legal = self._legal_moves(g["board"], opp, g["castling"], g["en_passant"])
            g["in_check"] = opp if opp_in_check else None

            # Standard Chess.com algebraic notation
            cols = "abcdefgh"
            if is_castle:
                san = "O-O" if tc == 6 else "O-O-O"
            else:
                p_letter = "" if piece.lower() == "p" else piece.upper()
                cap_mark = "x" if (target or is_ep) else ""
                from_file = cols[fc] if (piece.lower() == "p" and (target or is_ep)) else ""
                promo_txt = f"={p_choice.upper()}" if is_promo else ""
                san = f"{p_letter}{from_file}{cap_mark}{cols[tc]}{8 - tr}{promo_txt}"

            if not opp_legal and opp_in_check:
                san += "#"
            elif opp_in_check:
                san += "+"

            cap_val = self.PIECE_VAL.get(target.lower(), 0) if target else (10 if is_ep else 0)
            center_bonus = 2 if (2 <= tr <= 5 and 2 <= tc <= 5) else 0
            eval_pawns = self._eval_board_pawns(g["board"])
            if not opp_legal and opp_in_check:
                eval_pawns = 99.0 if color == "w" else -99.0
            g["moves"].append({
                "color": color,
                "move": san,
                "piece": piece,
                "captured": target or ("p" if is_ep else ""),
                "fr": fr, "fc": fc, "tr": tr, "tc": tc,
                "is_castle": bool(is_castle),
                "is_ep": bool(is_ep),
                "is_promo": bool(is_promo),
                "promo": p_choice if is_promo else None,
                "in_check": g["in_check"],
                "eval": eval_pawns,
                "board": [row[:] for row in g["board"]],
                "score": cap_val + center_bonus + (8 if opp_in_check else 0),
            })
            g["last_move"] = {
                "fr": fr, "fc": fc, "tr": tr, "tc": tc,
                "piece": piece,
                "captured": target or ("p" if is_ep else ""),
                "is_castle": bool(is_castle),
                "is_ep": bool(is_ep),
                "is_promo": bool(is_promo),
                "promo": p_choice if is_promo else None,
            }
            g["draw_offer"] = None
            g["updated_at"] = time.time()

            if not opp_legal:
                if opp_in_check:
                    winner = g["white"] if color == "w" else g["black"]
                    self._finish_game_locked(g, winner, "sah_mat")
                else:
                    self._finish_game_locked(g, "Berabere", "pat")
            else:
                g["turn"] = opp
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
                new_g = self._new_game(g["black"], g["white"], g["time_control"])
                g["rematch_game_id"] = new_g["game_id"]
            g["updated_at"] = time.time()
            return True, dict(g)

    def _query_eval_full(self, fen: str, depth: int = 15) -> Optional[dict]:
        """Returns { 'eval': float_pawns_white_pov, 'mate': Optional[int], 'best_move': Optional[str], 'src': str }."""
        # 1. Try Lichess Cloud (Stockfish d30-60+, ultra-fast)
        try:
            url = "https://lichess.org/api/cloud-eval?multiPv=1&fen=" + urllib.parse.quote(fen, safe="")
            req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": "ServersSatranc/1.0"})
            with urllib.request.urlopen(req, timeout=1.8) as r:
                data = json.loads(r.read().decode("utf-8"))
                pvs = data.get("pvs") or []
                if pvs:
                    pv = pvs[0]
                    bm = pv.get("moves", "").strip().split()[0] if isinstance(pv.get("moves"), str) and pv.get("moves").strip() else None
                    if pv.get("mate") is not None:
                        mval = int(pv["mate"])
                        ev = 99.0 if mval > 0 else -99.0
                        return {"eval": ev, "mate": mval, "best_move": bm, "src": "Stockfish Cloud"}
                    if pv.get("cp") is not None:
                        return {"eval": round(float(pv["cp"]) / 100.0, 2), "mate": None, "best_move": bm, "src": "Stockfish Cloud"}
        except Exception:
            pass

        # 2. Fall back to Stockfish Online v2 (depth 15)
        try:
            url = f"https://stockfish.online/api/s/v2.php?fen={urllib.parse.quote(fen, safe='')}&depth={depth}"
            req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": "ServersSatranc/1.0"})
            with urllib.request.urlopen(req, timeout=4.0) as r:
                data = json.loads(r.read().decode("utf-8"))
                if data.get("success"):
                    bm = None
                    if isinstance(data.get("bestmove"), str):
                        parts = data["bestmove"].split()
                        if len(parts) >= 2 and parts[0] == "bestmove" and parts[1] != "(none)":
                            bm = parts[1]
                    if data.get("mate") is not None:
                        mval = int(data["mate"])
                        ev = 99.0 if mval > 0 else -99.0
                        return {"eval": ev, "mate": mval, "best_move": bm, "src": f"Stockfish d{depth}"}
                    if data.get("evaluation") is not None:
                        return {"eval": round(float(data["evaluation"]), 2), "mate": None, "best_move": bm, "src": f"Stockfish d{depth}"}
        except Exception:
            pass
        return None

    def _board_to_simple_fen(self, board: list[list[str]], turn: str, move_num: int = 1) -> str:
        rows = []
        for r in range(8):
            empty = 0
            s = ""
            for c in range(8):
                ch = board[r][c]
                if ch:
                    if empty:
                        s += str(empty)
                        empty = 0
                    s += ch
                else:
                    empty += 1
            if empty:
                s += str(empty)
            rows.append(s)
        fm = max(1, (move_num // 2) + 1)
        return f"{'/'.join(rows)} {turn} - - 0 {fm}"

    def analyze_game(self, gid: str, deep_stockfish: bool = False) -> Optional[dict]:
        with self._lock:
            g = self._games.get(gid)
            if not g:
                return None
            if deep_stockfish and g.get("sf_analysis") and len(g["sf_analysis"].get("moves", [])) == len(g["moves"]):
                return g["sf_analysis"]
            moves = [dict(m) for m in g["moves"]]
            white_name, black_name = g["white"], g["black"]

        # Deep Stockfish analysis (parallelized across positions, capped to 60 plies for speed)
        sf_evals: list[Optional[dict]] = [None] * (len(moves) + 1)
        engine_label = "Material"
        if deep_stockfish and moves:
            fens = ["rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1"]
            for idx, m in enumerate(moves):
                b = m.get("board")
                next_turn = "b" if m["color"] == "w" else "w"
                fens.append(self._board_to_simple_fen(b, next_turn, idx + 1) if b else "")

            limit_n = min(len(fens), 61)
            with ThreadPoolExecutor(max_workers=8) as pool:
                futures = [(i, pool.submit(self._query_eval_full, fens[i], 15)) for i in range(limit_n) if fens[i]]
                for i, fut in futures:
                    try:
                        res = fut.result(timeout=6.0)
                        if res:
                            sf_evals[i] = res
                            engine_label = "Stockfish 16+ / Cloud"
                    except Exception:
                        pass

        annotated = []
        counts = {
            "w": {"brilliant": 0, "best": 0, "good": 0, "inaccuracy": 0, "mistake": 0, "blunder": 0, "loss_sum": 0.0, "n": 0},
            "b": {"brilliant": 0, "best": 0, "good": 0, "inaccuracy": 0, "mistake": 0, "blunder": 0, "loss_sum": 0.0, "n": 0},
        }
        files = "abcdefgh"

        for idx, m in enumerate(moves):
            c = m["color"]
            ev_before = sf_evals[idx]
            ev_after = sf_evals[idx + 1]
            uci_played = f"{files[m['fc']]}{8 - m['fr']}{files[m['tc']]}{8 - m['tr']}" if m.get("fr") is not None else ""
            best_uci = ev_before.get("best_move") if ev_before else None

            if ev_before and ev_after:
                # Centipawn loss from mover's perspective
                before_p = max(-15.0, min(15.0, ev_before["eval"]))
                after_p = max(-15.0, min(15.0, ev_after["eval"]))
                cp_loss = max(0.0, (before_p - after_p) * 100.0 if c == "w" else (after_p - before_p) * 100.0)
                is_exact_best = bool(best_uci and uci_played and best_uci[:4] == uci_played)

                if is_exact_best and (m.get("captured") or m.get("in_check")):
                    label, tag = "Çok İyi Hamle", "brilliant"
                elif is_exact_best or cp_loss <= 15:
                    label, tag = "En İyi Hamle", "best"
                elif cp_loss <= 55:
                    label, tag = "İyi Hamle", "good"
                elif cp_loss <= 125:
                    label, tag = "Hatalı", "inaccuracy"
                elif cp_loss <= 260:
                    label, tag = "Hata", "mistake"
                else:
                    label, tag = "Büyük Hata", "blunder"
                ev_val = ev_after["eval"]
                mate_val = ev_after.get("mate")
            else:
                # Fast fallback when engine unavailable
                sc = m.get("score", 0)
                next_cap = moves[idx + 1].get("score", 0) if idx + 1 < len(moves) else 0
                net = sc - next_cap
                if sc >= 30 and net >= 0:
                    label, tag, cp_loss = "Çok İyi Hamle", "brilliant", 0.0
                elif net <= -30:
                    label, tag, cp_loss = "Büyük Hata", "blunder", 300.0
                elif net <= -10:
                    label, tag, cp_loss = "Hata", "mistake", 150.0
                else:
                    label, tag, cp_loss = "İyi Hamle", "good", 25.0
                ev_val = m.get("eval", 0.0)
                mate_val = None

            counts[c][tag] += 1
            counts[c]["loss_sum"] += min(400.0, cp_loss)
            counts[c]["n"] += 1

            best_coords = None
            if best_uci and len(best_uci) >= 4:
                bf1, bf2 = files.find(best_uci[0].lower()), files.find(best_uci[2].lower())
                br1 = 8 - int(best_uci[1]) if best_uci[1].isdigit() else -1
                br2 = 8 - int(best_uci[3]) if best_uci[3].isdigit() else -1
                if 0 <= bf1 < 8 and 0 <= br1 < 8 and 0 <= bf2 < 8 and 0 <= br2 < 8:
                    best_coords = {"fr": br1, "fc": bf1, "tr": br2, "tc": bf2}

            annotated.append({
                "num": idx + 1,
                "color": c,
                "move": m["move"],
                "label": label,
                "tag": tag,
                "fr": m.get("fr"), "fc": m.get("fc"),
                "tr": m.get("tr"), "tc": m.get("tc"),
                "piece": m.get("piece", ""),
                "captured": m.get("captured", ""),
                "is_castle": bool(m.get("is_castle")),
                "is_ep": bool(m.get("is_ep")),
                "is_promo": bool(m.get("is_promo")),
                "in_check": m.get("in_check"),
                "eval": ev_val,
                "mate": mate_val,
                "best_move": best_uci if tag in ("inaccuracy", "mistake", "blunder") else None,
                "best_coords": best_coords if tag in ("inaccuracy", "mistake", "blunder") else None,
                "board": m.get("board"),
            })

        import math
        def calc_acc(side_c: dict) -> int:
            if not side_c["n"]:
                return 100
            avg_loss = side_c["loss_sum"] / side_c["n"]
            val = 103.1668 * math.exp(-0.004354 * avg_loss) - 3.1669
            return max(5, min(100, round(val)))

        result = {
            "game_id": gid,
            "engine": engine_label,
            "white": white_name,
            "black": black_name,
            "white_accuracy": calc_acc(counts["w"]),
            "black_accuracy": calc_acc(counts["b"]),
            "summary": counts,
            "moves": annotated,
        }
        if deep_stockfish:
            with self._lock:
                g2 = self._games.get(gid)
                if g2:
                    g2["sf_analysis"] = result
        return result


class RamCloudServer(ThreadingHTTPServer):
    allow_reuse_address = True
    daemon_threads = True

    def __init__(self, server_address, handler_cls, api_key: str):
        super().__init__(server_address, handler_cls)
        self.api_key = api_key
        self.boot_id = secrets.token_hex(6)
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

    def _get_client_ip(self) -> str:
        xff = self.headers.get("X-Forwarded-For", "")
        if xff:
            return xff.split(",")[0].strip()
        return self.client_address[0]

    def _get_cookies(self) -> dict[str, str]:
        out = {}
        raw = self.headers.get("Cookie", "")
        for part in raw.split(";"):
            if "=" in part:
                k, v = part.split("=", 1)
                out[k.strip()] = v.strip()
        return out

    def _send_json(self, status: int, payload: dict, extra_headers: Optional[list[tuple[str, str]]] = None) -> None:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self._send_cors_headers()
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        if extra_headers:
            for hk, hv in extra_headers:
                self.send_header(hk, hv)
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
                "boot_id": self.server.boot_id,
                "service": "servers-satranc",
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

        if path == "/admin/users":
            self._send_json(HTTPStatus.OK, {"users": self.server.accounts.admin_list_users()})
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
            res = self.server.chess.analyze_game(gid, deep_stockfish=True)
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
            self._send_json(HTTPStatus.OK, {
                "online": True,
                "boot_id": self.server.boot_id,
                "version": self.server.accounts.version,
            })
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

        if path == "/admin/user/update":
            uname = str(body.get("username", ""))
            elo_val = body.get("elo")
            pw_val = body.get("password")
            wins_val = body.get("wins")
            losses_val = body.get("losses")
            ok, msg, user = self.server.accounts.admin_update_user(
                uname,
                elo=int(elo_val) if elo_val is not None else None,
                password=str(pw_val) if (pw_val is not None and str(pw_val).strip()) else None,
                wins=int(wins_val) if wins_val is not None else None,
                losses=int(losses_val) if losses_val is not None else None,
            )
            if not ok:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": msg})
                return
            self._send_json(HTTPStatus.OK, {"updated": True, "user": user})
            return

        if path == "/admin/user/delete":
            uname = str(body.get("username", ""))
            ok, msg = self.server.accounts.admin_delete_user(uname)
            if not ok:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": msg})
                return
            self._send_json(HTTPStatus.OK, {"deleted": True, "username": uname})
            return

        if path == "/auth/register":
            cookies = self._get_cookies()
            try:
                cookie_ts = float(cookies.get("satranc_reg", "0"))
            except ValueError:
                cookie_ts = 0.0
            did = str(body.get("device_id", "")).strip() or cookies.get("satranc_did", "")
            fp = str(body.get("device_fp", "")).strip()
            ok, msg, user, code = self.server.accounts.register(
                str(body.get("username", "")),
                str(body.get("password", "")),
                client_ip=self._get_client_ip(),
                device_fp=fp,
                device_id=did,
                cookie_reg_ts=cookie_ts,
            )
            if not ok:
                self._send_json(code, {"error": msg})
                return
            now_int = int(time.time())
            set_cookies = [
                ("Set-Cookie", f"satranc_reg={now_int}; Max-Age=86400; Path=/; SameSite=Lax"),
            ]
            if did:
                set_cookies.append(("Set-Cookie", f"satranc_did={did[:64]}; Max-Age=31536000; Path=/; SameSite=Lax"))
            self._send_json(HTTPStatus.OK, {"user": user}, extra_headers=set_cookies)
            return

        if path == "/auth/login":
            ok, msg, user = self.server.accounts.login(str(body.get("username", "")), str(body.get("password", "")))
            if not ok:
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": msg})
                return
            self._send_json(HTTPStatus.OK, {"user": user})
            return

        if path == "/auth/session":
            ok, msg, user = self.server.accounts.ensure_session(
                str(body.get("username", "")),
                str(body.get("password", "")),
                int(body.get("elo", 100)),
                int(body.get("wins", 0)),
                int(body.get("losses", 0)),
                int(body.get("draws", 0)),
            )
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
                    gid,
                    str(body.get("color", "")),
                    int(body["fr"]),
                    int(body["fc"]),
                    int(body["tr"]),
                    int(body["tc"]),
                    str(body.get("promo", "q")),
                    bool(body.get("is_premove", False)),
                )
            except (KeyError, ValueError, TypeError):
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Eksik hamle verisi"})
                return
            if not ok:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": msg, "game": game})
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
            existing = _load_local()
            merged_users = dict(existing["users"])
            if isinstance(data.get("users"), dict):
                for k, v in data["users"].items():
                    if k not in merged_users:
                        merged_users[k] = v
                    else:
                        cur_g = merged_users[k].get("wins", 0) + merged_users[k].get("losses", 0) + merged_users[k].get("draws", 0)
                        new_g = v.get("wins", 0) + v.get("losses", 0) + v.get("draws", 0)
                        if new_g >= cur_g:
                            merged_users[k] = v
            merged_logs = existing["match_logs"]
            if isinstance(data.get("match_logs"), list) and len(data["match_logs"]) >= len(merged_logs):
                merged_logs = data["match_logs"]

            users_txt = os.path.join(config_dir, "users.txt")
            logs_txt = os.path.join(config_dir, "match_logs.txt")
            with open(users_file, "w", encoding="utf-8") as f:
                json.dump(merged_users, f, ensure_ascii=False, indent=2)
            with open(users_txt, "w", encoding="utf-8") as f:
                f.write("KULLANICI | ELO | GALIBIYET | MAGLUBIYET | KAYIT\n")
                f.write("-" * 64 + "\n")
                for u in sorted(merged_users.values(), key=lambda x: -x.get("elo", 100)):
                    f.write(
                        f"{u.get('username','?')} | ELO: {u.get('elo',100)} | "
                        f"{u.get('wins',0)}G / {u.get('losses',0)}M | {u.get('created_at','')}\n"
                    )
            with open(logs_file, "w", encoding="utf-8") as f:
                json.dump(merged_logs, f, ensure_ascii=False, indent=2)
            with open(logs_txt, "w", encoding="utf-8") as f:
                for m in merged_logs:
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
    print("  Bu CMD acik oldugu surece eslesme ACIK, kapattiginda KAPALI olur.\n", flush=True)

    stop_flag = threading.Event()
    is_online = False
    last_boot_id = ""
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
            boot_id = str(res.get("boot_id", ""))
            # Whenever Render starts/restarts, ALWAYS push local config UP first before pulling!
            if boot_id != last_boot_id:
                local_data = _load_local()
                if local_data["users"] or local_data["match_logs"]:
                    pushed = _req("POST", "/sync/push", local_data)
                    if pushed:
                        last_version = pushed.get("version", -1)
                last_boot_id = boot_id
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

    parser = argparse.ArgumentParser(description="Servers Satranc Server")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=env_port)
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
    server = RamCloudServer((bind_host, port), RamCloudHandler, api_key=api_key)

    print(f"Servers Satranc listening on http://{bind_host}:{port}", flush=True)
    try:
        server.serve_forever()
    finally:
        server.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
