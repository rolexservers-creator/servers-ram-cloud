#!/usr/bin/env python3
"""
RAM Cloud API — In-memory public cloud storage that lives as long as this CMD runs.
Zero external dependencies (Python standard library only).
"""

from __future__ import annotations

import argparse
import atexit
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
    """Thread-safe in-memory key-value/blob store with a hard RAM limit."""

    def __init__(self, max_bytes: int) -> None:
        self._lock = threading.RLock()
        self._items: dict[str, RamItem] = {}
        self._used_bytes: int = 0
        self._max_bytes: int = max_bytes
        self._started_at: float = time.time()

    def _purge_expired_locked(self, now: Optional[float] = None) -> int:
        now = time.time() if now is None else now
        expired_keys = [
            k for k, v in self._items.items()
            if v.expires_at is not None and v.expires_at <= now
        ]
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
                return False, (
                    f"RAM limit exceeded: need {len(data)} bytes, "
                    f"available {self._max_bytes - (self._used_bytes - old_size)} bytes"
                )
            created_at = existing.created_at if existing else now
            self._items[key] = RamItem(
                data=data,
                content_type=content_type,
                created_at=created_at,
                updated_at=now,
                expires_at=expires_at,
            )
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
            result = []
            for k, v in self._items.items():
                result.append({
                    "key": k,
                    "size_bytes": v.size,
                    "content_type": v.content_type,
                    "created_at": round(v.created_at, 3),
                    "updated_at": round(v.updated_at, 3),
                    "expires_in": round(v.expires_at - now, 2) if v.expires_at is not None else None,
                })
            return result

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


class ChessManager:
    """Thread-safe in-memory multiplayer chess & matchmaking engine."""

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

    def __init__(self) -> None:
        self._lock = threading.RLock()
        self._waiting: Optional[dict] = None
        self._tickets: dict[str, dict] = {}
        self._games: dict[str, dict] = {}

    @staticmethod
    def _is_white(piece: str) -> bool:
        return bool(piece) and piece.isupper()

    @staticmethod
    def _is_black(piece: str) -> bool:
        return bool(piece) and piece.islower()

    def _new_game(self, white_nick: str, black_nick: str) -> dict:
        gid = secrets.token_hex(4)
        game = {
            "game_id": gid,
            "white": white_nick,
            "black": black_nick,
            "turn": "w",
            "board": [row[:] for row in self.INITIAL_BOARD],
            "moves": [],
            "last_move": None,
            "status": "active",
            "winner": None,
            "created_at": time.time(),
            "updated_at": time.time(),
        }
        self._games[gid] = game
        return game

    def matchmake(self, nick: str) -> dict:
        nick = (nick or "Oyuncu").strip()[:24] or "Oyuncu"
        now = time.time()
        with self._lock:
            # Drop stale waiting ticket (> 60s without poll)
            if self._waiting and (now - self._waiting["last_seen"] > 60):
                self._tickets.pop(self._waiting["ticket"], None)
                self._waiting = None

            if self._waiting is not None:
                waiter = self._waiting
                self._waiting = None
                game = self._new_game(waiter["nick"], nick)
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
            self._waiting = {"ticket": ticket, "nick": nick, "last_seen": now}
            self._tickets[ticket] = {"status": "waiting", "ticket": ticket}
            return {"status": "waiting", "ticket": ticket}

    def poll_ticket(self, ticket: str) -> dict:
        now = time.time()
        with self._lock:
            if self._waiting and self._waiting["ticket"] == ticket:
                self._waiting["last_seen"] = now
            info = self._tickets.get(ticket)
            if not info:
                return {"status": "not_found"}
            return dict(info)

    def cancel_ticket(self, ticket: str) -> bool:
        with self._lock:
            if self._waiting and self._waiting["ticket"] == ticket:
                self._waiting = None
            return self._tickets.pop(ticket, None) is not None

    def get_game(self, gid: str) -> Optional[dict]:
        with self._lock:
            g = self._games.get(gid)
            return dict(g) if g else None

    def list_games(self) -> list[dict]:
        with self._lock:
            out = []
            for g in self._games.values():
                out.append({
                    "game_id": g["game_id"],
                    "white": g["white"],
                    "black": g["black"],
                    "turn": g["turn"],
                    "status": g["status"],
                    "winner": g["winner"],
                    "move_count": len(g["moves"]),
                })
            return out[-20:]

    def make_move(self, gid: str, color: str, fr: int, fc: int, tr: int, tc: int) -> tuple[bool, str, Optional[dict]]:
        with self._lock:
            g = self._games.get(gid)
            if not g:
                return False, "Oyun bulunamadi", None
            if g["status"] != "active":
                return False, "Oyun bitti", None
            if g["turn"] != color:
                return False, "Sira sende degil", None
            if not (0 <= fr < 8 and 0 <= fc < 8 and 0 <= tr < 8 and 0 <= tc < 8):
                return False, "Gecersiz kare", None
            if fr == tr and fc == tc:
                return False, "Ayni kareye hamle yapilamaz", None

            board = g["board"]
            piece = board[fr][fc]
            target = board[tr][tc]
            if not piece:
                return False, "Secilen karede tas yok", None
            if color == "w" and not self._is_white(piece):
                return False, "Sadece beyaz taslari oynayabilirsin", None
            if color == "b" and not self._is_black(piece):
                return False, "Sadece siyah taslari oynayabilirsin", None
            if color == "w" and self._is_white(target):
                return False, "Kendi tasini yiyemezsin", None
            if color == "b" and self._is_black(target):
                return False, "Kendi tasini yiyemezsin", None

            board[tr][tc] = piece
            board[fr][fc] = ""
            # Auto-promote pawn to queen
            if piece == "P" and tr == 0:
                board[tr][tc] = "Q"
            elif piece == "p" and tr == 7:
                board[tr][tc] = "q"

            cols = "abcdefgh"
            notation = f"{cols[fc]}{8-fr}->{cols[tc]}{8-tr}"
            g["moves"].append({"color": color, "move": notation, "piece": piece})
            g["last_move"] = {"fr": fr, "fc": fc, "tr": tr, "tc": tc}
            g["updated_at"] = time.time()

            if target.lower() == "k":
                g["status"] = "finished"
                g["winner"] = g["white"] if color == "w" else g["black"]
            else:
                g["turn"] = "b" if color == "w" else "w"

            return True, "ok", dict(g)

    def resign(self, gid: str, color: str) -> tuple[bool, Optional[dict]]:
        with self._lock:
            g = self._games.get(gid)
            if not g or g["status"] != "active":
                return False, None
            g["status"] = "finished"
            g["winner"] = g["black"] if color == "w" else g["white"]
            g["updated_at"] = time.time()
            return True, dict(g)


class RamCloudServer(ThreadingHTTPServer):
    allow_reuse_address = True
    daemon_threads = True

    def __init__(self, server_address, handler_cls, store: RamStore, api_key: str, max_item_bytes: int):
        super().__init__(server_address, handler_cls)
        self.store = store
        self.api_key = api_key
        self.max_item_bytes = max_item_bytes
        self.chess = ChessManager()
        self.require_heartbeat = bool(os.environ.get("RENDER"))
        self.last_heartbeat: float = 0.0

    def is_cmd_online(self) -> bool:
        if not self.require_heartbeat:
            return True
        return (time.time() - self.last_heartbeat) <= 12.0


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

        if not token:
            return False
        return hmac.compare_digest(token, self.server.api_key)

    def _parse_url(self) -> tuple[str, dict[str, list[str]]]:
        parsed = urllib.parse.urlsplit(self.path)
        return parsed.path, urllib.parse.parse_qs(parsed.query)

    def _extract_item_key(self, path: str) -> Optional[str]:
        if not path.startswith("/items/"):
            return None
        raw_key = urllib.parse.unquote(path[len("/items/"):]).strip("/")
        if not raw_key or len(raw_key) > 256:
            return None
        return raw_key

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
                "storage": "ram-only",
            })
            return

        if not self.server.is_cmd_online():
            if path == "/" or path == "/index.html":
                offline_html = (
                    "<!DOCTYPE html><html lang='tr'><head><meta charset='UTF-8'>"
                    "<meta name='viewport' content='width=device-width,initial-scale=1'>"
                    "<title>servers.ll.app — Kapali</title>"
                    "<style>body{margin:0;height:100vh;display:flex;align-items:center;justify-content:center;"
                    "background:#1e1d1b;color:#f3f3f3;font-family:sans-serif;text-align:center}"
                    ".box{background:#262522;border:1px solid #3c3a37;padding:32px 40px;border-radius:12px}"
                    "h1{color:#ef4444;margin:0 0 10px}p{color:#9b9995;margin:0}</style></head>"
                    "<body><div class='box'><h1>Site Kapali</h1>"
                    "<p>Sunucu sahibi CMD penceresini kapatti. Tekrar acildiginda site aktif olacaktir.</p>"
                    "</div></body></html>"
                ).encode("utf-8")
                self.send_response(HTTPStatus.SERVICE_UNAVAILABLE)
                self._send_cors_headers()
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(offline_html)))
                self.end_headers()
                self.wfile.write(offline_html)
                return
            self._send_json(HTTPStatus.SERVICE_UNAVAILABLE, {"error": "Site kapali (CMD acik degil)"})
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

        if path == "/health" or path == "/api/health" or path == "/":
            self._send_json(HTTPStatus.OK, {
                "status": "online",
                "service": "ram-cloud-api",
                "storage": "ram-only",
            })
            return

        if not self._check_auth(query):
            self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid or missing API key"})
            return

        if path == "/stats":
            self._send_json(HTTPStatus.OK, self.server.store.stats())
            return

        if path == "/chess/games":
            self._send_json(HTTPStatus.OK, {"games": self.server.chess.list_games()})
            return

        if path == "/chess/matchmake":
            ticket = (query.get("ticket") or [""])[0]
            self._send_json(HTTPStatus.OK, self.server.chess.poll_ticket(ticket))
            return

        if path.startswith("/chess/game/"):
            gid = path[len("/chess/game/"):].strip("/")
            game = self.server.chess.get_game(gid)
            if not game:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Oyun bulunamadi"})
                return
            self._send_json(HTTPStatus.OK, game)
            return

        if path == "/items" or path == "/items/":
            self._send_json(HTTPStatus.OK, {
                "items": self.server.store.list_items(),
                "stats": self.server.store.stats(),
            })
            return

        key = self._extract_item_key(path)
        if key is None:
            self._send_json(HTTPStatus.NOT_FOUND, {"error": "Endpoint not found"})
            return

        item = self.server.store.get(key)
        if item is None:
            self._send_json(HTTPStatus.NOT_FOUND, {"error": f"Key '{key}' not found"})
            return

        self.send_response(HTTPStatus.OK)
        self._send_cors_headers()
        self.send_header("Content-Type", item.content_type)
        self.send_header("Content-Length", str(item.size))
        self.end_headers()
        self.wfile.write(item.data)

    def _handle_write(self) -> None:
        path, query = self._parse_url()
        if not self._check_auth(query):
            self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid or missing API key"})
            return

        key = self._extract_item_key(path)
        if key is None:
            self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Use /items/<key> (max 256 chars)"})
            return

        content_length_raw = self.headers.get("Content-Length")
        if content_length_raw is None:
            self._send_json(HTTPStatus.LENGTH_REQUIRED, {"error": "Content-Length header required"})
            return

        try:
            content_length = int(content_length_raw)
        except ValueError:
            self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid Content-Length"})
            return

        if content_length < 0 or content_length > self.server.max_item_bytes:
            self._send_json(
                HTTPStatus.REQUEST_ENTITY_TOO_LARGE,
                {"error": f"Payload too large (max {self.server.max_item_bytes} bytes)"},
            )
            return

        ttl: Optional[float] = None
        if "ttl" in query and query["ttl"]:
            try:
                ttl = float(query["ttl"][0])
                if ttl <= 0:
                    raise ValueError()
            except ValueError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "ttl must be a positive number (seconds)"})
                return

        data = self.rfile.read(content_length) if content_length > 0 else b""
        content_type = self.headers.get("Content-Type", "application/octet-stream")
        ok, msg = self.server.store.put(key, data, content_type, ttl=ttl)
        if not ok:
            self._send_json(HTTPStatus.INSUFFICIENT_STORAGE, {"error": msg})
            return

        self._send_json(HTTPStatus.OK, {
            "stored": True,
            "key": key,
            "size_bytes": len(data),
            "content_type": content_type,
            "ttl": ttl,
            "stats": self.server.store.stats(),
        })

    def do_PUT(self) -> None:
        self._handle_write()

    def _read_json_body(self) -> Optional[dict]:
        try:
            length = int(self.headers.get("Content-Length", "0"))
            if length <= 0 or length > 65536:
                return {}
            raw = self.rfile.read(length)
            return json.loads(raw.decode("utf-8"))
        except Exception:
            return None

    def do_POST(self) -> None:
        path, query = self._parse_url()

        if path == "/heartbeat":
            if not self._check_auth(query):
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid or missing API key"})
                return
            self.server.last_heartbeat = time.time()
            self._send_json(HTTPStatus.OK, {"online": True})
            return

        if path == "/heartbeat/stop":
            if not self._check_auth(query):
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid or missing API key"})
                return
            self.server.last_heartbeat = 0.0
            self.server.store.clear()
            self._send_json(HTTPStatus.OK, {"online": False})
            return

        if not self.server.is_cmd_online():
            self._send_json(HTTPStatus.SERVICE_UNAVAILABLE, {"error": "Site kapali (CMD acik degil)"})
            return

        if path.startswith("/chess/"):
            if not self._check_auth(query):
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid or missing API key"})
                return
            body = self._read_json_body()
            if body is None:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON"})
                return

            if path == "/chess/matchmake":
                res = self.server.chess.matchmake(str(body.get("nick", "Oyuncu")))
                self._send_json(HTTPStatus.OK, res)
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

            self._send_json(HTTPStatus.NOT_FOUND, {"error": "Chess endpoint not found"})
            return

        self._handle_write()

    def do_DELETE(self) -> None:
        path, query = self._parse_url()
        if not self._check_auth(query):
            self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid or missing API key"})
            return

        if path == "/items" or path == "/items/":
            removed = self.server.store.clear()
            self._send_json(HTTPStatus.OK, {"cleared": removed})
            return

        key = self._extract_item_key(path)
        if key is None:
            self._send_json(HTTPStatus.NOT_FOUND, {"error": "Endpoint not found"})
            return

        deleted = self.server.store.delete(key)
        if not deleted:
            self._send_json(HTTPStatus.NOT_FOUND, {"error": f"Key '{key}' not found"})
            return

        self._send_json(HTTPStatus.OK, {"deleted": True, "key": key})


class TunnelManager:
    """Starts a public HTTPS tunnel (cloudflared or built-in OpenSSH localhost.run)."""

    URL_PATTERN = re.compile(r"https://[a-zA-Z0-9._-]+\.(?:trycloudflare\.com|lhr\.life)")

    def __init__(self, port: int) -> None:
        self.port = port
        self.proc: Optional[subprocess.Popen] = None
        self.public_url: Optional[str] = None
        self.provider: Optional[str] = None
        self._stop_event = threading.Event()

    def start(self, timeout_sec: float = 15.0) -> Optional[str]:
        cloudflared = shutil.which("cloudflared")
        ssh_bin = shutil.which("ssh")

        if cloudflared:
            cmd = [cloudflared, "tunnel", "--url", f"http://127.0.0.1:{self.port}", "--no-autoupdate"]
            self.provider = "cloudflared"
        elif ssh_bin:
            cmd = [
                ssh_bin,
                "-o", "StrictHostKeyChecking=no",
                "-o", "UserKnownHostsFile=NUL" if os.name == "nt" else "UserKnownHostsFile=/dev/null",
                "-o", "ExitOnForwardFailure=yes",
                "-o", "ServerAliveInterval=30",
                "-T",
                "-R", f"80:127.0.0.1:{self.port}",
                "nokey@localhost.run",
            ]
            self.provider = "localhost.run (SSH)"
        else:
            return None

        creationflags = 0
        if os.name == "nt":
            creationflags = subprocess.CREATE_NO_WINDOW

        try:
            self.proc = subprocess.Popen(
                cmd,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL,
                text=True,
                encoding="utf-8",
                errors="replace",
                bufsize=1,
                creationflags=creationflags,
            )
        except OSError:
            return None

        url_found = threading.Event()

        def _reader() -> None:
            assert self.proc is not None and self.proc.stdout is not None
            for line in self.proc.stdout:
                if self._stop_event.is_set():
                    break
                match = self.URL_PATTERN.search(line)
                if match and self.public_url is None:
                    self.public_url = match.group(0)
                    url_found.set()

        t = threading.Thread(target=_reader, daemon=True)
        t.start()
        url_found.wait(timeout=timeout_sec)
        return self.public_url

    def stop(self) -> None:
        self._stop_event.set()
        if self.proc is not None and self.proc.poll() is None:
            try:
                self.proc.terminate()
                self.proc.wait(timeout=3)
            except Exception:
                try:
                    self.proc.kill()
                except Exception:
                    pass
            self.proc = None


def find_available_port(preferred: int) -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        if s.connect_ex(("127.0.0.1", preferred)) != 0:
            return preferred
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def get_lan_ip() -> str:
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect(("8.8.8.8", 80))
            return s.getsockname()[0]
    except OSError:
        return "127.0.0.1"


def get_public_ip(timeout_sec: float = 4.0) -> Optional[str]:
    import urllib.request
    try:
        with urllib.request.urlopen("https://api.ipify.org", timeout=timeout_sec) as r:
            ip = r.read().decode("utf-8").strip()
            return ip if ip else None
    except Exception:
        return None


def print_banner(local_url: str, lan_url: Optional[str], public_url: Optional[str], provider: Optional[str], api_key: str, max_mb: int) -> None:
    line = "=" * 68
    print(f"\n{line}")
    print("  servers.ll.app — RAM CLOUD (CMD acik oldugu surece aktif)")
    print(line)
    print(f"  PUBLIC API KEY : {api_key}")
    print(f"  LOCAL URL      : {local_url}")
    if lan_url:
        print(f"  LAN URL        : {lan_url}")
    if public_url:
        suffix = f"  ({provider})" if provider else ""
        print(f"  PUBLIC URL     : {public_url}{suffix}")
    else:
        print("  PUBLIC URL     : [Alinamadi]")
    print(f"  RAM LIMIT      : {max_mb} MB (tum veriler sadece RAM'de tutulur)")
    print(line)
    base = public_url or lan_url or local_url
    print("  HIZLI TEST:")
    print(f'  curl -X PUT "{base}/items/test" -H "X-API-Key: {api_key}" -d "merhaba cloud"')
    print(f'  curl "{base}/items/test" -H "X-API-Key: {api_key}"')
    print(f'  curl "{base}/stats" -H "X-API-Key: {api_key}"')
    print(line)
    print("  Kapatmak icin Ctrl+C veya bu pencereyi kapatin (site ve RAM kapanir).\n", flush=True)


def main() -> int:
    env_port = int(os.environ.get("PORT", "8787"))
    env_key = os.environ.get("RAMCLOUD_API_KEY", "")
    is_render = bool(os.environ.get("RENDER"))

    parser = argparse.ArgumentParser(description="RAM-backed Public Cloud API")
    parser.add_argument("--host", default="127.0.0.1", help="Bind host (default: 127.0.0.1)")
    parser.add_argument("--port", type=int, default=env_port, help="Preferred port (default: 8787 or $PORT)")
    parser.add_argument("--max-mb", type=int, default=512, help="Max RAM storage in MB (default: 512)")
    parser.add_argument("--max-item-mb", type=int, default=64, help="Max single item size in MB (default: 64)")
    parser.add_argument("--local-only", action="store_true", help="Disable public internet tunnel")
    parser.add_argument("--direct", action="store_true", help="Direct mode (0.0.0.0, no third-party tunnel)")
    parser.add_argument("--api-key", default=env_key, help="Optional fixed API key (random if omitted)")
    parser.add_argument("--heartbeat-url", default="", help="Keep a remote Render site online while this CMD runs")
    args = parser.parse_args()

    if args.heartbeat_url.strip():
        import urllib.request
        remote = args.heartbeat_url.strip().rstrip("/")
        key = args.api_key.strip() or f"ramcloud_{secrets.token_urlsafe(24)}"
        line = "=" * 68
        print(f"\n{line}")
        print("  servers.ll.app — CMD KONTROL PANELI (Acikken site ACIK)")
        print(line)
        print(f"  SITE URL       : {remote}")
        print(f"  PUBLIC API KEY : {key}")
        print(line)
        print("  Bu CMD acik oldugu surece site aciktir.")
        print("  Kapattigin anda site kapanir (Ctrl+C veya pencereyi kapat).\n", flush=True)

        stop_flag = threading.Event()

        def _send(ep: str) -> bool:
            try:
                req = urllib.request.Request(f"{remote}{ep}", data=b"{}", method="POST", headers={"X-API-Key": key, "Content-Type": "application/json"})
                with urllib.request.urlopen(req, timeout=8) as r:
                    return r.status == 200
            except Exception:
                return False

        def _on_exit(*_a) -> None:
            stop_flag.set()
            _send("/heartbeat/stop")

        signal.signal(signal.SIGINT, _on_exit)
        signal.signal(signal.SIGTERM, _on_exit)
        atexit.register(lambda: _send("/heartbeat/stop"))

        while not stop_flag.is_set():
            ok = _send("/heartbeat")
            ts = time.strftime("%H:%M:%S")
            print(f"[{ts}] Site durumu: {'ONLINE' if ok else 'Baglaniyor...'}", flush=True)
            stop_flag.wait(4.0)
        return 0

    if args.max_mb <= 0 or args.max_item_mb <= 0:
        print("Error: --max-mb and --max-item-mb must be positive integers.", file=sys.stderr)
        return 1

    direct_mode = args.direct or is_render
    bind_host = "0.0.0.0" if direct_mode else args.host
    port = args.port if is_render else find_available_port(args.port)
    api_key = args.api_key.strip() if args.api_key.strip() else f"ramcloud_{secrets.token_urlsafe(24)}"
    store = RamStore(max_bytes=args.max_mb * 1024 * 1024)
    server = RamCloudServer(
        (bind_host, port),
        RamCloudHandler,
        store=store,
        api_key=api_key,
        max_item_bytes=args.max_item_mb * 1024 * 1024,
    )

    stop_reaper = threading.Event()

    def _reaper() -> None:
        while not stop_reaper.wait(5.0):
            store.purge_expired()

    threading.Thread(target=_reaper, daemon=True).start()

    tunnel: Optional[TunnelManager] = None
    public_url: Optional[str] = None
    provider: Optional[str] = None
    lan_url: Optional[str] = f"http://{get_lan_ip()}:{port}" if bind_host == "0.0.0.0" else None

    if args.direct:
        pub_ip = get_public_ip()
        if pub_ip:
            public_url = f"http://{pub_ip}:{port}"
            provider = "Direct Public IP — modemde port acik olmali"
    elif not args.local_only:
        print("Public tunel baslatiliyor, lutfen bekleyin...", flush=True)
        tunnel = TunnelManager(port)
        atexit.register(tunnel.stop)
        public_url = tunnel.start(timeout_sec=15.0)
        provider = tunnel.provider

    local_url = f"http://127.0.0.1:{port}"
    print_banner(local_url, lan_url, public_url, provider, api_key, args.max_mb)

    def _shutdown(*_args) -> None:
        print("\nKapatiliyor... RAM temizleniyor ve tunel kapatiliyor.", flush=True)
        stop_reaper.set()
        store.clear()
        if tunnel:
            tunnel.stop()
        threading.Thread(target=server.shutdown, daemon=True).start()

    signal.signal(signal.SIGINT, _shutdown)
    signal.signal(signal.SIGTERM, _shutdown)

    try:
        server.serve_forever()
    finally:
        stop_reaper.set()
        store.clear()
        if tunnel:
            tunnel.stop()
        server.server_close()

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
