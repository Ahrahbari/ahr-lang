# editor.py — ویرایشگر راست‌به‌چپ زبان AHR
# اجرا: python editor.py
import argparse
import codecs
import json
import os
import re
import secrets
import subprocess
import sys
import tempfile
import threading
import webbrowser
from itertools import groupby
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlsplit

import ahr

HERE = Path(__file__).resolve().parent
FOLDER = HERE  # پوشهٔ برنامه‌های کاربر
TOKEN = secrets.token_urlsafe(24)  # تا سایت‌های دیگر نتوانند به این سرور دستور بدهند
MAX_OUTPUT = 200_000  # نویسه؛ جلوی حلقهٔ بی‌پایانِ چاپ را می‌گیرد
MAX_BODY = 5_000_000


class EditorError(Exception):
    def __init__(self, message, status=400):
        super().__init__(message)
        self.status = status


# ---------- فایل‌ها ----------
def file_path(name):
    if (
        not isinstance(name, str)
        or not name.endswith(".ahr")
        or not name[:-4].strip(" .")
        or re.search(r'[<>:"/\\|?*\x00-\x1f]', name)
    ):
        raise EditorError("نام فایل معتبر نیست")
    return FOLDER / name


def list_files():
    return sorted(p.name for p in FOLDER.glob("*.ahr") if p.is_file())


def version(path):
    return str(path.stat().st_mtime_ns)


def read_file(name):
    path = file_path(name)
    try:
        return {"code": path.read_text(encoding="utf-8-sig"), "version": version(path)}
    except FileNotFoundError:
        raise EditorError(f"فایل «{name}» پیدا نشد", 404)
    except UnicodeDecodeError:
        raise EditorError(f"فایل «{name}» با قالب UTF-8 ذخیره نشده است")


def save_file(name, code, known_version, force):
    path = file_path(name)
    newline = "\n"
    if path.exists():
        if not force and version(path) != known_version:
            raise EditorError("فایل روی دیسک عوض شده است", 409)
        if b"\r\n" in path.read_bytes():
            newline = "\r\n"
    # اول در فایل موقت می‌نویسیم تا قطع ناگهانی، برنامهٔ کاربر را ناقص نکند
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(code, encoding="utf-8", newline=newline)
    os.replace(temp, path)
    return {"version": version(path)}


# ---------- اجرای برنامه ----------
class Run:
    def __init__(self, code):
        self.id = secrets.token_hex(8)
        self.lock = threading.Lock()
        self.events = []  # [("out" | "err", متن)]
        self.size = 0
        self.done = False

        fd, self.temp = tempfile.mkstemp(suffix=".ahr")
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(code)
        self.proc = subprocess.Popen(
            [sys.executable, "-u", str(HERE / "ahr.py"), self.temp],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            bufsize=0, cwd=FOLDER,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        )
        readers = [
            threading.Thread(target=self._read, args=(kind, stream), daemon=True)
            for kind, stream in (("out", self.proc.stdout), ("err", self.proc.stderr))
        ]
        for reader in readers:
            reader.start()
        threading.Thread(target=self._finish, args=(readers,), daemon=True).start()

    def _read(self, kind, stream):
        decoder = codecs.getincrementaldecoder("utf-8")("replace")
        while data := stream.read(8192):
            text = decoder.decode(data).replace("\r", "")
            with self.lock:
                if self.size > MAX_OUTPUT:
                    continue
                self.size += len(text)
                self.events.append((kind, text))
                if self.size > MAX_OUTPUT:
                    self.events.append(("err", "\nخروجی خیلی زیاد شد و برنامه متوقف شد.\n"))
                    self.proc.kill()

    def _finish(self, readers):
        self.proc.wait()
        for reader in readers:
            reader.join()
        for stream in (self.proc.stdin, self.proc.stdout, self.proc.stderr):
            try:
                stream.close()
            except OSError:
                pass
        os.unlink(self.temp)
        with self.lock:
            self.done = True

    def output(self, start):
        with self.lock:
            events, total, done = self.events[start:], len(self.events), self.done
        # تکه‌های پشت سر هم یکی می‌شوند تا مرورگر هزاران تکهٔ ریز رسم نکند
        merged = [[kind, "".join(text for _, text in group)]
                  for kind, group in groupby(events, key=lambda event: event[0])]
        return {"events": merged, "next": total, "done": done}

    def send(self, text):
        try:
            self.proc.stdin.write((text + "\n").encode("utf-8"))
        except (OSError, ValueError):
            pass  # برنامه همین حالا تمام شده است

    def stop(self):
        if self.proc.poll() is None:
            self.proc.kill()


current = None
current_lock = threading.Lock()


def start_run(code):
    global current
    with current_lock:
        if current:
            current.stop()
        current = Run(code)
        return {"id": current.id}


def get_run(run_id):
    run = current
    if run is None or run.id != run_id:
        raise EditorError("این اجرا دیگر فعال نیست", 404)
    return run


# ---------- سرور ----------
class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def reply(self, status, body, content_type):
        self.send_response(status)
        self.send_header("Content-Type", content_type + "; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.end_headers()
        self.wfile.write(body)

    def reply_json(self, data, status=200):
        self.reply(status, json.dumps(data, ensure_ascii=False).encode("utf-8"), "application/json")

    def handle_request(self, action):
        try:
            port = self.server.server_address[1]
            if self.headers.get("Host") not in (f"127.0.0.1:{port}", f"localhost:{port}"):
                raise EditorError("درخواست نامعتبر", 403)
            action()
        except EditorError as error:
            self.reply_json({"error": str(error)}, error.status)
        except ConnectionError:
            pass  # مرورگر بسته شده است
        except OSError as error:
            self.reply_json({"error": f"خطای فایل: {error.strerror}"}, 500)

    def check_token(self):
        if not secrets.compare_digest(self.headers.get("X-Token", ""), TOKEN):
            raise EditorError("صفحه را دوباره بارگذاری کنید", 403)

    def do_GET(self):
        self.handle_request(self.get)

    def do_POST(self):
        self.handle_request(self.post)

    def get(self):
        url = urlsplit(self.path)
        query = {k: v[0] for k, v in parse_qs(url.query).items()}
        if url.path == "/":
            config = json.dumps({"token": TOKEN, "keywords": ahr.KEYWORDS, "soft": ahr.SOFT}, ensure_ascii=False)
            page = (HERE / "editor.html").read_text(encoding="utf-8").replace("__CONFIG__", config)
            return self.reply(200, page.encode("utf-8"), "text/html")
        self.check_token()
        if url.path == "/files":
            return self.reply_json({"files": list_files()})
        if url.path == "/file":
            return self.reply_json(read_file(query.get("name")))
        if url.path == "/output":
            start = query.get("from", "0")
            return self.reply_json(get_run(query.get("id")).output(int(start) if start.isdecimal() else 0))
        raise EditorError("پیدا نشد", 404)

    def post(self):
        self.check_token()
        length = self.headers.get("Content-Length", "")
        if not length.isdecimal() or int(length) > MAX_BODY:
            raise EditorError("درخواست خیلی بزرگ است", 413)
        try:
            data = json.loads(self.rfile.read(int(length)))
            path = urlsplit(self.path).path
            if path == "/save":
                result = save_file(data["name"], data["code"], data.get("version"), data.get("force"))
            elif path == "/run":
                result = start_run(data["code"])
            elif path == "/input":
                result = get_run(data["id"]).send(data["text"])
            elif path == "/stop":
                result = get_run(data["id"]).stop()
            else:
                raise EditorError("پیدا نشد", 404)
        except (ValueError, KeyError, TypeError):
            raise EditorError("درخواست نامعتبر")
        self.reply_json(result or {})


class Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = False  # در ویندوز وگرنه دو سرور روی یک درگاه می‌نشینند


def main(arguments=None):
    global FOLDER
    sys.stdout.reconfigure(encoding="utf-8")
    options = argparse.ArgumentParser()
    options.add_argument("folder", nargs="?", default=HERE)
    options.add_argument("--port", type=int, default=0)
    options.add_argument("--no-browser", action="store_true")
    args = options.parse_args(arguments)
    FOLDER = Path(args.folder).resolve()
    if not FOLDER.is_dir():
        sys.exit(f"[AHR] پوشهٔ «{FOLDER}» پیدا نشد")

    server = Server(("127.0.0.1", args.port), Handler)
    url = f"http://127.0.0.1:{server.server_address[1]}/"
    print(f"ویرایشگر AHR باز شد: {url}")
    print(f"پوشهٔ برنامه‌ها: {FOLDER}")
    print("برای بستن، Ctrl+C را بزنید.", flush=True)
    if not args.no_browser:
        webbrowser.open(url)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        if current:
            current.stop()


if __name__ == "__main__":
    main()
