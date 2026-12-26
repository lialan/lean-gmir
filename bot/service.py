"""Poll once for /lean-gmir requests and drain a single local SQLite queue."""

import argparse
from contextlib import closing
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import logging
import os
from http.client import HTTPException
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import time

from bot.github_api import GitHub


def timestamp(seconds):
    return datetime.fromtimestamp(seconds, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def initialize(db, api, now):
    # A dry run must never consume or publish jobs from a different mode.
    db.executescript("""
        CREATE TABLE IF NOT EXISTS poll (
            id INTEGER PRIMARY KEY CHECK (id = 1), repo TEXT, bot INTEGER,
            started TEXT, cursor TEXT
        );
        CREATE TABLE IF NOT EXISTS requests (comment INTEGER PRIMARY KEY, job TEXT);
        CREATE TABLE IF NOT EXISTS jobs (
            key TEXT PRIMARY KEY, request TEXT, state TEXT, report TEXT
        );
    """)
    with db:
        db.execute(
            "INSERT OR IGNORE INTO poll VALUES (1, ?, ?, ?, ?)",
            (api.repo, api.bot_id, timestamp(now), timestamp(now)),
        )
    repo, bot, started, cursor = db.execute(
        "SELECT repo, bot, started, cursor FROM poll"
    ).fetchone()
    if (repo, bot) != (api.repo, api.bot_id):
        raise ValueError("use a separate database per repository, mode and bot account")
    return started, cursor


def enqueue(db, api, allowed, comment, started):
    user = comment["user"]
    if (
        not user
        or user["type"] != "User"
        or user["id"] not in allowed
        or user["id"] == api.bot_id
        or comment["created_at"] <= started
        or comment["updated_at"] != comment["created_at"]
    ):
        return
    command = re.fullmatch(
        r"/lean-gmir(?:[ \t]+([a-zA-Z_][a-zA-Z_0-9]*))?", (comment["body"] or "").strip()
    )
    if not command:
        return
    cid = comment["id"]
    if db.execute("SELECT 1 FROM requests WHERE comment=?", (cid,)).fetchone():
        return
    number = int(comment["issue_url"].rsplit("/", 1)[1])
    revision = api.revision(number)
    if not revision:
        return
    base, head = revision
    request = dict(repo=api.repo, pr=number, base=base, head=head, rule=command[1])
    key = hashlib.sha256(json.dumps(request, sort_keys=True).encode()).hexdigest()
    with db:
        db.execute("INSERT INTO requests VALUES (?, ?)", (cid, key))
        db.execute(
            "INSERT OR IGNORE INTO jobs VALUES (?, ?, 'queued', NULL)", (key, json.dumps(request))
        )
    if api.bot_id is not None:
        try:
            api.acknowledge(cid)
        except (OSError, HTTPException) as exc:
            logging.warning("Could not acknowledge comment %s: %r", cid, exc)


def run_worker(request):
    # Only the fixed, trusted worker runs here. No shell or GitHub credentials.
    worker = Path(__file__).with_name("worker.py")
    try:
        result = subprocess.run(
            [sys.executable, "-I", "-S", str(worker)],
            env={},
            timeout=30,
            input=json.dumps(request),
            text=True,
            capture_output=True,
            check=True,
        )
        if json.loads(result.stdout) == {"status": "UNSUPPORTED"}:
            return "UNSUPPORTED"
    except (OSError, subprocess.SubprocessError, ValueError) as exc:
        logging.warning("Worker failed: %r", exc)
    # Decisive results need a future evidence checker before publication.
    return "ERROR"


def render(request, status, marker):
    message = {
        "UNSUPPORTED": "No verifier is connected. No verification was performed.",
        "ERROR": "Worker failed or returned an invalid result. No verdict is available.",
    }[status]
    rule = f" for `{request['rule']}`" if request["rule"] else ""
    head = request["head"][:12]
    return f"**lean-gmir · {status}**{rule} at `{head}`\n\n{message}\n\n{marker}"


def process(db, api, key, request, report):
    number = request["pr"]
    marker = f"<!-- lean-gmir:{key} -->"
    publish = api.bot_id is not None

    def current():
        return api.revision(number) == (request["base"], request["head"])

    if not report:
        if not current():
            return "stale"
        report = render(request, run_worker(request), marker)
        with db:
            db.execute("UPDATE jobs SET report=? WHERE key=?", (report, key))
    # A previous POST may have succeeded just before a connection loss.
    if publish and api.already_sent(number, marker):
        return "sent"
    if not current():
        return "stale"
    if publish:
        api.reply(number, report)
        return "sent"
    print(f"{api.repo}#{number}\n{report}")
    return "preview"


def poll(db, api, allowed, now):
    started, cursor = initialize(db, api, now)
    for comment in api.comments(cursor):
        enqueue(db, api, allowed, comment, started)
    # Overlap pages across polls, including comments in the same second.
    with db:
        db.execute("UPDATE poll SET cursor=?", (max(started, timestamp(now - 60)),))
    pending = db.execute(
        "SELECT key, request, report FROM jobs WHERE state='queued' ORDER BY rowid"
    ).fetchall()
    error = None
    for key, request, report in pending:
        try:
            state = process(db, api, key, json.loads(request), report)
        except (OSError, HTTPException) as exc:
            logging.warning("Job %s remains queued: %r", key, exc)
            error = exc
            continue
        with db:
            db.execute("UPDATE jobs SET state=? WHERE key=?", (state, key))
    if error:
        raise error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, help="owner/repo")
    parser.add_argument(
        "--allow",
        type=int,
        action="append",
        required=True,
        help="allowed GitHub user ID (repeatable)",
    )
    parser.add_argument("--db", type=Path, required=True)
    parser.add_argument("--publish", action="store_true", help="post to a test fork")
    args = parser.parse_args()
    if not re.fullmatch(r"[\w-]+/[\w-][\w.-]*", args.repo, re.ASCII):
        parser.error("expected owner/repo")
    os.umask(0o077)
    api = GitHub(args.repo, os.getenv("BOT_GITHUB_TOKEN"), args.publish)
    # On Darwin flock interacts with the byte-range locks taken by SQLite,
    # even when the same process holds both through different descriptors.
    lock_path = args.db
    if sys.platform == "darwin":
        db_path = args.db.resolve()
        lock_path = db_path.with_name(db_path.name + ".lock")
    with lock_path.open("ab") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with closing(sqlite3.connect(args.db)) as db:
            poll(db, api, set(args.allow), time.time())


if __name__ == "__main__":
    main()
