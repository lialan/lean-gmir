"""Offline tests for the slash-command service and its GitHub boundary."""

from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import sqlite3
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch
from urllib.error import HTTPError

from bot import service
from bot.github_api import GitHub


def comment(cid=10, body="/lean-gmir", **fields):
    item = dict(
        id=cid,
        body=body,
        user={"id": 7, "type": "User"},
        issue_url="https://api.github.com/repos/test/fork/issues/42",
        created_at=service.timestamp(101),
        updated_at=service.timestamp(101),
    )
    return {**item, **fields}


class Service(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.api = Mock(spec=GitHub, repo="test/fork", bot_id=99)
        self.api.comments.return_value = [comment()]
        self.revision = ("a" * 40, "b" * 40)
        self.api.revision.return_value = self.revision
        self.api.already_sent.return_value = False

    def poll(self, now=102):
        service.poll(self.db, self.api, {7}, now)

    def states(self):
        return [row[0] for row in self.db.execute("SELECT state FROM jobs ORDER BY rowid")]

    def test_initialization_and_scope(self):
        self.poll()
        self.assertEqual(self.states(), [])
        self.api.bot_id = None
        with self.assertRaises(ValueError):
            self.poll()
        self.api.bot_id = 99
        self.api.repo = "another/fork"
        with self.assertRaises(ValueError):
            self.poll()

    def test_preview_runs_placeholder_without_writes(self):
        self.api.bot_id = None
        self.api.comments.return_value = [comment(body="/lean-gmir icmp_bool")]
        with redirect_stdout(io.StringIO()) as preview:
            self.poll(100)
            self.poll()
        self.assertEqual(self.states(), ["preview"])
        self.assertIn("UNSUPPORTED", preview.getvalue())
        self.assertIn("icmp_bool", preview.getvalue())
        self.api.acknowledge.assert_not_called()
        self.api.reply.assert_not_called()

    def test_ignore_non_commands_and_unauthorized(self):
        self.api.comments.return_value = [
            comment(user=None),
            comment(body=None),
            comment(body="> /lean-gmir"),
            comment(body="/lean-gmirX"),
            comment(body="/lean-gmir\nrun"),
            comment(body="/lean-gmir abc;ls"),
            comment(body="/lean-gmir --flag"),
            comment(body="/lean-gmir ../x"),
            comment(user={"id": 8, "type": "User"}),
            comment(user={"id": 7, "type": "Bot"}),
            comment(updated_at=service.timestamp(102)),
        ]
        self.poll(100)
        self.api.revision.assert_not_called()
        self.api.acknowledge.assert_not_called()
        self.assertEqual(self.states(), [])

    def test_closed_or_issue(self):
        self.api.revision.return_value = None
        self.poll(100)
        self.api.acknowledge.assert_not_called()
        self.assertEqual(self.states(), [])

    def test_dedup_and_new_head(self):
        self.api.comments.return_value = [comment(), comment(11), comment(12, "/lean-gmir r")]
        self.poll(100)
        self.api.revision.return_value = ("a" * 40, "c" * 40)
        self.poll()
        self.assertEqual(self.api.reply.call_count, 2)
        self.api.comments.return_value.append(comment(13))
        self.poll()
        self.assertEqual(self.api.reply.call_count, 3)
        self.assertEqual(self.states(), ["sent"] * 3)
        self.assertEqual(self.api.acknowledge.call_count, 4)
        self.assertIn("c" * 12, self.api.reply.call_args.args[1])

    def test_stale_head_or_base(self):
        self.api.comments.return_value = [comment(), comment(11, "/lean-gmir r")]
        self.api.revision.side_effect = [
            self.revision,
            self.revision,
            self.revision,
            ("a", "c"),
            self.revision,
            ("x", "b" * 40),
        ]
        self.poll(100)
        self.assertEqual(self.states(), ["stale", "stale"])
        self.api.reply.assert_not_called()

    def test_lost_response_and_retry(self):
        self.api.reply.side_effect = TimeoutError()
        with self.assertLogs(level="WARNING"), self.assertRaises(TimeoutError):
            self.poll(100)
        self.assertEqual(self.states(), ["queued"])
        self.api.already_sent.return_value = True
        with patch.object(service, "run_worker") as worker:
            self.poll()
            worker.assert_not_called()
        self.assertEqual(self.states(), ["sent"])
        self.api.reply.assert_called_once()
        marker = self.api.already_sent.call_args.args[1]
        self.assertTrue(self.api.reply.call_args.args[1].endswith(marker))

    def test_failed_reaction_does_not_block_queue(self):
        self.api.acknowledge.side_effect = TimeoutError()
        with self.assertLogs(level="WARNING"):
            self.poll(100)
        self.poll()
        self.assertEqual(self.states(), ["sent"])
        self.api.reply.assert_called_once()

    def test_partial_poll_keeps_cursor(self):
        def interrupted():
            yield comment()
            raise TimeoutError()

        self.api.comments.return_value = interrupted()
        with self.assertRaises(TimeoutError):
            self.poll(100)
        self.api.comments.return_value = [comment()]
        self.poll(200)
        self.api.comments.assert_called_with(service.timestamp(100))
        self.api.acknowledge.assert_called_once()
        self.api.reply.assert_called_once()

    def test_reject_unchecked_output_and_timeout(self):
        with patch.object(subprocess, "run") as run:
            run.return_value.stdout = '{"status":"PROVED"}'
            self.assertEqual(service.run_worker({}), "ERROR")
            self.assertEqual(run.call_args.kwargs["env"], {})
            run.side_effect = subprocess.TimeoutExpired("worker", 30)
            with self.assertLogs(level="WARNING"):
                self.assertEqual(service.run_worker({}), "ERROR")


class Transport(unittest.TestCase):
    def test_darwin_queue_lock_excludes_second_poller(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "queue.db"
            args = ["bot.service", "--repo", "test/fork", "--allow", "7", "--db", str(db)]
            with (
                patch("sys.argv", args),
                patch("sys.platform", "darwin"),
                patch("bot.service.GitHub"),
                patch("bot.service.poll") as poll,
                (Path(tmp) / "queue.db.lock").open("ab") as lock,
            ):
                service.fcntl.flock(lock, service.fcntl.LOCK_EX | service.fcntl.LOCK_NB)
                with self.assertRaises(BlockingIOError):
                    service.main()
                poll.assert_not_called()

    def test_cli_across_restarts(self):
        revision = {"state": "open", "base": {"sha": "a" * 40}, "head": {"sha": "b" * 40}}
        calls = []

        def respond(req, timeout):
            path = req.selector.split("?")[0]
            if req.data is not None:
                calls.append((path, json.loads(req.data)))
                return io.BytesIO(b"{}")
            response = {
                "/repos/test/fork": {"fork": True, "full_name": "test/fork"},
                "/user": {"id": 99},
                "/repos/test/fork/issues/comments": [comment()],
                "/repos/test/fork/pulls/42": revision,
                "/repos/test/fork/issues/42/comments": [],
            }
            return io.BytesIO(json.dumps(response[path]).encode())

        with tempfile.TemporaryDirectory() as tmp:
            args = [
                "bot.service",
                "--repo",
                "test/fork",
                "--allow",
                "7",
                "--publish",
                "--db",
                str(Path(tmp) / "state.db"),
            ]
            with (
                patch("sys.argv", args),
                patch.dict("os.environ", BOT_GITHUB_TOKEN="fixture"),
                patch("bot.github_api.build_opener") as opener,
                patch("bot.service.time.time", return_value=100),
            ):
                opener.return_value.open.side_effect = respond
                service.main()
                service.main()
        self.assertEqual(len(calls), 2)
        self.assertEqual(
            calls[0], ("/repos/test/fork/issues/comments/10/reactions", {"content": "+1"})
        )
        self.assertEqual(calls[1][0], "/repos/test/fork/issues/42/comments")
        self.assertIn("No verification was performed", calls[1][1]["body"])

    def test_publish_guard(self):
        with patch.object(GitHub, "request") as request:
            with self.assertRaises(ValueError):
                GitHub("LLVM/llvm-project", "token", True)
            with self.assertRaises(ValueError):
                GitHub("test/fork", None, True)
            request.assert_not_called()
            request.return_value = {"fork": False}
            with self.assertRaises(ValueError):
                GitHub("test/fork", "token", True)
        api = GitHub("test/fork", None)
        with self.assertRaises(ValueError):
            api.reply(42, "blocked")

    def test_pagination_and_bot_identity(self):
        with patch.object(GitHub, "request") as request:
            request.side_effect = [
                {"fork": True, "full_name": "test/fork"},
                {"id": 99},
                [comment(body="marker")] * 100,
                [comment(body="report marker", user={"id": 99})],
            ]
            api = GitHub("test/fork", "token", True)
            self.assertTrue(api.already_sent(42, "marker"))
            self.assertIn("page=2", request.call_args.args[0])

    def test_issue_and_transient_failure(self):
        api = GitHub("test/fork", None)
        with patch.object(api, "request") as request:
            request.side_effect = HTTPError("", 404, "", {}, None)
            self.assertIsNone(api.revision(42))
            request.side_effect = HTTPError("", 503, "", {}, None)
            with self.assertRaises(HTTPError):
                api.revision(42)


if __name__ == "__main__":
    unittest.main()
