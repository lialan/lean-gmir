"""Keep live verification independent of registered patches and examples."""
from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from bot import review
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


class Review(unittest.TestCase):
    @real_library_check
    def test_live_dispatch(self):
        with patch.object(review, "run", return_value="{}") as run, redirect_stdout(io.StringIO()):
            review.review(77)
        run.assert_called_once_with(review.GMIR, "verify", "--pr", "77")

    @real_library_check
    def test_no_catalog(self):
        for name in ("bot/catalog.json", "bot/rules", "integration/pr_snapshots.py"):
            self.assertFalse((review.ROOT/name).exists(), name)
        self.assertFalse(list((review.ROOT/"examples").rglob("*.zip")))
        help_text = subprocess.check_output([review.GMIR, "verify", "--help"], text=True)
        self.assertNotIn("--snapshot", help_text)
        for name in ("integration/live_pr.py", "integration/verify.py", "integration/cli.py",
                     "integration/gisel.py", "integration/live_slices.py",
                     "integration/live_ir.py", "integration/compilers.py", "bot/review.py"):
            code = (review.ROOT/name).read_text()
            self.assertNotRegex(code, r"""['"](?:[1-9]\d{5}|[0-9a-f]{40}|[0-9a-f]{64})['"]""")
            self.assertNotRegex(code, r"pr_snapshots|catalog\.json|fingerprint\(|examples/")

    def test_bad_evidence(self):
        text = "example"
        digest = hashlib.sha256(text.encode()).hexdigest()
        for change in (dict(replay="REJECTED"), dict(status="REFUTED", certificate="wrong"),
                       dict(rewrite="wrong"), dict(file="wrong"), dict(status="TOOL_ERROR")):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "rule.mir"
                row = dict(file=str(path), status="PROVED", replay="ACCEPTED",
                           rewrite=digest + ".mir", certificate=digest + ".gmir")
                row.update(change)
                with patch.object(review, "run", return_value=json.dumps({"results": [row]})):
                    with self.assertRaisesRegex(ValueError, "mismatch"):
                        review.verify_mir({path: text})
                self.assertFalse(path.with_suffix(".gmir").exists())

    def report(self, **rows):
        """The report of the bot for one rule. The product answers with these fields for its two directions."""
        rule = {"name": "rule", "forward": "forward text", "reverse": "reverse text"}

        def product(*args):
            files = args[2:args.index("--output")]
            batch = Path(args[-1])
            batch.mkdir()
            results = []
            for file, side in zip(files, ("forward", "reverse"), strict=True):
                digest = hashlib.sha256(rule[side].encode()).hexdigest()
                (batch / f"{digest}.gmir").write_text(side)
                results.append(dict(file=str(file), rewrite=f"{digest}.mir", certificate=f"{digest}.gmir",
                                    status="PROVED", replay="ACCEPTED") | rows.get(side, {}))
            return json.dumps({"results": results})

        with tempfile.TemporaryDirectory() as tmp, patch.object(review.tablegen, "extract", return_value=[rule]), \
                patch.object(review, "run", side_effect=product):
            text, success = review.check_tablegen(None, None, "rule", Path(tmp))
            return text, success, {path.name: path.read_text() for path in Path(tmp).glob("*.gmir")}

    def test_proved(self):
        text, success, certificates = self.report()
        self.assertTrue(success)
        self.assertIn("forward PROVED, reverse PROVED", text)
        self.assertIn("**1/1** scalar", text)
        self.assertEqual(certificates, {"rule.gmir": "forward", "rule-reverse.gmir": "reverse"})

    @real_library_check
    def test_replay_not_finished(self):
        for status, licence in (("PROVED", {}), ("LICENSED", {"licence": {"flags": ["nsz"]}})):
            with self.subTest(status=status):
                text, success, certificates = self.report(
                    reverse=dict(status=status, replay="NOT_FINISHED", replayReason="the cause", **licence))
                self.assertFalse(success)
                self.assertIn(f"forward PROVED, reverse REPLAY NOT FINISHED ({status}, the cause)", text)
                self.assertIn("**0/1** scalar", text)
                self.assertNotIn("other rewrites are LICENSED", text)
                self.assertEqual(certificates, {"rule.gmir": "forward"})

    def test_licensed(self):
        text, success, certificates = self.report(forward=dict(status="LICENSED", licence={"flags": ["nsz", "nnan"]}))
        self.assertFalse(success)
        self.assertIn("forward LICENSED (fast-math flags: nsz, nnan), reverse PROVED", text)
        self.assertIn("**0/1** scalar", text)
        self.assertIn("**1/1** other rewrites are LICENSED", text)
        self.assertEqual(certificates, {"rule.gmir": "forward", "rule-reverse.gmir": "reverse"})
        for change in (dict(status="LICENSED"), dict(licence={"flags": ["nsz"]})):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "licence mismatch"):
                self.report(forward=change)
