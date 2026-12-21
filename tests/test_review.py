"""Keep live verification independent of registered patches and examples."""
from contextlib import redirect_stdout
import io
import json
import subprocess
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
        for result in (dict(status="PROVED"), dict(status="PROVED", replay="REJECTED"),
                       dict(status="REFUTED", replay="ACCEPTED", rewriteSHA256="wrong")):
            with patch.object(review, "run", return_value=json.dumps(result)):
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    review.verify_mir(review.ROOT/"README.md", None)
