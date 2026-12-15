"""Offline regression tests for the LLVM review bot."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
import unittest
from unittest.mock import patch

from bot import review


PATCH = """diff --git a/llvm/lib/Fold.cpp b/llvm/lib/Fold.cpp
index 111..222 100644
--- a/llvm/lib/Fold.cpp
+++ b/llvm/lib/Fold.cpp
@@ -4,2 +5,3 @@
 if (Zeros >= C + 32)
+  B.buildShl(Ty, X, C, MI.getFlags());
"""
TEST = """diff --git a/llvm/test/a.mir b/llvm/test/a.mir
+test
"""


class Review(unittest.TestCase):
    def test_match(self):
        key = review.fingerprint(PATCH)
        moved = PATCH.replace("111..222", "333..444").replace("-4,2 +5,3", "-7,2 +8,3")
        self.assertEqual(key, review.fingerprint(TEST + moved + TEST))
        for diff in (TEST, PATCH.replace("MI.getFlags()", "0"),
                     PATCH.replace("C + 32", "C + 33"), PATCH.replace("Fold", "Other")):
            self.assertNotEqual(key, review.fingerprint(diff))

    def test_unrecognized(self):
        out, err = io.StringIO(), io.StringIO()
        with patch.object(review, "revision"), patch.object(review, "run", return_value=TEST), \
                patch.object(review, "verify") as verify, redirect_stdout(out), redirect_stderr(err):
            review.review(1)
        verify.assert_not_called()
        self.assertEqual(out.getvalue(), "")
        self.assertIn("SKIPPED", err.getvalue())

    def test_unknown_or_changed(self):
        catalog = json.loads((review.ROOT / "bot/catalog.json").read_text())
        for verdict in ("UNKNOWN", "PROVED"):
            with self.subTest(verdict=verdict), patch.object(review, "run", return_value=PATCH), \
                    patch.object(review, "fingerprint", return_value=next(iter(catalog))), \
                    patch.object(review, "verify", return_value=verdict), \
                    patch.object(review, "revision", side_effect=[("a", "b"), ("c", "b")]), \
                    redirect_stdout(io.StringIO()) as out, redirect_stderr(io.StringIO()) as err:
                if verdict == "UNKNOWN":
                    review.review(1)
                    self.assertIn("SKIPPED", err.getvalue())
                else:
                    with self.assertRaisesRegex(ValueError, "PR changed"):
                        review.review(1)
                self.assertEqual(out.getvalue(), "")

    def test_bad_evidence(self):
        with patch.object(review, "run", return_value="'verified' depends on axioms: [sorryAx]"):
            with self.assertRaisesRegex(ValueError, "audit"):
                review.verify(review.RULES / "icmp.lean")
        for status, replay in [("PROVED", "REJECTED"), ("REFUTED", "ACCEPTED")]:
            outputs = [json.dumps(dict(status="PROVED")),
                       json.dumps(dict(status=status, replay=replay))]
            with patch.object(review, "run", side_effect=outputs):
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    review.verify(review.RULES / "known-and.mir")

    def test_catalog(self):
        catalog = json.loads((review.ROOT / "bot/catalog.json").read_text())
        checked = {}
        for key, rule in catalog.items():
            with self.subTest(file=rule["file"]):
                self.assertRegex(key, "^[a-f0-9]{64}$")
                path = review.RULES / rule["file"]
                if path not in checked:
                    checked[path] = review.verify(path)
                draft = review.render(1, rule["reference"], rule, checked[path])
                self.assertIn(review.REPO, draft)
                self.assertIn(rule["file"], draft)
                if path.name == "narrow-shl.mir":
                    self.assertNotIn("found no", draft)
                    self.assertIn("REFUTED", draft)
                    self.assertIn("gmir replay", draft)
                    self.assertIn(rule["location"], draft)
                    self.assertIn("examples/narrow-shl-nsw.mir", draft)
                    self.assertIn("0xffffffff", draft)
                else:
                    self.assertIn("found no correctness issues", draft)
                    self.assertIn(rule["scope"], draft)
        self.assertEqual(set(checked), set(review.RULES.iterdir()))
