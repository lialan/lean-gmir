"""Exercise the TableGen frontend without an LLVM checkout or GitHub access."""

from contextlib import redirect_stdout
import io
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from bot import review, tablegen


# Names intentionally give no hint about the predicate or its replacement.
COMBINES = """
def defs; def root; def match; def apply; def i1; def i8;
def G_ICMP; def G_XOR; def G_AND; def G_OR;
class GICombineRule<string pred, dag replacement> {
  dag Defs = (defs root:$res);
  dag Action0 = (match (G_ICMP i1:$res, $p, i1:$a, i1:$b),
    "return ${p}.getPredicate() == CmpInst::ICMP_" # pred # ";",
    "LLT Ty = MRI.getType(${res}.getReg());" #
    "return Helper.isLegalOrBeforeLegalizer({TargetOpcode::G_AND, {Ty}});");
  dag Action1 = replacement;
  list<string> Predicates = [];
}
class GICombineGroup<list<GICombineRule> rs> { list<GICombineRule> Rules = rs; }
def first : GICombineRule<"SLT",
  (apply (G_XOR $t, $b, -1), (G_AND $res, $a, $t))>;
def second : GICombineRule<"NE", (apply (G_XOR $res, $a, $b))>;
def both : GICombineGroup<[second, first]>;
"""


@unittest.skipUnless(shutil.which("llvm-tblgen"), "needs llvm-tblgen")
class TableGen(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.td = self.root / "llvm/include" / tablegen.COMBINE
        self.td.parent.mkdir(parents=True)
        (self.td.parent.parent / "Target.td").touch()
        self.td.write_text(COMBINES)

    def test_extract(self):
        db = tablegen.records(self.root)
        self.assertEqual(tablegen.members(db, "both"), ["second", "first"])
        self.assertEqual(tablegen.members(db, "first"), ["first"])
        self.assertEqual(tablegen.extract(db["first"]), (
            "inputs %a:_(i1), %b:_(i1)\n",
            "%res:_(i1) = G_ICMP intpred(slt), %a, %b\nret %res\n",
            "%t:_(i1) = G_XOR %b, i1 -1\n%res:_(i1) = G_AND %a, %t\nret %res\n"))
        with self.assertRaises(ValueError):
            tablegen.members(db, "../both")

    def test_unsupported(self):
        for old, new in [
            ("i1:$a", "i8:$a"), ("i1:$a", "$a"), ("${p}", "${b}"),
            (" == ", " != "), ("Helper.isLegalOrBeforeLegalizer", "other"),
            ("G_AND $res", "G_ICMP $res"), ("G_AND $res", "G_AND $tmp"),
            ("$a, $t", "$a, $bad"), ("$t, $b", "$a, $b"), ("-1", "2"),
            ("Predicates = []", 'Predicates = ["custom"]'),
        ]:
            with self.subTest(new=new):
                self.td.write_text(COMBINES.replace(old, new))
                with self.assertRaises(ValueError):
                    tablegen.extract(tablegen.records(self.root)["first"])

    def test_incomplete_group(self):
        self.td.write_text(COMBINES.replace("G_AND $res", "G_ICMP $res"))
        with patch.object(review, "verify_mir", side_effect=[
                {"status": "PROVED"}, {"status": "UNKNOWN"}]):
            report, ok = review.check_tablegen(self.root, None, "both", self.root)
        self.assertFalse(ok)
        self.assertIn("0/2", report)
        self.assertIn("UNSUPPORTED", report)
        self.assertIn("reverse UNKNOWN", report)
        self.assertNotIn("found no", report)

    def test_mutation(self):
        self.td.write_text(COMBINES.replace("G_AND $res", "G_OR $res"))
        report, ok = review.check_tablegen(self.root, None, "first", self.root)
        self.assertFalse(ok)
        self.assertIn("forward REFUTED", report)
        self.assertIn("%a = 0, %b = 0, 0 => 1", report)
        self.assertIn("G_OR %a, %t", report)
        self.assertEqual(len(list(self.root.glob("*.gmir"))), 2)
        with self.assertRaises(FileExistsError):
            review.check_tablegen(self.root, None, "first", self.root)


class TableGenReview(unittest.TestCase):
    def test_changed_head(self):
        with patch.object(review, "revision", side_effect=[("a", "b"), ("c", "b")]), \
                patch.object(review, "run", return_value=""), \
                patch.object(review, "check_tablegen", return_value=("draft", True)) as check, \
                redirect_stdout(io.StringIO()) as out:
            with self.assertRaisesRegex(ValueError, "PR changed"):
                review.review(1, Path("llvm-project"), "both")
        self.assertEqual(check.call_args.args[1:3], ("a", "both"))
        self.assertEqual(out.getvalue(), "")
