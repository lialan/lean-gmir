"""Exercise the TableGen frontend without an LLVM checkout or GitHub access."""

from contextlib import chdir, redirect_stdout
import io
from pathlib import Path
import json
import subprocess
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


class TableGen(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.td = self.root / "llvm/include" / tablegen.COMBINE
        self.td.parent.mkdir(parents=True)
        (self.td.parent.parent / "Target.td").touch()
        self.td.write_text(COMBINES)

    def extract(self, selector):
        return tablegen.extract(review.GMIR, self.root, selector)

    def test_extract(self):
        with patch.dict("os.environ", PATH="/missing"):
            rules = self.extract("both")
        self.assertEqual([r["name"] for r in rules], ["second", "first"])
        self.assertEqual(self.extract("first"), [rules[1]])
        inputs = "inputs %a:_(i1), %b:_(i1)\n"
        src = "%res:_(i1) = G_ICMP intpred(slt), %a, %b\nret %res\n"
        dst = "%t:_(i1) = G_XOR %b, i1 -1\n%res:_(i1) = G_AND %a, %t\nret %res\n"
        self.assertEqual(rules[1]["forward"], inputs + src + "=>\n" + dst)
        self.assertEqual(rules[1]["reverse"], inputs + dst + "=>\n" + src)

    def test_include_directory(self):
        shadow = self.root / tablegen.COMBINE
        shadow.parent.mkdir(parents=True)
        shadow.write_text(COMBINES.replace("SLT", "EQ"))
        with chdir(self.root):
            rule, = self.extract("first")
        self.assertIn("intpred(slt)", rule["forward"])

    def test_invalid_selection(self):
        self.td.write_text(COMBINES.replace("[second, first]", "[first, first]"))
        for selector in ("../both", "missing", "G_AND", "both"):
            with self.subTest(selector=selector), self.assertRaises(subprocess.CalledProcessError):
                self.extract(selector)

    def test_unsupported(self):
        for old, new in [
            ("i1:$a", "i8:$a"), ("i1:$a", "$a"), ("${p}", "${b}"),
            (" == ", " != "), ("Helper.isLegalOrBeforeLegalizer", "other"),
            ("{Ty}});", "{Ty}}) && extra();"), ("{Ty}});", "{Ty}}) &&;"),
            ("G_AND $res", "G_ICMP $res"), ("G_AND $res", "G_AND $tmp"),
            ("$a, $t", "$a, $bad"), ("$t, $b", "$a, $b"), ("-1", "2"),
            ("$t, $b", "$p, $b"), ("i1:$b", "i1:$a"), ("$a, $t", "$a"),
            ("$t, $b", "$res, $b"), ("-1", "-1:$lit"),
            ("Predicates = []", 'Predicates = ["custom"]'),
        ]:
            with self.subTest(new=new):
                self.td.write_text(COMBINES.replace(old, new))
                rule, = self.extract("first")
                self.assertIn("reason", rule)
                self.assertNotIn("forward", rule)
                self.assertNotIn("reverse", rule)

    def test_incomplete_group(self):
        self.td.write_text(COMBINES.replace("G_AND $res", "G_ICMP $res"))
        with patch.object(review, "verify_mir", return_value={
                self.root / "second.mir": {"status": "PROVED"},
                self.root / "second-reverse.mir": {"status": "UNKNOWN"}}):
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
        # Either equal input pair witnesses the difference.
        self.assertRegex(report, r"forward REFUTED \(%a = ([01]), %b = \1, 0 => 1\)")
        self.assertRegex(report, r"reverse REFUTED \(%a = ([01]), %b = \1, 1 => 0\)")
        self.assertIn("G_OR %a, %t", report)
        for stem in ("first", "first-reverse"):
            cert = json.loads((self.root / f"{stem}.gmir").read_text())
            self.assertEqual(cert["rewrite"], (self.root / f"{stem}.mir").read_text())
            self.assertEqual(cert["result"]["status"], "REFUTED")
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
