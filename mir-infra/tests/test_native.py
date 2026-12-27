"""Black-box tests. No imports from integration or region-core."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
BIN = Path(os.environ.get("MIR_BUILD", ROOT / ".build/mir")).resolve()
REAL = Path(os.environ.get("MIR_SAMPLES", ROOT / ".build/real")).resolve()


def run(tool, *args, ok=True, **env):
    p = subprocess.run([BIN / tool, *args], capture_output=True, timeout=90,
                       env=dict(os.environ, **env, PATH="/usr/bin:/bin"))
    if (p.returncode == 0) != ok:
        raise AssertionError((tool, args, p.returncode, p.stderr[:900]))
    return p.stdout


def fixture(body):
    return '''--- |
  target triple = "aarch64"
  define void @test() { ret void }
...
---
name: test
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $w0
    %0:_(i32) = COPY $w0
''' + "\n".join("    " + line for line in body.splitlines()) + '''
    $w0 = COPY %5(i32)
    $w1 = COPY %6(i32)
    RET_ReallyLR implicit $w0, implicit $w1
...
'''


OLD = """%1:_(i32) = G_CONSTANT i32 3
%2:_(i32) = G_ADD %0, %1
%3:_(i32) = G_CONSTANT i32 1
%4:_(i32) = G_CONSTANT i32 2
%5:_(i32) = G_ADD %2, %3
%6:_(i32) = G_ADD %2, %4"""
PAIRED = OLD.replace("i32 1", "i32 -1").replace("i32 2", "i32 -2").replace("G_ADD %2", "G_SUB %2")
SHARED = PAIRED.replace("i32 3", "i32 -3").replace("G_ADD %0", "G_SUB %0")


class Native(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def capture(self, name, text):
        path = self.root / name
        path.with_suffix(".mir").write_text(text)
        run("mir-llc", "-run-pass=none", path.with_suffix(".mir"), "-o", "-",
            MIR_CAPTURE=str(path), MIR_PASSES="@import")
        return path

    def compare(self, old, new, *options):
        left = self.capture("before", old)
        right = self.capture("after", new)
        data = run("mir", "compare", left, right, *options)
        self.assertEqual(data, run("mir", "compare", left, right, *options, "--force-collisions"))
        path = self.root / "report"
        path.write_bytes(data)
        run("mir-check", "check-compare", left, right, path)
        return json.loads(data)["pairs"][0]["analysis"]

    def test_separate(self):
        a = self.compare(fixture(OLD), fixture(PAIRED))
        self.assertEqual([len(c["ports"]) for c in a["regions"]], [1, 1])
        self.assertFalse(a["gaps"])

    def test_shared(self):
        a = self.compare(fixture(OLD), fixture(SHARED))
        self.assertEqual(a["regions"], [{"old": [2, 5, 6], "new": [2, 5, 6], "ports": [0, 1]}])

    def test_joint(self):
        a = self.compare(fixture(OLD), fixture(SHARED), "--joint=2:2")
        self.assertEqual((len(a["regions"]), len(a["ports"])), (3, 3))
        self.assertEqual(a["old"]["interfaces"], [["node", 6, 2], ["node", 5, 2]])

    def test_reorder(self):
        lines = OLD.splitlines()
        lines[-2:] = reversed(lines[-2:])
        a = self.compare(fixture(OLD), fixture("\n".join(lines)))
        self.assertEqual(a["placement"], [[5, 6, "reordered"], [6, 5, "reordered"]])
        self.assertFalse(a["regions"])

    def test_rename(self):
        # Without an explicit declaration table LLVM allocates dense vreg
        # numbers in first-use order and erases this spelling difference.
        declarations = "".join(f"  - {{ id: {n}, class: _ }}\n" for n in range(10))
        old = fixture(OLD).replace("body:", f"registers:\n{declarations}body:")
        a = self.compare(old, old.replace("%2", "%9"))
        self.assertEqual(len(a["registerPairs"]), 1)
        self.assertFalse(a["regions"] or a["placement"] or a["gaps"])

    def test_literal(self):
        a = self.compare(fixture(OLD), fixture(OLD.replace("i32 1", "i32 7")))
        self.assertTrue(a["ports"])
        self.assertFalse(a["registerPairs"])

    def test_budget(self):
        a = self.compare(fixture(OLD), fixture(SHARED), "--budget=0")
        self.assertFalse(a["context"])
        self.assertTrue(a["gaps"])

    def test_real(self):
        expected = dict(i8=2, binop=12, fentry=1, cc=1, m3=9, slow=9, sink=1, fold=8,
                        flags=6, cse=1, undef=1, exit=1, exec=1)
        for name, count in expected.items():
            with self.subTest(name=name):
                source = REAL / (name + ".run")
                report = self.root / "report"
                report.write_bytes(run("mir", "analyze", source))
                run("mir-check", "check", source, report)
                rows = json.loads(report.read_bytes())["pairs"]
                self.assertEqual(len(rows), count)
                a = rows[0]["analysis"]
                if name == "m3":
                    self.assertEqual(a["regions"], [{"new": [3, 4], "old": [3, 4], "ports": [0]}])
                elif name == "i8":
                    a = rows[1]["analysis"]
                    self.assertEqual(a["regions"], [{"new": [2, 4], "old": [2, 3, 4, 5], "ports": [0]}])
                    self.assertEqual(a["new"]["owner"][3], "constant")
                elif name == "sink":
                    self.assertIn([1, 2, "cross-block-candidate"], a["placement"])
                    self.assertGreater(a["old"]["cfg"]["phiReads"], 0)
                elif name == "flags":
                    self.assertIn("EFLAGS", [q["location"] for q in a["ports"]])
                elif name == "exit":
                    self.assertIn("non-ssa", a["new"]["gaps"])
                elif name == "exec":
                    self.assertTrue(a["gaps"] or a["new"]["gaps"])
        self.assertEqual(json.loads(run("mir", "info", REAL / "file.run"))["imports"], 9)

    def test_reject(self):
        source = REAL / "i8.run"
        data = run("mir", "analyze", source)
        report = self.root / "bad"
        for text, replacement in [(b'"ports":[0]', b'"ports":[]'), (b'"operand":1', b'"operand":9'),
                                  (b'"context"', b'"ignored"'), (b'"op":"replace"', b'"op":"garbage"'),
                                  (b'"constant"', b'"context"')]:
            changed = data.replace(text, replacement, 1)
            self.assertNotEqual(data, changed)
            report.write_bytes(changed)
            run("mir-check", "check", source, report, ok=False)
        for bad in (source.read_bytes()[:-1], source.read_bytes()+b"\0", b"\xff"*4):
            report.write_bytes(bad)
            run("mir", "info", report, ok=False)


if __name__ == "__main__":
    unittest.main()

