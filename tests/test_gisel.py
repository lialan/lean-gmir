import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"integration"))
import gisel


BODY = """---
name: f
legalized: false
regBankSelected: false
selected: false
failedISel: false
body: |
  bb.1:
    liveins: $w0
    %0:_(i32) = COPY $w0
    %2:_(i32) = G_CONSTANT i32 0
    %1:_(i32) = G_ADD %0, %2
    $w0 = COPY %1(i32)
    RET_ReallyLR implicit $w0
...
"""


class Review(unittest.TestCase):
    def test_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            test = d/"input.ll"
            test.write_text("; RUN: llc -global-isel %s\n")
            base, head = d/"base", d/"head"
            from region_fixtures import module, pairs
            before, after = [module({"f": body}).replace("legalized:       true", "legalized:       false")
                             for body in pairs()["two_adjacent"]]
            for path, text in [(base, before), (head, after)]:
                path.write_text("#!/bin/sh\ncat <<'END'\n" + text + "END\n")
                path.chmod(0o755)

            def run(dest):
                output = subprocess.check_output(
                    [gisel.BIN, "review", test, "--base-llc", base, "--head-llc", head,
                     "--output", d/dest], text=True)
                return json.loads(output)["counts"]

            self.assertEqual(run("result"), {"PROVED": 2})
            report = json.loads((d/"result/report.json").read_text())
            fn = report["runs"][0]["functions"]["f"]
            for direction in ("forward", "reverse"):
                self.assertEqual(fn[direction]["basis"], "function-theorem")
            for binary, triple in [(base, "aarch64"), (head, "amdgcn")]:
                binary.write_text(f"""#!/bin/sh\ncat <<'END'\n  target triple = "{triple}"\n""" + BODY + "END\n")
            self.assertEqual(run("mismatch"), {"UNSUPPORTED": 2})
            head.write_text("#!/bin/sh\nexit 1\n")
            self.assertEqual(run("failure"), {"COMPILATION_FAILURE": 2})

    def test_pass_report(self):
        header = """--- |
  target triple = "aarch64"
  target datalayout = "e-m:e"
  define void @f() {
    unreachable
  }
...
"""
        before = header + BODY.replace("body:", "isSSA: true\nbody:")
        after = before.replace("legalized: false", "legalized: true").replace("G_ADD %0, %2", "COPY %0(i32)")
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            test = d/"case.mir"
            test.write_text("# RUN: llc -run-pass=legalizer %s | FileCheck %s\n")
            llc = d/"llc"
            llc.write_text(f"""#!/bin/sh
case "$1" in
-run-pass=none) cat <<'END'
{before}END
;;
-run-pass=legalizer) cat <<'END'
{after}END
;;
*) exit 1 ;;
esac
""")
            llc.chmod(0o755)
            out = d/"result"
            subprocess.check_output([gisel.BIN, "pass", test, "--llc", llc, "--output", out])
            report = json.loads((out/"report.json").read_text())
            self.assertTrue(report["forwardOnly"])
            # This fake binary emits no pass log. A snapshot alone cannot prove pairing.
            self.assertEqual(report["counts"], {"PAIR_UNVERIFIED": 1})
            self.assertEqual(report["summary"]["verdict"], "UNSUPPORTED")
            run, = report["runs"]
            cmd = [gisel.BIN, "diff", out/run["base"]["dump"], out/run["head"]["dump"],
                   "--forward", "--diff-only", "--output", d/"saved"]
            self.assertEqual(json.loads(subprocess.check_output(cmd))["counts"], {"GMIR_CHANGE": 1})
            head = out/run["head"]["dump"]
            head.write_text(head.read_text().replace("aarch64", "amdgcn"))
            mismatch = subprocess.run(cmd, capture_output=True)
            self.assertNotEqual(mismatch.returncode, 0)
            self.assertIn(b"incompatible targets", mismatch.stderr)
            llc.write_text("#!/bin/sh\nexit 1\n")
            result = subprocess.check_output([gisel.BIN, "pass", test, "--llc", llc, "--output", d/"bad"])
            self.assertEqual(json.loads(result)["counts"], {"COMPILATION_FAILURE": 1})
