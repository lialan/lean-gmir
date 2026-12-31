import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
import gisel
from region_fixtures import check_slice

BODY = """bb.0:
%0:_(p0) = COPY $x0
%1:_(p0) = COPY $x1
%2:_(i32) = G_LOAD %0(p0) :: (load (i32))
%3:_(i32) = G_CONSTANT i32 0
%4:_(i32) = G_ADD %2, %3
G_STORE %4(i32), %1(p0) :: (store (i32))
RET_ReallyLR"""
HEAD = BODY.replace("%4(i32)", "%2(i32)").replace("%0", "%12")


def dump(body):
    return "---\nname: f\nbody: |\n  " + body.replace("\n", "\n  ") + "\n...\n"


class Slices(unittest.TestCase):
    def test_diff(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            a, b = d/"a.mir", d/"b.mir"
            a.write_text(dump(BODY))
            b.write_text(dump(HEAD))
            # The native importer rejects incomplete MIR before comparing the effects.
            cmd = [gisel.BIN, "diff", a, b, "--output"]
            incomplete = subprocess.run([*cmd, d/"incomplete"], capture_output=True, text=True)
            self.assertEqual(incomplete.returncode, 2)
            self.assertIn("LLVM_MIR_INPUT", incomplete.stderr)
            header = '--- |\n  target triple = "aarch64"\n  define void @f() { ret void }\n...\n'
            for path, body in ((a, BODY), (b, HEAD)):
                path.write_text(header + dump(body.replace("bb.0:", "bb.0:\n  liveins: $x0, $x1")))
            data = json.loads(subprocess.check_output([*cmd, d/"out"], stderr=subprocess.PIPE))
            self.assertEqual(data["engine"], "llvm-cpp")
            self.assertEqual(data["counts"], {"UNSUPPORTED": 1})
            self.assertEqual(data["runs"][0]["functions"]["f"]["reason"], "effects or flags")
            # The projected value slice is checked separately from the full function.
            row = gisel.compare(BODY.splitlines(), HEAD.splitlines(), None, None, False, "e")
            self.assertEqual(row["boundary"]["inputs"], ["load1"])
            result = check_slice(d, row)
            self.assertEqual(result["scope"], "ValueSlice")
            self.assertEqual(result["status"], "PROVED")
            for direction in ("forward", "reverse"):
                self.assertEqual(result[direction]["replay"], "ACCEPTED")
