import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
import gisel
import live_pr

MIR = """# RUN: llc -mtriple=aarch64 -run-pass=legalizer %s -o - | FileCheck %s
---
name: identity
body: |
  bb.0:
    liveins: $w0
    ; CHECK-LABEL: name: identity
    ; CHECK: liveins: $w0
    ; CHECK-NEXT: {{  $}}
    ; CHECK-NEXT: [[COPY:%[0-9]+]]:_(i32) = COPY $w0
    ; CHECK-NEXT: $w0 = COPY [[COPY]](i32)
    ; CHECK-NEXT: RET_ReallyLR implicit $w0
    %x:_(i32) = COPY $w0
    %y:_(i32) = G_ADD %x, i32 0
    $w0 = COPY %y
    RET_ReallyLR implicit $w0
...
"""
PR = dict(head=dict(sha="a"*40), base=dict(sha="b"*40), changed_files=1)
FILE = dict(filename="llvm/test/CodeGen/AArch64/identity.mir", status="added")


class LivePR(unittest.TestCase):
    def test_unregistered_pr(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            gh = root/"gh"
            gh.write_text(f"""#!/bin/sh
case "$*" in
  *pulls/987654321/files*) echo '{json.dumps([FILE])}' ;;
  *pulls/987654321) echo '{json.dumps(PR)}' ;;
  *contents/*?ref={'a'*40}) cat <<'EOF'
{MIR}
EOF
  ;;
  *) exit 1 ;;
esac
""")
            gh.chmod(0o755)
            env = dict(os.environ, PATH=tmp+os.pathsep+os.environ["PATH"])
            path = root/"results"
            data = subprocess.check_output([gisel.BIN, "verify", "--pr", "987654321",
                                            "--output", path], env=env)
            self.assertEqual(json.loads(data)["counts"], {"PROVED": 1})
            report = json.loads((path/"report.json").read_bytes())
            self.assertEqual(report["head"], "a"*40)
            result = report["runs"][0]["functions"]["identity"]
            self.assertTrue(report["forwardOnly"])
            self.assertEqual(result["forward"]["replay"], "ACCEPTED")

    def test_changed_functions(self):
        text = MIR + MIR.replace("identity", "other")
        line = text.splitlines().index("name: other") + 1
        item = dict(FILE, status="modified", additions=1,
                    patch=f"@@ -{line} +{line} @@\n-name: old\n+name: other")
        self.assertEqual(list(live_pr.changed_functions(item, text)), ["other"])
        with self.assertRaisesRegex(ValueError, "diff disagrees"):
            live_pr.changed_functions(item, text.replace("other", "new"))
        with self.assertRaisesRegex(ValueError, "incomplete MIR diff"):
            live_pr.changed_functions(dict(item, additions=2), text)

    def test_incomplete_checks(self):
        lines = gisel.functions(MIR.replace("CHECK-NEXT", "CHECK", 1), "dump")
        with self.assertRaisesRegex(ValueError, "non-contiguous"):
            live_pr.extract("identity", lines["identity"], "CHECK")

    def test_changing_pr(self):
        with patch.object(gisel, "github", side_effect=[PR, [FILE], dict(PR, head=PR["base"])]):
            with self.assertRaisesRegex(ValueError, "changing PR"):
                list(gisel.inputs(["42"], {}))
