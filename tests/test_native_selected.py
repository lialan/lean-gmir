"""Public native selected-MIR checks using the pinned LLVM and real Lean."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check
from test_machine_add import ARGS, INPUT, LLC, RETURN


def capture(ir, stage):
    return subprocess.check_output([LLC, *ARGS, "-stop-after=" + stage, "-o", "-", "-"],
                                   text=True, input=ir)


def module(cases, side):
    # Share one real library audit across the block mutations.
    header, _, attrs = cases["sum"][side].partition("  define ")
    attrs = attrs.split("\n}", 1)[-1] if "\n}" in attrs else attrs.split("\n  }", 1)[1]
    functions, bodies = [], []
    for name, pair in cases.items():
        text = pair[side].replace("@sum(", f"@{name}(")
        functions.append("  define " + text.split("  define ", 1)[1].split("\n  }", 1)[0] + "\n  }\n")
        bodies.append(text.split("\n---\n", 1)[1].replace("name:            sum", "name:            " + name))
    return header + "".join(functions) + attrs.split("\n---\n", 1)[0] + "\n---\n" + "---\n".join(bodies)


@real_library_check
class NativeSelected(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        ir = INPUT.read_text()
        self.old = capture(ir, "legalizer")
        self.new = capture(ir, "instruction-select")

    def invoke(self, *args, expected=0):
        run = subprocess.run(["gmir", *args], capture_output=True, text=True,
                             env=dict(os.environ, GMIR_MIR_ENGINE="native"))
        self.assertEqual(run.returncode, expected, run.stderr)
        if not expected or expected in (3, 4):
            return json.loads(run.stdout)

    def test_blocks(self):
        a, b = self.old, self.new
        swapped = b.replace("V_ADD_U32_e64 %0, %1", "V_ADD_U32_e64 %1, %0")
        wrong = b.replace("V_ADD_U32_e64 %0, %1", "V_ADD_U32_e64 %0, %0")
        head, body = b.split("body:")
        renamed = head + "body:" + re.sub(r"%(0|10)\b", lambda m: "%10" if m[1] == "0" else "%0", body)
        cases = {
            "sum": (a, b),
            "swap": (a, swapped),
            "machine_swap": (b, swapped),
            "rename": (b, renamed),
            "operand": (a, wrong),
            "machine_operand": (b, wrong),
            "inactive": (a, b.replace(RETURN, "$vgpr2 = V_WRITELANE_B32 0, 7, $vgpr2\n    " + RETURN)),
            "scc": (a, b.replace(RETURN, "S_CMP_EQ_U32 0, 0, implicit-def $scc\n    " + RETURN)),
            "sub": (a, b.replace("V_ADD_U32_e64", "V_SUB_U32_e64")),
            "whole": (a, b.replace("isWholeWaveFunction: false", "isWholeWaveFunction: true")),
            "init": (a, b.replace("hasInitWholeWave: false", "hasInitWholeWave: true")),
            "back": (b, a),
            "added": (a, b.replace(" = V_ADD", " = nsw V_ADD")),
            "unresolved": (a.replace(" = G_ADD", " = nuw G_ADD"), wrong),
        }
        for flags in ("nuw", "nsw", "nuw nsw"):
            ir = INPUT.read_text().replace("add i32", f"add {flags} i32")
            pair = capture(ir, "legalizer"), capture(ir, "instruction-select")
            key = flags.replace(" ", "_")
            cases[key] = pair
            cases[key + "_swap"] = pair[0], swapped
        paths = self.root / "before.mir", self.root / "after.mir"
        for side, path in enumerate(paths):
            path.write_text(module(cases, side))
            subprocess.run([LLC, "-mcpu=gfx1250", "-run-pass=none", "-verify-machineinstrs",
                            "-o", os.devnull, path], check=True)
        out = self.root / "proof"
        report = self.invoke("diff", *paths, "--strict-ci", "--output", out, expected=4)
        rows = report["runs"][0]["functions"]
        self.assertEqual(set(rows), set(cases))
        for name, row in rows.items():
            if name in ("sub", "back", "added", "whole", "init"):
                self.assertEqual(row["status"], "UNSUPPORTED", name)
                continue
            if name == "unresolved":
                self.assertEqual(row["status"], "UNKNOWN", name)
                continue
            refuted = name in ("operand", "machine_operand", "inactive", "scc")
            self.assertEqual(row["status"], "REFUTED" if refuted else "PROVED", row)
            self.assertEqual((row["scope"], row["direction"]), ("Function", "new_refines_old"))
            self.assertEqual(row["waveSize"], 32)
            machine = name.startswith("machine_") or name == "rename"
            self.assertEqual(row["semanticProfile"], "machine-v1" if machine else "gmir-to-machine-v1")
            if refuted:
                entry, (before, after) = row["witness"]
                self.assertNotEqual(before, after)
                if name == "inactive":
                    # Only this cell can differ. Its values depend on the witness.
                    self.assertEqual((entry["lane"], entry["register"]), (7, 2))
                    self.assertNotEqual(before[0], after[0])
                elif name == "scc":
                    self.assertNotEqual(before[1], after[1])
                else:
                    self.assertTrue(entry["$exec"] & (1 << entry["lane"]))
            if name.startswith(("nuw", "nsw")):
                theorem = "FlaggedLowering" if name.endswith("swap") else "RetainedFlaggedLowering"
                self.assertIn(theorem, (out / row["claim"]).read_text())
        self.assertEqual(rows["inactive"]["entry"][-1]["origin"], "incomingFrame")
        self.assertIn("V_SUB_U32_e64", rows["sub"]["reason"])
        replay = ("replay", "--strict", "--evidence", out)
        self.assertEqual(self.invoke(*replay)["status"], "ACCEPTED")
        binding = out / "binding-0.json"
        original = binding.read_bytes()
        binding.write_text(json.dumps(dict(json.loads(original), waveSize=64)))
        self.invoke(*replay, expected=2)
        binding.write_bytes(original)
        (out / rows["sum"]["claim"]).write_bytes((out / rows["rename"]["claim"]).read_bytes())
        self.invoke(*replay, expected=2)

    def test_instruction_select(self):
        before = self.root / "banked.mir"
        before.write_text(subprocess.check_output(
            [LLC, *ARGS, "-stop-before=instruction-select", INPUT, "-o", "-"], text=True))
        out = self.root / "pass"
        report = self.invoke("pass", before, "--pass", "instruction-select", "--run",
                             "llc -mcpu=gfx1250 -run-pass=instruction-select %s",
                             "--semantic-profile", "gmir-to-machine", "--strict-ci", "--output", out)
        self.assertEqual(report, json.loads((out / "report.json").read_text()))
        row = report["runs"][0]["functions"]["sum"]
        self.assertEqual((row["status"], row["scope"], row["captureSource"]), ("PROVED", "Function", "native"))
        self.assertEqual(row["requestedProfile"], "gmir-to-machine")
        self.assertEqual(row["semanticProfile"], "gmir-to-machine-v1")
        self.assertEqual(row["returns"], [0, 1, 2])
        replay = ("replay", "--strict", "--evidence", out)
        self.assertEqual(self.invoke(*replay)["status"], "ACCEPTED")
        request = out / "request.json"
        request.write_text(request.read_text().replace("gmir-to-machine", "machine"))
        self.invoke(*replay, expected=2)

    def test_profiles(self):
        left, right = self.root / "old.mir", self.root / "new.mir"
        for old, new, profile in ((self.old, self.new, "gmir-v1"), (self.old, self.new, "machine"),
                                  (self.new, self.new, "gmir-to-machine"), (self.old, self.old, "machine")):
            left.write_text(old)
            right.write_text(new)
            report = self.invoke("diff", left, right, "--semantic-profile", profile, "--strict-ci", expected=3)
            self.assertEqual(report["runs"][0]["functions"]["sum"]["requestedProfile"], profile)
