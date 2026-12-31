"""Pre-ISel verification G. Real mask folds, live mutants and missing wave state."""
from pathlib import Path
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_choice_production import run_texts
from test_smin3 import PIN, TARGET
from gfx1250.capture import bodies, verify

# Intrinsic ID, redundant mask, mask losing a live bit.
PARAMETERS = {
    "item": ("llvm.amdgcn.workitem.id.x", 1023, 1022),
    "size": ("llvm.amdgcn.groupstaticsize", 524287, 524283),
}
RETURN = ["$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"]


def intrinsic_text(ident):
    return f"G_INTRINSIC intrinsic(@{ident})"


def module(rows, *, layouts=None):
    text = fx.module({k: fx.number(v + RETURN) for k, v in rows.items()})
    for name, count in (layouts or {}).items():
        line = f"name:            {name}\n"
        assert text.count(line) == 1
        text = text.replace(line, line + f"machineFunctionInfo:\n  ldsSize:         {count}\n")
    return text


def controls():
    for name, (ident, _, bad) in PARAMETERS.items():
        x = intrinsic_text(ident)
        masked = [f"%x = {x}", f"%r = G_AND %x, #{bad}"]
        if name == "size":
            # Clearing bit 2 makes a difference only in the allocated layout.
            yield "lost_size", [f"%r = {x}"], masked, "PROVED"
            yield "allocated_size", [f"%r = {x}"], masked, "REFUTED"
        else:
            yield "lost_item", [f"%r = {x}"], masked, "REFUTED"
        yield "repeat_" + name, [f"%x = {x}", f"%y = {x}", "%r = G_XOR %x, %y"], ["%r = G_CONSTANT i32 0"], "PROVED"
        # The intrinsic itself has no register operands. Its user must keep one choice per register.
        pick = [f"%x = {x}", "%u:vgpr_32(i32) = IMPLICIT_DEF", "%z = G_XOR %u, %u", "%r = G_XOR %x, %z"]
        yield "pick_" + name, [f"%r = {x}"], pick, "PROVED"
        yield "wrong_pick_" + name, [f"%x = {x}", "%r = G_XOR %x, #1"], pick, "REFUTED"
    incoming = ["%x = COPY $vgpr2"]
    first = "%r = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %x(i32)"
    lane = "%r = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readlane), %x(i32), "
    yield "first", incoming + [first], incoming + ["%r = G_OR %x, #0"], "UNSUPPORTED"
    yield "lane", incoming + [lane + "#1"], incoming + [lane + "#0"], "UNSUPPORTED"
    yield "other", ["%r = " + intrinsic_text("llvm.amdgcn.workitem.id.y")], ["%r = G_CONSTANT i32 0"], "UNSUPPORTED"


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        source = module({n: [f"%x = {intrinsic_text(i)}", f"%r = G_AND %x, #{mask}"]
                         for n, (i, mask, _) in PARAMETERS.items()}, layouts={"size": 4})
        cls.actual = [subprocess.check_output([fx.LLC, *TARGET, "-verify-machineinstrs", "-run-pass=" + step,
                                               "-x", "mir", "-", "-o", "-"], input=source.encode()).decode()
                      for step in ("none", "amdgpu-prelegalizer-combiner")]
        cls.extra = [module({n: pair[side] for n, *pair in controls()}, layouts={"lost_size": 0, "allocated_size": 4})
                     for side in (0, 1)]
        cls.rows, cls.checked = {}, {}
        for label, texts in (("fold", cls.actual), ("controls", cls.extra)):
            for text in texts:
                verify(fx.LLC, TARGET, text.encode())
            rows, answers = run_texts(cls.root / label, texts)
            cls.rows.update(rows)
            cls.checked.update({a["name"]: a for a in answers})

    def test_llvm(self):
        self.assertIn(PIN, (Path(fx.LLC).resolve().parents[1] / "include/llvm/Support/VCSRevision.h").read_text())
        for text in self.actual:
            self.assertIn("ldsSize:         4", text)
            self.assertNotIn("legalized:       true", text)
        before, after = [bodies(text.encode()) for text in self.actual]
        for name, (ident, mask, _) in PARAMETERS.items():
            for side in (before, after):
                self.assertIn("%0:_(i32) = " + intrinsic_text(ident), side[name])
            self.assertIn(f"G_CONSTANT i32 {mask}\n", before[name])
            self.assertIn("%2:_(i32) = G_AND %0, %1", before[name])
            self.assertIn("$vgpr0 = COPY %2(i32)", before[name])
            self.assertNotIn("G_AND", after[name])
            self.assertIn("$vgpr0 = COPY %0(i32)", after[name])

    def test_strict_claims(self):
        wants = {**dict.fromkeys(PARAMETERS, "PROVED"), **{n: w for n, _, _, w in controls()}}
        self.assertEqual(self.rows.keys(), wants.keys())
        self.assertEqual(self.checked.keys(), wants.keys())
        for name, want in wants.items():
            with self.subTest(name=name):
                row, again = self.rows[name], self.checked[name]
                self.assertEqual(row["status"], want, row)
                self.assertEqual(again["claim"]["status"], want)
                self.assertEqual(again["status"], "ACCEPTED")
                if want == "UNSUPPORTED":
                    self.assertEqual((row["basis"], row["function"]), (None, None))
                    continue
                self.assertEqual((row["scope"], row["direction"]), ("Function", "new_refines_old"))
                self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
                self.assertEqual(again["function"], row["function"])
                if name.endswith("size") and want == "REFUTED":
                    # The size is a constant of the function and no input.
                    self.assertEqual(row["function"]["inputs"], {})
                if name == "lost_item":
                    value, = row["function"]["inputs"].values()
                    self.assertNotEqual(value & PARAMETERS["item"][2], value & 1023)

    def test_wave_boundary(self):
        """An operation that reads another lane has no model for one lane."""
        for name in ("first", "lane"):
            self.assertEqual((self.rows[name]["status"], self.rows[name]["function"]), ("UNSUPPORTED", None))
            self.assertTrue(self.rows[name]["reason"])

    def test_a_changed_context_has_no_proof(self):
        """The value of the intrinsic comes from the function and its target, so another context is another function."""
        ident = PARAMETERS["size"][0]
        text = module({"size": ["%r = " + intrinsic_text(ident)]}, layouts={"size": 4})
        for old, new in (("ldsSize:         4", "ldsSize:         0"), ("ldsSize:         4", "ldsSize:         8")):
            with self.subTest(new=new):
                changed = text.replace(old, new)
                self.assertNotEqual(changed, text)
                verify(fx.LLC, TARGET, changed.encode())
                rows, _ = run_texts(self.root / new.replace(" ", ""), [text, changed])
                self.assertNotEqual(rows["size"]["status"], "PROVED")
