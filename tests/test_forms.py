"""The limits of the bit field and bit count operations in the function path: pairs inside the range that LLVM defines, and outside it."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx


def pair(before, after, inputs=1):
    entry = [f"%{n}:_(i32) = COPY $vgpr{k}" for k, n in enumerate("xy"[:inputs])]
    return [fx.number([*entry, *(s.strip() for s in side.splitlines()), "$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"])
            for side in (before, after)]


FIELD = "%a:_(i32) = G_CONSTANT i32 {}\n%b:_(i32) = G_CONSTANT i32 {}\n%r:_(i32) = G_UBFX %x, %a, %b"
SHIFT = "%k:_(i32) = G_CONSTANT i32 {}\n%r:_(i32) = G_LSHR %x, %k"
COUNT = "%c:_(i{1}) = G_{0} %x\n%r:_(i32) = G_ZEXT %c"
# The boundary of the two ranges. The function path refuses the other side of it, because LLVM defines no value there.
CLAIMS = {
    "field_top": (*pair(FIELD.format(31, 1), SHIFT.format(31)), "PROVED"),
    "field_wrong": (*pair(FIELD.format(31, 1), SHIFT.format(30)), "REFUTED"),
    "count_wrong": (*pair(COUNT.format("CTPOP", 6), COUNT.format("CTLZ", 6)), "REFUTED"),
}
CHANGED = {
    "field_beyond": pair(FIELD.format(31, 2), SHIFT.format(31)),
    "field_after": pair(FIELD.format(32, 1), "%r:_(i32) = G_CONSTANT i32 0"),
    "field_empty": pair(FIELD.format(0, 0), "%r:_(i32) = G_CONSTANT i32 0"),
    "field_empty_wrong": pair(FIELD.format(0, 0), "%r:_(i32) = G_CONSTANT i32 1"),
    "count_narrow": pair(COUNT.format("CTLZ", 5), "%n:_(i32) = G_CTLZ %x\n%k:_(i32) = G_CONSTANT i32 31\n%r:_(i32) = G_AND %n, %k"),
    "count_narrow_wrong": pair(COUNT.format("CTPOP", 5), "%r:_(i32) = G_CTPOP %x"),
}


def beside(op, ty, fields=()):
    """The instruction is equal on both sides, and a mask of another register changes."""
    names = [f"%k{i}" for i in range(len(fields))]
    lines = [*(f"{n}:_(i32) = G_CONSTANT i32 {v}" for n, v in zip(names, fields)), f"%r:_({ty}) = {op} {', '.join(['%x', *names])}"]
    lines += [] if ty == "i32" else ["%w:_(i32) = G_ZEXT %r"]
    masks = ["%a:_(i32) = G_CONSTANT i32 255", "%m:_(i32) = G_AND %y, %a", "%b:_(i32) = G_CONSTANT i32 15", "%n:_(i32) = G_AND %m, %b"]
    single = ["%b:_(i32) = G_CONSTANT i32 15", "%n:_(i32) = G_AND %y, %b"]
    return [fx.number(["%x:_(i32) = COPY $vgpr0", "%y:_(i32) = COPY $vgpr40", *mask, *lines,
                       f"$vgpr48 = COPY {'%r' if ty == 'i32' else '%w'}(i32)", "$vgpr41 = COPY %n(i32)"]) for mask in (masks, single)]


KEPT = {f"{op}_{name}": beside(op, "i32", fields) for op in ("G_UBFX", "G_SBFX") for name, fields in (("beyond", (31, 2)), ("empty", (0, 0)))}
KEPT |= {op + "_narrow": beside(op, ty) for op, ty in (("G_CTPOP", "i5"), ("G_CTLZ", "i5"), ("G_CTTZ", "i5"), ("G_CTLS", "i4"),
                                                      ("G_CTLZ_ZERO_POISON", "i4"), ("G_CTTZ_ZERO_POISON", "i4"))}


class Production(unittest.TestCase):
    def diff(self, out, pairs):
        out.mkdir()
        for k, side in enumerate(("before", "after")):
            (out / f"{side}.mir").write_text(fx.module({n: p[k] for n, p in pairs.items()}, legalized=False))
        done = subprocess.run([fx.ROOT / ".lake/build/bin/gmir", "diff", out / "before.mir", out / "after.mir", "--forward", "--output",
                               out / "out"], capture_output=True, text=True)
        self.assertTrue((out / "out/report.json").is_file(), done.stderr[-2000:])
        rows = native_report.functions(out / "out")
        self.assertEqual(rows.keys(), pairs.keys())
        return rows

    def replay(self, out):
        done = subprocess.run([fx.ROOT / ".lake/build/bin/gmir", "replay", "--evidence", out, "--strict"], capture_output=True, text=True)
        self.assertEqual(json.loads(done.stdout)["status"], "ACCEPTED", done.stdout[-2000:] + done.stderr[-2000:])

    @fx.real_library_check
    def test_the_range_that_llvm_defines(self):
        with tempfile.TemporaryDirectory() as tmp:
            rows = self.diff(Path(tmp) / "claims", CLAIMS)
            self.assertEqual({n: r["status"] for n, r in rows.items()}, {n: p[2] for n, p in CLAIMS.items()})
            self.assertEqual(rows["count_wrong"]["basis"], "function-refutation")
            self.replay(Path(tmp) / "claims/out")

    @fx.real_library_check
    def test_an_equal_instruction_outside_the_range(self):
        self.assertEqual(len(KEPT), 10)
        with tempfile.TemporaryDirectory() as tmp:
            for name, row in self.diff(Path(tmp) / "kept", KEPT).items():
                with self.subTest(name):
                    # Only the region of the other instruction has a certificate. That is no claim about the function.
                    self.assertEqual((row["status"], row["basis"], row["function"]["reason"]),
                                     ("REGIONS_PROVED", "regions", "composition: unmodeled-opcode"), row)

    @fx.real_library_check
    def test_a_changed_instruction_outside_the_range(self):
        """The local decoder refuses the changed region, so there is no local claim too. """
        with tempfile.TemporaryDirectory() as tmp:
            rows = self.diff(Path(tmp) / "changed", CHANGED)
            self.replay(Path(tmp) / "changed/out")
            for name, row in rows.items():
                with self.subTest(name):
                    self.assertIn(row["status"], ("UNKNOWN", "UNSUPPORTED"), row)
                    self.assertNotEqual((row["function"] or {}).get("status"), "REGIONS_PROVED", row)
                    self.assertEqual([r["reason"] for r in row["regions"]],
                                     ["bitfield range" if name.startswith("field") else "count result too narrow"], row)


if __name__ == "__main__":
    unittest.main()
