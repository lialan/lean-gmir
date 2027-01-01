"""Named Dcore regressions for vector compares, shared undef uses and denormal modes."""

from pathlib import Path
import tempfile
import unittest

import float_matrix_cases as matrix
import float_memory_cases as memory
import float_pairs
import native_report
from float_arith_cases import ONE, folded
from float_joined_cases import (ARITHMETIC, EXPANDED, FLAGGED, FLAGS, INFINITIES, NORMAL, PRESERVE, SHARED,
                                SHARED_FMAD, repeated)
from float_wide_cases import TWO
from float_verdicts import evident, run_legal, unanswered
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


def compare(ty, n, result, predicate="olt"):
    """AMDGPU has zero-or-one results. The i32 form agrees with zext of i1."""
    b = matrix.Body()
    x, y = b.read(ty, n), b.read(ty, n, 4)
    mask = b.add(f"<{n} x {result}>", f"G_FCMP floatpred({predicate}), {x}(<{n} x {ty}>), {y}")
    if result == "i1":
        mask = b.add(f"<{n} x i32>", f"G_ZEXT {mask}(<{n} x i1>)")
    return [*b.lines, f"{matrix.registers(8, n)} = COPY {mask}(<{n} x i32>)"]


WIDE = {f"i32_{ty}_{n}": (compare(ty, n, "i32"), compare(ty, n, "i1"), True)
        for ty in matrix.FORMATS for n in matrix.LANES}
WIDE["i32_order"] = compare("f32", 2, "i32"), compare("f32", 2, "i1", "ole"), False


def stored_sum(code, stored="%1", reload=False):
    """Store the computed sum and return it through memory or directly."""
    read = [memory.load("%2", "f32", "f32", "%91"), "$vgpr0 = COPY %2(f32)"] if reload else code[-1:]
    return [memory.Q, *code[:-1], memory.store(stored, "f32", "f32"), *read]


JOINT = {
    "nnan_forward": (stored_sum(FLAGGED, reload=True), stored_sum(FLAGGED), True, PRESERVE),
    "nnan_wrong_store": (stored_sum(FLAGGED), stored_sum(FLAGGED, "%0"), False, PRESERVE),
}

# The ordinary arithmetic has a mode, but no rewrite permission in that mode has been established.
REWRITES = {
    "fmad_contract": ("contract", "G_FMAD", folded("G_FMAD", ONE, ONE, ONE)),
    "fma_afn": ("afn", "G_FMA", folded("G_FMA", ONE, ONE, ONE)),
    "div_arcp": ("arcp", "G_FDIV", folded("G_FDIV", TWO, ONE)),
    "sum_reassoc": ("nnan reassoc", "G_FADD", stored_sum(NORMAL)),
    "vector_contract": ("contract", "G_FMUL", matrix.constant("G_FMUL", "f16", 2, matrix.ONE, matrix.TWO)),
}


# Known limits (docs/supported.md): the verdict that the pair must have, and the answer without it.
LIMITS = {"forward": native_report.Limit("PROVED", "UNKNOWN",
                                         "no proof, and no counterexample because a flag of G_FDIV permits forms that have no model")}


@real_library_check
class Joined(unittest.TestCase):
    def checked(self, cases):
        with tempfile.TemporaryDirectory() as tmp:
            rows, replay = run_legal(Path(tmp) / "pairs", float_pairs.snapshots(cases))
        self.assertEqual(rows.keys(), cases.keys())
        manifests = {x["name"]: x for x in replay}
        again = {n: x["claim"]["status"] for n, x in manifests.items()}
        self.assertEqual(again.keys(), cases.keys())
        for n, case in cases.items():
            with self.subTest(n):
                want = case[2] if isinstance(case[2], str) else "PROVED" if case[2] else "REFUTED"
                if n in LIMITS:
                    self.assertEqual(LIMITS[n].wanted, want)
                    native_report.at_limit(self, rows[n], LIMITS[n], manifests[n])
                    continue
                self.assertEqual((rows[n]["status"], (rows[n]["function"] or {}).get("status"), again[n]), (want,) * 3,
                                 (n, rows[n].get("reason")))

    def refused(self, cases):
        """LLVM can give each use of a register without a value another value, and the model has one value for all uses."""
        with tempfile.TemporaryDirectory() as tmp:
            rows, replay = run_legal(Path(tmp) / "pairs", float_pairs.snapshots(cases))
        self.assertEqual((rows.keys(), {m["name"] for m in replay}), (cases.keys(), set(cases)))
        for m in replay:
            row = rows[m["name"]]
            with self.subTest(m["name"]):
                self.assertEqual((row["status"], m["claim"]["status"], row["function"]), ("UNSUPPORTED", "UNSUPPORTED", None), row)
                self.assertIn("depends on a register without a value, and it has more than one use", row["reason"])

    def test_i32(self):
        # Equal signed zeros separate ordered less-than from less-than-or-equal.
        self.checked(WIDE)

    def test_shared(self):
        self.refused(SHARED)

    def test_repeated_fmad_source(self):
        """The rounded square plus the same value cannot be minus one. With another value for each use it can."""
        self.refused({"scalar" + suffix: (*SHARED_FMAD[:2], False, *mode) for suffix, mode in (("", ()), ("_flush", (PRESERVE,)))})

    def test_independent_fmad_choices(self):
        # Separate reads can choose zero for the square and minus one for the addend.
        pick = "%0:vgpr_32(f32) = IMPLICIT_DEF"
        end = "$vgpr0 = COPY %2(f32)"
        split = [pick, "%1:_(f32) = G_FMUL %0, %0", "%2:_(f32) = G_FADD %1, %0", end]
        distinct = [pick, "%1:vgpr_32(f32) = IMPLICIT_DEF", "%2:_(f32) = G_FMAD %0, %0, %1", end]
        cases = {"split": (split, folded("", 0xbf800000), True),
                 "distinct": (distinct, folded("", 0xbf800000), True, PRESERVE),
                 "reachable": (repeated(False, False), folded("", 0xbe800000), True)}
        texts = float_pairs.snapshots(cases)
        with tempfile.TemporaryDirectory() as tmp:
            rows, replay = run_legal(Path(tmp) / "independent", texts)
        self.assertEqual(rows.keys(), cases.keys())
        self.assertEqual(len(replay), len(cases))
        for m in replay:
            name = m["name"]
            self.assertEqual(rows[name]["status"], m["claim"]["status"])
            self.assertIn(rows[name]["status"], ("PROVED", *native_report.OPEN))

    def test_expanded(self):
        self.refused(EXPANDED)

    def test_flags(self):
        self.checked(FLAGS)

    def test_infinite_result(self):
        # Two finite addends overflow. Only the result violates ninf.
        self.checked(INFINITIES)

    def test_rewrite_and_access(self):
        def quotient(flag=""):
            return [s.replace("G_FADD", flag + "G_FDIV") for s in NORMAL]
        reciprocal = quotient("arcp ")
        root = [s.replace("G_FADD %0, %0", "G_FSQRT %0") for s in NORMAL]
        approximate = [s.replace("G_FSQRT", "afn G_FSQRT") for s in root]
        cases = {"forward": (stored_sum(reciprocal, reload=True), stored_sum(reciprocal), True),
                 "introduced": (stored_sum(quotient()), stored_sum(reciprocal), False)}
        self.checked(cases)
        with tempfile.TemporaryDirectory() as tmp:
            text = float_pairs.snapshots({"open_root": (stored_sum(root), stored_sum(approximate), None)})
            rows, (again,) = run_legal(Path(tmp) / "access", text)
        unanswered(self, rows["open_root"], again)
        # An operation without a bit-exact meaning has no model together with a memory access (21d418bb).
        self.assertEqual((rows["open_root"]["status"], rows["open_root"]["reason"]),
                         ("UNSUPPORTED", "G_FSQRT with the flag afn together with a memory access or a call: G_STORE"))

    def test_two_stores(self):
        # Opposite signs of the preferred quiet NaN can be stored only by two choices.
        def stores(split):
            return [memory.P, memory.Q, "%0:_(f32) = COPY $vgpr0", "%1:_(f64) = G_FPEXT %0(f32)",
                    memory.store("%1", "f64", "f64", "%90"), *(["%2:_(f64) = G_FPEXT %0(f32)"] if split else []),
                    memory.store("%2" if split else "%1", "f64", "f64")]
        self.checked({"split_stores": (stores(False), stores(True), False)})

    def test_input_reading(self):
        # Gradual inputs add to 2 * 2^-149. Flushed inputs add to zero.
        old, new = folded("G_FADD", 1, 1), folded("", 2)
        mode = "ieee|preservesign"
        with tempfile.TemporaryDirectory() as tmp:
            rows, (again,) = run_legal(Path(tmp) / "input", float_pairs.snapshots({"reading": (old, new, None, mode)}))
        unanswered(self, rows["reading"], again)

    def test_flags_and_memory(self):
        # At x = 1 the returned sum is 2, even when the target stores 1 instead.
        self.checked(JOINT)

    def test_other_format_is_gradual(self):
        # The float override changes only f32. The f64 contract still allows fusion, and the proof uses it (ffd02951).
        import fastmath_cases
        _, old, new, _ = fastmath_cases.CASES["fuse_f64"]
        self.checked({"wide_contract": (old, new, "LICENSED", "float: preservesign")})

    def test_rewrites_in_a_flush_mode(self):
        """The new side is the old one without the flags. ffd02951: this needs no rewrite, so the verdict is PROVED. G_FMAD with a rewrite
        flag and `reassoc` in this mode stay without a model."""
        cases = {name: ([s.replace(op, f"{flags} {op}") for s in code], code, None, PRESERVE)
                 for name, (flags, op, code) in REWRITES.items()}
        with tempfile.TemporaryDirectory() as tmp:
            rows, replay = run_legal(Path(tmp) / "pairs", float_pairs.snapshots(cases))
        again = {x["name"]: x for x in replay}
        self.assertEqual(rows.keys(), cases.keys())
        self.assertEqual(again.keys(), cases.keys())
        for name in REWRITES:
            with self.subTest(name):
                if name in ("fma_afn", "div_arcp", "vector_contract"):
                    evident(self, rows[name], again[name], "PROVED")
                    continue
                unanswered(self, rows[name], again[name])
                self.assertEqual(rows[name]["status"], "UNSUPPORTED")
                self.assertTrue(rows[name]["reason"])

    def test_arithmetic(self):
        self.checked(ARITHMETIC)

    def test_open_lowering(self):
        cases = {"env_two": (*memory.TWO_STEPS, None, "float: preservesign")}
        with tempfile.TemporaryDirectory() as tmp:
            rows, replay = run_legal(Path(tmp) / "pairs", float_pairs.snapshots(cases))
        again, = replay
        unanswered(self, rows["env_two"], again)
        # A known limit (docs/supported.md, "Floating-point functions with blocks, loads or stores"). Wanted: a model, so at least UNKNOWN.
        self.assertEqual((rows["env_two"]["status"], rows["env_two"]["reason"]),
                         ("UNSUPPORTED", "unsupported G_FPEXTLOAD: no model of this memory access"))
