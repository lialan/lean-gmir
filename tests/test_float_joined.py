"""Named Dcore regressions for vector compares, shared undef uses and denormal modes."""

from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import fastmath_model
import float_matrix_cases as matrix
import float_memory_cases as memory
import float_pairs
import float_model
import float_text_model
from float_arith_cases import ONE, folded
from float_wide_cases import TWO
from float_verdicts import Forged, run_legal, unanswered
from region_float import FPProgram, square_bound
from region_replay import project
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


def self_compare(predicate, extend="G_OR"):
    """An IMPLICIT_DEF read twice by one comparison. In a mode both operands read the same site."""
    code = ["%0:vgpr_32(f32) = IMPLICIT_DEF", f"%1:_(i1) = G_FCMP floatpred({predicate}), %0(f32), %0",
            "%2:_(i32) = G_ZEXT %1(i1)"]
    if extend:
        code += ["%3:_(i32) = G_CONSTANT i32 0", f"%4:_(i32) = {extend} %2, %3"]
    return [*code, "$vgpr0 = COPY " + ("%4" if extend else "%2") + "(i32)"]


PRESERVE = "preservesign"
SHARED = {
    "one_read": (self_compare("oeq", "G_XOR"), self_compare("oeq"), True, PRESERVE),
    "one_read_wrong": (["%0:_(i32) = G_CONSTANT i32 0", "$vgpr0 = COPY %0(i32)"], self_compare("oeq", None), False, PRESERVE),
}


def repeated(vector, back):
    """One choice per register at the vector add, or across the two steps of FMAD."""
    ty = "<2 x f16>" if vector else "f32"
    op = "G_FADD %0, %0" if vector else "G_FMAD %0, %0, %0"
    result = "%1"
    code = [f"%0:vgpr_32({ty}) = IMPLICIT_DEF", f"%1:_({ty}) = {op}"]
    if vector:
        code.append(f"%4:_({ty}) = G_FREEZE %1")
        result = "%4"
    if back:
        code += [f"%2:_({ty}) = G_FNEG {result}", f"%3:_({ty}) = G_FNEG %2"]
        result = "%3"
    return [*code, f"$vgpr0 = COPY {result}({ty})"]


EXPANDED = {name + "_same": (repeated(vector, True), repeated(vector, False), True, PRESERVE)
            for name, vector in (("lanes", True), ("fmad", False))}
EXPANDED["lanes_wrong"] = (["%0:_(f16) = G_FCONSTANT half 0.000000e+00",
                             "%1:_(<2 x f16>) = G_BUILD_VECTOR %0(f16), %0(f16)", "$vgpr0 = COPY %1(<2 x f16>)"],
                            repeated(True, False), False, PRESERVE)
EXPANDED["fmad_shared_wrong"] = folded("", 0), repeated(False, False), False, PRESERVE
SHARED_FMAD = repeated(False, False), folded("", 0xbf800000), False
NORMAL = ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = G_FADD %0, %0", "$vgpr0 = COPY %1(f32)"]
FLAGGED = [line.replace("G_FADD", "nnan G_FADD") for line in NORMAL]
FLAGS = {"drop_nnan": (FLAGGED, NORMAL, True, PRESERVE), "assume_nnan": (NORMAL, FLAGGED, False, PRESERVE)}
FINITE = [line.replace("G_FADD", "ninf G_FADD") for line in NORMAL]
INFINITIES = {"drop_ninf": (FINITE, NORMAL, True, PRESERVE), "assume_ninf": (NORMAL, FINITE, False, PRESERVE)}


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


# A normal exact calculation and a wrong constant for each arithmetic family.
NUMBERS = {"G_FADD": (ONE, ONE), "G_FSUB": (0x40400000, ONE), "G_FMUL": (TWO, ONE), "G_FDIV": (TWO, ONE),
           "G_FSQRT": (0x40800000,), "G_FMA": (ONE, ONE, ONE), "G_FMAD": (ONE, ONE, ONE)}
ARITHMETIC = {op[2:].lower() + suffix: (folded(op, *args), folded("", result), want, PRESERVE)
              for op, args in NUMBERS.items() for suffix, result, want in (("_two", TWO, True), ("_wrong", ONE, False))}
# With IEEE inputs and a permitted output flush the product may be kept or flushed.
# Flushing it before adding -2^-127 permits a negative subnormal result. The final flush is independent.
PRODUCT = folded("G_FMAD", 0x00800000, 0x3F000000, 0x80400000)
ARITHMETIC["separate_roundings"] = PRODUCT, folded("", 0x80400000), True, "preservesign|ieee"
ARITHMETIC["wrong_rounding"] = PRODUCT, folded("", 0x00400000), False, "preservesign|ieee"


@real_library_check
class Joined(unittest.TestCase):
    def checked(self, cases, group="other"):
        with tempfile.TemporaryDirectory() as tmp:
            rows, replay = run_legal(Path(tmp) / "pairs", float_pairs.snapshots(cases), group)
        self.assertEqual(rows.keys(), cases.keys())
        again = {x["evidence"].split("/")[-1].split("-", 1)[1]: x["claim"]["status"] for x in replay}
        self.assertEqual(again.keys(), cases.keys())
        for n, case in cases.items():
            with self.subTest(n):
                want = "PROVED" if case[2] else "REFUTED"
                self.assertEqual((rows[n]["status"], (rows[n]["function"] or {}).get("status"), again[n]), (want,) * 3,
                                 (n, rows[n].get("reason")))

    def test_i32(self):
        # Equal signed zeros separate ordered less-than from less-than-or-equal.
        for name, (old, new, want) in WIDE.items():
            _, ty, n = name.split("_") if name != "i32_order" else ("i32", "f32", "2")
            n = int(n)
            inputs = matrix.packed(ty, n, [0] * n) | matrix.packed(ty, n, [1 << (int(ty[1:]) - 1)] * n, 4)
            self.assertEqual(float_text_model.refines(old, new, inputs), want, name)
        self.checked(WIDE)

    def test_shared(self):
        text = float_pairs.snapshots(SHARED)[1]
        for name in SHARED:
            program = FPProgram(project(text, name, "new")[2].doc)
            body, _ = program.blocks[0]
            self.assertEqual([i[0] for i in body if i[0] in ("pick", "wideIn")], ["pick", "wideIn"])
        self.checked(SHARED)

    def test_repeated_fmad_source(self):
        """The rounded square plus its shared operand cannot return minus one
        for any source choice in either environment, independently per lane.
        """
        old = ["%0:vreg_64(<2 x f32>) = IMPLICIT_DEF", "%1:_(<2 x f32>) = G_FMAD %0, %0, %0",
               "$vgpr0_vgpr1 = COPY %1(<2 x f32>)"]
        new = ["%0:_(f32) = G_FCONSTANT float f0xBF800000",
               "%1:_(<2 x f32>) = G_BUILD_VECTOR %0(f32), %0", "$vgpr0_vgpr1 = COPY %1(<2 x f32>)"]
        cases = {name + suffix: (a, b, False, *mode)
                 for name, a, b in (("scalar", *SHARED_FMAD[:2]), ("vector", old, new))
                 for suffix, mode in (("", ()), ("_flush", (PRESERVE,)))}
        self.checked(cases, "shared_fmad")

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
        for name in cases:
            programs = [FPProgram(project(t, name, side)[2].doc) for t, side in zip(texts, ("old", "new"))]
            self.assertIsNone(square_bound(*programs))
        with tempfile.TemporaryDirectory() as tmp:
            rows, replay = run_legal(Path(tmp) / "independent", texts)
        self.assertEqual(rows.keys(), cases.keys())
        self.assertEqual(len(replay), len(cases))
        for m in replay:
            name = Path(m["evidence"]).name.split("-", 1)[1]
            self.assertEqual(rows[name]["status"], m["claim"]["status"])
            self.assertIn(rows[name]["status"], ("PROVED", "UNSUPPORTED", "UNKNOWN"))

    def test_rejected_square_bound(self):
        """An unconfirmed bound leaves the general solver available."""
        from argparse import Namespace
        import gisel
        import region_program
        import region_replay
        import symbolic_float
        from float_verdicts import illegal
        from test_symbolic import pair

        texts = float_pairs.snapshots({"f": SHARED_FMAD})
        for text in texts:
            self.assertIsNone(illegal(text))
        graphs, rules = pair(texts)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            args = Namespace(before=root / "before.mir", after=root / "after.mir", output=root / "out",
                             forward=True, diff_only=False, command="diff", no_cache=True)
            args.before.write_text(texts[0])
            args.after.write_text(texts[1])
            with (patch.object(region_program, "check_refutation", side_effect=region_program.Rejected("injected")) as check,
                  patch.object(symbolic_float, "solve", wraps=symbolic_float.solve) as solve):
                result = symbolic_float.refute(graphs, rules, budget=50000)
                check.assert_called_once()
                solve.assert_called_once()
                self.assertNotEqual(result["status"], "candidate")
                check.reset_mock()
                solve.reset_mock()
                # Production checks proposals separately in Case.refute.
                gisel.diff(args)
                check.assert_called_once()
                solve.assert_called_once()
            manifest, = region_replay.strict(args.output)["manifests"]
            self.assertEqual(manifest["claim"]["status"], "UNSUPPORTED")

    def test_expanded(self):
        for name, case in EXPANDED.items():
            text = float_pairs.snapshots({name: case})[1]
            body, _ = FPProgram(project(text, name, "new")[2].doc).blocks[0]
            picks = [i for i in body if i[0] == "pick"]
            self.assertEqual(len(picks), 2 if name.startswith("lanes") else 1)
            first, second = [i for i in body if i[0] == "wideIn"]
            self.assertEqual(first[-3], first[-2])
            if name.startswith("lanes"):
                self.assertEqual(second[-3], second[-2])
                self.assertNotEqual(first[-3], second[-3])
            else:
                self.assertEqual(first[-3], second[-2])
        self.checked(EXPANDED)

    def test_flags(self):
        for old, new, want, _ in FLAGS.values():
            self.assertEqual(float_text_model.refines(old, new, {"$vgpr0": 0x7FC00001}), want)
        self.checked(FLAGS)

    def test_infinite_result(self):
        # Two finite addends overflow. Only the result violates ninf.
        for old, new, want, mode in INFINITIES.values():
            for reading in (False, True):
                target = float_model.target_for(mode, obeyed=reading)
                results = [fastmath_model.Function(side).outcomes({"$vgpr0": 0x7F7FFFFF}, target) for side in (old, new)]
                self.assertEqual(float_model.permits(*results), want)
        self.checked(INFINITIES)

    def test_rewrite_and_access(self):
        def quotient(flag=""):
            return [s.replace("G_FADD", flag + "G_FDIV") for s in NORMAL]
        reciprocal = quotient("arcp ")
        root = [s.replace("G_FADD %0, %0", "G_FSQRT %0") for s in NORMAL]
        approximate = [s.replace("G_FSQRT", "afn G_FSQRT") for s in root]
        cases = {"forward": (stored_sum(reciprocal, reload=True), stored_sum(reciprocal), True),
                 "introduced": (stored_sum(quotient()), stored_sum(reciprocal), False)}
        graph = project(float_pairs.snapshots(cases)[0], "forward", "old")[2].doc
        keys = {i["opKey"].split(":")[0] for i in graph["instrs"]}
        self.assertLessEqual({"FP_PICK", "FP_HOLE", "FP_REWRITE"}, keys)
        self.checked(cases)
        with tempfile.TemporaryDirectory() as tmp:
            text = float_pairs.snapshots({"open_root": (stored_sum(root), stored_sum(approximate), None)})
            rows, (again,) = run_legal(Path(tmp) / "access", text)
        unanswered(self, rows["open_root"], again)
        self.assertEqual(rows["open_root"]["status"], "UNKNOWN")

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
        self.assertEqual({float_model.allows(old, new, {}, float_model.target_for(mode, obeyed=b))
                          for b in (True, False)}, {True, False})
        with tempfile.TemporaryDirectory() as tmp:
            rows, (again,) = run_legal(Path(tmp) / "input", float_pairs.snapshots({"reading": (old, new, None, mode)}))
        unanswered(self, rows["reading"], again)

    def test_flags_and_memory(self):
        # At x = 1 the returned sum is 2, even when the target stores 1 instead.
        inputs = {"$vgpr0": ONE, "$vgpr4_vgpr5": 0x2000}
        cells = dict.fromkeys(range(0x2000, 0x2004), 0)
        for old, new, want, _ in JOINT.values():
            self.assertEqual(float_text_model.refines(old, new, inputs, cells, dict.fromkeys(cells, 2)), want)
        self.checked(JOINT)

    def test_other_format_is_gradual(self):
        # The float override changes only f32. The f64 contract still allows fusion.
        import fastmath_cases
        _, old, new, _ = fastmath_cases.CASES["fuse_f64"]
        self.checked({"wide_contract": (old, new, True, "float: preservesign")})

    def test_rewrites_in_a_flush_mode(self):
        cases = {name: ([s.replace(op, f"{flags} {op}") for s in code], code, None, PRESERVE)
                 for name, (flags, op, code) in REWRITES.items()}
        with tempfile.TemporaryDirectory() as tmp:
            rows, replay = run_legal(Path(tmp) / "pairs", float_pairs.snapshots(cases))
        again = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in replay}
        self.assertEqual(rows.keys(), cases.keys())
        self.assertEqual(again.keys(), cases.keys())
        for name, (_, op, _) in REWRITES.items():
            with self.subTest(name):
                unanswered(self, rows[name], again[name])
                self.assertEqual(rows[name]["status"], "UNSUPPORTED")
                self.assertIn(f"fp-environment: rewrite flag on {op}", rows[name]["reason"])

    def test_arithmetic(self):
        for n, (old, new, want, attribute) in ARITHMETIC.items():
            for reading in (False, True):
                target = float_model.target_for(attribute, obeyed=reading)
                self.assertEqual(float_model.allows(old, new, {}, target), want, (n, target))
        self.checked(ARITHMETIC)

    def test_open_lowering(self):
        cases = {"env_two": (*memory.TWO_STEPS, None, "float: preservesign")}
        with tempfile.TemporaryDirectory() as tmp:
            rows, replay = run_legal(Path(tmp) / "pairs", float_pairs.snapshots(cases))
        again, = replay
        unanswered(self, rows["env_two"], again)
        self.assertEqual(rows["env_two"]["status"], "UNKNOWN")
        self.assertNotIn("internal", str(rows["env_two"].get("reason")))


@real_library_check
class Forgery(Forged, unittest.TestCase):
    cases = {"shared_fmad": SHARED_FMAD}
    texts = staticmethod(float_pairs.snapshots)

    def test_shared_fmad(self):
        def missing_execution(doc):
            doc["ends"]["new"]["coins"] = []

        def wrong_end(doc):
            doc["ends"]["new"]["kind"] = "undefined"

        self.forged("shared_fmad", "refutation.json", missing_execution, wrong_end, lean=(wrong_end,))
