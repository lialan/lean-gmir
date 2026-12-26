"""The minimum and maximum operations in a denormal mode (the open point `flush-minmax` of docs/phase29/forms.json), and G_FMAD with a
register that has no value (Phase 2.9, B3).

`Semantics`, `Import` and `Search` use Python only. `Lean` compares the Python results with the Lean definitions. `Snapshots` runs the
MachineVerifier of llc on both sides of each pair. `Production` runs `gmir diff` and strict replay on each pair of
float_minmax_cases.py. `Forgery` changes evidence and expects a rejection.
"""
import json
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import float_minmax_cases
import float_model
import float_wide
import float_wide_cases
import region_float
import region_float_search as search
import region_program
import region_replay
from float_format import FORMATS
from float_minmax_cases import LIMIT, LIMITS, texts
from float_verdicts import PROVED, REFUTED, Forged, Verdicts, evident, run_lean, run_legal
from float_wide_cases import EXTREMA
from mode_cases import moded
from region_core.exec import POISON
import test_region_fused

CASES = float_minmax_cases.build()
KINDS = {"ieee": ".ieee", "preservesign": ".preserveSign", "positivezero": ".positiveZero"}


def graph(body, attribute=None):
    """The graph of the production path."""
    return region_replay.project(moded({"f": (body, attribute)}), "f", "old")[2].doc


def unknowns(doc):
    return {u for i in doc["instrs"] for u in (i["effects"] or {}).get("unknowns", ())}


def docs_of(name):
    _, old, new, _, attribute = CASES[name]
    return dict(old=graph(old, attribute), new=graph(new, attribute))


def sites(f, op):
    """Use the opposite normal operand so that the extremum returns the small operand."""
    other = float_wide_cases.one(f.name) | (0 if op.startswith("min") else f.signbit)
    tiny, negative = (1, other, other), (f.signbit | 1, other, other)
    given, made = ("preservesign", "ieee"), ("ieee", "preservesign")
    # Operands, modes, honors mode, choice, result, fixed, exact.
    return {
        "input_ignored": (tiny, given, False, 0, 1, None, None),
        "input_flushed": (tiny, given, True, 0, 0, None, None),
        "negative_zero": (negative, given, True, 0, f.signbit, None, None),
        "sign_lost": (negative, ("positivezero", "ieee"), True, 0, 0, None, None),
        "output_kept": (tiny, made, True, 0, 1, 1, None),
        "output_flushed": (tiny, made, True, 2 << f.coins, 0, None, None),
        "equal_normals": ((other,) * 3, made, True, 0, other, other, other),
    }


class Semantics(unittest.TestCase):
    def test_each_result_in_each_reading(self):
        for f in FORMATS.values():
            for name, op in float_wide.EXTREMA.items():
                for purpose, (xs, modes, obeyed, n, value, fixed, exact) in sites(f, op).items():
                    with self.subTest(format=f.name, op=name, case=purpose):
                        target = float_model.Target(base=modes[::-1], single=modes[::-1], obeyed=obeyed)
                        self.assertIn(value, float_model.wide(name, f.name, xs[:2], target))
                        self.assertEqual(float_wide.run(op, f, xs, n, modes, obeyed=obeyed), value)
                        self.assertEqual(float_wide.permitted(op, f, xs, n, modes), fixed)
                        self.assertEqual(float_wide.exact(op, f, xs, modes), exact)

    def test_the_expected_verdicts(self):
        entry = {"$vgpr0": 0x3f800000, "$vgpr1": 0xbf800000, "$vgpr2": 0}
        for name, (_, old, new, want, attribute) in CASES.items():
            with self.subTest(name):
                if name.startswith("fmad_lack"):
                    # The fused instruction uses one for both reads. Only the split side
                    # of lack_split reads zero for the factor and one for the addend.
                    def result(lines):
                        factor = 0 if name == "fmad_lack_split" else 0x3f800000
                        picks = {("%3", "%0"): factor, ("%4", "%0"): 0x3f800000}
                        return float_model.outcomes(lines, entry, float_model.Target(), undef=picks)
                    self.assertEqual(float_model.permits(result(old), result(new)), LIMITS.get(name, want) == PROVED)
                elif want in (PROVED, REFUTED, None):
                    direct = float_model.allows(old, new, entry, float_model.target_for(attribute))
                    flushed = float_model.allows(old, new, entry, float_model.target_for(attribute, obeyed=True))
                    if want is None:
                        self.assertNotEqual(direct, flushed)
                    else:
                        self.assertEqual((direct, flushed), (want == PROVED,) * 2)

    def test_the_cases_are_complete(self):
        """Each of the eight operations has a proof, a refutation and an open pair in a mode."""
        for op in EXTREMA:
            wants = {c[3] for n, c in CASES.items() if n.startswith(float_wide_cases.short(op) + "_mode_") and c[4]}
            self.assertLessEqual({PROVED, REFUTED, None}, wants, op)
        self.assertEqual({n for n, c in CASES.items() if c[3] == LIMIT}, set(LIMITS))


class Import(unittest.TestCase):
    def test_the_mode_is_a_part_of_the_program(self):
        body, seen = CASES["fminimum_mode_same"][2], set()
        for attribute, want in ((None, ""), ("preservesign", ":preservesign:preservesign"), ("ieee|positivezero", ":positivezero:ieee"),
                                ("preservesign|ieee", ":ieee:preservesign"), ("preservesign, float: ieee", ""),
                                ("float: positivezero", ":positivezero:positivezero")):
            doc = graph(body, attribute)
            self.assertIn("G_FMINIMUM:f32" + want, [i["opKey"] for i in doc["instrs"]])
            seen.add(json.dumps(region_program.programs({"old": doc, "new": doc})["old"].echo()))
        self.assertEqual(len(seen), 5)

    def test_a_form_without_a_meaning_names_the_gap(self):
        names = [n for n, c in CASES.items() if (c[3] or "").startswith("fp-")]
        self.assertEqual(len(names), 10)
        for name in names:
            with self.subTest(name):
                self.assertTrue(any(u.startswith(CASES[name][3]) for u in unknowns(graph(CASES[name][1], CASES[name][4]))))

    def test_a_key_with_a_wrong_mode_is_refused(self):
        doc = graph(CASES["fminimum_mode_same"][2], "preservesign")
        ins = next(i for i in doc["instrs"] if i["opKey"].startswith("G_FMINIMUM"))
        self.assertEqual(region_float.conversion(ins), (("wideIn", "preservesign", "preservesign", "minimum", "f32", 32), 32))
        for modes in ("ieee:ieee", "ieee", "dynamic:ieee", "ieee:preservesign:ieee"):
            with self.subTest(modes), self.assertRaises(region_program.Unsupported):
                region_float.conversion(dict(ins, opKey="G_FMINIMUM:f32:" + modes))
        with self.assertRaises(region_program.Unsupported):
            region_float.conversion(dict(ins, opKey="G_FMA:f32:ieee:dynamic"))
        # `FPWide.direct`: a program has the operation of bf16 in the default modes only.
        doc = graph(float_wide_cases.build()["fmaximum_zeros_bf16"][1])
        ins = next(i for i in doc["instrs"] if i["opKey"].startswith("G_FMAXIMUM"))
        self.assertEqual(region_float.conversion(ins)[0][0], "wide")
        with self.assertRaises(region_program.Unsupported):
            region_float.conversion(dict(ins, opKey=ins["opKey"] + ":ieee:preservesign"))

    def test_the_two_steps_share_a_value(self):
        """docs/phase26/choices.md: all operands of one instruction with one register of IMPLICIT_DEF share the choice. G_FMAD is one
        instruction, and G_FMUL and G_FADD are two."""
        for name, side, want in (("fmad_lack_split", "old", 1), ("fmad_lack_split", "new", 2), ("fmad_lack_factors", "old", 1),
                                 ("fmad_lack_addend", "old", 1)):
            with self.subTest(name, side=side):
                (insts, _), = region_program.programs(docs_of(name))[side].blocks
                picks = [i[2] for i in insts if i[0] == "pick"]
                self.assertEqual(len(picks), want)
                product, total = (i for i in insts if i[0] == "arith")
                self.assertEqual(total[5], product[4])      # The sum reads the product.
                if name == "fmad_lack_split":
                    self.assertEqual((product[5], total[6]), (picks[0], picks[-1]))


class Search(unittest.TestCase):
    def test_a_site_has_each_result(self):
        for f in FORMATS.values():
            for op in float_wide.EXTREMA.values():
                for purpose, (xs, modes, _, n, value, _, _) in sites(f, op).items():
                    inst = ("wideIn", *modes, op, f.name, f.width, 3, 0, 1, 2)
                    for coin in (None, n):
                        patterns = [search.literals(v, f.width) for v in search.results(inst, xs, 1, coin) if v != POISON]
                        self.assertTrue(any(all(bit > 1 or bit == value >> i & 1 for i, bit in enumerate(p)) for p in patterns),
                                        (inst, purpose, coin))


@fx.real_library_check
class NaN(unittest.TestCase):
    def test_the_nan_of_each_operand(self):
        """The unchanged NaN of the third operand separates two results. The old side has only the first NaN."""
        code = [f"%{k}:_(f32) = G_FCONSTANT float f0x{x:08X}" for k, x in enumerate((0x7fc00001, 0x3f800000, 0x7fc00004, 0x7f800005))]
        old, new = ([*code, f"%4:_(f32) = G_FMA {args}", "$vgpr0 = COPY %4(f32)"] for args in ("%0, %1, %1", "%0, %2, %3"))
        name = "third_nan"
        case = (), old, new, REFUTED, None
        with tempfile.TemporaryDirectory() as tmp:
            rows, manifests = run_legal(Path(tmp) / "nan", texts({name: case}))
            again, = manifests
            evident(self, name, case, rows[name], again, REFUTED)


class Lean(unittest.TestCase):
    def test_maximum_select_lanes(self):
        run_lean(self, text="""import GMIR.FPSelect
open GMIR GMIR.FPSelect
example : FPSelect.eval .none .poison 0 (.maximum 0) = .poison := rfl
example : FPSelect.eval .none .poison 1 (.select 0 4 true) = .poison := rfl
example : run .none 0xff800000 0 (.maximum 0) = 0 := by decide +kernel
example : run .none 0x7f800000 0 (.maximum 0) = 0x7f800000 := by decide +kernel
example : run .none 1 0 (.maximum 0) = 1 := by decide +kernel
example : run .none 0x7fc00005 0 (.select 0 4 false) = 0x7fc00005 := by decide +kernel
example : run .none 0x7fc00005 0 (.select 0 12 false) = 0 := by decide +kernel
example : run .none 0x7fc00005 0 (.maximum 0) = 0x7fc00000 := by decide +kernel
example : extremeRun .none .maxnum .single 0x7fc00005 0 0 = 0 := by decide +kernel
example : run .none 0x7f800005 2 (.maximum 0) = 0x7fc00005 := by decide +kernel
example : run .none 0x7f800005 4 (.maximum 0) = 0x7f800005 := by decide +kernel
""")

    def test_the_python_results_are_the_lean_results(self):
        tests = []
        for f in FORMATS.values():
            for op in float_wide.EXTREMA.values():
                for xs, modes, obeyed, n, result, fixed, exact in sites(f, op).values():
                    lean = f"(FPWide.extremeIn {' '.join(KINDS[m] for m in modes)} .{op} {f.lean})"
                    args = " ".join(map(str, xs))
                    env = f"{{ FPEnv.none with flushed := {str(obeyed).lower()} }}"
                    tests.append(f"({lean}.run {env} {args} {n} == {result})")
                    for call, value in ((f"{lean}.fixed {args} {n}", fixed), (f"{lean}.exact {args}", exact)):
                        tests.append(f"({call} == {'none' if value is None else f'some {value}'})")
        run_lean(self, text="import GMIR.FPWideRules\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(tests[k:k + 100])}] : List Bool).all id = true := by decide +kernel\n" for k in range(0, len(tests), 100)))


class Snapshots(test_region_fused.Snapshots):
    cases = CASES


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases, shards = CASES, 6
    texts = staticmethod(texts)

    def test_no_counterexample_for_a_pair_that_is_correct_in_a_reading(self):
        tested = 0
        for name, (_, old, _, want, _) in CASES.items():
            if want in (PROVED, None) or LIMITS.get(name) == PROVED:
                with self.subTest(name):
                    self.assertNotEqual(self.rows[name]["status"], REFUTED)
                    self.assertNotEqual(self.replays[name]["claim"]["status"], REFUTED)
                    tested += 1
        self.assertGreater(tested, 100)

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none. Strict replay gives the same answer."""
        self.assertEqual(set(self.rows), set(CASES))
        for want, count in ((PROVED, 62), (REFUTED, 50)):
            names = [n for n, c in CASES.items() if c[3] == want]
            self.assertEqual(len(names), count, want)
            self.decided(want, *names)
        for name, (_, old, _, reason, _) in CASES.items():
            if reason in (PROVED, REFUTED):
                continue
            row, again = self.rows[name], self.replays[name]
            if not (reason or "").startswith("fp-environment") or row["reason"] != "unmodeled-opcode":
                self.refused(name)
                continue
            with self.subTest(name):
                # The two constants or negations precede the operation with the mode gap.
                self.assertEqual((row["status"], again["claim"]["status"]), ("UNSUPPORTED",) * 2)
                self.assertNotIn((row["function"] or {}).get("status"), (PROVED, REFUTED))
                self.assertFalse(again.get("function"))
                start = 0 if "G_FCONSTANT" in old[0] else 3
                first, second, mode = row["gaps"][:3]
                for k, gap in enumerate((first, second), start):
                    self.assertEqual((gap["old"], gap["name"]), (f"bb.0/{k}", "unmodeled-opcode"))
                self.assertEqual((mode["old"], mode["blocks"]), (f"bb.0/{start + 2}", "function"))
                self.assertTrue(mode["name"].startswith(reason), mode)

    def test_the_rules(self):
        for name, rules in dict(fminimum_mode_two={"foldWide"}, fminimum_mode_same={"site"}, fminnum_mode_relaxed_flush={"relax"},
                                clamp_mode_relaxed={"relax"}, fmad_lack_same={"site"}).items():
            with self.subTest(name):
                self.assertLessEqual(rules, set(self.steps(name)))


@fx.real_library_check
class Forgery(Forged, unittest.TestCase):
    """Strict replay rejects the evidence after each change, also with new digests. Lean itself rejects the changes in `lean`."""
    cases = CASES
    texts = staticmethod(texts)

    def test_forged_flush(self):
        """No choice number proves the result of one reading only."""
        bits = FORMATS["f32"].coins

        def flushed(doc):
            self.step(doc, "foldWide").update(choice=2 << bits, result=0)

        def only_the_choice(doc):
            self.step(doc, "foldWide")["choice"] = 2 << bits
        self.forged("fminimum_mode_output_kept", "composition.json", flushed, only_the_choice, lean=(flushed, only_the_choice))

    def test_forged_relaxation(self):
        def as_site(doc):
            step = self.step(doc, "relax")
            step["kind"] = "site"
            del step["rule"]
        self.forged("fminnum_mode_relaxed_flush", "composition.json", as_site)

    def test_forged_refutation(self):
        """The number 2 in place of the counterexample: the minimum of 2 and 2 is the maximum."""
        def other_input(doc):
            doc["inputs"] = dict.fromkeys(doc["inputs"], 0x40000000)
        self.forged("fminimum_mode_opposite", "refutation.json", other_input, lean=(other_input,))


if __name__ == "__main__":
    unittest.main()
