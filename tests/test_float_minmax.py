"""The minimum and maximum operations in a denormal mode (the open point `flush-minmax` of docs/phase29/forms.json), and G_FMAD with a
register that has no value (Phase 2.9, B3).

`Semantics`, `Import` and `Search` use Python only. `Lean` compares the Python results with the Lean definitions. `Snapshots` runs the
MachineVerifier of llc on both sides of each pair. `Production` runs `gmir diff` and strict replay on each pair of
float_minmax_cases.py. `Forgery` changes evidence and expects a rejection.
"""
import itertools
import json
import random
import re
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
from float_cases import boundary
from float_format import FORMATS
from float_minmax_cases import LIMIT, LIMITS, texts
from float_verdicts import PROVED, REFUTED, Forged, Verdicts, run_lean
from float_wide_cases import EXTREMA
from mode_cases import moded
from region_core.exec import POISON
import test_region_fused

CASES = float_minmax_cases.build()
KINDS = {"ieee": ".ieee", "preservesign": ".preserveSign", "positivezero": ".positiveZero"}
MODES = [m for m in itertools.product(KINDS, KINDS) if m != ("ieee", "ieee")]      # (input, output)
READINGS = [dict(zip(("zeros", "signaling", "obeyed"), x)) for x in itertools.product((False, True), repeat=3)]


def graph(body, attribute=None):
    """The graph of the production path."""
    return region_replay.project(moded({"f": (body, attribute)}), "f", "old")[2].doc


def unknowns(doc):
    return {u for i in doc["instrs"] for u in (i["effects"] or {}).get("unknowns", ())}


def docs_of(name):
    _, old, new, _, attribute = CASES[name]
    return dict(old=graph(old, attribute), new=graph(new, attribute))


def rows(rng, count):
    """(format, opcode, constructor, operands, modes) with boundary patterns. The first operand is often subnormal."""
    for f in FORMATS.values():
        for name, op in float_wide.EXTREMA.items():
            edge = boundary(f.name)
            subnormal = [x for x in edge if f.subnormal(x)]
            for k in range(count):
                x, y = rng.choice(subnormal if k % 2 else edge), rng.choice(edge)
                yield f, name, op, (x, y, y) if k % 4 < 2 else (y, x, x), rng.choice(MODES)


class Semantics(unittest.TestCase):
    """The Python tables of the product against float_model.py, which shares no code with them."""

    def test_each_result_in_each_reading(self):
        changed = 0
        for f, name, op, xs, modes in rows(random.Random(1), 120):
            every = []
            for reading in READINGS:
                pair = modes[::-1]      # `Target` has the output mode first.
                target = float_model.Target(base=pair, single=pair, **reading)
                want = set(float_model.wide(name, f.name, xs[:2], target))
                every.append(want)
                found = {float_wide.run(op, f, xs, n, modes, **reading) for n in float_wide.choices(op, f, xs, modes)}
                self.assertEqual(found, want, (name, f.name, [hex(x) for x in xs], modes, reading))
            found = {float_wide.permitted(op, f, xs, n, modes) for n in float_wide.choices(op, f, xs, modes)} - {None}
            self.assertEqual(found, set.intersection(*every), (name, f.name, [hex(x) for x in xs], modes))
            exact, union = float_wide.exact(op, f, xs, modes), set.union(*every)
            self.assertEqual(exact, next(iter(union)) if len(union) == 1 else None)
            changed += every[0] != every[1]
        self.assertGreater(changed, 300)

    def test_the_expected_verdicts(self):
        """Each expected verdict, by an executor that has no code of the product. An open pair depends on `flush-minmax`."""
        for name, (_, old, new, want, attribute) in CASES.items():
            with self.subTest(name):
                if want in (PROVED, REFUTED) or name in LIMITS:
                    self.assertEqual(float_model.verdict(old, new, attribute), LIMITS.get(name, want))
                elif want is None:
                    self.assertIsNone(float_model.verdict(old, new, attribute))
                    self.assertTrue(float_model.depends(old, new, "obeyed", attribute))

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
        self.assertEqual(len(names), 12)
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
            region_float.conversion(dict(ins, opKey="G_FMA:f32:ieee:preservesign"))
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
        """The symbolic results of a site cover each result with a choice number, in each reading."""
        for f, _, op, xs, modes in rows(random.Random(3), 30):
            inst = ("wideIn", *modes, op, f.name, f.width, 3, 0, 1, 2)
            for coin in (None, 0, 1, 2 << f.coins, 3 << f.coins | 1):
                patterns = [search.literals(v, f.width) for v in search.results(inst, xs, 1, coin) if v != POISON]
                for reading in READINGS:
                    for n in float_wide.choices(op, f, xs, modes) if coin is None else (coin,):
                        value = float_wide.run(op, f, xs, n, modes, **reading)
                        self.assertTrue(any(all(bit > 1 or bit == value >> i & 1 for i, bit in enumerate(p)) for p in patterns),
                                        (inst, [hex(x) for x in xs], hex(value)))

    def test_no_counterexample_for_a_pair_that_is_correct_in_a_reading(self):
        tested = 0
        for name, (_, old, _, want, _) in CASES.items():
            if want in (PROVED, None) or LIMITS.get(name) == PROVED:
                sides = region_program.programs(docs_of(name))
                inputs = [(r, 32) for r in sorted(set(re.findall(r"= COPY (\$\w+)", "\n".join(old))))]
                with self.subTest(name):
                    self.assertIsNone(search.find_refutation(sides["old"], sides["new"], inputs, count=8))
                    tested += 1
        self.assertGreater(tested, 100)

    def test_the_nan_of_each_operand(self):
        """The unchanged NaN of the third operand separates two results. The old side has only the first NaN."""
        code = [f"%{k}:_(f32) = G_FCONSTANT float f0x{x:08X}" for k, x in enumerate((0x7fc00001, 0x3f800000, 0x7fc00004, 0x7f800005))]
        old, new = ([*code, f"%4:_(f32) = G_FMA {args}", "$vgpr0 = COPY %4(f32)"] for args in ("%0, %1, %1", "%0, %2, %3"))
        sides = region_program.programs(dict(old=graph(old), new=graph(new)))
        self.assertIsNotNone(search.find_refutation(sides["old"], sides["new"], []))


class Lean(unittest.TestCase):
    def test_the_python_results_are_the_lean_results(self):
        rng, tests = random.Random(9), []
        for f, _, op, xs, modes in rows(rng, 16):
            lean = f"(FPWide.extremeIn {' '.join(KINDS[m] for m in modes)} .{op} {f.lean})"
            args, reading = " ".join(map(str, xs)), rng.choice(READINGS)
            n = rng.choice(list(float_wide.choices(op, f, xs, modes)))
            env = ", ".join(f"{'flushed' if k == 'obeyed' else k} := {str(v).lower()}" for k, v in reading.items())
            tests.append(f"({lean}.run {{ FPEnv.none with {env} }} {args} {n} == {float_wide.run(op, f, xs, n, modes, **reading)})")
            for call, value in ((f"{lean}.fixed {args} {n}", float_wide.permitted(op, f, xs, n, modes)),
                                (f"{lean}.exact {args}", float_wide.exact(op, f, xs, modes))):
                tests.append(f"({call} == {'none' if value is None else f'some {value}'})")
        self.assertEqual(len(tests), 4 * 8 * 16 * 3)
        run_lean(self, text="import GMIR.FPWideRules\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(tests[k:k + 100])}] : List Bool).all id = true := by decide +kernel\n" for k in range(0, len(tests), 100)))


class Snapshots(test_region_fused.Snapshots):
    cases = CASES


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases, shards = CASES, 6
    texts = staticmethod(texts)

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none. Strict replay gives the same answer."""
        self.assertEqual(set(self.rows), set(CASES))
        for want, count in ((PROVED, 60), (REFUTED, 50)):
            names = [n for n, c in CASES.items() if c[3] == want]
            self.assertEqual(len(names), count, want)
            self.decided(want, *names)
        self.refused(*(n for n, c in CASES.items() if c[3] not in (PROVED, REFUTED)))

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
