"""G_FMA, G_FMAD, the minimum and maximum operations and products with two uses in the function pipeline (Phase 2.9, 29B10 to 29B13).

`Semantics`, `Import` and `Search` use Python only. `Lean` compares the Python results with the Lean definitions. The theorems and
their axioms are in tests/RegionFused.lean, which is a test of its own. `Snapshots` runs the MachineVerifier of llc on both sides of
each pair. `Production` runs `gmir diff` and strict replay on each pair of float_wide_cases.py. `HostFused`, `Extrema` and `Execution`
test the executor of region_float.py, and `Ledger` tests float_ledger.py. A method `test_29bNN` has the acceptance ID 29BNN.
`Environments` has functions without a known environment. test_float_minmax.py has the denormal modes. `Forgery` changes evidence and
expects a rejection.
"""
import ctypes
import importlib
import itertools
import json
import math
from pathlib import Path
import random
import re
import tempfile
import unittest

import region_fixtures as fx
import dependencies
import float_model
import float_reference as ref
import float_wide
import float_minmax_cases
import float_wide_cases
import region_float
import region_float as rf
import region_float_search as search
import region_program
import region_replay
from float_cases import boundary
from float_format import FORMATS
from float_ledger import AXIOM_LISTS, LEDGER
from float_verdicts import PROVED, REFUTED, Forged, Verdicts, graph_of, modules, rejected, run_lean, run_legal, undeclared
from float_wide_cases import EXTREMA, FUSED, FUSION, NEEDS_ENVIRONMENT, OPEN
from region_choice import behaviors, paths, refines
from region_program import location
from slots import each, slot
from test_arith_sites import host_bits, patterns
from test_float_inventory import compiler, need
from test_float_sites import host

CASES = float_wide_cases.build()
IDS = [f"29B{n}" for n in range(10, 14)]
DEFAULT = "attributes #0 = { "
READINGS = [dict(zip(("zeros", "signaling", "doubled"), x)) for x in itertools.product((False, True), repeat=3)]


def operands(f, op, rng, count):
    """Triples of boundary patterns and of numbers near 1. In half of the last ones the third operand cancels the product."""
    edge = boundary(f.name)
    if op != "G_FMA":
        return [(x, y, y) for x in edge for y in edge]
    rows = [tuple(rng.choice(edge) for _ in range(3)) for _ in range(count)]
    for k in range(count):
        x, y = (rng.getrandbits(1) << f.width - 1 | f.bias + rng.randrange(-3, 4) << f.frac | rng.getrandbits(f.frac) for _ in range(2))
        near = ref.mul(f.name, x, y) ^ f.signbit ^ rng.getrandbits(2)
        rows.append((x, y, near if k % 2 else rng.getrandbits(f.width)))
    return rows


class Semantics(unittest.TestCase):
    """The Python tables of the product against float_model.py and float_reference.py, which share no code with them."""

    def test_each_result_in_each_reading(self):
        """29B10 to 29B12: the results of `run` for all choice numbers are the results that the texts of the pin permit."""
        for f in FORMATS.values():
            for name, op in float_wide.WIDE.items():
                rng, seen = random.Random(f.name + op), set()
                for xs in operands(f, name, rng, 150):
                    given = xs if op == "fma" else xs[:2]
                    for reading in READINGS:
                        want = set(float_model.wide(name, f.name, given, float_model.Target(**reading)))
                        found = {float_wide.run(op, f, xs, n, **reading) for n in float_wide.choices(op, f, xs)}
                        self.assertEqual(found, want, (name, f.name, [hex(x) for x in xs], reading))
                        seen.add(len(want))
                self.assertGreater(len(seen), 1)

    def test_permitted_results_have_no_open_point(self):
        """`permitted` and `exact` give a result only if each reading has it."""
        for f in FORMATS.values():
            for name, op in float_wide.WIDE.items():
                for xs in operands(f, name, random.Random(5), 60):
                    given = xs if op == "fma" else xs[:2]
                    every = [set(float_model.wide(name, f.name, given, float_model.Target(**r))) for r in READINGS]
                    found = {float_wide.permitted(op, f, xs, n) for n in float_wide.choices(op, f, xs)} - {None}
                    self.assertEqual(found, set.intersection(*every), (name, f.name, [hex(x) for x in xs]))
                    exact, union = float_wide.exact(op, f, xs), set.union(*every)
                    self.assertEqual(exact, next(iter(union)) if len(union) == 1 else None)

    def test_fused_values(self):
        """29B10: one rounding of the exact value. 29B11.bf16: the path through f32 is another operation."""
        for f in FORMATS.values():
            differ = 0
            for x, y, z in operands(f, "G_FMA", random.Random(7), 1500):
                if any(map(f.is_nan, (x, y, z))):
                    continue
                want, two = ref.fma(f.name, x, y, z), ref.fmad(f.name, x, y, z)
                self.assertEqual(float_wide.fused(f, x, y, z), None if want == ref.NAN else want)
                differ += want != two
            self.assertGreater(differ, 100)
        self.assertEqual([hex(run) for run in (float_wide.fused(FORMATS["bf16"], 0x3f88, 0x3f88, 0x2180), float_wide.fused_twice(
            0x3f88, 0x3f88, 0x2180))], ["0x3f91", "0x3f90"])

    def test_the_expected_verdicts(self):
        """Each expected verdict, by an executor that has no code of the product. It uses each reading of the open points."""
        for name, (_, old, new, want) in CASES.items():
            if want in (PROVED, REFUTED) or name in OPEN:
                with self.subTest(name):
                    self.assertEqual(float_model.verdict(old, new), want)
                    if want is None:
                        # The open point that the case names changes the answer, and nothing else is necessary for that.
                        self.assertTrue(float_model.depends(old, new, OPEN[name]), OPEN[name])


# The second reference: the C library and the host processor, and a table that was written from the texts of the pin. `Execution` runs
# the programs of `region_float.program_of`, and `Ledger` tests tests/float_ledger.py.


def fmaf(x, y, z):
    run = ctypes.CDLL("libm.so.6").fmaf
    run.restype, run.argtypes = ctypes.c_float, [ctypes.c_float] * 3
    return run(x, y, z)


def fma_half(x, y, z):
    """The exact product of two f16 values is a double. The sum is rounded to odd, so the last rounding is correct."""
    p = x * y
    s = p + z
    if not math.isfinite(s):
        return s
    t = s - p
    error = (p - (s - t)) + (z - t)
    if error and not int(math.ldexp(*math.frexp(abs(s))[:1], 53)) & 1:
        s = math.nextafter(s, math.inf if error > 0 else -math.inf)
    return s


def fma_double(x, y, z):
    try:
        return math.fma(x, y, z)
    except ValueError:
        return math.nan
    except OverflowError:
        # The result has the sign of the greater term. Both terms have one sign, or the product is the greater one.
        return math.copysign(math.inf, math.copysign(1, x) * math.copysign(1, y))


def fmad(env, f, x, y, z, n):
    """`GMIR.fmadRun`: G_FMUL with the low half of the choice, then G_FADD with the high half."""
    product = rf.Arith(env, "mul", f)(x, y, n % (1 << f.coins))
    return rf.Arith(env, "add", f)(product, z, n >> f.coins)


class HostFused(unittest.TestCase):
    """29B10 and 29B11. One rounding against the C library, and two against the host processor."""

    def check(self, f, fma, count):
        rng, edge, differ = random.Random(f.width), patterns(f, random.Random(1), 0), 0
        rows = [tuple(rng.choice(edge) for _ in range(3)) for _ in range(count)]
        for _ in range(count):
            x, y = (rng.randrange(f.bias - 6, f.bias + 6) << f.frac | rng.getrandbits(f.frac) for _ in range(2))
            # A third operand near the negated product, so that a cancellation shows the lost bits.
            near = host_bits(f, host(f, x) * host(f, y))
            rows += [(x, y, near ^ f.signbit ^ rng.getrandbits(2)), (x, y, rng.getrandbits(f.width))]
        for x, y, z in rows:
            if any(map(f.is_nan, (x, y, z))):
                continue
            a, b, c = (host(f, v) for v in (x, y, z))
            one = float_wide.fused(f, x, y, z)
            self.assertEqual(one, host_bits(f, fma(a, b, c)), (f.name, hex(x), hex(y), hex(z)))
            product = host_bits(f, a * b)
            two = None if product is None else host_bits(f, host(f, product) + c)
            steps = rf.arithmetic("mul", f, x, y)
            self.assertEqual(None if steps is None else rf.arithmetic("add", f, steps, z), two, (hex(x), hex(y), hex(z)))
            differ += one != two
        self.assertGreater(differ, count // 10)

    def test_f16(self):
        self.check(FORMATS["f16"], fma_half, 6000)

    def test_f32(self):
        self.check(FORMATS["f32"], fmaf, 6000)

    def test_f64(self):
        self.check(FORMATS["f64"], fma_double, 6000)

    def test_nan_results(self):
        """LangRef.md, "Behavior of Floating-Point NaN values". G_FMAD has the results of two operations."""
        f, xs = FORMATS["f16"], (0x7C01, 0x3C00, 0x7E02)
        extra = rf.Env({("G_FMA:f16", *xs): (7,)})

        def separate(env, *args):
            mul, add = rf.Arith(env, "mul", f), rf.Arith(env, "add", f)
            return {add(p, args[2], n) for p in {mul(*args[:2], k) for k in mul.numbers(*args[:2])} for n in add.numbers(p, args[2])}
        fused = rf.Fma(rf.Env(), f), rf.Fma(extra, f)
        for run, want in zip(fused, ({0x7E00, 0x7C01, 0x7E01, 0x7E02}, {0x7E00, 0x7C01, 0x7E01, 0x7E02, 0x7E07})):
            found = {run(*xs, n) for n in run.numbers(*xs)}
            self.assertEqual(found, {v | s for v in want for s in (0, 0x8000)})
            self.assertLessEqual({run(*xs, n) for n in range(0, 1 << 20, 97)}, found)
        found = separate(rf.Env(), *xs)
        self.assertEqual(found, {v | s for v in (0x7E00, 0x7C01, 0x7E01, 0x7E02) for s in (0, 0x8000)})
        self.assertLessEqual({fmad(rf.Env(), f, *xs, n) for n in range(0, 1 << 20, 97)}, found)
        # inf * 0 is invalid for the two operations, also if the third operand is a number.
        invalid = 0x7C00, 0, 0x3C00
        self.assertEqual({fused[0](*invalid, n) for n in fused[0].numbers(*invalid)}, {0x7E00, 0xFE00})
        self.assertEqual(separate(rf.Env(), *invalid), {0x7E00, 0xFE00})


# GenericOpcodes.td, lines 906 to 991, and LangRef.md, `llvm.minnum`, `llvm.minimum` and `llvm.minimumnum`:
# the result for (one quiet NaN and a number, one signaling NaN and a number, two NaNs).
NUMBER, NAN, QUIETED, NUMBER_OR_NAN = "number", "nan", "quieted", "number or nan"
NAN_TABLE = {"minnum": (NUMBER, NUMBER_OR_NAN, NAN), "maxnum": (NUMBER, NUMBER_OR_NAN, NAN),
             "minnum_ieee": (NUMBER, QUIETED, QUIETED), "maxnum_ieee": (NUMBER, QUIETED, QUIETED),
             "minimum": (NAN, NAN, NAN), "maximum": (NAN, NAN, NAN),
             "minimumnum": (NUMBER, NUMBER, NAN), "maximumnum": (NUMBER, NUMBER, NAN)}
MIXED = [rf.Env(zeros=z, signaling=s) for z in (False, True) for s in (False, True)]


class Extrema(unittest.TestCase):
    """29B12: `region_float.Extreme`, the executor with extra payloads."""

    def results(self, op, f, x, y, env):
        run = rf.Extreme(env, op, f)
        found = {run(x, y, y, n) for n in run.numbers(x, y, y)}
        few = [n | high << f.coins for n in range(48) for high in (0, 1)]
        self.assertLessEqual({run(x, y, y, n) for n in few}, found)
        return found

    def numbers(self, f):
        """The host compares the values. Equal values have one pattern, but the two zeros have two."""
        some = [x for x in patterns(f, random.Random(12), 60) if not f.is_nan(x)]
        for op in float_wide.EXTREMA.values():
            better = max if op.startswith("max") else min
            for x in some:
                for y in some:
                    want = {better((host(f, v), math.copysign(1, host(f, v)), v) for v in (x, y))[2]}
                    for env in MIXED:
                        free = op in ("minnum", "maxnum") and env.zeros and not (x | y) & ~f.signbit
                        self.assertEqual(self.results(op, f, x, y, env), {x, y} if free else want, (op, hex(x), hex(y)))

    # One test for each format, so that they can run at the same time.
    def test_numbers_f16(self):
        self.numbers(FORMATS["f16"])

    def test_numbers_bf16(self):
        self.numbers(FORMATS["bf16"])

    def test_numbers_f32(self):
        self.numbers(FORMATS["f32"])

    def test_numbers_f64(self):
        self.numbers(FORMATS["f64"])

    def test_nans(self):
        """Each kind of NaN in the left and in the right position, and two NaNs."""
        for f in FORMATS.values():
            inf = f.top << f.frac
            quiet, signaling, one = inf | 1 << (f.frac - 1) | 3, inf | 5, f.bias << f.frac
            preferred = f.nan(0, 1, 0)

            def nans(xs, unchanged):
                found = {preferred, *(x | 1 << (f.frac - 1) for x in xs), *(xs if unchanged else ())}
                return {v ^ s for v in found for s in (0, f.signbit)}

            for op, row in NAN_TABLE.items():
                for kind, xs in zip(row, ([quiet], [signaling], [quiet, signaling])):
                    for env in MIXED:
                        # A signaling NaN of G_FMINNUM is one of the open points.
                        want = {NUMBER: {one}, NAN: nans(xs, True), QUIETED: nans(xs, False),
                                NUMBER_OR_NAN: {one} | (nans(xs, True) if env.signaling else set())}[kind]
                        for x, y in [(*xs, one), (one, *xs)] if len(xs) == 1 else [xs, xs[::-1]]:
                            self.assertEqual(self.results(op, f, x, y, env), want, (op, f.name, hex(x), hex(y), env))

    def test_extra_payloads(self):
        """`minimumnum` has no payload that `minnum` does not have."""
        f, quiet = FORMATS["f32"], 0x7FC00000
        both = quiet, 0x7F800001
        only = rf.Env({("G_FMINIMUMNUM:f32", *both): (5,)})
        two = rf.Env({("G_FMINIMUMNUM:f32", *both): (5, 6), ("G_FMINNUM:f32", *both): (5, 7)})
        self.assertNotIn(quiet | 5, self.results("minimumnum", f, *both, only))
        found = self.results("minimumnum", f, *both, two)
        self.assertEqual([quiet | p in found for p in (5, 6, 7)], [True, False, False])
        self.assertLess(found, self.results("minnum", f, *both, two))


SNAN, ONE = 0x7F800001, 0x3F800000
# The readings, then targets with an extra payload for a signaling NaN: for each minimum and maximum, for G_FMA and for G_FADD.
TARGETS = [*MIXED, rf.Env(doubled=True), rf.Env({(f"{op}:f32", SNAN, ONE): (5,) for op in EXTREMA}),
           rf.Env({("G_FMA:f32", SNAN, ONE, ONE): (5,)}), rf.Env({("G_FADD:f32", SNAN, ONE): (5,)})]


def executable():
    return {n: c for n, c in CASES.items() if c[3] in (PROVED, REFUTED, None)}


class Execution(unittest.TestCase):
    """The programs of `region_float.program_of`, with extra payloads. float_model.py has no such target for these operations."""

    @staticmethod
    def points(old, new):
        text = "\n".join((*old, *new))
        registers = sorted(set(re.findall(r"= COPY (\$\w+)", text)))
        f = FORMATS[next(t for t in re.findall(r"_\((\w+)\)", text) if t in FORMATS)]
        one, inf = f.bias << f.frac, f.top << f.frac
        some = [0, f.signbit, one, inf, inf | 1 << f.frac - 1, inf | 1]
        rows = [(x, y, one) for x in some for y in some]
        # The operands of 29B10, exact operands, and two different numbers.
        rows += [(one + 1, one - 2, one | f.signbit), (one + (1 << f.frac), one + (3 << f.frac - 1), one + (2 << f.frac)),
                 (one, one + (1 << f.frac), one)]
        rows = list(dict.fromkeys(row[:len(registers)] for row in rows))
        return [{(64 if "_" in r else 32, location(r)): v for r, v in zip(registers, row)} for row in rows]

    def check(self, part):
        cases = list(executable().items())[part::4]
        for name, (_, old, new, want) in cases:
            sides, points = [rf.program_of(fx.module({"f": x}), "f") for x in (old, new)], self.points(old, new)
            found = set()
            for env in TARGETS:
                old_at, new_at = (p.at(env) for p in sides)
                found.add(all(refines(behaviors(old_at, x), behaviors(new_at, x)) for x in points))
            with self.subTest(name=name):
                # A pair without a verdict has two answers: the result depends on the reading or on the target.
                self.assertEqual(found, {PROVED: {True}, REFUTED: {False}, None: {True, False}}[want])

    # Four parts, so that they can run at the same time.
    def test_cases_1(self):
        self.check(0)

    def test_cases_2(self):
        self.check(1)

    def test_cases_3(self):
        self.check(2)

    def test_cases_4(self):
        self.check(3)

    def test_the_second_use(self):
        """29B13: the sum alone does not show the errors of `both_opposite` and `second_use_lost`."""
        product, total = location("$vgpr0"), location("$vgpr1")
        for name, bits in (("both_opposite", (SNAN, ONE, ONE)), ("second_use_lost", (0x40000000, 0x40400000, 0x40800000))):
            _, old, new, _ = CASES[name]
            entry = {(32, location(f"$vgpr{k}")): v for k, v in enumerate(bits)}
            with self.subTest(name=name):
                seen = [[{r: v for _, r, v in end[2]} for _, end in paths(rf.program_of(fx.module({"f": p}), "f").at(rf.Env()), entry)]
                        for p in (old, new)]
                self.assertLessEqual({x[total] for x in seen[1]}, {x[total] for x in seen[0]})
                pairs = [{(x[product], x[total]) for x in side} for side in seen]
                self.assertFalse(pairs[1] <= pairs[0])


class Import(unittest.TestCase):
    def test_the_constants_of_the_ledger(self):
        """29B10: a = 1 + 2^-23, b = 1 - 2^-23, c = -1 and the two results."""
        forms = json.loads((fx.ROOT / "docs/phase29/forms.json").read_text())
        a, b, c = (ref.value(*ref.decode("f32", x)[1:]) for x in FUSION)
        self.assertEqual((a, b, c), (1 + ref.Fraction(1, 1 << 23), 1 - ref.Fraction(1, 1 << 23), -1))
        self.assertEqual(ref.value(*ref.decode("f32", FUSED)[1:]), -ref.Fraction(1, 1 << 46))
        self.assertEqual((ref.fmad("f32", *FUSION), ref.fma("f32", *FUSION)), (0, FUSED))
        case = next(p for p in forms["openPoints"] if p["id"] == "bf16-fused")["case"]
        self.assertEqual([int(x, 16) for x in case["operands"]], [*float_wide_cases.BF16_OPEN])
        self.assertEqual((int(case["once"], 16), int(case["throughF32"], 16)), (float_wide_cases.BF16_ONCE, float_wide_cases.BF16_TWICE))

    def test_the_sites(self):
        """G_FMAD is two sites with a product of its own. The other operations have one site, whose key names the format."""
        def keys(name):
            return [i["opKey"] for i in graph_of(name, CASES[name][1])["instrs"]]
        self.assertEqual([k for k in keys("both") if k.startswith("G_F")], ["G_FMUL:f32", "G_FMUL:f32", "G_FADD:f32"])
        self.assertIn("G_FMA:bf16", keys("split_bf16"))
        for op in EXTREMA:
            self.assertIn(op + ":f32", keys(float_wide_cases.short(op) + "_self"))

    def test_the_two_sites_of_one_instruction_share_an_undefined_operand(self):
        """MachineOperand.h: the undef uses of one register in one instruction have one value. Two instructions have two values.

        With one value `%0 * -1 + %0` is a zero or a NaN. With two values it could be 1.
        """
        def body(*lines):
            return ["%0:_(f32) = IMPLICIT_DEF", "%1:_(f32) = G_FCONSTANT float -1.0", *lines, "$vgpr0 = COPY %3(f32)"]
        one = body("%3:_(f32) = G_FMAD %0, %1, %0")
        two = body("%2:_(f32) = G_FMUL %0, %1", "%3:_(f32) = G_FADD %2, %0")
        for lines, count in ((one, 1), (two, 2)):
            for path, p in (("claim", rf.program_of(fx.module({"f": lines}), "f")), ("production", rf.FPProgram(graph_of("f", lines)))):
                with self.subTest(path=path, count=count):
                    (insts, _), = p.blocks
                    picks = [i[2] for i in insts if i[0] == "pick"]
                    product, = (i for i in insts if i[:2] == ("arith", "mul"))
                    total, = (i for i in insts if i[:2] == ("arith", "add"))
                    self.assertEqual(picks, list(dict.fromkeys((product[-2], total[-1]))))
                    self.assertEqual(len(picks), count)

    def test_a_form_without_a_meaning_names_the_gap(self):
        names = {n for n, c in CASES.items() if c[3] not in (PROVED, REFUTED, None)}
        self.assertEqual(len(names), 12)
        for name in names:
            with self.subTest(name):
                found = [u for i in graph_of(name, CASES[name][1])["instrs"] for u in (i["effects"] or {}).get("unknowns", ())]
                self.assertTrue(any(u.startswith(CASES[name][3]) for u in found), found)

    def test_the_environment(self):
        """`program_of` has no meaning for these operations in another environment either."""
        for op in float_wide_cases.EXTREMA.keys() | {"G_FMA", "G_FMAD"}:
            line = float_wide_cases.three(op) if op in float_wide.FUSED else f"%4:_(f32) = {op} %0, %1"
            text = fx.module({"f": float_wide_cases.triple("f32", line)})
            rf.program_of(text, "f")
            for attribute in ("strictfp", "denormal_fpenv(preservesign)"):
                with self.subTest(op=op, attribute=attribute), self.assertRaisesRegex(rf.Unsupported, "fp-environment"):
                    rf.program_of(text.replace(DEFAULT, DEFAULT + attribute + " "), "f")

    def test_the_deterministic_model_accepts_no_operation(self):
        """A program without a choice site has no meaning for these operations."""
        for op in float_wide_cases.EXTREMA.keys() | {"G_FMA", "G_FMAD"}:
            line = float_wide_cases.three(op) if op in float_wide.FUSED else f"%4:_(f32) = {op} %0, %1"
            with self.subTest(op=op), self.assertRaises(rf.Unsupported):
                region_program.Program(graph_of("f", float_wide_cases.triple("f32", line)))

    def test_every_source_file_is_classified(self):
        for name in ("integration/float_wide.py", "GMIR/FPFused.lean", "GMIR/FPExtreme.lean", "GMIR/FPFusedSite.lean", "GMIR/FPWide.lean",
                     "GMIR/FPWideRules.lean"):
            self.assertIn(name, dependencies.checker_files())

    def test_every_case_of_the_ledger(self):
        """Each case of 29B10 to 29B13 has a pair for each direction that its kind names, and no pair names another case."""
        items = json.loads((fx.ROOT / "docs/phase29/ledger.json").read_text())["items"]
        found = {}
        for ids, _, _, want in CASES.values():
            for x in ids:
                found.setdefault(x, set()).add(want)
        for item in IDS:
            for case, row in items[item]["cases"].items():
                with self.subTest(f"{item}.{case}"):
                    self.assertLessEqual({dict(P=PROVED, R=REFUTED, G=None, T=PROVED)[k] for k in row["kind"].split()},
                                         found.get(f"{item}.{case}", set()))
        self.assertEqual(set(found), {f"{i}.{c}" for i in IDS for c in items[i]["cases"]})

    def test_all_ordered_pairs(self):
        """29B12.pairs: 56 pairs of different operations. Two are refinements, and four depend on an open point."""
        wants = [CASES[f"{float_wide_cases.short(a)}_to_{float_wide_cases.short(b)}"][3] for a in EXTREMA for b in EXTREMA if a != b]
        self.assertEqual([len(wants), *map(wants.count, (PROVED, REFUTED, None))], [56, 2, 50, 4])


class Search(unittest.TestCase):
    def test_a_site_has_each_result(self):
        """The symbolic results of a site cover each result with a choice number, in each reading."""
        for f in FORMATS.values():
            for name, op in float_wide.WIDE.items():
                inst = ("wide", op, f.name, f.width, 3, 0, 1, 2)
                for xs in operands(f, name, random.Random(3), 40):
                    patterns = [search.literals(v, f.width) for v in search.results(inst, xs, 1, None)]
                    for reading in READINGS:
                        for n in float_wide.choices(op, f, xs):
                            value = float_wide.run(op, f, xs, n, **reading)
                            self.assertTrue(any(all(bit > 1 or bit == value >> i & 1 for i, bit in enumerate(p)) for p in patterns),
                                            (inst, [hex(x) for x in xs], hex(value)))

    def test_no_counterexample_for_a_pair_that_is_correct_in_a_reading(self):
        tested = 0
        for name, (_, old, new, want) in CASES.items():
            if want == PROVED or name in OPEN:
                docs = dict(old=graph_of(name, old), new=graph_of(name, new))
                if region_program.model(docs) is region_float.FPProgram:
                    inputs = [(r, 64 if "_" in r else 32) for r in sorted(set(re.findall(r"COPY (\$\w+)", "\n".join(old))))]
                    with self.subTest(name):
                        sides = region_program.programs(docs)
                        self.assertIsNone(search.find_refutation(sides["old"], sides["new"], inputs, count=16))
                        tested += 1
        self.assertGreater(tested, 180)


class Lean(unittest.TestCase):
    def test_the_python_results_are_the_lean_results(self):
        """`Semantics` compares the same Python functions with the reference."""
        rows = []
        for f in FORMATS.values():
            for name, op in float_wide.WIDE.items():
                rng = random.Random(f.name + op)
                lean = f"(FPWide.{'fma' if op == 'fma' else 'extreme .' + op} {f.lean})"
                some = operands(f, name, rng, 40)
                for xs in rng.sample(some, 40):
                    args, reading = " ".join(map(str, xs)), rng.choice(READINGS)
                    n = rng.choice(list(float_wide.choices(op, f, xs)))
                    env = ", ".join(f"{k} := {str(v).lower()}" for k, v in reading.items())
                    rows += [(f"{lean}.run {{ FPEnv.none with {env} }} {args} {n}", str(float_wide.run(op, f, xs, n, **reading)))]
                    for call, value in ((f"{lean}.fixed {args} {n}", float_wide.permitted(op, f, xs, n)),
                                        (f"{lean}.exact {args}", float_wide.exact(op, f, xs))):
                        rows.append((call, "none" if value is None else f"some {value}"))
        self.assertEqual(len(rows), 4 * 9 * 40 * 3)
        tests = [f"({a} == {b})" for a, b in rows]
        run_lean(self, text="import GMIR.FPWideRules\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(tests[k:k + 100])}] : List Bool).all id = true := by decide +kernel\n" for k in range(0, len(tests), 100)))


    def test_the_executor_gives_the_lean_results(self):
        """`fmaRun`, `fmadRun` and `extremeRun` for a target that has the extra payload 5."""
        rng, rows = random.Random(13), []

        def target(**reading):
            return "{ FPEnv.none with extra := fun _ _ p => p == 5" + "".join(f", {k} := {str(v).lower()}" for k, v in reading.items()) + " }"
        for f in FORMATS.values():
            some = patterns(f, rng, 12)
            for k in range(60):
                x, y, z = (rng.choice(some) for _ in range(3))
                if k % 2:
                    x, y = (rng.randrange(f.bias - 3, f.bias + 3) << f.frac | rng.getrandbits(f.frac) for _ in range(2))
                    z = rf.arithmetic("mul", f, x, y) ^ f.signbit ^ rng.getrandbits(1)
                n = rng.getrandbits(5) | rng.getrandbits(3) << f.coins
                small, doubled = n % (1 << f.coins), rng.random() < 0.5
                one = rf.Env({("G_FMA:" + f.name, x, y, z): (5,)}, doubled=doubled)
                rows.append((f"fmaRun {target(doubled=doubled)} {f.lean} {x} {y} {z} {small}", rf.Fma(one, f)(x, y, z, small)))
                mul = rf.Arith(rf.Env({(f"G_FMUL:{f.name}", x, y): (5,)}), "mul", f)
                two = rf.Env({(f"G_FMUL:{f.name}", x, y): (5,), **{
                    (f"G_FADD:{f.name}", p, z): (5,) for p in {mul(x, y, k) for k in mul.numbers(x, y)}}})
                rows.append((f"fmadRun {target()} {f.lean} {x} {y} {z} {n}", fmad(two, f, x, y, z, n)))
                for op in float_wide.EXTREMA.values():
                    reading = dict(zeros=rng.random() < 0.5, signaling=rng.random() < 0.5)
                    a, b = rng.choice(((x, y), (y, x), (0, f.signbit), (f.signbit, 0), (x, x)))
                    env = rf.Env({(f"{key}:{f.name}", a, b): (5,) for key in EXTREMA}, **reading)
                    m = n % (2 << f.coins)
                    rows.append((f"extremeRun {target(**reading)} .{op} {f.lean} {a} {b} {m}", rf.Extreme(env, op, f)(a, b, b, m)))
        self.assertEqual(len(rows), 4 * 60 * 10)
        tests = [f"({a} == {b})" for a, b in rows]
        run_lean(self, text="import GMIR.FPWideRules\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(tests[k:k + 100])}] : List Bool).all id = true := by decide +kernel\n" for k in range(0, len(tests), 100)))


class Snapshots(unittest.TestCase):
    """The MachineVerifier of the model pin accepts each function before the legalizer. A pair that LLVM rejects is no evidence.
    The class of test_float_minmax.py has other cases."""
    cases = CASES

    @classmethod
    def setUpClass(cls):
        need(compiler(), "the compiler of docs/phase29/captures.json (GMIR_TEST_FLOAT_LLC)")

    def test_the_snapshots_are_valid_mir(self):
        names = list(self.cases)
        parts = [{n: self.cases[n] for n in names[k:k + 32]} for k in range(0, len(names), 32)]
        texts = {(k, side): text for k, part in enumerate(parts) for side, text in enumerate(float_minmax_cases.texts(part))}
        # llc stops at the first function that it rejects. The error names the function.
        self.assertEqual({k: v for k, v in each(lambda k: (k, rejected(texts[k])), texts) if v}, {})

    def test_a_wrong_function_in_a_module_is_rejected(self):
        """The form of the reviewed `undef_` cases: a generic register without a class. The other functions of the module are correct."""
        part = {n: self.cases[n] for n in list(self.cases)[:3]}
        wrong = ["%1:_(f32) = G_FCONSTANT float f0x3F800000", "%4:_(f32) = G_FMINNUM %1, undef %7:_(f32)", "$vgpr0 = COPY %4(f32)"]
        text, _ = float_minmax_cases.texts({**part, "wrong": ((), wrong, wrong, None)})
        self.assertIn("Generic virtual register use cannot be undef", rejected(text))

    def test_each_read_register_is_a_live_in(self):
        """The function and its entry block declare each physical register that the function reads."""
        declared = 0
        for name, c in self.cases.items():
            for text in float_minmax_cases.texts({name: c}):
                self.assertEqual(undeclared(text), {})
                declared += "= COPY $" in text
        self.assertGreater(declared, 40)

    def test_a_read_without_a_live_in_is_rejected(self):
        """The checks see the defects that they are for, and no such text comes to `gmir diff`."""
        lines = [s for s in CASES["fuse"][1] if not s.startswith("liveins")]
        without = fx.module({"f": lines}, legalized=False, inputs=False)
        self.assertIn("Using an undefined physical register", rejected(without))
        # The MachineVerifier accepts a function that has the live-ins in its entry block only.
        entry = fx.module({"f": CASES["fuse"][1]}, legalized=False)
        self.assertIsNone(rejected(entry))
        good = modules({"f": CASES["fuse"]})[0]
        rows = "".join(f"  - {{ reg: '$vgpr{k}', virtual-reg: '' }}\n" for k in range(3))
        self.assertIn(rows, good)
        for bad in (without, entry, good.replace(rows, rows.split("\n", 1)[1]), good.replace("liveins: $vgpr0, ", "liveins: ")):
            self.assertEqual(list(undeclared(bad)), ["f"])
            for texts in ((bad, good), (good, bad)):
                with self.assertRaisesRegex(AssertionError, "is no legal MIR: no live-in"):
                    run_legal(Path("unused"), texts)
        code = ["%1:_(f32) = G_FCONSTANT float 1.0", "%2:_(f32) = G_FNEG undef %7:_(f32)", "$vgpr0 = COPY %1(f32)"]
        with self.assertRaisesRegex(AssertionError, "(?s)is no legal MIR: .*use cannot be undef"):
            run_legal(Path("unused"), modules({"f": ((), code, code)}))


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases, shards = CASES, 8
    texts = staticmethod(float_minmax_cases.texts)

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES))
        for want in (PROVED, REFUTED):
            self.decided(want, *(n for n, c in CASES.items() if c[3] == want))
        self.refused(*(n for n, c in CASES.items() if c[3] not in (PROVED, REFUTED)))
        self.assertEqual({n for n, c in CASES.items() if c[3] is None}, set(OPEN))

    def item(self, item, proved, refuted, undecided=0):
        """All pairs of a ledger item. The numbers are written here, so a lost pair is an error."""
        for want, count in ((PROVED, proved), (REFUTED, refuted), (None, undecided)):
            names = [n for n, c in CASES.items() if c[3] == want and any(x.startswith(item + ".") for x in c[0])]
            self.assertEqual(len(names), count, (item, want))
            self.refused(*names) if want is None else self.decided(want, *names)

    def test_29b10(self):
        """The refutation has the operands of the ledger, up to the order of the factors, for the three free inputs."""
        self.item("29B10", 0, 16)
        for name in ("fuse", "split"):
            inputs = self.rows[name]["witnesses"][0]["inputs"]
            bits = [inputs[f"$vgpr{k}"] for k in range(3)]
            self.assertNotEqual(ref.fma("f32", *bits), ref.fmad("f32", *bits), [hex(x) for x in bits])

    def test_29b11(self):
        self.item("29B11", 18, 10, 2)

    def test_29b12(self):
        self.item("29B12", 106, 133, 16)

    def test_29b13(self):
        """The refutation of `second_use` returns the same product and another sum."""
        self.item("29B13", 2, 4)
        self.assertLessEqual({"site", "twin"}, set(self.steps("both")))

    def test_the_rules(self):
        """Each rule has a production case."""
        for name, rules in dict(fma_operands={"site"}, fma_merge={"site", "twin"}, exact_fma={"foldWide"}, exact_fma_to_fmad={"foldWide", "newFold"},
                                exact_fmad_to_fma={"fold", "newFold"}, fminnum_to_fminimumnum={"relax"}, fmaximum_self={"sameOperands"},
                                fma_keep_f32={"fusedKeep"}, fma_keep_left_f32={"fusedKeepLeft"}, fma_removed={"old"}, fma_added={"new"},
                                clamp_relaxed={"relax"}).items():
            with self.subTest(name):
                self.assertLessEqual(rules, set(self.steps(name)))


@fx.real_library_check
class Environments(unittest.TestCase):
    def test_no_verdict_without_a_known_environment(self):
        """The attribute and the machine mode of the second text do not agree. Strict replay gives the same answer."""
        for attribute in ("strictfp", "denormal_fpenv(preservesign)"):
            for name in NEEDS_ENVIRONMENT:
                text = modules({name: CASES[name]})[0].replace(DEFAULT, DEFAULT + attribute + " ")
                doc = region_replay.project(text, name, "old")[2].doc
                found = [u for i in doc["instrs"] for u in (i["effects"] or {}).get("unknowns", ())]
                self.assertTrue(any(u.startswith("fp-") for u in found), (name, attribute, found))
        texts = [text.replace(DEFAULT, DEFAULT + "denormal_fpenv(preservesign) ") for text in modules(
            {n: CASES[n] for n in NEEDS_ENVIRONMENT})]
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, manifests = run_legal(Path(tmp) / "0", texts)
        replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in manifests}
        for name in NEEDS_ENVIRONMENT:
            with self.subTest(name):
                self.assertEqual((rows[name]["status"], replays[name]["claim"]["status"]), ("UNSUPPORTED",) * 2, rows[name])


@fx.real_library_check
class Forgery(Forged, unittest.TestCase):
    """Strict replay rejects the evidence after each change, also with new digests. Lean itself rejects the changes in `lean`."""
    cases = CASES
    texts = staticmethod(float_minmax_cases.texts)

    def test_forged_folds(self):
        def other_result(doc):
            self.step(doc, "foldWide")["result"] ^= 1

        def other_operand(doc):
            self.step(doc, "foldWide")["third"] ^= 1

        def other_new_result(doc):
            self.step(doc, "newFold")["result"] ^= 1

        def other_new_operand(doc):
            self.step(doc, "newFold")["values"][0] ^= 1

        def one_value_less(doc):
            self.step(doc, "newFold")["values"].pop()

        def as_arithmetic(doc):
            """The rule for two operands."""
            step = self.step(doc, "foldWide")
            step["rule"] = "fold"
            del step["third"]
        changes = other_result, other_operand, other_new_result, other_new_operand
        self.forged("exact_fma_to_fmad", "composition.json", *changes, one_value_less, as_arithmetic, lean=changes)

    def test_forged_open_points(self):
        """No choice number proves the result of one reading only."""
        def other_zero(doc):
            self.step(doc, "foldWide").update(choice=1, result=0)

        def only_the_choice(doc):
            self.step(doc, "foldWide")["choice"] = 1
        self.forged("fminnum_zeros_minus_plus", "composition.json", other_zero, only_the_choice, lean=(other_zero, only_the_choice))

    def test_forged_signaling_number(self):
        def quiet_nan(doc):
            self.step(doc, "foldWide").update(choice=1 << FORMATS["f32"].coins, result=0x7fc00000)

        def nan_for_a_number(doc):
            self.step(doc, "foldWide")["choice"] = 1 << FORMATS["f32"].coins
        self.forged("fminnum_signaling_left_number", "composition.json", quiet_nan, nan_for_a_number, lean=(quiet_nan, nan_for_a_number))

    def test_forged_relaxation(self):
        def as_site(doc):
            step = self.step(doc, "relax")
            step["kind"] = "site"
            del step["rule"]

        def as_old(doc):
            self.step(doc, "relax")["rule"] = "old"
        self.forged("fminnum_to_fminimumnum", "composition.json", as_site, as_old)

    def test_forged_operands(self):
        def other_mate(doc):
            self.step(doc, "fusedKeep")["mate"] += 1

        def other_side(doc):
            self.step(doc, "fusedKeep")["rule"] = "fusedKeepLeft"

        def as_minimum(doc):
            self.step(doc, "fusedKeep")["rule"] = "sameOperands"
        self.forged("fma_keep_f32", "composition.json", other_mate, other_side, as_minimum, lean=(other_mate, other_side))

    def test_forged_refutation(self):
        def other_input(doc):
            """2 * 3 + 4 has one result for one rounding and for two."""
            doc["inputs"] = dict(zip(sorted(doc["inputs"]), (0x40000000, 0x40400000, 0x40800000)))

        def undefined_source(doc):
            doc["ends"]["old"]["kind"] = "undefined"
        self.forged("fuse", "refutation.json", other_input, undefined_source, lean=(other_input,))


class Ledger(unittest.TestCase):
    """tests/float_ledger.py names the evidence for 29B01 to 29B13. Each name must exist."""

    def test_the_rows(self):
        self.assertEqual(list(LEDGER), [f"29B{k:02}" for k in range(1, 14)])
        for key, row in LEDGER.items():
            with self.subTest(key=key):
                self.assertEqual(row.keys(), {"production", "functions", "undecided", "mathematics", "references", "open"})
                # 29B09 is about values. Its functions are the folds of 29B06 to 29B08.
                self.assertEqual(bool(row["production"] or row["functions"]), key != "29B09")
                self.assertTrue(row["mathematics"])
                self.assertTrue(row["references"])

    def test_each_case_has_one_row(self):
        from arith_site_cases import ARITH, COMPARE
        from float_site_cases import BITS, CASES as FORMAT_CASES
        found = [n for row in LEDGER.values() for n in (*row["production"], *row["functions"], *row["undecided"])]
        self.assertEqual(len(found), len(set(found)))
        own = {n for n, c in CASES.items() if c[0]}
        self.assertLessEqual({*COMPARE, *ARITH, *own}, set(found))
        self.assertLessEqual(set(found), {*COMPARE, *ARITH, *own, *BITS, *FORMAT_CASES})
        # A production row has a verdict, and the other pairs of this file are the ones of OPEN.
        for key in IDS:
            self.assertTrue(all(CASES[n][3] in (PROVED, REFUTED) for n in LEDGER[key]["production"]))
            self.assertLessEqual(set(LEDGER[key]["undecided"]), set(OPEN))

    def test_each_theorem_and_test_exists(self):
        source = "\n".join(p.read_text() for p in sorted((fx.ROOT / "GMIR").glob("FP*.lean")))
        audited = "\n".join((fx.ROOT / p).read_text() for p in AXIOM_LISTS)
        for key, row in LEDGER.items():
            for name in row["mathematics"]:
                with self.subTest(key=key, theorem=name):
                    self.assertRegex(source, rf"theorem (?:\w+\.)*{re.escape(name.split('.')[-1])}\b")
                    # tests/RegionFused.lean tests the axioms of each name of its list `library`.
                    self.assertRegex(audited, rf"#print axioms {re.escape(name)}\n|``{re.escape(name)}\)")
            for name in row["references"]:
                with self.subTest(key=key, test=name):
                    module, group, test = name.split(".")
                    self.assertTrue(callable(getattr(getattr(importlib.import_module(module), group), test, None)))


if __name__ == "__main__":
    unittest.main()
