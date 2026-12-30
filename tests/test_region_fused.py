"""G_FMA, G_FMAD, the minimum and maximum operations and products with two uses in the function pipeline (Phase 2.9, 29B10 to 29B13).

`Semantics`, `Import` and `Search` use Python only. `Lean` compares the Python results with the Lean definitions. The theorems and
their axioms are in tests/RegionFused.lean, which is a test of its own. `Snapshots` runs the MachineVerifier of llc on both sides of
each pair. `Production` runs `gmir diff` and strict replay on each pair of float_wide_cases.py. `HostFused`, `Extrema` and `Execution`
test the executor of region_float.py, and `Ledger` tests float_ledger.py. A method `test_29bNN` has the acceptance ID 29BNN.
`Environments` has functions without a known environment. test_float_minmax.py has the denormal modes. `Forgery` changes evidence and
expects a rejection.
"""
import ctypes.util
import importlib
import json
import math
from pathlib import Path
import re
import tempfile
import unittest

import native_report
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
from float_format import FORMATS
from float_ledger import AXIOM_LISTS, LEDGER
from float_verdicts import PROVED, REFUTED, REJECTED, Forged, Verdicts, graph_of, modules, rejected, run_lean, run_legal, undeclared
from float_wide_cases import EXTREMA, FUSED, FUSION, NEEDS_ENVIRONMENT, OPEN
from region_choice import refines
from explicit_semantics import behaviors, paths
from region_program import location
from slots import each, slot
from test_arith_sites import host_bits
from test_float_inventory import compiler, need
from test_float_sites import host

CASES = float_wide_cases.build()
IDS = [f"29B{n}" for n in range(10, 14)]
DEFAULT = "attributes #0 = { "


def site_cases(f, op):
    """For each named expression give operands, reading, choice, result, fixed result and exact result."""
    one = float_wide_cases.one(f.name)
    sign = f.signbit
    inf = (1 << (f.width - 1)) - (1 << f.frac)
    preferred = inf | 1 << (f.frac - 1)
    if op == "fma":
        xs, value = float_wide_cases.fusion(f.name)
        yield "cancellation", xs, {}, 0, value, value, value
        yield "invalid", (inf, 0, one), {}, 0, preferred, preferred, None
        yield "negative_zero", (sign, one, sign), {}, 0, sign, sign, sign
        if f.name == "bf16":
            yield "one_rounding", float_wide_cases.BF16_OPEN, {}, 0, 0x3f91, None, None
            yield "through_single", float_wide_cases.BF16_OPEN, {"doubled": True}, 0, 0x3f90, None, None
    else:
        low = op.startswith("min")
        smaller, larger = one | sign, one
        value = smaller if low else larger
        yield "ordered", (smaller, larger, larger), {}, 0, value, value, value
        zero = sign if low else 0
        loose = op in ("minnum", "maxnum")
        yield "zero_tie", (sign, 0, 0), {}, 0, zero, zero, None if loose else zero
        yield "two_nans", (inf | 1, preferred, preferred), {}, 0, preferred, preferred, None
        if loose:
            yield "signaling_number", (inf | 1, one, one), {}, 0, one, one, None


class Semantics(unittest.TestCase):
    """The Python tables of the product against float_model.py and float_reference.py, which share no code with them."""

    def test_each_result_in_each_reading(self):
        for f in FORMATS.values():
            for name, op in float_wide.WIDE.items():
                for purpose, xs, reading, n, want, _, _ in site_cases(f, op):
                    given = xs if op == "fma" else xs[:2]
                    with self.subTest(purpose, ty=f.name, op=op):
                        self.assertIn(want, float_model.wide(name, f.name, given, float_model.Target(**reading)))
                        self.assertEqual(float_wide.run(op, f, xs, n, **reading), want)

    def test_permitted_results_have_no_open_point(self):
        for f in FORMATS.values():
            for op in float_wide.WIDE.values():
                for purpose, xs, _, n, _, fixed, exact in site_cases(f, op):
                    with self.subTest(purpose, ty=f.name, op=op):
                        self.assertEqual(float_wide.permitted(op, f, xs, n), fixed)
                        self.assertEqual(float_wide.exact(op, f, xs), exact)

    def test_fused_values(self):
        for f in FORMATS.values():
            xs, value = float_wide_cases.fusion(f.name)
            self.assertEqual(float_wide.fused(f, *xs), value)
            self.assertEqual(ref.fma(f.name, *xs), value)
            self.assertEqual(ref.fmad(f.name, *xs), 0)
        self.assertEqual(float_wide.fused_twice(*float_wide_cases.BF16_OPEN), 0x3f90)

    def test_the_expected_verdicts(self):
        """Each open question has two explicit readings of the same expression and state."""
        for name, (_, old, new, want) in executable().items():
            given = inputs(name, old)
            direct = float_model.allows(old, new, given)
            with self.subTest(name):
                if want is None:
                    field = OPEN[name]
                    other = float_model.Target(**{field: (5,) if field == "ordered" else True})
                    self.assertNotEqual(direct, float_model.allows(old, new, given, other))
                else:
                    self.assertEqual(direct, want == PROVED)


# The second reference: the C library and the host processor, and a table that was written from the texts of the pin. `Execution` runs
# the programs of `region_float.program_of`, and `Ledger` tests tests/float_ledger.py.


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

    def check(self, f, fma):
        (x, y, z), residual = float_wide_cases.fusion(f.name)
        a, b, c = (host(f, v) for v in (x, y, z))
        self.assertEqual(host_bits(f, fma(a, b, c)), residual)
        self.assertEqual(float_wide.fused(f, x, y, z), residual)
        product = host_bits(f, a * b)
        self.assertEqual(product, float_wide_cases.one(f.name))
        self.assertEqual(host_bits(f, host(f, product) + c), 0)
        self.assertEqual(rf.arithmetic("add", f, rf.arithmetic("mul", f, x, y), z), 0)

    def test_f16(self):
        self.check(FORMATS["f16"], fma_half)

    def test_f32(self):
        fmaf = ctypes.CDLL(ctypes.util.find_library("m")).fmaf
        fmaf.restype, fmaf.argtypes = ctypes.c_float, [ctypes.c_float] * 3
        self.check(FORMATS["f32"], fmaf)

    def test_f64(self):
        self.check(FORMATS["f64"], fma_double)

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
        self.assertEqual(fused[1](*xs, 7 * 8 + 6), 0x7e07)
        found = separate(rf.Env(), *xs)
        self.assertEqual(found, {v | s for v in (0x7E00, 0x7C01, 0x7E01, 0x7E02) for s in (0, 0x8000)})
        # Keep the signaling operand through both operations.
        self.assertEqual(fmad(rf.Env(), f, *xs, 4 | (4 << f.coins)), 0x7c01)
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


class Extrema(unittest.TestCase):
    """29B12: `region_float.Extreme`, the executor with extra payloads."""

    def results(self, op, f, x, y, env):
        run = rf.Extreme(env, op, f)
        found = {run(x, y, y, n) for n in run.numbers(x, y, y)}
        return found

    def numbers(self, f):
        # A tie between opposite zeros is ordered by sign, unless minnum/maxnum permits both.
        one = float_wide_cases.one(f.name)
        for op in float_wide.EXTREMA.values():
            low = op.startswith("min")
            self.assertEqual(self.results(op, f, one, 1, rf.Env()), {1 if low else one})
            zero = {f.signbit if low else 0}
            self.assertEqual(self.results(op, f, 0, f.signbit, rf.Env()), zero)
            self.assertEqual(self.results(op, f, f.signbit, 0, rf.Env(zeros=True)),
                             {0, f.signbit} if op in ("minnum", "maxnum") else zero)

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
            preferred = inf | 1 << (f.frac - 1)

            def nans(xs, unchanged):
                found = {preferred, *(x | 1 << (f.frac - 1) for x in xs), *(xs if unchanged else ())}
                return {v ^ s for v in found for s in (0, f.signbit)}

            def both_orders(op, x, y, want, env):
                self.assertEqual(self.results(op, f, x, y, env), want, (op, f.name, "left"))
                self.assertEqual(self.results(op, f, y, x, env), want, (op, f.name, "right"))

            for op, (quiet_rule, signaling_rule, both_rule) in NAN_TABLE.items():
                with self.subTest(op, ty=f.name):
                    both_orders(op, quiet, one, {one} if quiet_rule == NUMBER else nans([quiet], True), rf.Env())
                    both_orders(op, quiet, signaling, nans([quiet, signaling], both_rule == NAN), rf.Env())
                    if signaling_rule == NUMBER_OR_NAN:
                        both_orders(op, signaling, one, {one}, rf.Env())
                        both_orders(op, signaling, one, {one} | nans([signaling], True), rf.Env(signaling=True))
                    else:
                        want = {one} if signaling_rule == NUMBER else nans([signaling], signaling_rule == NAN)
                        both_orders(op, signaling, one, want, rf.Env())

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
def executable():
    return {n: c for n, c in CASES.items() if c[3] in (PROVED, REFUTED, None)}


def inputs(name, old):
    """One state per fixture. Each difference follows from the opcode or the stated identity."""
    text = "\n".join(old)
    registers = sorted(set(re.findall(r"= COPY (\$\w+)", text)))
    if not registers:
        return {}
    ty = next(t for t in re.findall(r"_\((\w+)\)", text) if t in FORMATS)
    f, one = FORMATS[ty], float_wide_cases.one(ty)
    snan = (f.top << f.frac) | 1
    quiet = (f.top << f.frac) | (1 << (f.frac - 1))
    # Distinct finite numbers separate minimum from maximum and expose a lost second use.
    values = (one, one | f.signbit, one)
    if name.startswith(("fuse", "split", "fma_to_fmad", "fmad_to_fma", "second_use")):
        values = float_wide_cases.fusion(ty)[0]
    elif name.startswith("fma_plus_zero"):
        values = (f.signbit,)
    elif name == "clamp_exchanged":
        values = (0, one, one | f.signbit)
    elif name in ("fma_exchanged", "minimum_exchanged"):
        values = (SNAN, ONE, ONE)
    elif name == "fma_one_to_add":
        values = (ONE, ONE, SNAN)
    elif name == "both_opposite":
        values = (SNAN, ONE, ONE)
    elif name.endswith(("_split", "_merge")):
        values = (snan, snan, one)
    elif name.endswith("_self"):
        values = (snan,)
    elif name.startswith("propagated_"):
        values = (quiet, one, one)
    elif "_to_" in name and name.startswith(("fmin", "fmax")):
        left, right = name.split("_to_")
        if left[:4] == right[:4]:
            # A propagating operation returns NaN instead of the number. IEEE quiets a signaling operand.
            if OPEN.get(name) == "zeros":
                values = (0, f.signbit)
            elif left.endswith("imum") or right.endswith("imum"):
                values = (quiet, one)
            else:
                values = (snan, one)
    return dict(zip(registers, values))


class Execution(unittest.TestCase):
    """The imported pair on its stated input, with one additional target for each open point."""

    def check(self, part):
        for name, (_, old, new, want) in list(executable().items())[part::4]:
            sides = [rf.program_of(fx.module({"f": x}), "f") for x in (old, new)]
            state = {(64 if "_" in r else 32, location(r)): v for r, v in inputs(name, old).items()}

            def allows(env):
                return refines(*(behaviors(p.at(env), state) for p in sides))

            with self.subTest(name):
                direct = allows(rf.Env())
                if want is not None:
                    self.assertEqual(direct, want == PROVED)
                elif OPEN[name] == "ordered":
                    key = {"fma_one_to_add": ("G_FADD:f32", ONE, SNAN), "fma_exchanged": ("G_FMA:f32", ONE, SNAN, ONE),
                           "minimum_exchanged": ("G_FMINIMUM:f32", ONE, SNAN)}[name]
                    self.assertTrue(direct)
                    self.assertFalse(allows(rf.Env({key: (5,)})))
                else:
                    self.assertNotEqual(direct, allows(rf.Env(**{OPEN[name]: True})))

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
                for purpose, xs, _, n, value, _, _ in site_cases(f, op):
                    patterns = [search.literals(v, f.width) for v in search.results(inst, xs, 1, n)]
                    self.assertTrue(any(all(bit > 1 or bit == value >> i & 1 for i, bit in enumerate(p)) for p in patterns),
                                    (purpose, inst, hex(value)))


class Lean(unittest.TestCase):
    def test_the_python_results_are_the_lean_results(self):
        """`Semantics` compares the same Python functions with the reference."""
        rows = []
        for f in FORMATS.values():
            for name, op in float_wide.WIDE.items():
                lean = f"(FPWide.{'fma' if op == 'fma' else 'extreme .' + op} {f.lean})"
                for _, xs, reading, n, want, fixed, exact in site_cases(f, op):
                    args = " ".join(map(str, xs))
                    env = "{ FPEnv.none with doubled := true }" if reading else "FPEnv.none"
                    rows.append((f"{lean}.run {env} {args} {n}", str(want)))
                    for call, value in ((f"{lean}.fixed {args} {n}", fixed), (f"{lean}.exact {args}", exact)):
                        rows.append((call, "none" if value is None else f"some {value}"))
        tests = [f"({a} == {b})" for a, b in rows]
        run_lean(self, text="import GMIR.FPWideRules\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(tests[k:k + 100])}] : List Bool).all id = true := by decide +kernel\n" for k in range(0, len(tests), 100)))


    def test_the_executor_gives_the_lean_results(self):
        """`fmaRun`, `fmadRun` and `extremeRun` for a target that has the extra payload 5."""
        rows = []
        # Choice 46 asks for the extra payload of the target. Both halves of FMAD use this choice.
        for f in FORMATS.values():
            x, y, z = (f.top << f.frac) | 1, 0, 0
            extra = 8 * 5 + 6
            want = (f.top << f.frac) | (1 << (f.frac - 1)) | 5
            env = rf.Env({("G_FMA:" + f.name, x, y, z): (5,), ("G_FMUL:" + f.name, x, y): (5,),
                          ("G_FADD:" + f.name, want, z): (5,), **{(key + ":" + f.name, x, x): (5,) for key in EXTREMA}})
            target = "{ FPEnv.none with extra := fun _ _ p => p == 5 }"
            self.assertEqual(rf.Fma(env, f)(x, y, z, extra), want)
            n = extra | extra << f.coins
            self.assertEqual(fmad(env, f, x, y, z, n), want)
            rows += [(f"fmaRun {target} {f.lean} {x} {y} {z} {extra}", want), (f"fmadRun {target} {f.lean} {x} {y} {z} {n}", want)]
            for op in float_wide.EXTREMA.values():
                self.assertEqual(rf.Extreme(env, op, f)(x, x, x, extra), want)
                rows.append((f"extremeRun {target} .{op} {f.lean} {x} {x} {extra}", want))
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
        self.assertEqual(undeclared(entry), {})
        self.assertEqual(undeclared(good.replace(rows, rows.split("\n", 1)[1])), {})
        for bad in (without, good.replace("liveins: $vgpr0, ", "liveins: ")):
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

    def test_no_counterexample_for_a_pair_that_is_correct_in_a_reading(self):
        tested = 0
        for name, (_, old, new, want) in CASES.items():
            if want == PROVED or name in OPEN:
                docs = dict(old=graph_of(name, old), new=graph_of(name, new))
                if region_program.model(docs) is region_float.FPProgram:
                    with self.subTest(name):
                        self.assertNotEqual(self.rows[name]["status"], REFUTED)
                        self.assertNotEqual(self.replays[name]["claim"]["status"], REFUTED)
                        tested += 1
        self.assertGreater(tested, 180)

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES) - set(REJECTED))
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
        """The checked inputs distinguish one rounding from two."""
        self.item("29B10", 0, 16)
        for name in ("fuse", "split"):
            inputs = self.inputs(name)
            bits = [inputs[f"$vgpr{k}"] for k in range(3)]
            self.assertNotEqual(ref.fma("f32", *bits), ref.fmad("f32", *bits), [hex(x) for x in bits])
        # G_TRUNC takes the low half of each physical input. Check the replayed
        # witnesses for overflow cancellation without requiring a specific model.
        for ty in ("f16", "bf16"):
            for name in ("fuse_" + ty, "split_" + ty):
                with self.subTest(name):
                    inputs = self.inputs(name)
                    bits = [inputs[f"$vgpr{k}"] & 0xffff for k in range(3)]
                    product = ref.mul(ty, *bits[:2])
                    self.assertEqual(ref.decode(ty, product)[0], "inf")
                    self.assertEqual(ref.fmad(ty, *bits), product)
                    self.assertEqual(ref.decode(ty, ref.fma(ty, *bits))[0], "num")
                    if ty == "bf16":
                        self.assertEqual(ref.decode(ty, float_wide.fused_twice(*bits))[0], "num")

    def test_29b11(self):
        self.item("29B11", 18, 10, 2)

    def test_29b12(self):
        self.item("29B12", 106, 133, 16)

    def test_29b13(self):
        """The refutation of `second_use` returns the same product and another sum."""
        self.item("29B13", 2, 4)

    @native_report.retired(native_report.DOCUMENTS)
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
        replays = {x["name"]: x for x in manifests}
        for name in NEEDS_ENVIRONMENT:
            with self.subTest(name):
                self.assertIn(rows[name]["status"], ("UNSUPPORTED", "UNKNOWN"), rows[name])
                self.assertEqual(rows[name]["status"], replays[name]["claim"]["status"])


@fx.real_library_check
class Forgery(Forged, unittest.TestCase):
    """Strict replay rejects the evidence after each change, also with new digests. Lean itself rejects the changes in `lean`."""
    cases = CASES
    texts = staticmethod(float_minmax_cases.texts)

    @native_report.retired(native_report.DOCUMENTS)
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

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_open_points(self):
        """No choice number proves the result of one reading only."""
        def other_zero(doc):
            self.step(doc, "foldWide").update(choice=1, result=0)

        def only_the_choice(doc):
            self.step(doc, "foldWide")["choice"] = 1
        self.forged("fminnum_zeros_minus_plus", "composition.json", other_zero, only_the_choice, lean=(other_zero, only_the_choice))

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_signaling_number(self):
        def quiet_nan(doc):
            self.step(doc, "foldWide").update(choice=1 << FORMATS["f32"].coins, result=0x7fc00000)

        def nan_for_a_number(doc):
            self.step(doc, "foldWide")["choice"] = 1 << FORMATS["f32"].coins
        self.forged("fminnum_signaling_left_number", "composition.json", quiet_nan, nan_for_a_number, lean=(quiet_nan, nan_for_a_number))

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_relaxation(self):
        def as_site(doc):
            step = self.step(doc, "relax")
            step["kind"] = "site"
            del step["rule"]

        def as_old(doc):
            self.step(doc, "relax")["rule"] = "old"
        self.forged("fminnum_to_fminimumnum", "composition.json", as_site, as_old)

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_operands(self):
        def other_mate(doc):
            self.step(doc, "fusedKeep")["mate"] += 1

        def other_side(doc):
            self.step(doc, "fusedKeep")["rule"] = "fusedKeepLeft"

        def as_minimum(doc):
            self.step(doc, "fusedKeep")["rule"] = "sameOperands"
        self.forged("fma_keep_f32", "composition.json", other_mate, other_side, as_minimum, lean=(other_mate, other_side))

    @native_report.retired(native_report.DOCUMENTS)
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
