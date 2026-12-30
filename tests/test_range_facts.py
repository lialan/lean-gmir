"""An operation with a range (GMIR/InRange.lean) together with contextual facts, the place of an object, floating-point
operations, memory and another order of the instructions.

The claim of such a function holds in each reading of a poison operand, and it has the range of each side: `refinesInEach_of_factBlocks`,
`RefinesInEach.reorder`, `FPProgram.RefinesInRange` and `MemoryProgram.RefinesInRange`. A function with an operand that can leave the
range gets no verdict. Only a refutation for each place of an object has no such theorem (`Program.refutesAbove`). `Refusals` needs
no Lean. The other classes run `gmir diff` and strict replay.
"""
from pathlib import Path
import tempfile
import types
import unittest
from unittest import mock

import native_report
import region_fixtures as fx
import bulk_cases
import families
import convert_cases
import float_arith_cases
import float_cases
import float_minmax_cases
import float_wide_cases
import legal_mir
import legal_pairs
import load_cases
import memory_cases
import mode_cases
import region_memory
import region_program
import region_replay
import store_cases
import test_flags
from control_cases import diamond
from fact_cases import OTHER, SMALL, constant, less
from flag_cases import PROVED, REFUTED
from mir import PARTIAL, UNDEFINED, Invalid, Unsupported, conditions, partial_text, read_rewrite
from region_core.canon import digest, loads
from region_core.contract import REFINES
from slots import each
from test_choice_production import run_texts
from test_flags import AXIOMS
from test_region_realign import NEW, OLD, ended


def build():
    """`extend_ult_*` of fact_cases.py, and a field of one bit reads the extended value.

    With the bound 128 the change needs the branch condition. Only bit 8 and higher bits show a wrong extension.
    """
    out = {}
    for kind, offset in (("register", "%n"), ("constant", "%nine")):
        for bound, value in ((128, -128), (255, -1)):
            entry = (SMALL + constant("k", "i8", value) + constant("m", "i32", 15) + constant("nine", "i32", 9)
                     + "%n:_(i32) = G_AND %y, %m\n" + less("ult", "h", "k"))
            code = [f"%w:_(i32) = G_{op} %h(i8)\n%b:_(i32) = G_UBFX %w, {offset}(i32), %one\n" for op in ("ZEXT", "SEXT")]
            expected = REFUTED if bound == 255 else PROVED
            out[f"field_{kind}_{bound}"] = *(diamond(OTHER, x, cond=entry) for x in code), expected
            # The other arm reads a choice. Facts go past a choice site too (GMIR/ChoiceFacts.lean), but not with a range.
            other, free = OTHER.replace("%y", "%free"), "%free:_(i32) = G_FREEZE %y\n"
            out[f"frozen_{kind}_{bound}"] = *(diamond(other, x, cond=free + entry) for x in code), expected
    return out


def conversions():
    """Conversion and arithmetic pairs of f16, with an unchanged operation of $vgpr1 and $vgpr2 on both sides.

    A field with an offset from a register and a product without saturation have a range, and here it always holds. A field
    with constants and a product with saturation have none. The offset of `outside` can be larger than the source.
    """
    trip, keep = float_cases.trip("f16"), float_cases.keep("f16")
    times_one, plus_zero = (float_arith_cases.binary("f16", op, x) for op, x in (
        ("G_FMUL", float_arith_cases.one("f16")), ("G_FADD", 0)))
    entry = ["%50:_(i32) = COPY $vgpr1", "%51:_(i32) = COPY $vgpr2", "%52:_(i32) = G_CONSTANT i32 15",
             "%53:_(i32) = G_CONSTANT i32 9", "%54:_(i32) = G_CONSTANT i32 1", "%55:_(i32) = G_AND %51, %52",
             "%56:_(i32) = G_AND %50, %52"]
    code = dict(register="%57:_(i32) = G_UBFX %50, %55(i32), %54", product="%57:_(i32) = G_SMULFIX %55, %56, 1",
                constant="%57:_(i32) = G_UBFX %50, %53(i32), %54", saturated="%57:_(i32) = G_SMULFIXSAT %55, %56, 1",
                outside="%57:_(i32) = G_UBFX %50, %51(i32), %54")
    out = {}
    for name, line in code.items():
        def both(lines):
            return [*entry, line, *lines, "$vgpr1 = COPY %57(i32)"]
        decided = name != "outside"
        out["fold_" + name] = both(trip), both(keep), PROVED if decided else None
        out["reverse_" + name] = both(keep), both(trip), REFUTED if decided else None
        # `x * 1.0` can give `x`. `x + 0.0` changes the sign of a negative zero.
        out["times_one_" + name] = both(times_one), both(keep), PROVED if decided else None
        out["plus_zero_" + name] = both(plus_zero), both(keep), REFUTED if decided else None
    return out


# The attribute `denormal_fpenv` and the verdict of `fold_*` of `conversions`, as in mode_cases.py (`trip_f16_*`).
MODES = dict(single=("float: preservesign", PROVED), all=("preservesign", REFUTED))


def modes():
    """The pairs `fold_*` of `conversions` in two denormal modes. A site with modes is another instruction of `FPProgram`."""
    found = conversions()
    return {f"{key}_{name}": (*found["fold_" + name][:2], None if name == "outside" else expected)
            for key, (_, expected) in MODES.items() for name in ("register", "product", "constant", "outside")}


def fused():
    """Pairs with G_FMA and the minimum and maximum operations (Phase 2.9, B3), with an unchanged operation of $vgpr3 and $vgpr4.

    One pair for each rule of GMIR/FPWideRules.lean and its refutations. `relaxed_mode` and `opposite_mode` have a denormal mode, so
    their sites are `FPInst.wideIn`. A value is (lines, expected, attribute).
    """
    entry = ["%50:_(i32) = COPY $vgpr3", "%51:_(i32) = COPY $vgpr4", "%52:_(i32) = G_CONSTANT i32 15", "%54:_(i32) = G_CONSTANT i32 1",
             "%55:_(i32) = G_AND %51, %52", "%56:_(i32) = G_AND %50, %52"]
    code = dict(register="%57:_(i32) = G_UBFX %50, %55(i32), %54", product="%57:_(i32) = G_SMULFIX %55, %56, 1",
                outside="%57:_(i32) = G_UBFX %50, %51(i32), %54")
    wide = float_wide_cases.build()
    chosen = dict(keep="fma_keep_f32", keep_left="fma_keep_left_f32", plus_zero="fma_plus_zero_f32", fuse="fuse", merge="fma_merge",
                  fold="exact_fma", new_fold="exact_separate_to_fma", self="fminnum_self", relaxed="fminnum_to_fminimumnum",
                  propagated="fminnum_to_fminimum")
    pairs = {name: (*wide[key][1:4], None) for name, key in chosen.items()}
    modes = float_minmax_cases.build()
    pairs |= {name: modes[key][1:] for name, key in dict(relaxed_mode="fminnum_mode_relaxed_flush", opposite_mode="fminnum_mode_opposite").items()}
    pairs = {name: (*([s for s in x if s.strip() != "bb.0:" and not s.strip().startswith("liveins:")] for x in sides), *rest)
             for name, (*sides, expected, mode) in pairs.items() for rest in [(expected, mode)]}
    return {f"{name}_{kind}": (*([*entry, line, *x, "$vgpr5 = COPY %57(i32)"] for x in (old, new)), None if kind == "outside" else expected, mode)
            for name, (old, new, expected, mode) in pairs.items() for kind, line in code.items()}


def integers():
    """Conversions of an integer (families/conversions.py) with an operation of $vgpr0 and $vgpr1 on both sides.

    A conversion to f32 is an expression of the program and no site. An i32 value to bf16 is a site of `FPProgram`. The operands of
    the field and of the product are always in the range.
    """
    head = ["%0:_(i32) = COPY $vgpr0", "%50:_(i32) = COPY $vgpr1", "%51:_(i32) = G_CONSTANT i32 15", "%52:_(i32) = G_CONSTANT i32 1",
            "%53:_(i32) = G_AND %50, %51", "%54:_(i32) = G_AND %0, %51"]
    code = dict(register="%57:_(i32) = G_UBFX %0, %53(i32), %52", product="%57:_(i32) = G_SMULFIX %53, %54, 1")
    site = [[f"%7:_(bf16) = G_{sign}ITOFP %0(i32)", "%9:_(i32) = G_ZEXT %7(bf16)"] for sign in "SU"]
    pairs = {f"{name}_{mask}": (*([x for x in side if "$vgpr" not in x] for side in convert_cases.bounded(
        "U", convert_cases.masked(mask))), expected) for name, mask, expected in (("trip", 0xFFFFFF, PROVED), ("trip", 0x1FFFFFF, REFUTED))}
    out = {}
    for name, line in code.items():
        for kind, (old, new, expected) in pairs.items():
            out[f"{kind}_{name}"] = *([*head, line, *lines, f"$vgpr4 = COPY {result}(i32)", "$vgpr1 = COPY %57(i32)"]
                                      for lines, result in ((old, "%9"), (new, "%7"))), expected
        out["site_" + name] = *([*head, line, *lines, "$vgpr4 = COPY %9(i32)", "$vgpr1 = COPY %57(i32)"] for lines in site), REFUTED
    return out


def memory():
    """A store of %x to the address %p with another calculation of the address, and a store of another value.

    Both sides return the same operation of %x and %y. Only the offset of `outside` can leave the range. The pairs `extend` and `sign`
    load one byte: a load without a rule for the high bits and a mask against G_ZEXTLOAD, and G_ZEXTLOAD against G_SEXTLOAD.
    `forward` and `path` read a stored value again, in the same block and after a branch. `path` gives another value.
    """
    entry = "%fifteen = 15\n%nine = 9\n%one = 1\n%left:_(i32) = G_AND %x, %fifteen\n%right:_(i32) = G_AND %y, %fifteen\n"
    code = dict(register="%r:_(i32) = G_UBFX %x, %right(i32), %one\n", product="%r:_(i32) = G_SMULFIX %left, %right, 1\n",
                constant="%r:_(i32) = G_UBFX %x, %nine(i32), %one\n", saturated="%r:_(i32) = G_SMULFIXSAT %left, %right, 1\n",
                outside="%r:_(i32) = G_UBFX %x, %y(i32), %one\n")
    out = {}
    for name, line in code.items():
        for kind, old, new, expected in (("address", "%at = %p + 0\nstore i32 %x, %at", "store i32 %x, %p", PROVED),
                                         ("value", "store i32 %x, %p", "store i32 %y, %p", REFUTED)):
            sides = [memory_cases.lines(entry + line + x) for x in (old, new)]
            out[f"{kind}_{name}"] = *sides, expected if name != "outside" else None
        # A load with free high bits has too many executions for a search of a counterexample, so `sign` starts from G_ZEXTLOAD.
        for kind, old, new, expected in (("extend", "%w = load i32 s8 %p\n%v = and i32 %w, 255", "zload", PROVED),
                                         ("sign", "%v = zload i32 s8 %p", "sload", REFUTED)):
            sides = [load_cases.lines(entry + line.replace("%r:", "%u:") + x + "\n%r = xor i32 %u, %v")
                     for x in (old, f"%v = {new} i32 s8 %p")]
            out[f"{kind}_{name}"] = *sides, expected if name != "outside" else None
        before, after = entry + line.replace("%r:", "%u:") + "store i32 %x, %p\n", "\n%r = xor i32 %u, %v"
        for kind, shape, copied, expected in (("forward", "{before}{after}", "%x", PROVED), ("path", store_cases.PATH, "%y", REFUTED)):
            sides = [store_cases.lines(shape.format(before=(store_cases.ANY if kind == "path" else "") + before,
                                                    inside="%w:_(i32) = G_ADD %x, %y", after=x + after))
                     for x in ("%v = load i32 %p", f"%v:_(i32) = COPY {copied}")]
            out[f"{kind}_{name}"] = *sides, expected if name != "outside" else None
    return out


def transfers():
    """Copies (GMIR/MemoryBulk.lean) and an unused choice (GMIR/MemoryUnread.lean) with the same operation of %x and %y on both sides.

    G_MEMCPY has a test, so the proof of `copy` has two cases for the rest of the block (`EachMemoryBlock.cases`). G_MEMMOVE permits
    more entry states. The old side of `idle` has 2 ^ 128 results of a value that nobody reads (`refutedInRange_without`).
    In `overlap`, the ranges of the copy have a part in common for each address (`EachMemoryBlock.overlap`). In `masked`, the reader
    ignores 2 ^ 24 results of a load (`refutedInRange_through`).
    """
    entry = "%fifteen = 15\n%nine = 9\n%one = 1\n%left:_(i32) = G_AND %x, %fifteen\n%right:_(i32) = G_AND %y, %fifteen\n"
    code = dict(register="%r:_(i32) = G_UBFX %x, %right(i32), %one\n", product="%r:_(i32) = G_SMULFIX %left, %right, 1\n",
                constant="%r:_(i32) = G_UBFX %x, %nine(i32), %one\n", outside="%r:_(i32) = G_UBFX %x, %y(i32), %one\n")
    copy, idle = "copy 8 %p, %q, align 4 4", "%idle:_(<4 x i32>) = G_IMPLICIT_DEF\n"
    near = "%near = %p + 4\ncopy 8 %near, %p, align 4 4"
    masked = "%v = load i32 s8 %p\n%m = and i32 %v, 255\nstore i32 %m, %q"
    pairs = dict(copy=(copy, bulk_cases.words(2), PROVED), move=("move" + copy[4:], copy, REFUTED),
                 idle=(idle + "store i32 %x, %p", "store i32 %y, %p", REFUTED),
                 overlap=(near, near + "\nstore i32 %y, %p", PROVED),
                 masked=(masked, "%m = sload i32 s8 %p\nstore i32 %m, %q", REFUTED))
    return {f"{kind}_{name}": (*(bulk_cases.lines(entry + line + x) for x in sides), None if name == "outside" else expected)
            for kind, (*sides, expected) in pairs.items() for name, line in code.items()}


def orders():
    """The pair of test_region_realign.py that needs another order of the block, with an unchanged operation of %x and %y.

    A product has a rounding direction, which is a choice. So `region_plan` composes this pair, and its windows need no other
    order. The claim then has the range. The offset of `outside` can leave it.
    """
    code = dict(register="%n = G_AND %y, #15\n%u = G_UBFX %x, %n(i32), #1\n",
                product="%n = G_AND %y, #15\n%m = G_AND %x, #15\n%u = G_SMULFIX %n, %m, 1\n",
                constant="%u = G_UBFX %x, #9(i32), #1\n", outside="%u = G_UBFX %x, %y(i32), #1\n")
    return {name: (*(ended(line + x, "%r %s %u") for x in (OLD, NEW)), None if name == "outside" else PROVED)
            for name, line in code.items()}


def graphs(text=None, choice=""):
    """Both sides of a function, by default of an unchanged one. The code `choice` gives %f, and then the field reads %f."""
    code = build()["field_register_128"][0]
    if choice:
        code = diamond(OTHER, choice + "%b:_(i32) = G_UBFX %f, %y(i32), %one\n")
    text = text or fx.module({"f": code})
    return {side: region_replay.project(text, "f", side)[2].doc for side in ("old", "new")}


class Refusals(unittest.TestCase):
    def test_a_refutation_for_each_place_and_a_range_is_refused(self):
        family = types.SimpleNamespace(refutation=lambda *args: True)
        ends = {s: region_program.stop("returns") for s in ("old", "new")}
        contract = dict(conclusion=REFINES, entry=dict(inputs=[dict(location=f"$vgpr{k}", type="i32") for k in (0, 1)]))
        sides = graphs()
        with mock.patch.object(families, "FAMILIES", [family]), \
                self.assertRaisesRegex(region_program.Unsupported, "unspecified-result: a refutation for each value"):
            region_program.render_refutation(sides, {"$vgpr0": 128, "$vgpr1": 8}, ends, contract)

    def test_no_claim_without_a_proof_of_the_range(self):
        """The renderers read no evidence for the range. They calculate it again, for a claim and for a refutation."""
        ends = dict(old=dict(kind="returns", fuel=1, every=True), new=dict(kind="returns", coins=[[0] * 16]))
        contract = dict(conclusion=REFINES, entry=dict(inputs=[dict(location=f"$vgpr{k}", type="i32") for k in range(3)]))
        sides = graphs(fx.module({"f": conversions()["fold_outside"][0]}, legalized=False))
        self.assertTrue(region_program.model(sides).FLOATS)
        doc = dict(conclusion=REFINES, graphs={s: digest(g) for s, g in sides.items()}, blocks=[], names=dict(new=None))
        rows = [region_replay.project(memory_cases.module({"f": x}), "f", s)[2].doc
                for x, s in zip(memory()["value_outside"], ("old", "new"))]
        part = dict(region_memory.memory_contract(rows, ()), layout=region_memory.LAYOUT, addressSpaces=[])
        both, request = dict(old=rows[0], new=rows[1]), dict(conclusion=REFINES, memory=part, entry=contract["entry"])
        request["machines"] = {s: dict(abi="abstract-physical-copies") for s in both}
        calls = dict(
            float_claim=lambda: region_program.render(doc, sides, {}),
            float_refutation=lambda: region_program.render_refutation(sides, {f"$vgpr{k}": 1 for k in range(3)}, ends, contract),
            memory_claim=lambda: region_memory.render(
                dict(model=digest(part), graphs={s: digest(g) for s, g in both.items()}), both, request),
            memory_ranges=lambda: region_memory.range_lines(region_memory.programs(both, request)[0]))
        for name, call in calls.items():
            with self.subTest(name), self.assertRaisesRegex(
                    region_program.Unsupported, "unspecified-result: no proof that each operand of G_UBFX is in the range"):
                call()

    def test_a_memory_step_with_a_partial_operation(self):
        """Only the rule `pair` has a theorem for an operation of the new side that has no result for some operands."""
        field = 32, 7, ("op", "G_UBFX", 32, [("in", k, 32) for k in (1, 2, 3)])
        self.assertIn(".pair", region_memory.in_each_reading("pair", "x", dict(old=[field], new=[field]), "t l m"))
        self.assertIn(".plain", region_memory.in_each_reading("oldOnly", "x", dict(old=[field], new=[]), ""))
        for rule in ("newOnly", "again", "certified"):
            with self.subTest(rule), self.assertRaisesRegex(region_program.Unsupported, "unspecified-result: the memory step " + rule):
                region_memory.in_each_reading(rule, "x", dict(old=[], new=[field]), "")

    def test_the_first_lines_have_one_order(self):
        """`undefined division`, `partial results`, `given N`. Another order, or a missing first or second line, is no statement."""
        body = ("inputs %x:_(i8), %y:_(i8)\n%c:_(i1) = G_ICMP intpred(ult), %x, i8 4\n%q:_(i8) = G_UDIV %x, %y\n"
                "%r:_(i8) = G_UBFX %q, %y, i8 1\nret %c, %r\n=>\n%q:_(i8) = G_UDIV %x, %y\n"
                "%r:_(i8) = G_UBFX %q, %y, i8 1\nret i1 true, %r\n")
        head = [UNDEFINED, PARTIAL, "given 1"]
        text = "\n".join(head) + "\n" + body
        read_rewrite(text)
        read_rewrite(text, reverse=True)
        self.assertEqual((conditions(text), partial_text(text)), ((True, 1), True))
        for wrong in (head[1:], [head[0], head[2]], [head[1], head[0], head[2]], [head[0], head[2], head[1]]):
            with self.subTest(wrong), self.assertRaises((Invalid, Unsupported)):
                read_rewrite("\n".join(wrong) + "\n" + body)


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = types.SimpleNamespace(build=build)
    SHARDS = 1
    UNDECIDED = ("PROVED", "REGIONS_REFUTED", "REGIONS_PROVED", "UNKNOWN", "UNSUPPORTED")

    def test_the_verdicts_agree_with_langref(self):
        """The sign bit can change a higher field only when the bound admits negative bytes."""
        for name, (_, _, expected) in self.cases.items():
            _, kind, bound = name.split("_")
            with self.subTest(name):
                if expected == REFUTED:
                    given = self.rows[name]["function"]["inputs"]
                    x = given["$vgpr0"] & 255
                    n = given["$vgpr1"] & 15 if kind == "register" else 9
                    self.assertLess(x, int(bound))
                    self.assertGreaterEqual(x, 128)
                    self.assertGreaterEqual(n, 8)
                else:
                    self.assertLessEqual(int(bound), 128)

    @native_report.retired("the theorem names RefinesInRangeOn and RefutedInRangeOn")
    def test_the_claims_name_the_range(self):
        for name, kind in (("field_register_255", "GMIR.Program.RefutedInRange"), ("field_constant_128", "GMIR.Program.Refines"),
                           ("field_register_128", "GMIR.Program.RefinesInRange"),
                           ("frozen_register_128", "GMIR.ChoiceProgram.RefinesInRange"),
                           ("frozen_register_255", "GMIR.ChoiceProgram.RefutedInRange"),
                           ("frozen_constant_128", "GMIR.ChoiceProgram.Refines")):
            with self.subTest(name):
                self.assertIn(kind + "On ", self.rows[name]["function"]["theorem"])


class Combined(legal_pairs.Verified, native_report.Gaps):
    """Run the pairs. Each class has its own test, because a tool can list the tests of a file by class.

    A pair with an operand that can leave its range gets no verdict. The claim of each other pair with such an
    operation has the range."""
    REASON = "unspecified-result: "
    CLAIM = "Program"
    RANGED = ("register", "product")
    SHARDS = 2      # Parallel runs of `gmir diff` and of strict replay.

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.cases, cls.root = cls.build(), Path(tmp.name)
        pairs = list(cls.cases.items())
        parts = each(lambda k: cls.run_cases(cls.root / f"run{k}", dict(pairs[k::cls.SHARDS])), range(cls.SHARDS))
        cls.rows = {n: row for rows, _ in parts for n, row in rows.items()}
        cls.replays = {x["name"]: x for _, found in parts for x in found}
        cls.without_gaps({n: c[2] for n, c in cls.cases.items()})

    def check(self):
        self.assertEqual((set(self.rows), set(self.replays)), (set(self.cases), set(self.cases)))
        for name, (_, _, expected, *_) in self.cases.items():
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                function = row.get("function") or {}
                self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", row["status"]))
                if expected is None or name in self.gaps:
                    self.assertNotIn(row["status"], (PROVED, REFUTED))
                    self.assertNotIn(function.get("status"), (PROVED, REFUTED))
                    self.assertFalse(again.get("function"))
                    self.assertTrue(row["reason"])
                    continue
                self.assertEqual((row["status"], row["scope"], again["function"]["status"]), (expected, "Function", expected), row)
                self.assertEqual(function["axioms"], AXIOMS)
                self.assertRegex(function["theorem"], r"^¬?beforeP\.Refines\b" if expected == PROVED else r"^(¬beforeP\.Refines|beforeP\.Refuted)\b")


@fx.real_library_check
class Conversions(Combined, unittest.TestCase):
    CLAIM, PLAIN = "GMIR.FPProgram", {PROVED: "Refines", REFUTED: "Refuted"}
    build = staticmethod(conversions)

    @staticmethod
    def run_cases(here, cases):
        return run_texts(here, [legal_pairs.text({n: c[side] for n, c in cases.items()}) for side in (0, 1)])

    def test_the_verdicts(self):
        self.check()


@fx.real_library_check
class Modes(Combined, unittest.TestCase):
    CLAIM, PLAIN = Conversions.CLAIM, Conversions.PLAIN
    build = staticmethod(modes)

    @staticmethod
    def run_cases(here, cases):
        def text(side):
            return mode_cases.moded({n: (legal_mir.valid(c[side]), MODES[n.split("_")[0]][0]) for n, c in cases.items()})
        return run_texts(here, [legal_pairs.declare(text(side)) for side in (0, 1)])

    def test_the_verdicts(self):
        self.check()


@fx.real_library_check
class Fused(Combined, unittest.TestCase):
    """The rules of GMIR/FPWideRules.lean in each reading (`FPEach.sites` of GMIR/FPReading.lean)."""
    SHARDS = 3
    CLAIM, PLAIN = Conversions.CLAIM, Conversions.PLAIN
    build = staticmethod(fused)

    @staticmethod
    def run_cases(here, cases):
        def text(side):
            return mode_cases.moded({n: (legal_mir.valid(c[side]), c[3]) for n, c in cases.items()})
        return run_texts(here, [legal_pairs.declare(text(side)) for side in (0, 1)])

    def test_the_verdicts(self):
        self.check()


@fx.real_library_check
class Integers(Combined, unittest.TestCase):
    build = staticmethod(integers)
    run_cases = Conversions.run_cases

    def test_the_verdicts(self):
        self.check()


@fx.real_library_check
class Memory(Combined, unittest.TestCase):
    SHARDS = 5
    CLAIM, PLAIN = "GMIR.MemoryProgram", {PROVED: "Refines", REFUTED: "Refines"}
    build = staticmethod(memory)

    @staticmethod
    def run_cases(here, cases):
        return run_texts(here, [legal_pairs.declare(memory_cases.module({n: c[side] for n, c in cases.items()})) for side in (0, 1)])

    def test_the_verdicts(self):
        self.check()


@fx.real_library_check
class Transfers(Memory):
    SHARDS = 4
    build = staticmethod(transfers)


@fx.real_library_check
class Orders(Combined, unittest.TestCase):
    PLAIN = {PROVED: "Refines"}
    build = staticmethod(orders)
    run_cases = Conversions.run_cases

    def test_the_verdicts(self):
        self.check()

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_claim_with_a_range_can_use_another_order(self):
        for name, theorem, scheduled in (("constant", "GMIR.Program.RefinesOn ", True), ("register", "GMIR.Program.RefinesInRangeOn ", True),
                                         ("product", "ChoiceProgram.RefinesInRangeOn ", False)):
            with self.subTest(name):
                path, = self.root.glob(f"run*/out/evidence/*-{name}/composition.json")
                self.assertEqual("schedule" in loads(path.read_bytes()), scheduled)
                self.assertIn(theorem, self.rows[name]["function"]["theorem"])


if __name__ == "__main__":
    unittest.main()
