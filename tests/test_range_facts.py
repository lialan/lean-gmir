"""An operation with a range (GMIR/InRange.lean) together with contextual facts, the place of an object, floating-point
operations, memory and another order of the instructions.

`Program.refinesInEach_of_factBlocks` and `Program.RefinesInEach.reorder` (GMIR/Reading.lean) join facts and another order with
the readings of a poison operand. No theorem does that for a program with choices. `FPProgram.Refines` and
`MemoryProgram.Refines` say nothing about the readings of a poison operand or about the range, and `Program.refutesAbove`,
`FPProgram.refutes` and `MemoryProgram.refutes` examine no operand. So the checker must refuse these combinations. `Refusals`
needs no Lean. The other classes run `gmir diff` and strict replay.
"""
from pathlib import Path
import tempfile
import types
import unittest
from unittest import mock

import region_fixtures as fx
import families
import convert_cases
import float_arith_cases
import float_cases
import load_cases
import memory_cases
import region_compose
import region_memory
import region_program
import region_replay
import test_flags
from control_cases import diamond
from fact_cases import OTHER, SMALL, constant, less
from flag_cases import PROVED, REFUTED, VALID
from mir import PARTIAL, UNDEFINED, Invalid, Unsupported, conditions, partial_text, read_rewrite
from region_core.canon import digest, loads
from region_core.contract import REFINES
from slots import slot
from test_choice_production import run_pairs, run_texts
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
            # The correct pair with an operation that has a range needs facts in each reading. The tool does not have to prove it.
            expected = REFUTED if bound == 255 else VALID if kind == "register" else PROVED
            out[f"field_{kind}_{bound}"] = *(diamond(OTHER, x, cond=entry) for x in code), expected
            # The other arm reads a choice. Facts go past a choice site too (GMIR/ChoiceFacts.lean), but not with a range.
            other, free = OTHER.replace("%y", "%free"), "%free:_(i32) = G_FREEZE %y\n"
            out[f"frozen_{kind}_{bound}"] = *(diamond(other, x, cond=free + entry) for x in code), expected
    return out


def conversions():
    """Conversion and arithmetic pairs of f16, with an unchanged operation of $vgpr1 and $vgpr2 on both sides.

    A field with an offset from a register and a product without saturation have a range, and here it always holds. A field
    with constants and a product with saturation have none, so the verdict of the floating-point pair stays.
    """
    trip, keep = float_cases.trip("f16"), float_cases.keep("f16")
    times_one, plus_zero = (float_arith_cases.binary("f16", op, x) for op, x in (
        ("G_FMUL", float_arith_cases.one("f16")), ("G_FADD", 0)))
    entry = ["%50:_(i32) = COPY $vgpr1", "%51:_(i32) = COPY $vgpr2", "%52:_(i32) = G_CONSTANT i32 15",
             "%53:_(i32) = G_CONSTANT i32 9", "%54:_(i32) = G_CONSTANT i32 1", "%55:_(i32) = G_AND %51, %52",
             "%56:_(i32) = G_AND %50, %52"]
    code = dict(register="%57:_(i32) = G_UBFX %50, %55(i32), %54", product="%57:_(i32) = G_SMULFIX %55, %56, 1",
                constant="%57:_(i32) = G_UBFX %50, %53(i32), %54", saturated="%57:_(i32) = G_SMULFIXSAT %55, %56, 1")
    out = {}
    for name, line in code.items():
        def both(lines):
            return [*entry, line, *lines, "$vgpr1 = COPY %57(i32)"]
        decided = name in ("constant", "saturated")
        out["fold_" + name] = both(trip), both(keep), PROVED if decided else None
        out["reverse_" + name] = both(keep), both(trip), REFUTED if decided else None
        # `x * 1.0` can give `x`. `x + 0.0` changes the sign of a negative zero.
        out["times_one_" + name] = both(times_one), both(keep), PROVED if decided else None
        out["plus_zero_" + name] = both(plus_zero), both(keep), REFUTED if decided else None
    return out


def integers():
    """Conversions of an integer (families/conversions.py) with an operation of $vgpr0 and $vgpr1 on both sides.

    A conversion to f32 is an expression of the program and no site, so the claim with the range stays possible. An i32 value to
    bf16 is a site of `FPProgram`. The operands of the field and of the product are always in the range.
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
        out["site_" + name] = *([*head, line, *lines, "$vgpr4 = COPY %9(i32)", "$vgpr1 = COPY %57(i32)"] for lines in site), None
    return out


# The operations of `memory`, and if a claim about each one needs no range.
DECIDED = dict(register=False, product=False, constant=True, saturated=True)


def memory():
    """A store of %x to the address %p with another calculation of the address, and a store of another value.

    Both sides return the same operation of %x and %y. The operands are always in the range. The pairs `extend` and `sign`
    load one byte: a load without a rule for the high bits and a mask against G_ZEXTLOAD, and G_ZEXTLOAD against G_SEXTLOAD.
    """
    entry = "%fifteen = 15\n%nine = 9\n%one = 1\n%left:_(i32) = G_AND %x, %fifteen\n%right:_(i32) = G_AND %y, %fifteen\n"
    code = dict(register="%r:_(i32) = G_UBFX %x, %right(i32), %one\n", product="%r:_(i32) = G_SMULFIX %left, %right, 1\n",
                constant="%r:_(i32) = G_UBFX %x, %nine(i32), %one\n", saturated="%r:_(i32) = G_SMULFIXSAT %left, %right, 1\n")
    out = {}
    for name, line in code.items():
        for kind, old, new, expected in (("address", "%at = %p + 0\nstore i32 %x, %at", "store i32 %x, %p", PROVED),
                                         ("value", "store i32 %x, %p", "store i32 %y, %p", REFUTED)):
            sides = [memory_cases.lines(entry + line + x) for x in (old, new)]
            out[f"{kind}_{name}"] = *sides, expected if DECIDED[name] else None
        # A load with free high bits has too many executions for a search of a counterexample, so `sign` starts from G_ZEXTLOAD.
        for kind, old, new, expected in (("extend", "%w = load i32 s8 %p\n%v = and i32 %w, 255", "zload", PROVED),
                                         ("sign", "%v = zload i32 s8 %p", "sload", REFUTED)):
            sides = [load_cases.lines(entry + line.replace("%r:", "%u:") + x + "\n%r = xor i32 %u, %v")
                     for x in (old, f"%v = {new} i32 s8 %p")]
            out[f"{kind}_{name}"] = *sides, expected if DECIDED[name] else None
    return out


def orders():
    """The pair of test_region_realign.py that needs another order of the block, with an unchanged operation of %x and %y.

    A field with an offset from a register has a range and no choice, so the claim has the range and another order. A product has
    a rounding direction, which is a choice. So `region_plan` composes this pair, and its windows need no other order. The claim
    then has the range.
    """
    code = dict(register="%n = G_AND %y, #15\n%u = G_UBFX %x, %n(i32), #1\n",
                product="%n = G_AND %y, #15\n%m = G_AND %x, #15\n%u = G_SMULFIX %n, %m, 1\n",
                constant="%u = G_UBFX %x, #9(i32), #1\n")
    return {name: (*(ended(line + x, "%r %s %u") for x in (OLD, NEW)), PROVED) for name, line in code.items()}


def graphs(text=None, choice=""):
    """Both sides of a function, by default of an unchanged one. The code `choice` gives %f, and then the field reads %f."""
    code = build()["field_register_128"][0]
    if choice:
        code = diamond(OTHER, choice + "%b:_(i32) = G_UBFX %f, %y(i32), %one\n")
    text = text or fx.module({"f": code})
    return {side: region_replay.project(text, "f", side)[2].doc for side in ("old", "new")}


class Refusals(unittest.TestCase):
    def test_a_composition_with_facts_a_range_and_a_choice_is_refused(self):
        sides = graphs(choice="%f:_(i32) = G_FREEZE %x\n")
        self.assertTrue(region_program.programs(sides)["old"].CHOICES)
        doc = dict(conclusion=REFINES, graphs={s: digest(g) for s, g in sides.items()}, blocks=[], facts=[], contexts=[])
        with self.assertRaisesRegex(region_program.Unsupported, "unspecified-result: contextual facts"):
            region_program.render(doc, sides, {})
        # The theorem with facts for a program with choices has no range either.
        sides = graphs(fx.module({"f": build()["frozen_register_128"][0]}))
        self.assertTrue(region_program.model(sides).CHOICES)
        with self.assertRaisesRegex(region_program.Unsupported, "unspecified-result: contextual facts"):
            region_program.render(dict(doc, graphs={s: digest(g) for s, g in sides.items()}), sides, {})

    def test_a_refutation_for_each_place_and_a_range_is_refused(self):
        family = types.SimpleNamespace(refutation=lambda *args: True)
        ends = {s: region_program.stop("returns") for s in ("old", "new")}
        contract = dict(conclusion=REFINES, entry=dict(inputs=[dict(location=f"$vgpr{k}", type="i32") for k in (0, 1)]))
        sides = graphs()
        with mock.patch.object(families, "FAMILIES", [family]), \
                self.assertRaisesRegex(region_program.Unsupported, "unspecified-result: a refutation for each value"):
            region_program.render_refutation(sides, {"$vgpr0": 128, "$vgpr1": 8}, ends, contract)

    def test_a_conversion_and_a_range_are_refused(self):
        """Each kind of a range, for a claim and for a refutation. The other two operations pass this check."""
        ends = dict(old=dict(kind="returns", fuel=1, every=True), new=dict(kind="returns", coins=[[0] * 16]))
        contract = dict(conclusion=REFINES, entry=dict(inputs=[dict(location=f"$vgpr{k}", type="i32") for k in range(3)]))
        for name, code, expected in ((n, x, c[2]) for n, c in conversions().items() for x in c[:2]):
            sides = graphs(fx.module({"f": code}, legalized=False))
            doc = dict(conclusion=REFINES, graphs={s: digest(g) for s, g in sides.items()}, blocks=[],
                       names=dict(new=None))
            for call in (lambda: region_program.render(doc, sides, {}),
                         lambda: region_program.render_refutation(sides, {f"$vgpr{k}": 1 for k in range(3)}, ends, contract)):
                with self.subTest(name):
                    if region_program.model(sides).FLOATS and expected is None:
                        with self.assertRaisesRegex(region_program.Unsupported, "unspecified-result: a (function|refutation of a function) with a floating-point site"):
                            call()
                    else:
                        try:
                            call()
                        except region_program.Unsupported as exc:
                            self.fail(exc)
                        except ValueError:
                            pass    # The document has no names.

    def test_memory_and_a_range_are_refused(self):
        """Each kind of a range. A claim and a refutation both start with `region_memory.programs`."""
        for name, (old, new, expected) in memory().items():
            rows = [region_replay.project(memory_cases.module({"f": x}), "f", s)[2].doc for x, s in ((old, "old"), (new, "new"))]
            part = dict(region_memory.memory_contract(rows, ()), layout=region_memory.LAYOUT, addressSpaces=[])
            sides, request = dict(old=rows[0], new=rows[1]), dict(conclusion=REFINES, memory=part)
            doc = dict(model=digest(part), graphs={s: digest(g) for s, g in sides.items()})
            with self.subTest(name):
                if expected:
                    self.assertEqual(set(region_memory.programs(sides, request)[0]), {"old", "new"})
                    continue
                for call in (lambda: region_memory.render(doc, sides, request),
                             lambda: region_memory.render_refutation(sides, {}, {}, {}, request)):
                    with self.assertRaisesRegex(region_program.Unsupported, "unspecified-result: a function with memory"):
                        call()

    def test_another_order_a_range_and_a_choice_are_refused(self):
        """Neither the composer nor the renderer accepts another order then. Without a choice, the theorem is about each reading."""
        for choice in ("", "%q = G_FREEZE %y\n"):
            for name, code in dict(register="%u = G_UBFX %x, %n(i32), #1", constant="%u = G_UBFX %x, #9(i32), #1").items():
                sides = graphs(fx.module({"f": ended(f"%n = G_AND %y, #15\n{choice}{code}\n%s = G_ADD %x, %y", "%u %s")}))
                size = len(sides["old"]["instrs"])
                coverage = dict(deletions=[], contextBlocks=[dict(map="parallel", oldNodes=[[0, size]], newNodes=[[0, size]])])
                doc = region_compose.compose(sides, coverage, [])
                theorem = region_program.render(doc, sides, {})[2]
                rows = {s: [list(range(len(insts))) for insts, _ in p.blocks] for s, p in region_program.programs(sides).items()}
                with self.subTest(name, choice=bool(choice)):
                    self.assertIn("ChoiceProgram." if choice else "GMIR.Program.", theorem)
                    self.assertEqual("RefinesInRange" in theorem, name == "register")
                    if name == "constant" or not choice:
                        source, _, again = region_program.render(dict(doc, schedule=rows), sides, {})
                        self.assertEqual(again, theorem)
                        kind = "RefinesInEach" if name == "register" else "Refines"
                        self.assertIn(f"Program.{kind}.reorder topSteps ", source)
                        continue
                    with self.assertRaisesRegex(region_compose.Failure, "choices and an operation that has a range"):
                        region_compose.Composer(sides, coverage, [], scheduled=True)
                    for value in (rows, None):
                        with self.assertRaisesRegex(region_program.Unsupported, "unspecified-result: another order .* with choices"):
                            region_program.render(dict(doc, schedule=value), sides, {})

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
class Production(test_flags.Pairs, unittest.TestCase):
    CASES = types.SimpleNamespace(build=build)
    SHARDS = 1
    UNDECIDED = ("PROVED", "REGIONS_REFUTED", "REGIONS_PROVED", "UNKNOWN", "UNSUPPORTED")

    def test_the_verdicts_agree_with_langref(self):
        """Compare the two extensions of each byte below the bound, and one bit of them."""
        for name, (_, _, expected) in self.cases.items():
            _, kind, bound = name.split("_")
            offsets = range(16) if kind == "register" else [9]
            bad = [(x, n) for x in range(int(bound)) for n in offsets if x >> n & 1 != (x - (x >> 7 << 8)) >> n & 1]
            with self.subTest(name):
                self.assertEqual(bool(bad), expected == REFUTED)
                if expected == REFUTED:
                    given = self.rows[name]["function"]["inputs"]
                    self.assertIn((given["$vgpr0"] & 255, given["$vgpr1"] & 15 if kind == "register" else 9), bad)

    def test_the_claims_name_the_range(self):
        for name, kind in (("field_register_255", "GMIR.Program.RefutedInRange"), ("field_constant_128", "GMIR.Program.Refines"),
                           ("frozen_register_255", "GMIR.ChoiceProgram.RefutedInRange"),
                           ("frozen_constant_128", "GMIR.ChoiceProgram.Refines")):
            with self.subTest(name):
                self.assertIn(kind + " ", self.rows[name]["function"]["theorem"])


class Combined:
    """Run the pairs. A pair whose range has no theorem gets no verdict, and each other pair keeps its verdict."""
    REASON = "unspecified-result: "
    THEOREMS = {}

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.cases, cls.root = cls.build(), Path(tmp.name) / "run"
        with slot():
            cls.rows, found = cls.run_cases(cls.root, {n: c[:2] for n, c in cls.cases.items()})
        cls.replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in found}

    def test_the_range_removes_the_verdict(self):
        for name, (_, _, expected) in self.cases.items():
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                function = row.get("function") or {}
                self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", row["status"]))
                if expected is None:
                    self.assertNotIn(row["status"], (PROVED, REFUTED))
                    self.assertNotIn(function.get("status"), (PROVED, REFUTED))
                    self.assertFalse(again.get("function"))
                    self.assertIn(self.REASON, str(row))
                    continue
                self.assertEqual((row["status"], row["scope"], again["function"]["status"]), (expected, "Function", expected), row)
                self.assertEqual(function["axioms"], AXIOMS)
                self.assertIn(self.THEOREMS[expected], function["theorem"])


@fx.real_library_check
class Conversions(Combined, unittest.TestCase):
    THEOREMS = {PROVED: "FPProgram.Refines", REFUTED: "FPProgram.Refuted"}
    build = staticmethod(conversions)

    @staticmethod
    def run_cases(here, cases):
        return run_pairs(here, cases, legalized=False)


@fx.real_library_check
class Integers(Combined, unittest.TestCase):
    THEOREMS = {PROVED: "Program.RefinesInRange", REFUTED: "Program.RefutedInRange"}
    build = staticmethod(integers)
    run_cases = Conversions.run_cases


@fx.real_library_check
class Memory(Combined, unittest.TestCase):
    THEOREMS = {PROVED: "GMIR.MemoryProgram.Refines", REFUTED: "¬ GMIR.MemoryProgram.Refines"}
    build = staticmethod(memory)

    @staticmethod
    def run_cases(here, cases):
        return run_texts(here, [memory_cases.module({n: c[side] for n, c in cases.items()}) for side in (0, 1)])


@fx.real_library_check
class Orders(Combined, unittest.TestCase):
    THEOREMS = {PROVED: "Program.Refines"}
    build, run_cases = staticmethod(orders), staticmethod(run_pairs)

    def test_a_claim_with_a_range_and_a_choice_uses_no_other_order(self):
        for name, theorem, scheduled in (("constant", "GMIR.Program.Refines ", True), ("register", "GMIR.Program.RefinesInRange ", True),
                                         ("product", "ChoiceProgram.RefinesInRange ", False)):
            with self.subTest(name):
                path, = self.root.glob(f"out/evidence/*-{name}/composition.json")
                self.assertEqual("schedule" in loads(path.read_bytes()), scheduled)
                self.assertIn(theorem, self.rows[name]["function"]["theorem"])


if __name__ == "__main__":
    unittest.main()
