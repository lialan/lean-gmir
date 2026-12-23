"""An operation with a range (GMIR/InRange.lean) together with contextual facts, the place of an object and conversions.

`Program.refinesInEach_of_factBlocks` (GMIR/Reading.lean) joins facts with the readings of a poison operand. No theorem does
that for a program with choices. `FPProgram.Refines` says nothing about the readings of a poison operand or about the range, and
`Program.refutesAbove` and `FPProgram.refutes` examine no operand. So the checker must refuse these combinations. `Refusals`
needs no Lean. `Production` and `Conversions` run `gmir diff` and strict replay.
"""
from pathlib import Path
import tempfile
import types
import unittest
from unittest import mock

import region_fixtures as fx
import families
import float_cases
import region_program
import region_replay
import test_flags
from control_cases import diamond
from fact_cases import OTHER, SMALL, constant, less
from flag_cases import PROVED, REFUTED, VALID
from mir import PARTIAL, UNDEFINED, Invalid, Unsupported, conditions, partial_text, read_rewrite
from region_core.canon import digest
from region_core.contract import REFINES
from slots import slot
from test_choice_production import run_pairs
from test_flags import AXIOMS


def build():
    """`extend_ult_*` of fact_cases.py, and a field of one bit reads the extended value.

    With the bound 128 the change needs the branch condition. Only bit 8 and higher bits show a wrong extension.
    """
    out = {}
    for kind, offset in (("register", "%n"), ("constant", "%nine")):
        for bound, value in ((128, -128), (255, -1)):
            entry = (SMALL + constant("k", "i8", value) + constant("m", "i32", 15) + constant("nine", "i32", 9)
                     + "%n:_(i32) = G_AND %y, %m\n" + less("ult", "h", "k"))
            sides = [diamond(OTHER, f"%w:_(i32) = G_{op} %h(i8)\n%b:_(i32) = G_UBFX %w, {offset}(i32), %one\n", cond=entry)
                     for op in ("ZEXT", "SEXT")]
            # The correct pair with an operation that has a range needs facts in each reading. The tool does not have to prove it.
            out[f"field_{kind}_{bound}"] = *sides, REFUTED if bound == 255 else VALID if kind == "register" else PROVED
    return out


def conversions():
    """The conversion pairs of f16 in float_cases.py, with an unchanged operation of $vgpr1 and $vgpr2 on both sides.

    A field with an offset from a register and a product without saturation have a range, and here it always holds. A field
    with constants and a product with saturation have none, so the verdict of the conversions stays.
    """
    trip, keep = float_cases.trip("f16"), float_cases.keep("f16")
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
    return out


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
        for name, (_, new, expected) in conversions().items():
            sides = graphs(fx.module({"f": new}, legalized=False))
            doc = dict(conclusion=REFINES, graphs={s: digest(g) for s, g in sides.items()}, blocks=[],
                       names=dict(new=None))
            for call in (lambda: region_program.render(doc, sides, {}),
                         lambda: region_program.render_refutation(sides, {f"$vgpr{k}": 1 for k in range(3)}, ends, contract)):
                with self.subTest(name):
                    if region_program.model(sides).FLOATS and expected is None:
                        with self.assertRaisesRegex(region_program.Unsupported, "unspecified-result: a (function|refutation of a function) with a conv"):
                            call()
                    else:
                        try:
                            call()
                        except region_program.Unsupported as exc:
                            self.fail(exc)
                        except ValueError:
                            pass    # The document has no names.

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
        for name, kind in (("field_register_255", "RefutedInRange"), ("field_constant_128", "Refines")):
            self.assertIn(f"Program.{kind} ", self.rows[name]["function"]["theorem"])


@fx.real_library_check
class Conversions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.cases = conversions()
        with slot():
            cls.rows, found = run_pairs(Path(tmp.name) / "run", {n: c[:2] for n, c in cls.cases.items()}, legalized=False)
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
                    self.assertIn("unspecified-result: ", str(row))
                    continue
                self.assertEqual((row["status"], row["scope"], again["function"]["status"]), (expected, "Function", expected), row)
                self.assertEqual(function["axioms"], AXIOMS)
                self.assertIn("FPProgram." + ("Refines" if expected == PROVED else "Refuted"), function["theorem"])


if __name__ == "__main__":
    unittest.main()
