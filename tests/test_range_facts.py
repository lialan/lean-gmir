"""An operation with a range (GMIR/InRange.lean) together with contextual facts and with the place of an object.

`Program.refinesInEach_of_factBlocks` (GMIR/Reading.lean) joins facts with the readings of a poison operand. No theorem does
that for a program with choices, and `Program.refutesAbove` examines no operand. So the checker must refuse these two
combinations. `Refusals` needs no Lean. `Production` runs `gmir diff` and strict replay.
"""
import types
import unittest
from unittest import mock

import region_fixtures as fx
import families
import region_program
import region_replay
import test_flags
from control_cases import diamond
from fact_cases import OTHER, SMALL, constant, less
from flag_cases import PROVED, REFUTED, VALID
from mir import PARTIAL, UNDEFINED, Invalid, Unsupported, conditions, partial_text, read_rewrite
from region_core.canon import digest
from region_core.contract import REFINES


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


def graphs(choice=""):
    """Both sides of an unchanged function. The code `choice` gives %f, and then the field reads %f."""
    code = build()["field_register_128"][0]
    if choice:
        code = diamond(OTHER, choice + "%b:_(i32) = G_UBFX %f, %y(i32), %one\n")
    text = fx.module({"f": code})
    return {side: region_replay.project(text, "f", side)[2].doc for side in ("old", "new")}


class Refusals(unittest.TestCase):
    def test_a_composition_with_facts_a_range_and_a_choice_is_refused(self):
        sides = graphs("%f:_(i32) = G_FREEZE %x\n")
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


if __name__ == "__main__":
    unittest.main()
