"""Addresses and pointer conversions in the function theorem (28A01, 28A02, 28A05 to 28A08).

`Production` runs the pairs of pointer_cases.py through `gmir diff` and strict replay, and compares each
verdict with `run`, an interpreter of the MIR text that uses nothing of the pipeline.
"""
import random
import re
import unittest

import pointer_cases
import region_fixtures as fx
import region_graph
import region_pointer
import region_program
import region_replay
import store_cases
import test_flags
from flag_cases import OPEN, REFUTED
from mir import Invalid
from region_core import contract
from region_core.binding import BindingError
from region_core.storage import shared_inputs

WIDE = "$vgpr0_vgpr1"
LAYOUT = ("e-m:e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-"
          "p9:192:256:256:32-i64:64-n32:64-S32-A5-G1-ni:7:8:9")


def width(ty):
    return int(ty[1:]) if ty[0] == "i" else {0: 64, 1: 64, 3: 32, 4: 64, 5: 32}[int(ty[1:])]


def run(lines, address):
    """The address bits that the function returns. None is poison. `address` is a pair if an offset is a second input."""
    regs = {}
    for line in lines:
        if line.startswith("$"):
            return regs[re.search(r"%\d+", line)[0]]
        name, ty, code = re.fullmatch(r"(%\d+):_\((\w+)\) = (.*)", line).groups()
        size, args = 1 << width(ty), [regs[x] for x in re.findall(r"%\d+", code)]
        op = re.search(r"COPY|G_[A-Z_]+", code)[0]
        if op == "COPY":
            regs[name] = (address if type(address) is int else address[code.split()[-1] in pointer_cases.OFFSET.values()]) % size
        elif op == "G_CONSTANT":
            regs[name] = int(code.split()[-1]) % size
        elif None in args:
            regs[name] = None
        elif op == "G_PTR_ADD":
            total = sum(args)
            # `nusw` reads the offset as a signed number.
            signed = args[0] + args[1] - size * (args[1] >= size // 2)
            bad = "nuw " in code and total >= size or "nusw " in code and not 0 <= signed < size
            regs[name] = None if bad else total % size
        elif op == "G_PTRMASK":
            regs[name] = args[0] & args[1]
        else:
            assert op in ("G_PTRTOINT", "G_INTTOPTR", "G_ADDRSPACE_CAST", "G_TRUNC", "G_ZEXT"), op
            regs[name] = args[0] % size
    raise AssertionError("no output")


class Group:
    """The pairs whose name matches. Each group has its own class, so the groups can run side by side."""

    def __init__(self, pattern):
        self.pattern = pattern

    def build(self):
        return {k: v for k, v in pointer_cases.build().items() if re.fullmatch(self.pattern, k)}


@fx.real_library_check
class Production(test_flags.Pairs):
    MODULE = staticmethod(store_cases.module)
    # Each shard rechecks the complete library two times. Separate classes run at the same time instead.
    SHARDS = 1

    def test_the_verdicts_agree_with_langref(self):
        rng = random.Random(28)
        for name, (source, target, expected) in self.cases.items():
            if expected == OPEN:
                continue
            wide = WIDE in source[0]
            top = 1 << (64 if wide else 32)
            points = [0, 1, 4, 15, 16, top // 2 - 1, top // 2, top - 12, top - 1, *(rng.randrange(top) for _ in range(200))]
            second = next((x for x in pointer_cases.OFFSET.values() if f"COPY {x}" in "\n".join(source)), None)
            if second:
                points = [(x, y) for x in points[:9] for y in points]

            def differs(x):
                a, b = run(source, x), run(target, x)
                return a is not None and a != b
            with self.subTest(name):
                self.assertEqual(any(map(differs, points)), expected == REFUTED)
                if expected == REFUTED:
                    given = self.rows[name]["function"]["inputs"]
                    first = given[WIDE if wide else "$vgpr0"]
                    self.assertTrue(differs((first, given[second]) if second else first), given)

    def test_an_open_pair_names_its_gap(self):
        """The reason is the missing rule, not a missing opcode."""
        want = dict(inbounds="unmodeled-pointer-flag", cast="unmodeled-address-space-cast", views="register-overlap", buffer="unmodeled-address-space")
        for name, (_, _, expected) in self.cases.items():
            if expected == OPEN:
                with self.subTest(name):
                    self.assertIn(want[name.partition("_")[0]], str(self.rows[name]))


ARITHMETIC = "(?!round_trip|narrow_cast|wide_cast|cast_|sum_|each_|masks?_p).*_p{}(_.*)?"


@fx.real_library_check
class Global(Production, unittest.TestCase):
    CASES = Group(ARITHMETIC.format(1))


@fx.real_library_check
class Private(Production, unittest.TestCase):
    CASES = Group(ARITHMETIC.format(5))


@fx.real_library_check
class Integers(Production, unittest.TestCase):
    CASES = Group("(round_trip|narrow_cast|wide_cast|views|buffer)_.*")
    # The layout of the target, which lists the non-integral spaces.
    MODULE = staticmethod(lambda functions: store_cases.module(functions).replace(fx.LAYOUT, LAYOUT))


@fx.real_library_check
class Each(Production, unittest.TestCase):
    """The addition, its flags and the mask in each supported space."""
    CASES = Group("(sum_p|masks_p|each_).*")


@fx.real_library_check
class Spaces(Production, unittest.TestCase):
    CASES = Group("cast_.*")


class Reader(unittest.TestCase):
    def test_each_pair_is_in_one_group(self):
        names = [n for group in (Global, Private, Integers, Each, Spaces) for n in group.CASES.build()]
        self.assertEqual(sorted(names), sorted(pointer_cases.build()))

    def test_two_views_of_one_register(self):
        """Pointers of two spaces with one width are one view. A pointer and a shorter integer are two."""
        for ty, copy, want in (("p0", "%1:_(p0) = G_ADDRSPACE_CAST %0(p1)", []), ("i64", "%1:_(i64) = G_PTRTOINT %0(p1)", []),
                               ("i32", "%1:_(i32) = G_CONSTANT i32 1", ["register-view"])):
            lines = [f"%0:_(p1) = COPY {WIDE}", copy, f"{WIDE} = COPY %1({ty})", f"S_ENDPGM 0, implicit {WIDE}"]
            with self.subTest(ty):
                doc = region_graph.graph_of(fx.module({"f": lines}), "f", "old").doc
                self.assertEqual([u["kind"] for u in doc["unknowns"]], want)

    def test_the_layout_decides_the_spaces(self):
        self.assertEqual(region_pointer.spaces("amdgcn", LAYOUT), region_pointer.SPACES)
        self.assertEqual(region_pointer.spaces("amdgcn", fx.LAYOUT), region_pointer.SPACES)
        self.assertEqual(region_pointer.spaces("aarch64", LAYOUT), {})
        self.assertEqual(region_pointer.spaces("amdgcn", ""), {})
        for change, lost in (("-p1:64:64", "-p1:64:64:64:32"), 1), (("-p5:32:32", ""), 5), (("ni:7", "ni:4:7"), 4):
            with self.subTest(change):
                found = region_pointer.spaces("amdgcn", LAYOUT.replace(*change))
                self.assertEqual(set(region_pointer.SPACES) - set(found), {lost})

    def test_invalid_forms(self):
        """The machine verifier rejects these forms, so they are invalid input and not a gap."""
        known = region_pointer.SPACES
        for op, defs, reads in (("G_PTR_ADD", ["p1"], ["p1", "i32"]), ("G_PTR_ADD", ["p1"], ["p1", "p1"]),
                                ("G_PTR_ADD", ["i64"], ["i64", "i64"]), ("G_ADDRSPACE_CAST", ["p1"], ["p1"]),
                                ("G_PTRTOINT", ["p1"], ["p1"]), ("G_INTTOPTR", ["i64"], ["i64"])):
            with self.subTest(op=op, reads=reads), self.assertRaises(Invalid):
                region_pointer.meaning(op, [], defs, reads, known)

    @fx.real_library_check
    def test_a_replayed_refutation_cannot_use_shared_registers(self):
        """The strict replay rejects the witness of the review: the pair 0 and the low half 1 are no machine state."""
        source, target, _ = pointer_cases.build()["views_shared"]
        graphs = {s: region_graph.graph_of(fx.module({"f": x}), "f", s) for s, x in (("old", source), ("new", target))}
        inputs = [dict(location=x, type=t) for x, t in (("$vgpr2", "i32"), ("$vgpr2_vgpr3", "i64"))]
        contract, end = dict(entry=dict(inputs=inputs), conclusion="behavioral_refinement"), dict(kind="returns", fuel=9)
        adapter = region_replay.Adapter()
        adapter.audited = True  # The library check is not the subject.
        for witness in ({"$vgpr2": 1, "$vgpr2_vgpr3": 0}, {"$vgpr2": 1}):
            with self.subTest(witness), self.assertRaisesRegex(BindingError, "registers that share storage"):
                adapter.refutation_check({s: g.doc for s, g in graphs.items()}, witness, dict(old=end, new=end), contract)

    def test_the_registers_that_share_storage(self):
        """Only the lanes of one shape are separate. Two other views of one register are not, also its two halves."""
        pair = "$vgpr0_vgpr1"
        lanes = [pair + "[0:2xi32]", pair + "[1:2xi32]"]
        for names in ([], ["$xmm0"], lanes, [*lanes, "$vgpr2_lo16", "$vgpr3_hi16", "$sgpr0"]):
            with self.subTest(names):
                self.assertIsNone(region_program.shared_storage(names))
        for names in ([pair, "$vgpr1"], [*lanes, pair], [*lanes, "$vgpr1"], [*lanes, pair + "[0:4xi16]"], ["$xmm0", "$vgpr0"],
                      ["$vgpr2_lo16", "$vgpr2_hi16"], ["$vgpr2", "$vgpr2_lo16", "$vgpr2_hi16"],
                      ["$vgpr2_vgpr3", "$vgpr2_hi16"], ["$xmm0_lo16", "$xmm0_hi16"]):
            with self.subTest(names):
                self.assertIsNotNone(region_program.shared_storage(names))

    def test_two_functions_with_views_of_one_register(self):
        """The pair 0 and the low half 1 are no machine state. The contract blocks each claim, also in strict replay."""
        source, target, _ = pointer_cases.build()["views_shared"]
        graphs = [region_graph.graph_of(fx.module({"f": x}), "f", s) for s, x in (("old", source), ("new", target))]
        inputs = [dict(location=x, type=t, old=x in graphs[0].locations, new=x in graphs[1].locations)
                  for x, t in (("$vgpr2", "i32"), ("$vgpr2_vgpr3", "i64"))]
        self.assertEqual(contract.register_overlap(dict(entry=dict(inputs=inputs))), ("$vgpr2", "$vgpr2_vgpr3"))

    def test_the_inputs_that_share_storage(self):
        """An aperture is one register with two halves. An object is no register, so it shares nothing."""
        one, two = "$object.frame.0.0123456789ab.size4.align4.strong", "$object.frame.1.0123456789ab.size4.align4.strong"
        for a, b in (([one], [two]), ([one, "$vgpr0"], [two, "$sgpr0"]), (["$src_shared_base"], ["$vgpr0", one]),
                     (["$src_shared_base"], ["$src_private_base"])):
            with self.subTest(a=a, b=b):
                self.assertIsNone(shared_inputs(a, b))
        self.assertEqual(shared_inputs(["$src_shared_base"], ["$src_shared_base_hi"]), ("$src_shared_base", "$src_shared_base_hi"))

    def test_non_integral_casts_keep_a_gap(self):
        """28A06: equal widths are not sufficient. The buffer spaces are non-integral."""
        text = ["%0:_(i128) = G_CONSTANT i128 0", "%1:_(p8) = G_INTTOPTR %0(i128)", "%2:_(i128) = G_PTRTOINT %1(p8)",
                "%3:_(i32) = G_TRUNC %2(i128)", "$vgpr0 = COPY %3(i32)", "S_ENDPGM 0, implicit $vgpr0"]
        doc = region_graph.graph_of(fx.module({"f": text}).replace(fx.LAYOUT, LAYOUT), "f", "old").doc
        self.assertEqual([i["effects"]["unknowns"] for i in doc["instrs"][1:3]], [["unmodeled-address-space"]] * 2)

    def test_non_integral_and_reserved_spaces(self):
        for space in (2, 6, 7, 8, 9, 10, 13, 15, 128):
            with self.subTest(space):
                self.assertEqual(region_pointer.meaning("G_PTRTOINT", [], ["i64"], [f"p{space}"], region_pointer.SPACES),
                                 "unmodeled-address-space")


if __name__ == "__main__":
    unittest.main()
