"""Two views of one physical register in one function: a vector and a part of it, or two types of one register.

`Production` runs the pairs of register_view_cases.py through `gmir diff` and strict replay. The entry registers and the
registers of an exit are examined separately, so an argument and a result can overlap. It also runs functions in which a
value depends on a write to another view: no region of them has a verdict.
"""
import re
import unittest

import native_report
import object_cases
import region_fixtures as fx
import region_graph
import region_replay
import region_vector
import register_view_cases
import test_vector
import test_vector_flow
from flag_cases import REFUTED
from mir import Unsupported
from region_core.storage import ALIAS, clashing
from region_replay import semantic_profile
from test_region_report import replay
from test_vector import entry_types, graph, machine_errors


def whole_graph(lines, side):
    return region_graph.graph_of(fx.module({"f": fx.number(lines)}), "f", side)


def vector_result(lines, extra):
    """The function of object_cases.py with its address as a vector of i32 in $vgpr0_vgpr1. `extra` comes before the end."""
    copy = next(x for x in lines if x.startswith("$vgpr"))
    value, ty = re.search(r"(%\d+)\((p\d)\)", copy).groups()
    if ty == "p5":
        cast = [f"%80:_(i32) = G_PTRTOINT {value}(p5)", "%81:_(<2 x i32>) = G_BUILD_VECTOR %80(i32), %80(i32)"]
    else:
        cast = [f"%80:_(i64) = G_PTRTOINT {value}({ty})", "%81:_(<2 x i32>) = G_BITCAST %80(i64)"]
    return [*lines[:lines.index(copy)], *cast, "$vgpr0_vgpr1 = COPY %81(<2 x i32>)", *extra,
            "S_ENDPGM 0, implicit $vgpr0_vgpr1" + ", implicit $vgpr6" * bool(extra)]


class Rules(unittest.TestCase):
    def kinds(self, *lines):
        return [u["kind"] for u in graph(fx.number(["bb.0:", *lines]))["unknowns"]]

    def test_two_names_of_one_storage(self):
        pair = "$vgpr0_vgpr1"
        for names in ((pair + "[0:2xi32]", pair), (pair + "[0:2xi32]", "$vgpr1"), (pair + "[0:2xi32]", pair + "[0:4xi16]"), (pair, "$vgpr0"),
                      (pair + "[0:2xi32]", "$unknown")):
            self.assertTrue(clashing(names), names)
        for names in ((pair + "[0:2xi32]", pair + "[1:2xi32]"), (pair + "[0:2xi32]", "$vgpr2"), (pair,), ("$unknown",), ()):
            self.assertFalse(clashing(names), names)

    def test_the_order_of_the_accesses_decides(self):
        read, part = "%v:_(<2 x i32>) = COPY $vgpr0_vgpr1", "%p = COPY $vgpr0"
        whole, end = "$vgpr0_vgpr1 = COPY %v(<2 x i32>)", "S_ENDPGM 0, implicit $vgpr0_vgpr1"
        other = "%v:_(<2 x i32>) = COPY $vgpr4_vgpr5"
        self.assertEqual(self.kinds(read, "%x:_(i64) = G_BITCAST %v(<2 x i32>)", "$vgpr0_vgpr1 = COPY %x(i64)", end), [])
        self.assertEqual(self.kinds(other, whole, end), [])
        self.assertIn(ALIAS, self.kinds(other, whole, part, "$vgpr6 = COPY %p(i32)", "S_ENDPGM 0, implicit $vgpr6"))
        self.assertIn(ALIAS, self.kinds(other, whole, "%x:_(i64) = COPY $vgpr0_vgpr1", "$vgpr6_vgpr7 = COPY %x(i64)",
                                        "S_ENDPGM 0, implicit $vgpr6_vgpr7"))
        # The exit observes a part of the register that the function wrote.
        self.assertIn(ALIAS, self.kinds(part, other, whole, "S_ENDPGM 0, implicit $vgpr0"))
        # Without a second view, the block of the exit can be a later one than the block of the write.
        self.assertEqual(self.kinds("successors: %bb.1", other, whole, "G_BR %bb.1", "bb.1:", end), [])

    def test_the_type_of_an_exit_is_the_type_of_its_last_write(self):
        doc = graph(fx.number(["%v:_(<2 x i32>) = COPY $vgpr0_vgpr1", "%x:_(i64) = G_BITCAST %v(<2 x i32>)",
                               "$vgpr0_vgpr1 = COPY %x(i64)", "S_ENDPGM 0, implicit $vgpr0_vgpr1"]))
        self.assertEqual([(o["read"]["loc"], o["type"]) for x in doc["exits"] for o in x["observes"]], [("$vgpr0_vgpr1", "i64")])

    def test_the_two_functions_need_equal_views(self):
        """The entry registers of both functions together, and the exits of both functions together."""
        vector = ["%v:_(<2 x i32>) = COPY $vgpr0_vgpr1", "%r = G_EXTRACT_VECTOR_ELT %v(<2 x i32>), #0", "$vgpr6 = COPY %r(i32)",
                  "S_ENDPGM 0, implicit $vgpr6"]
        part = ["%r = COPY $vgpr0", *vector[2:]]
        left = [vector[0], "$vgpr6_vgpr7 = COPY %v(<2 x i32>)", "S_ENDPGM 0, implicit $vgpr6_vgpr7"]
        right = [vector[0], "%x:_(i64) = G_BITCAST %v(<2 x i32>)", "$vgpr6_vgpr7 = COPY %x(i64)", left[-1]]
        for pair in ((vector, part), (left, right)):
            for old, new in (pair, pair[::-1]):
                graphs = [whole_graph(old, "old"), whole_graph(new, "new")]
                with self.assertRaisesRegex(Unsupported, "register-view"):
                    semantic_profile(*graphs)
        self.assertEqual(region_vector.entries(whole_graph(vector, "old")), ["$vgpr0_vgpr1[0:2xi32]", "$vgpr0_vgpr1[1:2xi32]"])

    def test_the_address_of_an_object_is_no_register(self):
        """A function can have the address of an object and a vector. The rules for two views of a register still apply."""
        thing = "$object.frame.0.abc.size16.align16.strong"
        self.assertFalse(clashing((thing, "$vgpr0_vgpr1[0:2xi32]", "$vgpr0_vgpr1[1:2xi32]")))
        self.assertTrue(clashing((thing, "$vgpr0_vgpr1[0:2xi32]", "$vgpr0")))
        pairs = object_cases.build()
        # The write to the vector and the read of a part of it have no order that `separate` accepts.
        bad = ["%90:_(i32) = COPY $vgpr0", "$vgpr6 = COPY %90(i32)"]
        for name in ("frame_chain", "global_chain"):
            for extra in ([], bad):
                sides = []
                for k, lines in enumerate(pairs[name][:2]):
                    side = object_cases.Side(vector_result(lines, extra))
                    side.side, side.uses = k, lines.uses
                    sides.append(object_cases.module({"f": side}))
                for k, side in enumerate(("old", "new")):
                    with self.subTest(name, side=side, aliased=bool(extra)):
                        found = region_replay.project(sides[k], "f", side, other=lambda k=k: sides[1 - k])[2]
                        self.assertTrue([x for x in found.locations if x.startswith("$object.")])
                        self.assertTrue([x for x in region_vector.observed(found) if x.endswith("xi32]")])
                        self.assertEqual(ALIAS in {u["kind"] for u in found.doc["unknowns"]}, bool(extra))

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_pairs_are_legal_machine_code(self):
        pairs = {**register_view_cases.build(), **register_view_cases.aliased()}
        for side in (0, 1):
            code, found, text = machine_errors({n: c[side] for n, c in pairs.items()})
            self.assertEqual((code, found), (0, []), text)


@fx.real_library_check
class Production(test_vector.Production):
    CASES = register_view_cases
    SHARDS = 3

    def test_the_verdicts_agree_with_langref(self):
        for name, (source, target, expected) in self.cases.items():
            types = entry_types(source, target)
            given = self.given(name, types) if expected == REFUTED else test_vector.marked_entry(types)
            with self.subTest(name):
                self.assertEqual(test_vector_flow.allowed(source, target, given), expected != REFUTED, given)

    def test_no_region_of_an_aliased_function_has_a_verdict(self):
        """The review of the draft found REGIONS_REFUTED with $vgpr0 as a free input of a function that writes it."""
        cases = {n: (*c, None) for n, c in register_view_cases.aliased().items()}
        out, rows = self.diff("aliased", cases)
        self.assertEqual(rows.keys(), cases.keys())
        for name, row in rows.items():
            with self.subTest(name):
                self.assertEqual((row["status"], row["reason"]), ("UNSUPPORTED", ALIAS), row)
                self.assertFalse(any(x["location"].startswith(("$vgpr0", "$vgpr1")) for x in row["entry"]["inputs"]))
                self.assertTrue(row["regions"])
                self.assertEqual({(r["status"], r["reason"]) for r in row["regions"]}, {("UNSUPPORTED", ALIAS)})
                self.assertNotIn("witnesses", row)
                self.assertFalse(any("counterexample" in r for r in row["regions"]))
                self.assertNotIn((row.get("function") or {}).get("status"), ("PROVED", "REFUTED"))
        code, answer, err = replay(out)
        self.assertEqual(code, 0, err)
        self.assertEqual({(x["proved"], x["refuted"], x["function"]) for x in native_report.manifests(out, answer)}, {(0, 0, None)})
        self.assertEqual(len(native_report.manifests(out, answer)), len(cases))

    # These need compositions and pairs of vector_cases.py.
    test_an_order_is_checked = None
    test_equal_outputs_are_checked = None
    test_the_counterexamples = None
    test_pairs_without_a_claim = None


if __name__ == "__main__":
    unittest.main()
