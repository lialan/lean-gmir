"""Pre-ISel verification of exact FP transformations and format evidence."""
import json
import re
import sys
import unittest

import region_fixtures as fx
import convert_cases
import float_arith_cases
import float_cases
import float_memory_cases
import float_verdicts
import float_wide_cases
import mode_cases
import region_float
import region_graph
from float_verdicts import PROVED, REFUTED

sys.path.insert(0, str(fx.ROOT / "docs/pre-isel"))
import benchmark
import preisel


def lane(ty, twice):
    """The second result of a legalizer split, with the first still observable."""
    vector = f"<2 x {ty}>"
    return [f"%0:_({vector}) = COPY $vgpr0", f"%1:_({ty}), %2:_({ty}) = G_UNMERGE_VALUES %0({vector})",
            f"%3:_({ty}) = G_FCANONICALIZE %2",
            *([f"%4:_({ty}) = G_FCANONICALIZE %3"] if twice else []),
            f"%5:_({vector}) = G_BUILD_VECTOR %1({ty}), %{4 if twice else 3}({ty})",
            f"$vgpr0 = COPY %5({vector})", "S_ENDPGM 0, implicit $vgpr0"]


def signs(split, both=True):
    start = ["%0:_(<2 x f16>) = COPY $vgpr0"]
    if split:
        start += ["%1:_(f16), %2:_(f16) = G_UNMERGE_VALUES %0(<2 x f16>)",
                  "%3:_(f16) = G_FNEG %1", "%4:_(f16) = G_FNEG %2" if both else "%4:_(f16) = COPY %2(f16)",
                  "%5:_(<2 x f16>) = G_BUILD_VECTOR %3(f16), %4(f16)"]
    else:
        start.append("%5:_(<2 x f16>) = G_FNEG %0")
    return [*start, "$vgpr0 = COPY %5(<2 x f16>)", "S_ENDPGM 0, implicit $vgpr0"]


def parts(ty, exchange):
    """The low and high halves are distinct even when both have the same format."""
    order = (2, 1) if exchange else (1, 2)
    return ["%0:_(i32) = COPY $vgpr0", f"%1:_({ty}), %2:_({ty}) = G_UNMERGE_VALUES %0(i32)",
            f"%3:_(i32) = G_MERGE_VALUES %{order[0]}({ty}), %{order[1]}({ty})",
            "$vgpr0 = COPY %3(i32)", "S_ENDPGM 0, implicit $vgpr0"]


def shared():
    """Two copies of one choice cannot make the packed integer 0x00000001."""
    return ["%0:vgpr_16(f16) = IMPLICIT_DEF", "%1:_(i32) = G_MERGE_VALUES %0(f16), %0(f16)",
            "%2:_(i32) = G_CONSTANT i32 1", "%3:_(i1) = G_ICMP intpred(eq), %1(i32), %2",
            "%4:_(i32) = G_ZEXT %3(i1)", "$vgpr0 = COPY %4(i32)", "S_ENDPGM 0, implicit $vgpr0"]


def literal(bit):
    return [f"%0:_(i32) = G_CONSTANT i32 {bit}", "$vgpr0 = COPY %0(i32)", "S_ENDPGM 0, implicit $vgpr0"]


def memory(twice, *, split=False):
    second = ["%3:_(f32) = G_FCANONICALIZE %2"] if twice else []
    body = float_memory_cases.copied("f32", "%2:_(f32) = G_FCANONICALIZE %1", *second,
                                     value="%3" if twice else "%2")
    if split:
        body = ["bb.0:", "successors: %bb.1", *body[:-1], "G_BR %bb.1", "bb.1:", body[-1]]
    return [*body, "S_ENDPGM 0"]


def canonical_store(*code, value="%2"):
    return ["%0:_(p1) = COPY $vgpr2_vgpr3", "%1:_(f32) = COPY $vgpr0", "%2:_(f32) = G_FCANONICALIZE %1",
            *code, float_memory_cases.store(value, "f32", "f32", at="%0"), "S_ENDPGM 0"]


def round_trip_across_edge(old):
    """Keep the first extension for LDS. Only the second extension feeds the round trip."""
    if old:
        code = ["%3:_(p3) = COPY $vgpr1", "%4:_(f64) = G_FPEXT %2(f32)",
                "%5:_(f64) = G_FPEXT %2(f32)", "%6:_(f32) = G_FPTRUNC %5(f64)"]
        narrow, wide, addr = "%6", "%4", "%3"
    else:
        code = ["%3:_(f64) = G_FPEXT %2(f32)", "%4:_(p3) = COPY $vgpr1"]
        narrow, wide, addr = "%2", "%3", "%4"
    return ["bb.0:", "successors: %bb.1", "%0:_(p1) = COPY $vgpr2_vgpr3", "%1:_(f32) = COPY $vgpr0",
            "%2:_(f32) = G_FCANONICALIZE %1", *code, "G_BR %bb.1", "bb.1:",
            float_memory_cases.store(narrow, "f32", "f32", at="%0"),
            f"G_STORE {wide}(f64), {addr}(p3) :: (store (f64), addrspace 3)", "S_ENDPGM 0"]


def twin_with_guarded_store(old):
    """The true edge needs the twin. The false edge needs a proof that the loaded byte is zero."""
    extra = ["%7:_(f64) = G_FPEXT %2(f32)", "%8:_(f32) = G_FPTRUNC %7(f64)"] if old else []
    return ["bb.0:", "successors: %bb.1, %bb.2", "%0:_(p1) = COPY $vgpr2_vgpr3",
            "%1:_(p3) = COPY $vgpr1", "%2:_(f32) = COPY $vgpr0", float_memory_cases.load("%3", "i8", "s8", at="%0"),
            "%4:_(i8) = G_CONSTANT i8 0", "%5:_(i1) = G_ICMP intpred(ne), %3(i8), %4",
            "%6:_(f64) = G_FPEXT %2(f32)", *extra, "G_BRCOND %5(i1), %bb.1", "G_BR %bb.2",
            "bb.1:", f"%9:_(f32) = G_FPTRUNC %{7 if old else 6}(f64)",
            float_memory_cases.store("%9", "f32", "f32", at="%0"), "S_ENDPGM 0",
            "bb.2:", f"G_STORE %{3 if old else 4}(i8), %1(p3) :: (store (s8), addrspace 3)", "S_ENDPGM 0"]


SAME = ["%0:_(i32) = COPY $vgpr0", "$vgpr0 = COPY %0(i32)", "S_ENDPGM 0, implicit $vgpr0"]
CASES = {
    "canonical_lane": ((), lane("f16", True), lane("f16", False), PROVED),
    "canonical_bfloat": ((), lane("bf16", True), lane("bf16", False), PROVED),
    "canonical_flush": ((), lane("f16", True), lane("f16", False), PROVED),
    "canonical_access": ((), memory(True), memory(False), PROVED),
    "canonical_across_edge": ((), memory(True, split=True), memory(False, split=True), PROVED),
    "round_trip_store": ((), canonical_store("%3:_(f64) = G_FPEXT %2(f32)", "%4:_(f32) = G_FPTRUNC %3(f64)", value="%4"),
                         canonical_store(), PROVED),
    "round_trip_across_edge": ((), round_trip_across_edge(True), round_trip_across_edge(False), PROVED),
    "twin_with_guarded_store": ((), twin_with_guarded_store(True), twin_with_guarded_store(False), PROVED),
    "twin_store": ((), canonical_store("%3:_(f32) = G_FCANONICALIZE %1", value="%3"), canonical_store(), PROVED),
    "scalarize_neg": ((), signs(False), signs(True), PROVED),
    "miss_second_sign": ((), signs(False), signs(True, False), REFUTED),
    "packed": ((), parts("bf16", False), SAME, PROVED),
    "swapped": ((), parts("bf16", True), SAME, REFUTED),
    "same_choice": ((), literal(0), shared(), PROVED),
    "not_one": ((), literal(1), shared(), REFUTED),
    "no_format": ((), lane("s16", True), lane("s16", False), "fp-format-unknown"),
}


@fx.real_library_check
class Production(float_verdicts.Verdicts, unittest.TestCase):
    cases = CASES
    shards = 1

    @staticmethod
    def texts(cases):
        return [mode_cases.moded({n: (row[k], "preservesign" if n == "canonical_flush" else None)
                                  for n, row in cases.items()}) for k in (1, 2)]

    def test_verdicts(self):
        self.assertIsNotNone(float_verdicts.compiler())
        self.assertEqual(self.rows.keys(), self.cases.keys())
        for name, (_, _, _, want) in self.cases.items():
            if want not in (PROVED, REFUTED):
                self.refused(name)
                continue
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                self.assertEqual((row["status"], row["scope"], row["direction"]), (want, "Function", "new_refines_old"), row)
                self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", want))
                self.assertEqual((row["function"]["status"], again["function"]["status"]), (want, want))
                self.assertTrue(row["function"]["theorem"])
                self.assertEqual(row["function"]["theorem"], again["function"]["theorem"])
                self.assertEqual(row["function"]["axioms"], float_verdicts.AXIOMS)
                if want == REFUTED:
                    self.assertEqual(row["function"]["inputs"], again["function"]["inputs"])
        for name in ("canonical_lane", "canonical_bfloat", "canonical_flush"):
            self.assertIn("recanon", self.steps(name))
        for name, outgoing, rules in (("canonical_access", [0], ("recanon",)),
                                      ("canonical_across_edge", [1, 0], ("recanon",)),
                                      ("round_trip_store", [0], ("site", "extend", "truncate")),
                                      ("round_trip_across_edge", [1, 0], ("site", "extend", "truncate")),
                                      ("twin_store", [0], ("site", "twin"))):
            self.assertIn("memory-interference:no-other-agent", self.rows[name]["assumptions"])
            doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
            self.assertEqual([len(edges) for edges in doc["edgeProofs"]], outgoing)
            steps = [s["fp"]["rule"] for s in doc["blocks"][0]["steps"] if "fp" in s]
            for rule in rules:
                self.assertIn(rule, steps, name)


@fx.real_library_check
class Forgery(float_verdicts.Forged, unittest.TestCase):
    cases = CASES

    def test_fact_belongs_to_the_actual_operand(self):
        def unrelated(doc):
            self.step(doc, "recanon")["operand"] += 1
        self.forged("canonical_lane", "composition.json", unrelated, lean=(unrelated,))


class Evidence(unittest.TestCase):
    def test_legalizer_capture(self):
        doc = preisel.unpack(preisel.HERE / "captures.json.xz")
        record, = [r for r in doc["records"] if r["stage"] == "legalizer" and r["path"].endswith("/legalize-fadd.mir")]
        name = "test_fadd_bf16"
        for side, role, count in (("before", "old", 1), ("after", "new", 2)):
            text = preisel.split(record[side]["text"])[name]
            graph = region_float.declared(region_graph.graph_of(text, name, role).doc)
            adds = [i for i in graph["instrs"] if i["opKey"] == "G_FADD"]
            self.assertEqual([i["defs"] for i in adds], [["bf16"]] * count)
            self.assertTrue(any(i["opKey"].startswith("S_NOP") for i in graph["instrs"]))
            if side == "after":
                parts = [i for i in graph["instrs"] if i["opKey"] == "COPY" and ":" in i["id"]
                         and i["reads"][0].get("def") in {a["id"] + "#0" for a in adds}]
                self.assertEqual([i["defs"] for i in parts], [["bf16"], ["bf16"]])
                self.assertEqual([i["reads"][0]["def"] for i in parts], [a["id"] + "#0" for a in adds])

    def test_copy_phi_bitcast(self):
        for ty in ("f16", "bf16"):
            body = float_cases.BRANCH.format(code="%2:_(f16) = COPY %1(f16)", result="%2").replace("f16", ty)
            body = body.replace(f"%5:_(i32) = G_ZEXT %4({ty})",
                                f"%5:_(f32) = G_FPEXT %4({ty})").replace("COPY %5(i32)", "COPY %5(f32)")
            graph = float_verdicts.graph_of("join", body)
            self.assertIn(f"G_FPEXT:{ty}:f32", [i["opKey"] for i in graph["instrs"]])
            # Only the explicit destination of the bitcast licenses the new interpretation.
            other = "bf16" if ty == "f16" else "f16"
            converted = body.replace(f"%5:_(f32) = G_FPEXT %4({ty})",
                                     f"%6:_({other}) = G_BITCAST %4({ty})\n%5:_(f32) = G_FPEXT %6({other})")
            graph = float_verdicts.graph_of("changed", converted)
            self.assertIn(f"G_FPEXT:{other}:f32", [i["opKey"] for i in graph["instrs"]])

    def test_mandatory_controls(self):
        """The production suites run these pairs with MachineVerifier and strict replay."""
        required = set(json.loads((fx.ROOT / "docs/phase29/forms.json").read_text())["opcodes"]) - {
            "G_FDIV", "G_FSQRT", "G_FCONSTANT", "G_FPEXTLOAD", "G_FPTRUNCSTORE"}
        seen = {PROVED: set(), REFUTED: set()}
        for table in (float_cases.build(), float_arith_cases.build(), float_wide_cases.build(), convert_cases.build()):
            for _, old, new, want in table.values():
                if want in seen:
                    for body in (old, new):
                        text = body if isinstance(body, str) else "\n".join(body)
                        seen[want].update(re.findall(r"\bG_\w+", text))
        for want, ops in seen.items():
            self.assertFalse(required - ops, (want, required - ops))

    def test_diagnosis_preserves_the_blocker(self):
        for verdict, blocker, cause in (
                ("UNSUPPORTED", "fp-format-unknown: a 16-bit type without a format", "format"),
                ("UNSUPPORTED", "fp-environment: ieee", "environment"),
                ("UNSUPPORTED", "fp-boundary: G_FREM (exact)", "semantics"),
                ("UNKNOWN", "need-stronger-fact", "proof search"),
                ("REGIONS_PROVED", "no function composition", "composition"),
                ("PROVED", None, None), ("REFUTED", None, None)):
            row = dict(group="changed", scopes=["exact-fp"], verdict=verdict, firstBlocker=blocker)
            self.assertEqual(benchmark.exact_fp_cause(row), cause)
            self.assertEqual(row["firstBlocker"], blocker)
