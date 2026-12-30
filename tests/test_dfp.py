"""Pre-ISel verification of exact FP transformations and format evidence."""
import json
import os
from pathlib import Path
import re
import sys
import unittest

import native_report
import region_fixtures as fx
import convert_cases
import float_arith_cases
import float_cases
import float_memory_cases
import float_vector_cases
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


def subvector(order=None):
    start = ["%0:_(<4 x bf16>) = COPY $vgpr0_vgpr1"]
    if order:
        start += ["%1:_(<2 x bf16>), %2:_(<2 x bf16>) = G_UNMERGE_VALUES %0(<4 x bf16>)",
                  f"%3:_(<4 x bf16>) = G_CONCAT_VECTORS %{order[0]}(<2 x bf16>), %{order[1]}(<2 x bf16>)"]
    return [*start, f"$vgpr0_vgpr1 = COPY %{3 if order else 0}(<4 x bf16>)", "S_ENDPGM 0, implicit $vgpr0_vgpr1"]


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


def round_trip_prefix(old):
    """Only the second extension feeds the round trip."""
    if old:
        code = ["%3:_(p3) = COPY $vgpr1", "%4:_(f64) = G_FPEXT %2(f32)",
                "%5:_(f64) = G_FPEXT %2(f32)", "%6:_(f32) = G_FPTRUNC %5(f64)"]
        narrow, wide, addr = "%6", "%4", "%3"
    else:
        code = ["%3:_(f64) = G_FPEXT %2(f32)", "%4:_(p3) = COPY $vgpr1"]
        narrow, wide, addr = "%2", "%3", "%4"
    prefix = ["%0:_(p1) = COPY $vgpr2_vgpr3", "%1:_(f32) = COPY $vgpr0", "%2:_(f32) = G_FCANONICALIZE %1", *code]
    return prefix, narrow, wide, addr


def round_trip_across_edge(old, *, select=False):
    """Keep the first extension for LDS."""
    prefix, narrow, wide, addr = round_trip_prefix(old)
    extra = []
    if select:
        # The retry relates only the false arm to the new extension.
        extra = ["%7:_(i1) = G_CONSTANT i1 false", f"%8:_(f64) = G_SELECT %7(i1), {'%5' if old else '%3'}, {wide}"]
        wide = "%8"
    return ["bb.0:", "successors: %bb.1", *prefix, "G_BR %bb.1", "bb.1:",
            float_memory_cases.store(narrow, "f32", "f32", at="%0"), *extra,
            f"G_STORE {wide}(f64), {addr}(p3) :: (store (f64), addrspace 3)", "S_ENDPGM 0"]


def branch_prefix(prefix):
    return ["bb.0:", "successors: %bb.1, %bb.2", *prefix,
            "%7:_(i32) = COPY $vgpr4", "%8:_(i1) = G_TRUNC %7(i32)", "G_BRCOND %8(i1), %bb.1", "G_BR %bb.2",
            "bb.1:", "%9:_(i1) = G_CONSTANT i1 false"]


def round_trip_branches(old):
    """The twin needs both select proofs. The retry loses the first LDS store's relation."""
    prefix, narrow, wide, addr = round_trip_prefix(old)
    first = ["%10:_(f32) = G_SELECT %9(i1), %6, %2"] if old else []
    return [*branch_prefix(prefix), *first,
            float_memory_cases.store("%10" if old else "%2", "f32", "f32", at="%0"),
            f"G_STORE {'%5' if old else '%3'}(f64), {addr}(p3) :: (store (f64), addrspace 3)", "S_ENDPGM 0",
            "bb.2:", "%11:_(i1) = G_CONSTANT i1 false", f"%12:_(f32) = G_SELECT %11(i1), {narrow}, %2",
            float_memory_cases.store("%12", "f32", "f32", at="%0"),
            f"G_STORE {wide}(f64), {addr}(p3) :: (store (f64), addrspace 3)", "S_ENDPGM 0"]


def round_trip_copy(old, *, branches=1):
    """Each returning select needs a separate proof before the twin can pair the final copies."""
    prefix, narrow, _, addr = round_trip_prefix(old)
    body = []
    for i in range(branches):
        b, r = 2 * i, 7 + 4 * i
        body += [f"bb.{b}:", f"successors: %bb.{b + 1}, %bb.{b + 2}", *(prefix if not i else []),
                 f"%{r}:_(i32) = COPY $vgpr{i + 4}", f"%{r + 1}:_(i1) = G_TRUNC %{r}(i32)",
                 f"G_BRCOND %{r + 1}(i1), %bb.{b + 1}", f"G_BR %bb.{b + 2}",
                 f"bb.{b + 1}:", f"%{r + 2}:_(i1) = G_CONSTANT i1 false",
                 f"%{r + 3}:_(f32) = G_SELECT %{r + 2}(i1), {narrow}, %2",
                 float_memory_cases.store(f"%{r + 3}", "f32", "f32", at="%0"), "S_ENDPGM 0"]
    # The retry can relate the new copy only to the unselected arm.
    copy = 7 + 4 * branches
    select = [f"%{copy + 2}:_(f64) = G_SELECT %{copy + 1}(i1), %4, %{copy}"] if old else []
    return [*body, f"bb.{2 * branches}:", f"%{copy}:_(f64) = COPY {'%5' if old else '%3'}(f64)",
            f"%{copy + 1}:_(i1) = G_CONSTANT i1 false", *select,
            f"G_STORE %{copy + 2 if old else copy}(f64), {addr}(p3) :: (store (f64), addrspace 3)", "S_ENDPGM 0"]


def round_trip_copy_use(old):
    """A proof of the LDS value alone can lose the copy relation needed by the next block."""
    prefix, narrow, wide, addr = round_trip_prefix(old)
    return [*branch_prefix(prefix), f"%10:_(f32) = G_SELECT %9(i1), {narrow}, %2",
            float_memory_cases.store("%10", "f32", "f32", at="%0"), "S_ENDPGM 0",
            "bb.2:", "successors: %bb.3", "%11:_(i1) = G_CONSTANT i1 false",
            f"%12:_(f64) = COPY {'%5' if old else '%3'}(f64)", f"%13:_(f64) = G_SELECT %11(i1), %12, {wide}",
            f"G_STORE %13(f64), {addr}(p3) :: (store (f64), addrspace 3)", "G_BR %bb.3",
            "bb.3:", "%14:_(f32) = G_FPTRUNC %12(f64)", float_memory_cases.store("%14", "f32", "f32", at="%0"),
            "S_ENDPGM 0"]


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
    "join_halves": ((), subvector((1, 2)), subvector(), PROVED),
    "exchange_halves": ((), subvector((2, 1)), subvector(), REFUTED),
    "canonical_lane": ((), lane("f16", True), lane("f16", False), PROVED),
    "canonical_bfloat": ((), lane("bf16", True), lane("bf16", False), PROVED),
    "canonical_flush": ((), lane("f16", True), lane("f16", False), PROVED),
    "canonical_access": ((), memory(True), memory(False), PROVED),
    "canonical_across_edge": ((), memory(True, split=True), memory(False, split=True), PROVED),
    "round_trip_store": ((), canonical_store("%3:_(f64) = G_FPEXT %2(f32)", "%4:_(f32) = G_FPTRUNC %3(f64)", value="%4"),
                         canonical_store(), PROVED),
    "round_trip_across_edge": ((), round_trip_across_edge(True), round_trip_across_edge(False), PROVED),
    "round_trip_select": ((), round_trip_across_edge(True, select=True), round_trip_across_edge(False, select=True), PROVED),
    "round_trip_branches": ((), round_trip_branches(True), round_trip_branches(False), PROVED),
    "round_trip_copy": ((), round_trip_copy(True), round_trip_copy(False), PROVED),
    "round_trip_copy_use": ((), round_trip_copy_use(True), round_trip_copy_use(False), PROVED),
    "round_trip_copy_budget": ((), round_trip_copy(True, branches=11), round_trip_copy(False, branches=11), PROVED),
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
        texts = [mode_cases.moded({n: (row[k], "preservesign" if n == "canonical_flush" else None)
                                 for n, row in cases.items()}) for k in (1, 2)]
        llc = os.environ["GMIR_LLC"]
        header = Path(llc).resolve().parents[1] / "include/llvm/Support/VCSRevision.h"
        if f'#define LLVM_REVISION R"({preisel.capture.PIN})"' not in header.read_text().splitlines():
            raise AssertionError("wrong Pre-ISel compiler")
        for text in texts:
            preisel.capture.verify(llc, preisel.TARGET, text.encode())
        return texts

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
                                      ("round_trip_select", [1, 0], ("site", "extend", "truncate")),
                                      ("round_trip_branches", [2, 0, 0], ("site", "twin")),
                                      ("round_trip_copy", [2, 0, 0], ("site", "twin")),
                                      ("round_trip_copy_use", [2, 0, 1, 0], ("site", "twin")),
                                      ("round_trip_copy_budget", [2, 0] * 11 + [0], ("site", "twin")),
                                      ("twin_with_guarded_store", [2, 0, 0], ("twin",)),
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

    @native_report.retired(native_report.DOCUMENTS)
    def test_fact_belongs_to_the_actual_operand(self):
        def unrelated(doc):
            self.step(doc, "recanon")["operand"] += 1
        self.forged("canonical_lane", "composition.json", unrelated, lean=(unrelated,))


def select_add(a, b, addend=None):
    code = ["%0:_(i32) = COPY $vgpr0", "%1:_(i1) = G_TRUNC %0(i32)",
            f"%2:_(f32) = G_FCONSTANT float f0x{a:08X}", f"%3:_(f32) = G_FCONSTANT float f0x{b:08X}",
            "%4:_(f32) = G_SELECT %1(i1), %2, %3"]
    if addend is not None:
        code += [f"%5:_(f32) = G_FCONSTANT float f0x{addend:08X}", "%6:_(f32) = G_FADD %4, %5"]
    return [*code, f"$vgpr1 = COPY %{4 if addend is None else 6}(f32)", "S_ENDPGM 0, implicit $vgpr1"]


@fx.real_library_check
class SelectFold(float_verdicts.Verdicts, unittest.TestCase):
    # Adding half an ulp rounds down on the true arm and up on the false arm.
    ties = select_add(0x3f800000, 0x3f800001, 0x33800000)
    cases = {
        "ties": ((), ties, select_add(0x3f800000, 0x3f800002), PROVED),
        "wrong_arm": ((), ties, select_add(0x3f800000, 0x3f800001), REFUTED),
        "signed_zero": ((), select_add(0x80000000, 0, 0x80000000), select_add(0x80000000, 0), PROVED),
        "flush_input": ((), select_add(1, 0x40000000, 0), select_add(1, 0x40000000), None),
        "extra_payload": ((), select_add(0x7fc00001, 0, 0), select_add(0x7fc00002, 0), None),
    }
    shards = 1

    @staticmethod
    def texts(cases):
        modes = {"flush_input": "float: ieee|preservesign", "signed_zero": "float: positivezero"}
        return [mode_cases.moded({n: (row[k], modes.get(n)) for n, row in cases.items()}) for k in (1, 2)]

    def test_select(self):
        self.decided(PROVED, "ties", "signed_zero")
        self.decided(REFUTED, "wrong_arm")
        # Only some input readings preserve the subnormal. A distinct NaN
        # payload can depend on a target-specific permission.
        self.refused("flush_input", "extra_payload")
        self.assertIn("selectFold", self.steps("ties"))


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

        name = "test_fadd_v4bf16"
        for side, role in (("before", "old"), ("after", "new")):
            text = preisel.split(record[side]["text"])[name]
            graph = region_float.declared(region_graph.graph_of(text, name, role).doc)
            adds = [i for i in graph["instrs"] if i["opKey"] == "G_FADD"]
            self.assertEqual([i["defs"] for i in adds], [["bf16"]] * 4)
            for k, ins in enumerate(adds):
                for operand in ins["reads"]:
                    self.assertTrue(operand["def"].endswith(("~" if side == "before" else ":") + f"{k}#0"), ins)
            if side == "after":
                origins = {i["id"] + "#0" for i in adds}
                joined = [i for i in graph["instrs"] if i["opKey"] == "COPY" and i["reads"]
                          and i["reads"][0].get("def") in origins]
                self.assertEqual([i["reads"][0]["def"] for i in joined], [a["id"] + "#0" for a in adds])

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
        def live(body):
            # Follow only SSA definitions that reach a physical output copy.
            used, ops = set(), set()
            for line in reversed(body.splitlines() if isinstance(body, str) else body):
                lhs, eq, rhs = line.partition(" = ")
                if eq and (lhs.strip().startswith("$") or used.intersection(re.findall(r"%\w+", lhs))):
                    used.update(re.findall(r"%\w+", rhs))
                    ops.update(re.findall(r"\bG_\w+", rhs))
            return ops

        seen = {PROVED: {}, REFUTED: {}}
        for table in (float_cases.build(), float_arith_cases.build(), float_wide_cases.build(),
                      convert_cases.build(), mode_cases.build()):
            for name, (*_, old, new, want) in table.items():
                if want in seen:
                    for op in live(old) ^ live(new):
                        seen[want].setdefault(op, set()).add(name)
        for want, ops in seen.items():
            self.assertFalse(required - ops.keys(), (want, required - ops.keys()))
        self.assertIn("canonicalize_flush", seen[PROVED]["G_FCANONICALIZE"])
        for name, op, expected in (("mul_one_v2f16", "G_FMUL", True), ("mul_one_lane_two", "G_FMUL", False),
                                   ("add_zero_v4f32", "G_FADD", True), ("add_zero_lane_two", "G_FADD", False)):
            old, new, want = float_vector_cases.CHOICES[name]
            self.assertEqual(want, expected)
            self.assertIn(op, live(old) ^ live(new))

    def test_diagnosis_preserves_the_blocker(self):
        for verdict, blocker, cause in (
                ("UNSUPPORTED", "fp-format-unknown: a 16-bit type without a format", "format"),
                ("UNSUPPORTED", "fp-environment: ieee", "environment"),
                ("UNSUPPORTED", "fp-boundary: G_FREM (exact)", "semantics"),
                ("UNKNOWN", "need-stronger-fact", "proof search"),
                ("UNSUPPORTED", "nondeterministic-value: no precision contract for afn", "semantics"),
                ("REGIONS_PROVED", "no function composition", "composition"),
                ("PROVED", None, None), ("REFUTED", None, None)):
            row = dict(group="changed", scopes=["exact-fp"], verdict=verdict, firstBlocker=blocker)
            self.assertEqual(benchmark.exact_fp_cause(row), cause)
            self.assertEqual(row["firstBlocker"], blocker)
