"""Phase 2.11 D and F. The checked application and the sites of its original operands."""
from dataclasses import replace
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import native_report
import region_fixtures as fx
import families
import region_memory
import region_program
import regions
from mir import Unsupported
from region_core.canon import digest
from region_core.effects import summary_gaps
from region_replay import project
from test_amdgpu_gmir import AFTER, BEFORE, OP
from test_choice_production import run_texts
from test_region_alignment import extract
from test_region_replay import edit, reseal
from test_region_report import replay
from test_region_repairs import case_of
from test_smin3 import TARGET

PHASE = fx.ROOT / "docs/phase211"
FROZEN = {row["id"]: row for row in json.loads((PHASE / "cases.json").read_bytes())["cases"]
          if row["section"] in (6, 8)}


def body(width, case, target):
    """F02–F15 in the notation of the freeze. Return every result in an i32 VGPR."""
    ty = f"i{width}"
    lines = []
    for i, name in enumerate("abc"):
        if width == 16:
            lines.extend([f"%{name}32:_(i32) = COPY $vgpr{i}", f"%{name} = G_TRUNC %{name}32(i32)"])
        else:
            lines.append(f"%{name} = COPY $vgpr{i}")
    if case in (7, 15):
        flag = "nsw " if case == 7 or target else ""
        suffix = "32" if width == 16 else ""
        lines.append(f"%sum{suffix}:_(i32) = {flag}G_ADD %a{suffix}(i32), %b{suffix}")
        if width == 16:
            lines.append("%sum = G_TRUNC %sum32(i32)")
    if case in (8, 9, 11, 12, 13):
        lines.append(f"%u:vgpr_{width}({ty}) = IMPLICIT_DEF")
    if case in (9, 13):
        lines.append("%f = G_FREEZE %u")
    if case == 13 and target:
        lines.append("%g = G_FREEZE %u")

    def minimum(out, first):
        if case == 14 or target != (case == 2):
            args = {3: "cab", 5: "aba", 14: "bca"}.get(case) if target else None
            operands = ", ".join("%" + x for x in (args or [first, "b", "c"]))
            lines.append(f"%{out} = {OP} {operands}")
        else:
            op = "G_UMIN" if case == 6 else "G_SMIN"
            lines.extend([f"%t{out} = {op} %{first}, %b", f"%{out} = {op} %t{out}, %c"])

    if case in (11, 12):
        bound = "b" if case == 11 else "c"
        lines.append(f"%r = {OP} %u, %{bound}, %u" if target else "%r = G_SMIN %u, %b")
        outputs = "r"
    elif case == 8:
        minimum("r", "u")
        minimum("s", "u")
        outputs = "rs"
    elif case in (4, 10):
        if case == 4:
            lines.append("%sum = G_ADD %a, %b")
        minimum("r", "sum" if case == 4 else "a")
        lines.append("%s = G_XOR %r, %a")
        outputs = "s" if case == 4 else "rs"
    elif case in (9, 13):
        minimum("r", "g" if case == 13 and target else "f")
        outputs = "fr"
    else:
        minimum("r", "sum" if case in (7, 15) else "a")
        outputs = "r"
    for k, name in enumerate(outputs):
        if width == 16:
            lines.append(f"%out{k}:_(i32) = G_SEXT %{name}(i16)")
            name = f"out{k}"
        lines.append(f"$vgpr{k} = COPY %{name}(i32)")
    lines.append("S_ENDPGM 0, implicit $vgpr0" + (", implicit $vgpr1" if len(outputs) == 2 else ""))
    return fx.number(lines, ty)


def refusals():
    """D07–D13 and D16. D07 and D08 now require a mode outside the supported profile."""
    for op in ("FMED3", "CLAMP"):
        args = "%0" if op == "CLAMP" else "%0, %1, %2"
        yield op, "fp-environment: dx10-clamp", "f32", [f"%3:_(f32) = G_AMDGPU_{op} {args}"]
    for op in ("FMIN3", "FMAX3"):
        args = "%0, %1, %2"
        yield op, "missing target floating-point mode model", "f32", [f"%3:_(f32) = G_AMDGPU_{op} {args}"]
    wave = "missing wave execution state model"
    yield "READANYLANE", wave, "i32", ["%3:_(i32) = G_AMDGPU_READANYLANE %0"]
    yield "BALLOT", wave, "i32", ["%4:_(i1) = G_ICMP intpred(eq), %0(i32), %1",
                                   "%3:_(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.ballot), %4(i1)"]
    yield "BUFFER_LOAD", "missing execution and buffer memory model", "i32", [
        "%4:_(i128) = G_MERGE_VALUES %0(i32), %1, %2, %0",
        "%3:_(i32) = G_AMDGPU_BUFFER_LOAD %4(i128), %0(i32), %1, %2, 0, 0, 0 :: (load (s32), addrspace 8)"]
    yield "SMAX3", "no enabled extension for this operation", "i32", ["%3:_(i32) = G_AMDGPU_SMAX3 %0, %1, %2"]


def snapshots():
    for target in (False, True):
        pairs = {f"bind{case}_{w}": body(w, case, target) for w in (16, 32) for case in range(2, 16)}
        for alias, original in (("delta", "bind3_16"), ("epsilon", "bind5_32")):
            text = "\n".join(pairs[original])
            pairs[alias] = fx.renumber(text, fx.permutation(text))
        pairs["same_smin3"] = body(32, 10, True)
        undef = "%u:vgpr_32(i32) = IMPLICIT_DEF"
        pairs["same_sign"] = fx.number([
            undef, "%r = G_AMDGPU_SMIN3 %u, #1, %u" if target else "%r = G_SMIN %u, #0",
            "$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"])
        pairs["dead_min"] = fx.number([
            undef, "%f = G_FREEZE %u", "%dead = G_SMIN %f, #0",
            *(["%g = G_FREEZE %u"] if target else []),
            "$vgpr0 = COPY %f(i32)", "$vgpr1 = COPY %g(i32)" if target else "$vgpr1 = COPY %f(i32)",
            "S_ENDPGM 0, implicit $vgpr0, implicit $vgpr1"])
        # A deterministic source makes the wrong repeated-operand fold refutable
        # without enumerating source choices.
        pairs["wrong_shared"] = body(32, 11, True) if target else [
            *fx.block("%r = G_CONSTANT i32 0", "%r", entry=3), "S_ENDPGM 0, implicit $vgpr0"]
        controls = {f"generic{int(wrong)}_{w}": control(w, wrong, target) for w in (16, 32) for wrong in (True, False)}
        for op, _, ty, lines in refusals():
            inputs = [f"%{k}:_({ty}) = COPY $vgpr{k}" for k in range(3)]
            end = "S_ENDPGM 0, implicit $vgpr0"
            same = [*inputs, *lines, f"$vgpr0 = COPY %3({ty})", end]
            pairs["same_" + op] = same
            pairs["changed_" + op] = same if target else [*inputs, f"$vgpr0 = COPY %0({ty})", end]
        text = fx.module({**pairs, **controls})
        for prefix in ("same_", "changed_"):
            for op in ("FMED3", "CLAMP"):
                header = f"name:            {prefix}{op}\n"
                text = text.replace(header, header + "machineFunctionInfo:\n  mode:\n    dx10-clamp: false\n")
        yield text


def control(width, wrong, expanded):
    """Generic controls for the two steps on a shared pick under the unextended contract."""
    ty = f"i{width}"
    lines = ["%x:_(i32) = COPY $vgpr0"]
    if width == 16:
        lines.append("%b = G_TRUNC %x(i32)")
    b = "%b" if width == 16 else "%x"
    if wrong and not expanded:
        lines.append(f"%r = G_CONSTANT {ty} 0")
    else:
        lines.extend([f"%u:vgpr_{width}({ty}) = IMPLICIT_DEF", "%f = G_FREEZE %u"])
        if expanded:
            lines.extend([f"%t = G_SMIN %f, {b}", "%r = G_SMIN %t, %f"])
        else:
            lines.append(f"%r = G_SMIN %f, {b}")
    if width == 16:
        lines.append("%z:_(i32) = G_SEXT %r(i16)")
    lines.extend(["$vgpr0 = COPY " + ("%z" if width == 16 else "%r") + "(i32)", "S_ENDPGM 0, implicit $vgpr0"])
    return fx.number(lines, ty)


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name) / "pairs"
        cls.rows, checked = run_texts(cls.root, list(snapshots()))
        cls.again = {r["name"]: r for r in checked}

    def test_mir(self):
        for side in ("before", "after"):
            subprocess.run([fx.LLC, *TARGET, "-run-pass=none", "-verify-machineinstrs",
                            self.root / (side + ".mir"), "-o", os.devnull], check=True)

    def claim(self, name, expected):
        row, again = self.rows[name], self.again[name]
        want = expected["expected"]
        basis = {"PROVED": "function-theorem", "REFUTED": "function-refutation"}[want]
        detail = None
        if want == "REFUTED":
            path, = self.root.glob(f"out/evidence/*-{name}")
            attempts = [json.loads(line) for line in (path / "attempts.jsonl").read_bytes().splitlines()]
            detail = [a["detail"] for a in attempts if a["strategy"] == "refute"]
        self.assertEqual((row["status"], row["scope"], row["basis"], row["function"]["status"]),
                         (want, expected["scope"], basis, want), detail)
        self.assertEqual((again["status"], again["claim"]["status"], again["claim"]["basis"], again["function"]["status"]),
                         (expected["strictReplay"], want, basis, want))
        model, = row["semanticExtensions"]
        self.assertEqual(model["operations"], [OP])
        self.assertEqual(again["semanticExtensions"], [model])
        if want == "REFUTED":
            ref = json.loads((path / "refutation.json").read_bytes())
            self.assertTrue(ref["inputs"])
            self.assertEqual(row["function"]["inputs"], ref["inputs"])
            self.assertIn(("refute", "symbolic", ref["theorem"]),
                          [(a["strategy"], a["source"], a["detail"]) for a in attempts])
            if expected["id"].startswith(("F12-", "F13-")):
                self.assertTrue(ref["ends"]["old"]["every"])
                self.assertTrue(ref["ends"]["new"]["coins"])

    def test_function_claims(self):
        """F02–F15, F17. Exclude renamed copies and the separate real captures from the counts."""
        for w in (16, 32):
            verdicts = []
            for case in range(2, 16):
                name = f"bind{case}_{w}"
                with self.subTest(name=name):
                    self.claim(name, FROZEN[f"F{case:02}-s{w}"])
                    count = 2 if case in (8, 9, 10, 13) else 1
                    self.assertEqual(len(self.rows[name]["observations"]), count)
                    verdicts.append(self.rows[name]["status"])
            for verdict, minimum in FROZEN["F17"]["minimum"].items():
                self.assertGreaterEqual(verdicts.count(verdict), minimum)

    @native_report.retired(native_report.DOCUMENTS)
    def test_renamed(self):
        for name, case in (("delta", "F03-s16"), ("epsilon", "F05-s32")):
            with self.subTest(name=name):
                self.claim(name, FROZEN[case])

    @native_report.retired(native_report.DOCUMENTS)
    def test_allowed_execution_is_rejected(self):
        """Equal target picks restore the shared freeze. Check the resealed evidence in Lean."""
        def share(ref):
            row, = ref["ends"]["new"]["coins"]
            row[:] = [row[0]] * len(row)

        source, = self.root.glob("out/evidence/*-bind13_16")
        with tempfile.TemporaryDirectory(dir=source.parent) as tmp:
            path = Path(tmp)
            shutil.copytree(source, path, dirs_exist_ok=True)
            edit(path, "refutation.json", share)
            reseal(path)
            code, _, error = replay(path)
            self.assertEqual(code, 1, error)
            self.assertIn("Lean did not confirm the counterexample", error)

    def test_repeated_operand(self):
        for name, want in (("bind11_32", "PROVED"), ("wrong_shared", "REFUTED")):
            row, again = self.rows[name], self.again[name]
            self.assertEqual((row["status"], row["scope"]), (want, "Function"))
            self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                             ("ACCEPTED", want, want))

    def test_wide_choice_separation(self):
        for name in ("same_sign", "dead_min"):
            row, again = self.rows[name], self.again[name]
            self.assertEqual((row["status"], row["scope"]), ("REFUTED", "Function"))
            self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                             ("ACCEPTED", "REFUTED", "REFUTED"))
            path, = self.root.glob(f"out/evidence/*-{name}")
            ref = json.loads((path / "refutation.json").read_bytes())
            self.assertTrue(ref["ends"]["old"]["every"])
            graphs = {s: json.loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
            contract = json.loads((path / "contract.json").read_bytes())
            source, _, _ = region_program.render_refutation(graphs, ref["inputs"], ref["ends"], contract)
            self.assertIn("separateMinima", source)
            self.assertEqual(digest(source), ref["lean"])

    def test_shared_pick_controls(self):
        """Function checks and strict replay of generic code under ComparisonContract/v3."""
        for w in (16, 32):
            for k, want in enumerate(("PROVED", "REFUTED")):
                name = f"generic{k}_{w}"
                row, again = self.rows[name], self.again[name]
                self.assertEqual((row["status"], row["scope"]), (want, "Function"))
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                 ("ACCEPTED", want, want))

    def test_unsupported_changes_and_identical_programs(self):
        """Unmodeled operations remain blockers even when both snapshots have the same graph."""
        for op, reason, _, _ in refusals():
            for prefix, status in (("changed_", "UNSUPPORTED"), ("same_", "NO_GMIR_CHANGE")):
                name = prefix + op
                with self.subTest(name=name):
                    row, again = self.rows[name], self.again[name]
                    self.assertEqual((row["status"], again["status"], again["claim"]["status"]),
                                     (status, "ACCEPTED", status))
                    self.assertIsNone(again["function"])
                    key = "llvm.amdgcn.ballot" if op == "BALLOT" else "G_AMDGPU_" + op
                    gap = f"target-model: {key}: {reason}"
                    self.assertIn(gap, [g["name"] for g in row["gaps"]])
                    if status == "UNSUPPORTED":
                        self.assertEqual(row["reason"], gap)
                    if op == "BUFFER_LOAD":
                        self.assertIn("memory-effect", [g["name"] for g in row["gaps"]])

    def test_strict_replay_without_certificates(self):
        """Replay this expansion alone, without a library audit from other jobs."""
        path, = self.root.glob("out/evidence/*-same_smin3")
        self.assertEqual(self.rows["same_smin3"]["status"], "NO_GMIR_CHANGE")
        self.assertEqual(self.rows["same_smin3"]["semanticExtensions"][0]["operations"], [OP])
        self.assertEqual(json.loads((path / "instances.json").read_bytes())["instances"], [])
        code, answer, error = replay(path)
        self.assertEqual(code, 0, error)
        self.assertEqual((answer["status"], answer["libraryChecks"]), ("ACCEPTED", 1))
        row, = native_report.manifests(path, answer)
        self.assertIn("library", row["rechecked"])
        self.assertIn("semanticExtensions", row["rechecked"])
        self.assertNotIn("certificates", row["rechecked"])
        self.assertIn("propext", row["trusted"][-1])

    def test_choice_binding(self):
        """D06. Inspect the exact choice program of each checked graph, including both occurrences of u."""
        for w in (16, 32):
            for case in range(8, 14):
                name = f"bind{case}_{w}"
                with self.subTest(name=name):
                    path, = self.root.glob(f"out/evidence/*-{name}")
                    row, again = self.rows[name], self.again[name]
                    self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", row["status"]))
                    self.assertEqual(row["function"]["status"], FROZEN[f"F{case:02}-s{w}"]["expected"])
                    want = "PROVED" if case <= 11 else "REFUTED"
                    self.assertEqual((row["status"], row["scope"], again["function"]["status"]),
                                     (want, "Function", want))
                    self.claim(name, FROZEN[f"F{case:02}-s{w}"])
                    graphs = {s: json.loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
                    for side, program in region_program.programs(graphs).items():
                        self.binding(program, w, case, side == "new")

    def binding(self, program, w, case, target):
        (insts, _), = program.blocks
        picks = [i[2] for i in insts if i[0] == "pick"]
        frozen = [i for i in insts if i[0] == "freeze"]
        count = 0 if case == 10 else 2 if case == 8 or case == 13 and target else 1
        self.assertEqual(len(picks), count)
        self.assertEqual(len(set(picks)), count)
        self.assertEqual([i[3] for i in frozen], picks if case in (9, 13) else [])

        def ops(key):
            return [(i[1], [a[1] for a in i[2][3]]) for i in insts
                    if not region_program.is_site(i) and i[2][:2] == ("op", key)]
        mins = ops("G_SMIN")
        a, b, c = (1, 3, 5) if w == 16 else (0, 1, 2)
        if case in (11, 12):
            self.assertEqual(mins[0][1], [picks[0], c if case == 12 and target else b])
            self.assertEqual([args for _, args in mins[1:]], [[mins[0][0], picks[0]]] if target else [])
            return
        firsts = picks if case == 8 else [a] if case == 10 else [frozen[-1][2]]
        self.assertEqual(len(mins), 2 * len(firsts))
        for k, first in enumerate(firsts):
            (tmp, inner), (result, outer) = mins[2*k:2*k+2]
            self.assertEqual((inner, outer), ([first, b], [tmp, c]))
        if case == 10:
            self.assertEqual(ops("G_XOR")[0][1], [result, a])
        if case in (9, 10, 13):
            # The first observable value is the original freeze (even in F13) or the shared result.
            outputs = [args[0] for _, args in ops("G_SEXT")] if w == 16 else [
                i[2][1] for i in insts if not region_program.is_site(i) and i[2][0] == "in" and i[1] >= region_program.LOCATIONS]
            self.assertEqual(outputs[0], result if case == 10 else frozen[0][2])
            if case == 13 and target:
                self.assertNotEqual(frozen[0][2], frozen[1][2])


class Boundaries(unittest.TestCase):
    def refused(self, number, row, diagnostic):
        self.assertEqual(row["status"], FROZEN[f"F-B{number:02}"]["expected"])
        self.assertIn(diagnostic, row["reason"])
        self.assertIsNone(row["function"])

    def test_refusals(self):
        """Invalid importer controls. No LLVM pass produces these malformed profiles or instructions."""
        for number, old, new, reason in (
                (1, "amdgcn-amd-amdhsa", "x86_64-unknown-linux", "architecture mismatch"),
                (2, "gfx1250", "gfx900", "required target capability unavailable"),
                (3, "+wavefrontsize32", "+wavefrontsize64", "required target capability unavailable"),
                (6, OP, "nsw " + OP, "flag"),
                (7, OP + " %0, %1, %2", OP + " %0, %1, %2, implicit $vgpr0", "effect"),
                (8, '"target-cpu"="gfx1250"', "", "no applicable target"),
                (8, '"target-features"="+wavefrontsize32"', "", "no applicable target"),
                (9, "selected:        false", "selected:        true", "selected MIR")):
            with self.subTest(number=number, change=old):
                case = case_of([BEFORE, AFTER.replace(old, new)], "min32")
                self.assertIsNone(case.planner)
                case.settle({})
                self.refused(number, case.report(), reason)
        _, row = extract([BEFORE, AFTER.replace(OP, "G_AMDGPU_UNREGISTERED")])
        self.refused(4, row, "unmodeled-target-opcode")
        wide = fx.module({"f": ["%0:_(i32) = COPY $vgpr0", "%1:_(i64) = G_SEXT %0(i32)",
                                f"%2:_(i64) = {OP} %1, %1, %1", "%3:_(i32) = G_TRUNC %2(i64)",
                                "$vgpr0 = COPY %3(i32)", "S_ENDPGM 0, implicit $vgpr0"]})
        case = case_of([wide.replace(OP + " %1, %1, %1", "G_SMIN %1, %1"), wide])
        case.settle({})
        self.refused(5, case.report(), "shape")

    def test_capture_refusals(self):
        base = case_of([BEFORE, AFTER], "min32")
        for number, compiler, reason in ((10, None, "compiler identity"), (11, {"commit": "0" * 40}, "compiler revision")):
            with self.subTest(number=number):
                capture = dict(base.capture, source="same-run", captureCompiler=compiler)
                case = regions.Case(base.texts, base.name, capture, base.comparison, base.budget, regions.Clock())
                case.settle({})
                self.refused(number, case.report(), reason)

    def test_compiler(self):
        with self.assertRaisesRegex(Unsupported, "compiler revision"):
            project(AFTER, "min16", "new", revision="0" * 40)
        capture = case_of([BEFORE, BEFORE], "min16").capture
        with self.assertRaisesRegex(Unsupported, "compiler identity"):
            project(AFTER, "min32", "new", capture=dict(capture, source="same-run"))

    def test_wrong_rule(self):
        """D05. Even type-correct substitutions must match the theorem at these actual arguments."""
        declaration = families.target_operation(OP)
        for first in (("G_UMIN", (0, 1)), ("G_SMIN", (1, 0))):
            wrong = replace(declaration, steps=(first, declaration.steps[1]))
            with self.subTest(first=first), patch.dict(families.TABLES["operations"], {OP: wrong}):
                with self.assertRaisesRegex(Unsupported, "rejected target expansion"):
                    project(AFTER, "min32", "new")
        other = "G_AMDGPU_UNREGISTERED"
        with patch.dict(families.TABLES["operations"], {other: replace(declaration, name=other)}):
            with self.assertRaisesRegex(Unsupported, "rejected target expansion"):
                project(AFTER.replace(OP, other), "min32", "new")

    def test_d16_reproduction(self):
        """Keep the historical median distinct from the current missing-model control."""
        case = FROZEN["D16"]
        results = json.loads((PHASE / "results-D.json").read_bytes())["results"]
        methods, = (row for row in results if row["id"] == case["id"])
        (name, _, _, lines), = (row for row in refusals() if row[1] == case["reason"])
        op = families.target_operation("G_AMDGPU_" + name)
        self.assertIn(op.name, " ".join(lines).split())
        self.assertFalse(op.lean)
        self.assertEqual(op.gap, case["reason"])
        self.assertTrue(families.target_operation("G_AMDGPU_SMED3").theorem)

        document = (PHASE / "checked-expansion.md").read_text()
        text = document.partition("## Reproduction\n")[2].partition("\n## ")[0]
        self.assertIn("`G_AMDGPU_SMED3`", text)
        self.assertIn(f"`{op.name}`", text)
        self.assertIn(f"`target-model: {op.name}: {op.gap}`", text)
        for prefix, status in (("changed", case["expected"]), ("same", "NO_GMIR_CHANGE")):
            self.assertRegex(text, f"`{prefix}_{name}`[^`]*`{status}`")
        required = {methods["test"], methods["production"], "test_region_alignment.Projection.test_banks",
                    "test_amdgpu_med3.Production.test_functions"}
        commands = [block.partition("```")[0].split() for block in text.split("```sh")[1:]]
        self.assertTrue(any(required.issubset(command) for command in commands), required)

    def test_missing_models(self):
        """Reader negatives. Operand syntax alone cannot enable any other target operation."""
        for op in ("G_AMDGPU_FFBH_U32", "G_AMDGPU_FFBL_B32"):
            with self.assertRaisesRegex(Unsupported, "unsupported operand shape"):
                project(AFTER.replace(OP, op), "min32", "new")
        for reason, names in (
                ("missing target floating-point mode model", ("FMIN3", "FMAX3")),
                ("missing wave execution state model", ("READANYLANE", "BALLOT")),
                ("missing execution and buffer memory model", ("BUFFER_LOAD",)),
                ("no enabled extension", ("UMIN3", "SMAX3", "UMAX3")),
                ("unsupported operand shape", ("S_MUL_U64_U32", "S_MUL_I64_I32"))):
            for name in names:
                op = "G_INTRINSIC intrinsic(@llvm.amdgcn.ballot)," if name == "BALLOT" else "G_AMDGPU_" + name
                with self.subTest(name=name):
                    _, _, graph = project(AFTER.replace(OP, op), "min32", "new")
                    ins, = (i for i in graph.instrs if i["opKey"].startswith(op.split()[0]))
                    self.assertIn(reason, ins["effects"]["unknowns"][0])
                    with self.assertRaises(region_program.Unsupported):
                        region_program.Program(graph.doc)

    def test_retained_effects(self):
        """D14. An unrelated memory or ordering effect survives the checked substitution."""
        store = "G_STORE %0(i32), %13(p3)"
        for line, event, reason in (
                (store + " :: (volatile store (s32), addrspace 3)",
                 ("memory-effect", True, [], False), "volatile-effect"),
                (store + " :: (store monotonic (s32), addrspace 3)",
                 ("atomic-effect", False, ["monotonic"], False), "atomic-effect"),
                ("G_FENCE 7, 1", ("fence-effect", False, ["seq_cst"], True), "unmodeled-memory-opcode"),
                ("S_BARRIER", None, "unmodeled-opcode"),
                (store, ("memory-effect", False, [], False), "missing-memory-operand")):
            with self.subTest(line=line):
                pointer = "%13:vgpr(p3) = G_INTTOPTR %1(i32)\n    " if line.startswith(store) else ""
                text = AFTER.replace("    %12:vgpr(i32) = ", f"    {pointer}{line}\n    %12:vgpr(i32) = ")
                _, profile, graph = project(text, "min32", "new")
                ins, = (i for i in graph.doc["instrs"] if i["opKey"].split()[0] == line.split()[0])
                if event:
                    e, = ins["effects"]["events"]
                    self.assertEqual((e["kind"], e["volatile"], e["orders"], e["fence"]), event)
                    self.assertIn(("volatile-effect" if e["volatile"] else e["kind"], ins["id"]), summary_gaps(graph))
                    self.assertEqual(region_memory.gap(graph.doc, graph.doc, [profile, profile]), reason + ": " + ins["id"])
                else:
                    self.assertTrue(region_memory.untracked(ins))
                    self.assertIn((reason, ins["id"]), summary_gaps(graph))
                with self.assertRaises(region_program.Unsupported):
                    region_program.Program(graph.doc)
