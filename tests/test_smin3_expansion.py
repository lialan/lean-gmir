"""Phase 2.11 D. The checked application and the sites of its original operands."""
from dataclasses import replace
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import region_fixtures as fx
import families
import region_memory
import region_program
from mir import Unsupported
from region_replay import project
from test_amdgpu_gmir import AFTER, BEFORE, OP
from test_choice_production import run_texts
from test_region_report import replay
from test_region_repairs import case_of
from test_smin3 import TARGET


def body(width, case, target):
    """F08–F13 in the notation of the freeze. Return every result in an i32 VGPR."""
    ty = f"i{width}"
    lines = []
    for i, name in enumerate("abc"):
        if width == 16:
            lines.extend([f"%{name}32:_(i32) = COPY $vgpr{i}", f"%{name} = G_TRUNC %{name}32(i32)"])
        else:
            lines.append(f"%{name} = COPY $vgpr{i}")
    if case != 10:
        lines.append(f"%u:vgpr_{width}({ty}) = IMPLICIT_DEF")
    if case in (9, 13):
        lines.append("%f = G_FREEZE %u")
    if case == 13 and target:
        lines.append("%g = G_FREEZE %u")

    def minimum(out, first):
        if target:
            lines.append(f"%{out} = {OP} %{first}, %b, %c")
        else:
            lines.extend([f"%t{out} = G_SMIN %{first}, %b", f"%{out} = G_SMIN %t{out}, %c"])

    if case in (11, 12):
        bound = "b" if case == 11 else "c"
        lines.append(f"%r = {OP} %u, %{bound}, %u" if target else "%r = G_SMIN %u, %b")
        outputs = "r"
    elif case == 8:
        minimum("r", "u")
        minimum("s", "u")
        outputs = "rs"
    elif case == 10:
        minimum("r", "a")
        lines.append("%s = G_XOR %r, %a")
        outputs = "rs"
    else:
        minimum("r", "g" if case == 13 and target else "f")
        outputs = "fr"
    for k, name in enumerate(outputs):
        if width == 16:
            lines.append(f"%out{k}:_(i32) = G_SEXT %{name}(i16)")
            name = f"out{k}"
        lines.append(f"$vgpr{k} = COPY %{name}(i32)")
    lines.append("S_ENDPGM 0, implicit $vgpr0" + (", implicit $vgpr1" if len(outputs) == 2 else ""))
    return fx.number(lines, ty)


def refusals():
    """D07–D13 and D16. Each result is observable, including the ballot and buffer read."""
    for op in ("FMED3", "CLAMP", "FMIN3", "FMAX3"):
        args = "%0" if op == "CLAMP" else "%0, %1, %2"
        yield op, "missing target floating-point mode model", "f32", [f"%3:_(f32) = G_AMDGPU_{op} {args}"]
    wave = "missing wave execution state model"
    yield "READANYLANE", wave, "i32", ["%3:_(i32) = G_AMDGPU_READANYLANE %0"]
    yield "BALLOT", wave, "i32", ["%4:_(i1) = G_ICMP intpred(eq), %0(i32), %1",
                                   "%3:_(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.ballot), %4(i1)"]
    yield "BUFFER_LOAD", "missing execution and buffer memory model", "i32", [
        "%4:_(i128) = G_MERGE_VALUES %0(i32), %1, %2, %0",
        "%3:_(i32) = G_AMDGPU_BUFFER_LOAD %4(i128), %0(i32), %1, %2, 0, 0, 0 :: (load (s32), addrspace 8)"]
    yield "SMED3", "no enabled extension for this operation", "i32", ["%3:_(i32) = G_AMDGPU_SMED3 %0, %1, %2"]


def snapshots():
    for target in (False, True):
        pairs = {f"bind{case}_{w}": body(w, case, target) for w in (16, 32) for case in range(8, 14)}
        pairs["same_smin3"] = body(32, 10, True)
        controls = {f"generic{int(wrong)}_{w}": control(w, wrong, target) for w in (16, 32) for wrong in (True, False)}
        for op, _, ty, lines in refusals():
            inputs = [f"%{k}:_({ty}) = COPY $vgpr{k}" for k in range(3)]
            end = "S_ENDPGM 0, implicit $vgpr0"
            same = [*inputs, *lines, f"$vgpr0 = COPY %3({ty})", end]
            pairs["same_" + op] = same
            pairs["changed_" + op] = same if target else [*inputs, f"$vgpr0 = COPY %0({ty})", end]
        yield fx.module({**pairs, **controls})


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
        cls.again = {Path(r["evidence"]).name.split("-", 1)[1]: r for r in checked}

    def test_mir(self):
        for side in ("before", "after"):
            subprocess.run([fx.LLC, *TARGET, "-run-pass=none", "-verify-machineinstrs",
                            self.root / (side + ".mir"), "-o", os.devnull], check=True)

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

    def test_choice_binding(self):
        """D06. Inspect the exact choice program of each checked graph, including both occurrences of u."""
        for w in (16, 32):
            for case in range(8, 14):
                name = f"bind{case}_{w}"
                with self.subTest(name=name):
                    path, = self.root.glob(f"out/evidence/*-{name}")
                    self.assertIsNone(self.rows[name]["function"])
                    self.assertEqual(self.again[name]["status"], "ACCEPTED")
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

    def test_missing_models(self):
        """Reader negatives. Operand syntax alone cannot enable any other target operation."""
        for reason, names in (
                ("missing target floating-point mode model", ("FMED3", "CLAMP", "FMIN3", "FMAX3")),
                ("missing wave execution state model", ("READANYLANE", "BALLOT")),
                ("missing execution and buffer memory model", ("BUFFER_LOAD",)),
                ("no enabled extension", ("UMIN3", "SMAX3", "UMAX3", "SMED3", "UMED3", "FFBH_U32", "FFBL_B32",
                                          "S_MUL_U64_U32", "S_MUL_I64_I32"))):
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
        for line in ("G_STORE %0, %1 :: (volatile store (s32))", "G_STORE %0, %1 :: (store monotonic (s32))",
                     "G_FENCE 7, 1", "S_BARRIER", "G_STORE %0, %1"):
            with self.subTest(line=line):
                text = AFTER.replace("    %12:vgpr(i32) = ", f"    {line}\n    %12:vgpr(i32) = ")
                _, profile, graph = project(text, "min32", "new")
                ins, = (i for i in graph.doc["instrs"] if i["opKey"].split()[0] == line.split()[0])
                self.assertTrue(ins["effects"])
                self.assertTrue(region_memory.untracked(ins) or region_memory.gap(graph.doc, graph.doc, [profile, profile]))
                with self.assertRaises(region_program.Unsupported):
                    region_program.Program(graph.doc)
