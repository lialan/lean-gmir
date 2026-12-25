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


def snapshots():
    for target in (False, True):
        pairs = {f"bind{case}_{w}": body(w, case, target) for w in (16, 32) for case in range(8, 14)}
        controls = {f"generic{int(wrong)}_{w}": control(w, wrong, target) for w in (16, 32) for wrong in (True, False)}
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
        """Function checks and strict replay of generic code under ComparisonContract/v2."""
        for w in (16, 32):
            for k, want in enumerate(("PROVED", "REFUTED")):
                name = f"generic{k}_{w}"
                row, again = self.rows[name], self.again[name]
                self.assertEqual((row["status"], row["scope"]), (want, "Function"))
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                 ("ACCEPTED", want, want))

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
                with self.subTest(name=name), self.assertRaisesRegex(region_program.Unsupported, reason):
                    project(AFTER.replace(OP, op), "min32", "new")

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
