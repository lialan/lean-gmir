"""G_AMDGPU_SMIN3 in a function: the verdict of each pair, with shared, repeated and separate choices of the operands."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_amdgpu_gmir import OP
from test_choice_production import run_texts
from test_smin3 import TARGET

FROZEN = {row["id"]: row for row in json.loads((fx.ROOT / "tests/data/smin3-cases.json").read_bytes())["cases"]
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
    """An operation without a claim about the function: its name, the reason, the type and the lines."""
    for op in ("FMIN3", "FMAX3"):
        yield op, f"unsupported G_AMDGPU_{op}", "f32", [f"%3:_(f32) = G_AMDGPU_{op} %0, %1, %2"]
    yield "READANYLANE", "missing register bank", "i32", ["%3:_(i32) = G_AMDGPU_READANYLANE %0"]
    yield "BALLOT", "lane-local exit", "i32", ["%4:_(i1) = G_ICMP intpred(eq), %0(i32), %1",
                                               "%3:_(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.ballot), %4(i1)"]
    yield "BUFFER_LOAD", "requires single-block effect-free SSA", "i32", [
        "%4:_(i128) = G_MERGE_VALUES %0(i32), %1, %2, %0",
        "%3:_(i32) = G_AMDGPU_BUFFER_LOAD %4(i128), %0(i32), %1, %2, 0, 0, 0 :: (load (s32), addrspace 8)"]
    yield "SMAX3", "unsupported G_AMDGPU_SMAX3", "i32", ["%3:_(i32) = G_AMDGPU_SMAX3 %0, %1, %2"]


def floats():
    """G_AMDGPU_FMED3 and G_AMDGPU_CLAMP have a model. The other side of each pair returns %0."""
    yield "FMED3", None, "f32", ["%3:_(f32) = G_AMDGPU_FMED3 %0, %1, %2"]
    yield "CLAMP", None, "f32", ["%3:_(f32) = G_AMDGPU_CLAMP %0"]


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
        for op, _, ty, lines in (*refusals(), *floats()):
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
    """Generic controls for the two steps on a shared pick, without a target operation."""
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

    def claim(self, name, want):
        row, again = self.rows[name], self.again[name]
        basis = {"PROVED": "function-theorem", "REFUTED": "function-refutation"}[want]
        self.assertEqual((row["status"], row["scope"], row["basis"]), (want, "Function", basis), row.get("reason"))
        self.assertEqual(row["function"]["status"], want)
        self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
        self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]), ("ACCEPTED", want, want))

    def test_function_claims(self):
        """The renamed copies are not in the counts."""
        for w in (16, 32):
            verdicts = []
            for case in range(2, 16):
                name = f"bind{case}_{w}"
                verdicts.append(self.rows[name]["status"])
                with self.subTest(name=name):
                    expected = FROZEN[f"F{case:02}-s{w}"]
                    self.assertEqual((expected["scope"], expected["strictReplay"]), ("Function", "ACCEPTED"))
                    self.claim(name, expected["expected"])
                    if expected["expected"] == "REFUTED":
                        self.assertTrue(self.rows[name]["function"]["inputs"])
            for verdict, minimum in FROZEN["F17"]["minimum"].items():
                self.assertGreaterEqual(verdicts.count(verdict), minimum)

    def test_renamed_registers(self):
        for alias, original in (("delta", "F03-s16"), ("epsilon", "F05-s32")):
            with self.subTest(alias):
                self.claim(alias, FROZEN[original]["expected"])

    def test_repeated_operand(self):
        for name, want in (("bind11_32", "PROVED"), ("wrong_shared", "REFUTED")):
            with self.subTest(name):
                self.claim(name, want)

    def test_wide_choice_separation(self):
        for name in ("same_sign", "dead_min"):
            with self.subTest(name):
                self.claim(name, "REFUTED")

    def test_shared_pick_controls(self):
        """The same choices in generic code, without a target operation."""
        for w in (16, 32):
            for k, want in enumerate(("PROVED", "REFUTED")):
                with self.subTest(width=w, want=want):
                    self.claim(f"generic{k}_{w}", want)

    def test_operations_without_a_claim(self):
        for op, reason, _, _ in refusals():
            with self.subTest(op):
                row, again = self.rows["changed_" + op], self.again["changed_" + op]
                self.assertEqual((row["status"], row["reason"], row["function"]), ("UNSUPPORTED", reason, None))
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]),
                                 ("ACCEPTED", "UNSUPPORTED", None))

    def test_float_operations(self):
        for op, *_ in floats():
            with self.subTest(op):
                self.claim("changed_" + op, "REFUTED")

    def test_identical_programs(self):
        """Equal texts need no model of the operation."""
        for name in ("same_smin3", *("same_" + op for op, *_ in (*refusals(), *floats()))):
            with self.subTest(name):
                row, again = self.rows[name], self.again[name]
                self.assertEqual((row["status"], row["function"]), ("NO_GMIR_CHANGE", None))
                self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", "NO_GMIR_CHANGE"))


if __name__ == "__main__":
    unittest.main()
