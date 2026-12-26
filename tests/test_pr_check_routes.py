"""Regression coverage for selecting IR owners and preserving MIR replay controls."""
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_pr_infra import gisel, live_ir, live_pr, test_live_pr
import compilers
import live_checks
from worker import HEADER


class Owners(unittest.TestCase):
    def select(self, label, want=True):
        text = ("; RUN: llc -global-isel %s | FileCheck %s --check-prefix=GI\n"
                "define void @other() { ret void }\n"
                f"; GI-LABEL: {label}\n; GI: old\n"
                "define void @func() { ret void }\n")
        added = text.replace("; GI: old\n", "; GI: old\n; GI-NEXT: new\n")
        for old, new in ((text, added), (added, text)):
            changed, fresh = live_pr.ir_selection(test_live_pr.Frontend.change(old, new), new)
            self.assertFalse(fresh)
            self.assertEqual(set(live_ir.selected(live_ir.definitions(new), changed)), {"func"} if want else set())

    def test_p2081_asm_line_start(self):
        self.select("{{^}}func:")
        self.select("{{^.*}}func:", False)

    def test_p2082_mir_line_end(self):
        self.select("name: func{{$}}")
        self.select("name: func{{.*}}", False)

    def test_p2083_fallback_warning_owner(self):
        self.select("warning: Instruction selection used fallback path for func")
        self.select("warning: Instruction selection used fallback path for other", False)

    def test_p2084_ir_definition_header(self):
        self.select("define dso_local void @func(")
        self.select("declare void @func(", False)

    def test_p2085_assembly_symbol_comment(self):
        self.select("func: // @func")
        self.select("_func: # @func")
        self.select("func: // @other", False)


# RUN lines from llvm/test/CodeGen in worker.HEADER["llvm"].
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
CASES = r"""
2086 embedded AArch64/GlobalISel/legalize-property.mir llc -O0 -run-pass=legalizer %s -o - | FileCheck %s
2087 preset AMDGPU/GlobalISel/inst-select-icmp.mir llc -mtriple=amdgpu10.10 -run-pass=instruction-select -o - %s | FileCheck -check-prefix=GCN -DVCCRC=sreg_32_xm0_xexec %s
2088 global-isel-abort AArch64/GlobalISel/opt-fold-trunc-tbz-tbnz.mir llc -mtriple aarch64-unknown-unknown -run-pass=instruction-select -global-isel-abort=1 %s -o - | FileCheck %s
2089 amdgpu-global-isel-new-legality AMDGPU/GlobalISel/no-legalize-atomic.mir llc -amdgpu-global-isel-new-legality -mtriple=amdgpu6.00-mesa-mesa3d -O0 -run-pass=legalizer -global-isel-abort=0 -o - %s | FileCheck %s
2090 disable-gisel-legality-check RISCV/GlobalISel/regbankselect/zilsd-load-store-rv32.mir llc -mtriple=riscv32 -mattr=+zilsd -run-pass=reg-bank-select  -disable-gisel-legality-check -simplify-mir %s -o - | FileCheck %s
2091 regbankselect-greedy AMDGPU/GlobalISel/regbankselect-amdgcn.else.64.mir llc -mtriple=amdgpu8.03 -run-pass=reg-bank-select -regbankselect-greedy -o - %s | FileCheck %s
2092 verify-machineinstrs AMDGPU/GlobalISel/inst-select-or-vcc-wave64.mir llc -mtriple=amdgpu6.00-amd-amdhsa -run-pass=instruction-select -verify-machineinstrs  -global-isel-abort=0 -o - %s | FileCheck -check-prefix=WAVE64 %s
2093 enable-cse-in-legalizer AArch64/GlobalISel/legalize-ext-cse.mir llc -mtriple=aarch64 -run-pass=legalizer %s -o - -enable-cse-in-legalizer=1 | FileCheck %s
2094 code-model AArch64/GlobalISel/select-gv-cmodel-tiny.mir llc -mtriple=aarch64 -code-model=tiny -run-pass=instruction-select -O0 %s -o - | FileCheck %s
2095 float-abi ARM/GlobalISel/arm-legalize-vfp4.mir llc -mtriple arm-linux-gnu -mattr=+vfp4,+soft-float -float-abi=soft -run-pass=legalizer %s -o - | FileCheck %s  -check-prefix CHECK -check-prefix SOFT -check-prefix SOFT-ABI
2096 amdhsa-code-object-version AMDGPU/GlobalISel/legalize-trap-gfx11.mir llc -mtriple=amdgpu11--amdhsa --amdhsa-code-object-version=6 -o - -run-pass=legalizer %s | FileCheck -check-prefix=GFX1100 %s
2097 allow-ginsert-as-artifact AMDGPU/GlobalISel/legalize-freeze.mir llc -O0 -mtriple=amdgpu6.00-mesa-mesa3d -run-pass=legalizer -allow-ginsert-as-artifact=0 -global-isel-abort=0 %s -o - | FileCheck %s
2098 bank-pair AMDGPU/GlobalISel/regbankselect-fptosi-sat.mir llc -mtriple=amdgpu8.03 -run-pass=amdgpu-reg-bank-select,amdgpu-reg-bank-legalize -o - %s | FileCheck %s
2099 pass-remarks-missed AArch64/GlobalISel/debug-loc-legalize-tail-call.mir llc %s -mtriple=aarch64-unknown-unknown -run-pass=legalizer -pass-remarks-missed=gisel* -o - 2>&1 | FileCheck %s
2100 filetype AMDGPU/GlobalISel/legalize-amdgcn.if.xfail.mir llc -mtriple=amdgpu8.03-mesa-mesa3d -run-pass=legalizer -global-isel-abort=2 -pass-remarks-missed='gisel*' %s -filetype=null 2>&1 | FileCheck -check-prefix=ERR %s
"""


def cases():
    for line in CASES.strip().splitlines():
        yield line.split(" ", 3)


class Controls(unittest.TestCase):
    def route(self, relative, command):
        backend = relative.split("/")[0]
        report = dict(patchedTree="tree", _tools={"tree": {backend: {}, "FileCheck": {}}})
        src = ('--- |\n  target triple = "aarch64--"\n...\n' if "-mtriple" not in command else "")
        src += "---\nname: f\nbody: |\n  bb.0:\n    ; GCN: [[VCCRC]]\n...\n"
        row = dict(status="UNSUPPORTED", command=command)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/Path(relative).name
            path.write_text(src)
            with patch.object(live_ir, "trusted_tool", side_effect=lambda r, rev, name: dict(path=name)), \
                    patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, b"dump", b"")) as proc:
                live_checks.snapshot_test(report, row, path)
            self.assertEqual(row.get("regression"), "PASSED", command)
            self.assertEqual(row["status"], "UNSUPPORTED")
            llc, check = proc.call_args_list
            args = [a for a in gisel.llc_tokens(command)[1:] if a not in ("-o", "-", "%s", "2>&1")]
            self.assertEqual(llc.args[0], [backend, *args, str(path), "-o", "-"])
            self.assertEqual(llc.kwargs["stderr"], subprocess.STDOUT if "2>&1" in command else subprocess.PIPE)
            self.assertEqual(check.kwargs["input"], b"dump")
            opts = shlex.split(command.partition("|")[2])[1:]
            self.assertEqual(check.args[0], ["FileCheck", str(path), *(opt for opt in opts if opt != "%s")])


def control_case(relative, command):
    def test(self):
        self.route(relative, command)
    return test


for number, kind, relative, command in cases():
    setattr(Controls, f"test_p{number}_" + kind.replace("-", "_"), control_case(relative, command))


class Boundaries(unittest.TestCase):
    def test_control_owners(self):
        for target, stage, option in (
                ("aarch64", "legalizer", "-amdhsa-code-object-version=6"),
                ("amdgpu9.00", "instruction-select", "-allow-ginsert-as-artifact=0"),
                ("amdgpu9.00", "legalizer", "-disable-gisel-legality-check"),
                ("aarch64", "instruction-select", "-enable-cse-in-legalizer=1"),
                ("aarch64", "reg-bank-select", "-regbankselect-fast -regbankselect-greedy"),
                ("aarch64", "legalizer", "-pass-remarks-missed=other 2>&1"),
                ("aarch64", "legalizer", "-pass-remarks-missed=gisel*"),
                ("aarch64", "legalizer", "-filetype=null 2>&1"),
                ("amdgpu9.00", "amdgpu-reg-bank-legalize,amdgpu-reg-bank-select", ""),
                ("x86_64", "amdgpu-reg-bank-select,amdgpu-reg-bank-legalize", "")):
            cmd = f"llc -mtriple={target} -run-pass={stage} %s -o - {option}"
            with self.subTest(cmd=cmd), self.assertRaises(ValueError):
                live_checks.snapshot_flags(gisel.llc_tokens(cmd), True)

    def test_unused_preset_not_sent(self):
        run = dict(command="llc -mtriple=aarch64 -run-pass=legalizer %s -o - | FileCheck -DBANK=gpr %s")
        with tempfile.TemporaryDirectory() as tmp, patch.object(live_ir, "trusted_tool") as tool:
            p = Path(tmp)/"test.mir"
            p.write_text("# CHECK: foo\n")
            report = dict(patchedTree="tree", _tools={"tree": {"AArch64": {}, "FileCheck": {}}})
            live_checks.snapshot_test(report, run, p)
            tool.assert_not_called()


@unittest.skipUnless(os.environ.get("GMIR_PR_TOOLS"), "provide the trusted pinned tool pair for LLVM replay")
class Upstream(unittest.TestCase):
    def test_original_unmodified_inputs(self):
        rev = HEADER["llvm"]
        report = dict(patchedTree=rev, _tools=json.loads(Path(os.environ["GMIR_PR_TOOLS"]).read_text()))
        with tempfile.TemporaryDirectory() as tmp:
            for number, kind, relative, command in cases():
                with self.subTest(case=number, kind=kind):
                    name = "llvm/test/CodeGen/" + relative
                    path = Path(tmp)/Path(name).name
                    path.write_bytes(compilers.git("cat-file", "blob", rev + ":" + name))
                    src = path.read_text()
                    self.assertIn(command, gisel.runs(src, mir=True, filecheck=True))
                    with patch.object(gisel, "runs", return_value=[command]):
                        row, = live_pr.analyze(dict(filename=name, status="added"), src, None, {},
                                               report=report, path=path)
                    self.assertEqual(row.get("regression"), "PASSED", row.get("reason"))
                    self.assertNotIn("passCompatibility", row)
                    flags = shlex.split(command.partition("|")[0])[1:]
                    args = [a.replace("%s", str(path)) for a in flags if a != "2>&1"]
                    original = subprocess.run([row["compiler"]["path"], *args], stdout=subprocess.PIPE, cwd=tmp,
                                              stderr=subprocess.STDOUT if "2>&1" in flags else subprocess.PIPE,
                                              timeout=30)
                    self.assertEqual(original.returncode, 0)
                    self.assertEqual(hashlib.sha256(original.stdout).hexdigest(), row["fileCheckInputSHA256"])
                    self.assertEqual(row["fileCheckExit"], 0)
