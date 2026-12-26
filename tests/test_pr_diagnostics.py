"""Diagnostic replay routing. The retained verdict is never a proof."""
from pathlib import Path
import re
import shlex
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_pr_infra import FILE, gisel, live_ir, live_pr


class DiagnosticRoutes(unittest.TestCase):
    def mock_run(self, path, command, check, *, tools=True, events=None):
        target = path.split("/")[0]
        outputs = events or [subprocess.CompletedProcess([], 0, check.encode(), b""),
                             subprocess.CompletedProcess([], 0, b"", b"")]
        manifest = {"tree": {target: {}, "FileCheck": {}}} if tools else {}
        report = dict(patchedTree="tree", _tools=manifest, runs=[], passHints=[], files=[path])
        with tempfile.TemporaryDirectory() as directory, \
                patch.object(live_ir, "trusted_tool", side_effect=lambda r, rev, name: dict(path="/tools/" + name)), \
                patch.object(subprocess, "run", side_effect=outputs) as proc, \
                patch.object(live_ir, "builds", side_effect=AssertionError("no proof build")):
            mir = path.endswith(".mir")
            src = ("#" if mir else ";") + " RUN: " + command + "\n" + check + "\n"
            src += "---\nname: f\nbody: |\n  bb.0:\n...\n" if mir else "define void @f() { ret void }\n"
            file = Path(directory)/Path(path).name
            file.write_text(src)
            if mir:
                row, = live_pr.analyze(dict(FILE, filename=path), src, None, {}, report=report, path=file)
            else:
                live_ir.analyze(report, path, file, src, None)
                row, = report["runs"]
            self.calls = proc.call_args_list
        return row, file, src

    def route(self, path, command, check):
        row, file, src = self.mock_run(path, command, check)
        self.assertEqual(row.get("regression"), "PASSED", path)
        self.assertIn(row["status"], ("SKIPPED", "UNSUPPORTED"))
        self.assertFalse(row.get("functions"))
        compiler, checker = self.calls
        args = gisel.llc_tokens(command)[1:]
        merged = "2>&1" in args
        stdin = "<" in args
        self.assertEqual(compiler.kwargs["stderr"], subprocess.STDOUT if merged else subprocess.PIPE)
        if stdin:
            self.assertEqual(compiler.kwargs["input"], src.encode())
        self.assertEqual(compiler.args[0][0], "/tools/" + path.split("/")[0])
        expected = [a for a in args if a not in ("<", "%s", "2>&1", "-o", "-")]
        self.assertEqual(compiler.args[0][1:], [*expected, "-" if stdin else str(file), "-o", "-"])
        flags = shlex.split(command.partition("|")[2])[1:]
        self.assertEqual(checker.args[0], ["/tools/FileCheck", str(file), *(x for x in flags if x != "%s")])
        self.assertEqual(checker.kwargs["input"], check.encode())
        self.assertNotIn("regression", self.mock_run(path, command, check, tools=False)[0])
        self.assertFalse(self.calls)


def route_case(path, command, check):
    def test(self):
        self.route(path, command, check)
    return test


# LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, llvm/test/CodeGen.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Original joined RUN and one active directive per file, deduplicated by
# (command, directive). These mock tool calls test routing, not LLVM results.
COMMANDS = r"""
llc -mtriple=aarch64 -passes="print<gisel-value-tracking>" -filetype=null %s 2>&1 | FileCheck %s
llc -mtriple aarch64 -passes="print<gisel-value-tracking>" %s -filetype=null 2>&1 | FileCheck %s
llc -mtriple=aarch64 -passes='print<gisel-value-tracking>' -filetype=null %s 2>&1 | FileCheck %s
llc -mtriple aarch64 -passes="print<gisel-value-tracking>" %s -o - 2>&1 | FileCheck %s
llc -mtriple aarch64 -mattr=+sve -passes="print<gisel-value-tracking>" %s -filetype=null 2>&1 | FileCheck %s
llc -mtriple aarch64 -passes="print<gisel-value-tracking>" %s -filetype=null 2>&1 | FileCheck %s --check-prefix=CHECK-DEFAULT
llc -mtriple aarch64 -mattr=+sve -passes="print<gisel-value-tracking>" %s -o - 2>&1 | FileCheck %s
llc -mtriple=aarch64 -passes="print<gisel-value-tracking>" %s -o - 2>&1 | FileCheck %s
llc -mtriple=amdgpu9.00 -passes='print<gisel-value-tracking>' %s -filetype=null 2>&1 | FileCheck %s
llc -mtriple=amdgpu9.00-mesa-mesa3d -passes='print<gisel-value-tracking>' %s -filetype=null 2>&1 | FileCheck %s
llc -mtriple=amdgpu9.00-amd-amdhsa -passes='print<gisel-value-tracking>' %s -filetype=null 2>&1 | FileCheck %s
llc -mtriple=amdgpu6.00 -passes="print<gisel-value-tracking>" %s -filetype=null 2>&1 | FileCheck %s
llc -O0 -mtriple=arm64eb-- -run-pass=instruction-select %s -o - | FileCheck %s
llc -O0 -mtriple arm-- -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple armv7-gnueabihf -run-pass instruction-select -o - %s | FileCheck %s
llc -O0 -mtriple arm-linux -relocation-model=pic -mattr=+no-movt -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=CHECK,ELF
llc -O0 -mtriple arm-linux -relocation-model=ropi -mattr=-no-movt,+v8m -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=CHECK,RW-DEFAULT-MOVT,ROPI-MOVT
llc -O0 -mtriple arm-linux -relocation-model=static -mattr=+no-movt -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=CHECK,ELF-NOMOVT
llc -O0 -mtriple arm-- -mattr=+v6 -run-pass=instruction-select %s -o - | FileCheck %s --check-prefixes=CHECK,ARM
llc -mtriple arm-- -mattr=+v6 -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple arm-- -run-pass=instruction-select %s -o - | FileCheck %s
llc -O0 -mtriple arm-- -mattr=+vfp2 -run-pass=instruction-select %s -o - | FileCheck %s --check-prefixes=CHECK
llc -O0 -mtriple arm-- -mattr=+vfp3,-neonfp -run-pass=instruction-select %s -o - | FileCheck %s --check-prefixes=CHECK,VFP3
llc -O0 -mtriple arm-- -mattr=+vfp4,-neonfp -run-pass=instruction-select %s -o - | FileCheck %s
llc -O0 -mtriple arm-- -mattr=+neon -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple arm-gnueabihf -mattr=+vfp4 -run-pass=instruction-select -o - %s | FileCheck %s
llc -O0 -mtriple thumb-- -mattr=+v6t2 -run-pass=instruction-select %s -o - | FileCheck %s
llc -O0 -mtriple thumb-- -mattr=+v6t2,+hwdiv -run-pass=instruction-select %s -o - | FileCheck %s
llc -O0 -mtriple thumb-linux -relocation-model=pic -mattr=+v6t2,+no-movt -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=CHECK,ELF
llc -O0 -mtriple thumb-linux -relocation-model=ropi -mattr=-no-movt,+v6t2 -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=CHECK,RW-DEFAULT-MOVT,ROPI-MOVT
llc -O0 -mtriple thumb-linux -mattr=+v6t2 -relocation-model=static -mattr=+no-movt -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=CHECK,ELF-NOMOVT
llc -O0 -mtriple=mipsel-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=MIPS32
llc -mtriple=mipsel-linux-gnu -mcpu=mips32r5 -mattr=+msa,+fp64,+nan2008 -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=P5600
llc -O0 -mtriple=mipsel-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=FP32
llc -O0 -mtriple=mipsel-linux-gnu -relocation-model=pic -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=MIPS32
llc -O0 -mtriple=mipsel-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=MIPS32FP32
llc -O0 -mtriple=mipsel-linux-gnu -run-pass=instruction-select -mcpu=mips32r6 %s -o - | FileCheck %s -check-prefixes=MIPS32R6
llc -O0 -mtriple=mipsel-linux-gnu -mcpu=mips32r5 -mattr=msa,+fp64 -mattr=nan2008 -run-pass=instruction-select %s -o - | FileCheck %s -check-prefixes=P5600
llc -mtriple=riscv32 -run-pass=instruction-select -simplify-mir %s -o -  | FileCheck -check-prefix=RV32I %s
llc -mtriple=riscv64 -run-pass=instruction-select -simplify-mir %s -o -  | FileCheck -check-prefix=RV64I %s
llc -mtriple=riscv32 -mattr=+m -run-pass=instruction-select -simplify-mir %s -o -  | FileCheck -check-prefix=RV32I %s
llc -mtriple=riscv64 -mattr=+m -run-pass=instruction-select -simplify-mir %s -o -  | FileCheck -check-prefix=RV64I %s
llc -mtriple=riscv32 -mattr=+a,+zacas,+zabha -run-pass=instruction-select %s -o -  | FileCheck %s --check-prefixes=RV32IA-ZABHA
llc -mtriple=riscv64 -mattr=+a,+zacas,+zabha -run-pass=instruction-select %s -o -  | FileCheck %s --check-prefixes=RV64IA-ZABHA
llc -mtriple=riscv32 -mattr=+a,+zabha -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+a,+zabha -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=riscv32 -run-pass=instruction-select -simplify-mir  %s -o - | FileCheck -check-prefix=RV32I %s
llc -mtriple=riscv64 -run-pass=instruction-select -simplify-mir  %s -o - | FileCheck -check-prefix=RV64I %s
llc -mtriple=riscv32 -mattr=+zbb -run-pass=instruction-select  -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+zbb -run-pass=instruction-select  -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv32 -run-pass=instruction-select %s -o -  | FileCheck %s
llc -mtriple=riscv64 -run-pass=instruction-select %s -o -  | FileCheck %s
llc -mtriple=riscv32 -mattr=+zbb -run-pass=instruction-select  -simplify-mir %s -o -  | FileCheck -check-prefix=RV32I %s
llc -mtriple=riscv64 -mattr=+zbb -run-pass=instruction-select  -simplify-mir %s -o -  | FileCheck -check-prefix=RV64I %s
llc -mtriple=riscv32 -mattr=+zfh -run-pass=instruction-select  -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+zfh -run-pass=instruction-select  -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+d -run-pass=instruction-select  -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+d -run-pass=instruction-select  -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+zfh,+d -run-pass=instruction-select  -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+d -run-pass=instruction-select  -simplify-mir %s -o - | FileCheck %s --check-prefixes=CHECK,RV32
llc -mtriple=riscv32 -mattr=+d,+zfh -run-pass=instruction-select  -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+d,+zfh -run-pass=instruction-select %s -o -  | FileCheck %s
llc -mtriple=riscv32 -run-pass=instruction-select -relocation-model=pic  %s -o - | FileCheck --check-prefix=RV32-PIE %s
llc -mtriple=riscv64 -run-pass=instruction-select -relocation-model=pic  %s -o - | FileCheck --check-prefix=RV64-PIE %s
llc -mtriple=riscv32 -run-pass=instruction-select -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv64 -run-pass=instruction-select -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+f -run-pass=instruction-select -simplify-mir %s -o -  | FileCheck -check-prefix=RV32F %s
llc -mtriple=riscv64 -mattr=+d -run-pass=instruction-select -simplify-mir %s -o -  | FileCheck -check-prefix=RV64D %s
llc -mtriple=riscv32 -mattr=+zfh -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+zfh -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+d -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+d -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=riscv32 -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=riscv64 -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+v -run-pass=instruction-select -simplify-mir %s -o - | FileCheck -check-prefix=RV32I %s
llc -mtriple=riscv32 -mattr=+v -run-pass=instruction-select -simplify-mir  %s -o - | FileCheck -check-prefix=RV32I %s
llc -mtriple=riscv32 -mattr=+v,+m -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+v,+m -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+v,+m -run-pass=instruction-select  -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+v,+m -run-pass=instruction-select  -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv32 -run-pass=instruction-select --simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr='+zba' -run-pass=instruction-select -simplify-mir %s -o -  | FileCheck %s
llc -mtriple=riscv64 -mattr='+zba' -run-pass=instruction-select -simplify-mir %s -o -  | FileCheck %s
llc -mtriple=riscv32 -mattr=+zilsd -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+zbb,+f -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=i386-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=CHECK --check-prefix=X32ALL --check-prefix=X32
llc -mtriple=x86_64-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=CHECK --check-prefix=X64ALL --check-prefix=X64
llc -mtriple=x86_64-linux-gnu -mattr=+sse2 -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=ALL --check-prefix=NOVL --check-prefix=SSE2
llc -mtriple=x86_64-linux-gnu -mattr=+avx2 -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=ALL --check-prefix=AVX2
llc -mtriple=x86_64-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=ALL
llc -mtriple=i386-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=X32
llc -mtriple=x86_64-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefixes=ALL,NO_AVX512VL,SSE
llc -mtriple=x86_64-linux-gnu -mattr=+bmi -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=x86_64-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=x86_64-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=CHECK --check-prefix=X64
llc -mtriple=x86_64-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=CHECK
llc -mtriple=x86_64-linux-gnu -mattr=+avx -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=x86_64-linux-gnu -mattr=+avx512f -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=i386-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefixes=CHECK,X86
llc -mtriple=i386-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=X86
llc -mtriple=x86_64-linux-gnu -mattr=+avx -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=ALL --check-prefix=AVX
llc -mtriple=x86_64-linux-gnu -mattr=+avx512f -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=ALL
llc -mtriple=x86_64-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=SSE
llc -mtriple=x86_64-linux-gnu -mattr=+sse2 -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=CHECK_NOPIC64
llc -mtriple=x86_64-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefixes=ALL,INC
llc -mtriple=x86_64-linux-gnu -mattr=+avx -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=AVX
llc -mtriple=i386-- -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=i586-linux-gnu -mcpu=haswell -mattr=-slow-incdec -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=CHECK
llc -mtriple=i386-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=ALL
llc -mtriple=x86_64-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefixes=ALL,NO_AVX512F,SSE
llc -mtriple=x86_64-linux-gnu -mattr=+avx -run-pass=instruction-select %s -o - | FileCheck %s --check-prefixes=ALL,NO_AVX512F
llc -mtriple=x86_64-linux-gnu -mattr=+avx512f -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=AVX512F
llc -mtriple=x86_64-linux-gnu -mattr=+sse2 -run-pass=instruction-select %s -o - | FileCheck %s --check-prefixes=ALL,SSE2
llc -mtriple=x86_64-linux-gnux32 -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=CHECK
llc -mtriple=i386-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s --check-prefix=CHECK
llc -mtriple=i386-linux-gnu -run-pass=instruction-select %s -o - | FileCheck %s
llc -mtriple=aarch64-apple-ios -global-isel -stop-before=instruction-select %s -o - | FileCheck %s --check-prefix=PRESELECTION
llc < %s -mtriple=i686-- -mattr=+sse -global-isel -stop-after=reg-bank-select | FileCheck %s
llc < %s -mtriple=i686-- -mattr=+x87,-sse,-sse2 -global-isel -stop-after=reg-bank-select | FileCheck %s --check-prefix=X86
llc -global-isel -mtriple aarch64-apple-ios -stop-after=instruction-select %s -o - | FileCheck %s
llc -mtriple=arm64-apple-macosx -global-isel -O0 -stop-after=instruction-select < %s | FileCheck %s
llc -mtriple aarch64 -O0 -stop-after=instruction-select -global-isel %s -o - 2>&1 | FileCheck %s
llc -mtriple=aarch64-apple-ios -stop-after=instruction-select -global-isel %s -o - | FileCheck %s
llc -global-isel -mtriple=amdgpu10.10-amd-amdhsa -stop-after=instruction-select < %s | FileCheck %s --check-prefixes=GFX10
llc -global-isel -mtriple=amdgpu9.08 -stop-after=instruction-select < %s | FileCheck -check-prefix=GFX908_GFX11 %s
llc -global-isel -mtriple=amdgpu9.0a -stop-after=instruction-select < %s | FileCheck -check-prefix=GFX90A_GFX942 %s
llc -global-isel -mtriple=amdgpu9.08 -stop-after=instruction-select < %s | FileCheck -check-prefix=GFX908 %s
llc -global-isel -mtriple=amdgpu9.0a -stop-after=instruction-select < %s | FileCheck --check-prefix=GFX9 %s
llc -global-isel -mtriple=amdgpu9.00-amd-amdhsa -stop-after=instruction-select -o - %s | FileCheck %s
llc -global-isel -mtriple=amdgpu9.42 -stop-after=instruction-select < %s | FileCheck -check-prefix=GFX942 %s
llc -global-isel -mtriple=amdgpu9.08 -amdgpu-atomic-optimizer-strategy=DPP -stop-after=instruction-select < %s | FileCheck -check-prefix=GFX908 %s
llc -global-isel -mtriple=amdgpu9.0a -stop-after=instruction-select -amdgpu-atomic-optimizer-strategy=DPP < %s | FileCheck -check-prefix=GFX90A %s
llc -global-isel -mtriple=amdgpu9.0a -stop-after=instruction-select -amdgpu-atomic-optimizer-strategy=None < %s | FileCheck -check-prefixes=GFX90A_GFX942,GFX90A %s
llc -global-isel -mtriple=amdgpu9.42 -stop-after=instruction-select < %s | FileCheck -check-prefix=GFX90A_GFX942 %s
llc -mtriple=amdgpu6.00 -global-isel -stop-after=instruction-select -o - %s | FileCheck -check-prefixes=GCN,GFX8 %s
llc -global-isel -mtriple=amdgpu9.00 -stop-after=instruction-select < %s | FileCheck %s
llc -global-isel -mtriple=amdgpu6.00-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck -check-prefix=GFX6 %s
llc -global-isel -mtriple=amdgpu8.03-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck -check-prefixes=GFX8 %s
llc -global-isel -mtriple=amdgpu8.03-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck  --check-prefixes=GFX8 %s
llc -global-isel -mtriple=amdgpu9.08-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck %s -check-prefix=GFX908
llc -global-isel -mtriple=amdgpu8.10-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck -check-prefix=PACKED %s
llc -global-isel -mtriple=amdgpu6.00-- -stop-after=instruction-select < %s | FileCheck %s -check-prefixes=GFX67,GFX6
llc -global-isel -mtriple=amdgpu8.02-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck -check-prefix=UNPACKED %s
llc -global-isel -mtriple=amdgpu8.02-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck -check-prefix=GFX8 %s
llc -global-isel -mtriple=amdgpu8.03-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck -check-prefix=GFX8 %s
llc -global-isel -mtriple=amdgpu8.03-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck %s
llc -global-isel -mtriple=amdgpu8.02-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck %s
llc -global-isel -mtriple=amdgpu8.03-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck -check-prefix=UNPACKED %s
llc -global-isel -mtriple=amdgpu10.10-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck %s
llc -global-isel -mtriple=amdgpu10.10-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck -check-prefix=GFX10_GFX11 %s
llc -global-isel -mtriple=amdgpu7.01 -stop-after=instruction-select < %s | FileCheck -check-prefix=GCN %s
llc -global-isel -mtriple=amdgpu8.10-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck -check-prefix=GFX8 %s
llc -global-isel -mtriple=amdgpu8.10-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck %s
llc -global-isel -mtriple=amdgpu8.10-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck -check-prefixes=PACKED %s
llc -global-isel -mtriple=amdgpu6.00-mesa-mesa3d -stop-after=instruction-select -o - %s | FileCheck --check-prefixes=CHECK %s
llc -global-isel -mtriple=amdgpu9.50-amd-amdpal -stop-after=instruction-select < %s | FileCheck -check-prefix=GFX-950 %s
llc < %s -mtriple=aarch64-unknown-linux-gnu -global-isel -global-isel-abort=1 -stop-after=aarch64-expand-pseudo | FileCheck %s --check-prefixes=CHECK,CHECK-NOLSE
llc -global-isel -stop-after=si-memory-legalizer -mtriple=amdgpu6.00-amd- < %s | FileCheck -check-prefix=GFX6 %s
llc -global-isel -mtriple=amdgpu9.00 -stop-after=finalize-isel < %s | FileCheck %s
""".strip().splitlines()

CASES = r"""
1371 0 AArch64/GlobalISel/knownbits-abds.mir ; CHECK-LABEL: name: @Cst
1372 1 AArch64/GlobalISel/knownbits-abdu.mir ; CHECK-LABEL: name: @Cst
1373 2 AArch64/GlobalISel/knownbits-abs.mir ; CHECK-LABEL: name: @Cst
1374 0 AArch64/GlobalISel/knownbits-add.mir ; CHECK-LABEL: name: @CstZero
1375 3 AArch64/GlobalISel/knownbits-ashr.mir ; CHECK-LABEL: name: @Cst
1376 4 AArch64/GlobalISel/knownbits-assertzext.mir ; CHECK-LABEL: name: @ScalarConst
1377 0 AArch64/GlobalISel/knownbits-avg.mir ; CHECK-LABEL: name: @Cst_UAvgFloor
1378 1 AArch64/GlobalISel/knownbits-buildvector.mir ; CHECK-LABEL: name: @const
1379 0 AArch64/GlobalISel/knownbits-clmul.mir ; CHECK-LABEL: name: @ClmulConst
1380 1 AArch64/GlobalISel/knownbits-concat.mir ; CHECK-LABEL: name: @no_knownbits
1381 1 AArch64/GlobalISel/knownbits-const.mir ; CHECK-LABEL: name: @CstWithClass
1382 0 AArch64/GlobalISel/knownbits-ctls.mir ; CHECK-LABEL: name: @CTLSConst8AmbigousMaxSignbitNum
1383 0 AArch64/GlobalISel/knownbits-cttz.mir ; CHECK-LABEL: name: @CTTZNoKnown8
1384 1 AArch64/GlobalISel/knownbits-extract-subvector.mir ; CHECK-LABEL: name: @ExtractSubvector_Constant
1385 1 AArch64/GlobalISel/knownbits-extract-vector.mir ; CHECK-LABEL: name: @all_knownbits_const_idx
1386 2 AArch64/GlobalISel/knownbits-fcmeq.mir ; CHECK-LABEL: name: @FCMEQ
1387 0 AArch64/GlobalISel/knownbits-freeze.mir ; CHECK-LABEL: name: @FreezeAnd
1388 3 AArch64/GlobalISel/knownbits-fshl-fshr.mir ; CHECK-LABEL: name: @CstBig
1389 0 AArch64/GlobalISel/knownbits-insert-subvector.mir ; CHECK-LABEL: name: @no_knownbits
1390 1 AArch64/GlobalISel/knownbits-insert-vector.mir ; CHECK-LABEL: name: @all_knownbits_unknown_lane
1391 5 AArch64/GlobalISel/knownbits-maxdepth.mir ; CHECK-DEFAULT-LABEL: name: @test_depth_within_limit
1392 2 AArch64/GlobalISel/knownbits-mul.mir ; CHECK-LABEL: name: @scalar
1393 3 AArch64/GlobalISel/knownbits-rotl-rotr.mir ; CHECK-LABEL: name: @CstSext
1394 0 AArch64/GlobalISel/knownbits-sadde.mir ; CHECK-LABEL: name: @CstCarryInZeroOutZero
1395 0 AArch64/GlobalISel/knownbits-saddo.mir ; CHECK-LABEL: name: @CstCarryOutZero
1396 0 AArch64/GlobalISel/knownbits-sat.mir ; CHECK-LABEL: name: @Cst_UAddSat
1397 2 AArch64/GlobalISel/knownbits-sdiv.mir ; CHECK-LABEL: name: @PartialKnown
1398 3 AArch64/GlobalISel/knownbits-shl.mir ; CHECK-LABEL: name: @CstSextBig
1399 1 AArch64/GlobalISel/knownbits-shuffle.mir ; CHECK-LABEL: name: @lane0
1400 2 AArch64/GlobalISel/knownbits-smulh.mir ; CHECK-LABEL: name: @CstZero
1401 1 AArch64/GlobalISel/knownbits-srem.mir ; CHECK-LABEL: name: @srem_pow2
1402 0 AArch64/GlobalISel/knownbits-stepvector.mir ; CHECK-LABEL: name: @StepVector_One
1403 0 AArch64/GlobalISel/knownbits-sub.mir ; CHECK-LABEL: name: @CstNegOne
1404 6 AArch64/GlobalISel/knownbits-sve-splat.mir ; CHECK-LABEL: name: @Scalable
1405 0 AArch64/GlobalISel/knownbits-trunc-ssat-usat.mir ; CHECK-LABEL: name: @SSatS_ScalarConstPosSat
1406 1 AArch64/GlobalISel/knownbits-trunk.mir ; CHECK-LABEL: name: @ScalarConst
1407 0 AArch64/GlobalISel/knownbits-uadde.mir ; CHECK-LABEL: name: @CstCarryInOneOutZero
1408 0 AArch64/GlobalISel/knownbits-uaddo.mir ; CHECK-LABEL: name: @CstCarryOutOne
1409 2 AArch64/GlobalISel/knownbits-udiv.mir ; CHECK-LABEL: name: @Exact
1410 2 AArch64/GlobalISel/knownbits-umulh.mir ; CHECK-LABEL: name: @ScalarVar
1411 3 AArch64/GlobalISel/knownbits-unmerge.mir ; CHECK-LABEL: name: @Scalar
1412 1 AArch64/GlobalISel/knownbits-urem.mir # CHECK-LABEL: name: @urem_pow2
1413 0 AArch64/GlobalISel/knownbits-vashr.mir ; CHECK-LABEL: name: @VASHR
1414 0 AArch64/GlobalISel/knownbits-vector-compress.mir ; CHECK-LABEL: name: @CompressKnownIntersect
1415 7 AArch64/GlobalISel/knownbits-vector.mir ; CHECK-LABEL: name: @TestKnownBitsBuildVector
1416 0 AArch64/GlobalISel/knownbits-vscale.mir ; CHECK-LABEL: name: @VScale_NoAttr
1417 4 AArch64/GlobalISel/knownbits-zext.mir ; CHECK-LABEL: name: @ScalarVar
1418 8 AMDGPU/GlobalISel/known-bits-readlane.mir ; CHECK-LABEL: name: @readfirstlane_high_zero
1419 9 AMDGPU/GlobalISel/known-bits-sbfe.mir ; CHECK-LABEL: name: @test_s_bfe_u32_constants
1420 10 AMDGPU/GlobalISel/known-never-zero-vector.mir ; CHECK-LABEL: name: @known_never_zero_build_vector
1421 11 AMDGPU/GlobalISel/knownbits-ptrtoint.mir ; CHECK-LABEL: name: @PtrToInt
1422 12 AArch64/GlobalISel/select-bitcast-bigendian.mir ; CHECK-LABEL: name: bitcast_v2f32_to_s64
1423 13 ARM/GlobalISel/arm-instruction-select-cmp.mir ; CHECK-LABEL: name: test_icmp_eq_s32
1424 13 ARM/GlobalISel/arm-instruction-select-combos.mir ; CHECK-LABEL: name: test_mla
1425 13 ARM/GlobalISel/arm-instruction-select.mir ; CHECK-LABEL: name: test_trunc_and_zext_s1_to_s32
1426 14 ARM/GlobalISel/arm-select-copy_to_regclass-of-fptosi.mir ; CHECK-LABEL: name: test_fptosi
1427 15 ARM/GlobalISel/arm-select-globals-pic.mir # CHECK-LABEL: name: test_internal_global
1428 16 ARM/GlobalISel/arm-select-globals-ropi-rwpi.mir # CHECK-LABEL: name: test_internal_global
1429 17 ARM/GlobalISel/arm-select-globals-static.mir # CHECK-LABEL: name: test_internal_global
1430 18 ARM/GlobalISel/select-clz.mir # CHECK-LABEL: name: test_clz
1431 19 ARM/GlobalISel/select-const.mir ; CHECK-LABEL: name: get_inverted
1432 20 ARM/GlobalISel/select-constpool.mir ; CHECK-LABEL: name: get_const
1433 21 ARM/GlobalISel/select-dbg.mir # CHECK-LABEL: name: test_dbg_value
1434 22 ARM/GlobalISel/select-fp-const.mir # CHECK-LABEL: name: test_fpconst_zero_s32
1435 23 ARM/GlobalISel/select-fp.mir ; CHECK-LABEL: name: test_fadd_s32
1436 24 ARM/GlobalISel/select-neon.mir ; CHECK-LABEL: name: test_add_s64
1437 18 ARM/GlobalISel/select-pkhbt.mir # CHECK-LABEL: name: test_pkhbt
1438 25 ARM/GlobalISel/select-pr35926.mir ; CHECK-LABEL: name: vfnmsd
1439 18 ARM/GlobalISel/select-revsh.mir # CHECK-LABEL: name: test_shifts_to_revsh
1440 26 ARM/GlobalISel/thumb-instruction-select-cmp.mir ; CHECK-LABEL: name: test_icmp_eq_s32
1441 27 ARM/GlobalISel/thumb-select-arithmetic-ops.mir ; CHECK-LABEL: name: test_add_regs
1442 26 ARM/GlobalISel/thumb-select-br.mir ; CHECK-LABEL: name: test_br
1443 26 ARM/GlobalISel/thumb-select-casts.mir # CHECK-LABEL: name: test_inttoptr_s32
1444 26 ARM/GlobalISel/thumb-select-exts.mir ; CHECK-LABEL: name: test_trunc_and_zext_s1_to_s32
1445 28 ARM/GlobalISel/thumb-select-globals-pic.mir # CHECK-LABEL: name: test_internal_global
1446 29 ARM/GlobalISel/thumb-select-globals-ropi-rwpi.mir # CHECK-LABEL: name: test_internal_global
1447 30 ARM/GlobalISel/thumb-select-globals-static.mir # CHECK-LABEL: name: test_internal_global
1448 26 ARM/GlobalISel/thumb-select-imm.mir ; CHECK-LABEL: name: test_movi
1449 26 ARM/GlobalISel/thumb-select-load-store.mir ; CHECK-LABEL: name: test_s8
1450 26 ARM/GlobalISel/thumb-select-logical-ops.mir ; CHECK-LABEL: name: test_and_regs
1451 26 ARM/GlobalISel/thumb-select-phi.mir # CHECK-LABEL: name: test_phi_s32
1452 26 ARM/GlobalISel/thumb-select-select.mir ; CHECK-LABEL: name: test_select_s32
1453 26 ARM/GlobalISel/thumb-select-shifts.mir ; CHECK-LABEL: name: test_ashr_rr
1454 31 Mips/GlobalISel/instruction-select/add.mir ; MIPS32-LABEL: name: add_i32
1455 32 Mips/GlobalISel/instruction-select/add_vec.mir ; P5600-LABEL: name: add_v16i8
1456 31 Mips/GlobalISel/instruction-select/bitwise.mir ; MIPS32-LABEL: name: and_i32
1457 31 Mips/GlobalISel/instruction-select/branch.mir ; MIPS32-LABEL: name: Unconditional_branch
1458 31 Mips/GlobalISel/instruction-select/brindirect.mir ; MIPS32-LABEL: name: indirectbr
1459 31 Mips/GlobalISel/instruction-select/constants.mir ; MIPS32-LABEL: name: _0xABCD0000
1460 31 Mips/GlobalISel/instruction-select/ctlz.mir ; MIPS32-LABEL: name: ctlz_i32
1461 33 Mips/GlobalISel/instruction-select/fabs.mir ; FP32-LABEL: name: fabs_f32
1462 32 Mips/GlobalISel/instruction-select/fabs_vec.mir ; P5600-LABEL: name: fabs_v4f32
1463 33 Mips/GlobalISel/instruction-select/fcmp.mir ; FP32-LABEL: name: false_s
1464 31 Mips/GlobalISel/instruction-select/fence.mir ; MIPS32-LABEL: name: atomic_load_i32
1465 33 Mips/GlobalISel/instruction-select/float_args.mir ; FP32-LABEL: name: float_in_fpr
1466 33 Mips/GlobalISel/instruction-select/float_arithmetic_operations.mir ; FP32-LABEL: name: float_add
1467 33 Mips/GlobalISel/instruction-select/float_constants.mir ; FP32-LABEL: name: e_single_precision
1468 32 Mips/GlobalISel/instruction-select/floating_point_vec_arithmetic_operations.mir ; P5600-LABEL: name: fadd_v4f32
1469 33 Mips/GlobalISel/instruction-select/fpext_and_fptrunc.mir ; FP32-LABEL: name: fpext
1470 33 Mips/GlobalISel/instruction-select/fptosi_and_fptoui.mir ; FP32-LABEL: name: f32toi32
1471 33 Mips/GlobalISel/instruction-select/fsqrt.mir ; FP32-LABEL: name: sqrt_f32
1472 32 Mips/GlobalISel/instruction-select/fsqrt_vec.mir ; P5600-LABEL: name: sqrt_v4f32
1473 31 Mips/GlobalISel/instruction-select/gloal_address.mir ; MIPS32-LABEL: name: main
1474 34 Mips/GlobalISel/instruction-select/gloal_address_pic.mir ; MIPS32-LABEL: name: f_with_local_linkage
1475 31 Mips/GlobalISel/instruction-select/icmp.mir ; MIPS32-LABEL: name: eq_i32
1476 31 Mips/GlobalISel/instruction-select/implicit_def.mir ; MIPS32-LABEL: name: g_i32
1477 31 Mips/GlobalISel/instruction-select/inttoptr_and_ptrtoint.mir ; MIPS32-LABEL: name: inttoptr
1478 31 Mips/GlobalISel/instruction-select/jump_table_and_brjt.mir ; MIPS32-LABEL: name: mod4_0_to_11
1479 35 Mips/GlobalISel/instruction-select/load.mir ; MIPS32FP32-LABEL: name: load_i32
1480 31 Mips/GlobalISel/instruction-select/load_4_unaligned.mir ; MIPS32-LABEL: name: load_float_align1
1481 36 Mips/GlobalISel/instruction-select/load_4_unaligned_r6.mir ; MIPS32R6-LABEL: name: load_float_align1
1482 31 Mips/GlobalISel/instruction-select/load_store_fold.mir ; MIPS32-LABEL: name: _16_bit_positive_offset
1483 37 Mips/GlobalISel/instruction-select/load_store_vec.mir ; P5600-LABEL: name: load_store_v16i8
1484 31 Mips/GlobalISel/instruction-select/mul.mir ; MIPS32-LABEL: name: mul_i32
1485 32 Mips/GlobalISel/instruction-select/mul_vec.mir ; P5600-LABEL: name: mul_v16i8
1486 35 Mips/GlobalISel/instruction-select/phi.mir ; MIPS32FP32-LABEL: name: phi_i32
1487 31 Mips/GlobalISel/instruction-select/pointers.mir ; MIPS32-LABEL: name: ptr_arg_in_regs
1488 31 Mips/GlobalISel/instruction-select/rem_and_div.mir ; MIPS32-LABEL: name: sdiv_i32
1489 32 Mips/GlobalISel/instruction-select/rem_and_div_vec.mir ; P5600-LABEL: name: sdiv_v16i8
1490 35 Mips/GlobalISel/instruction-select/select.mir ; MIPS32FP32-LABEL: name: select_i32
1491 33 Mips/GlobalISel/instruction-select/sitofp_and_uitofp.mir ; FP32-LABEL: name: i32tof32
1492 31 Mips/GlobalISel/instruction-select/stack_args.mir ; MIPS32-LABEL: name: g
1493 35 Mips/GlobalISel/instruction-select/store.mir ; MIPS32FP32-LABEL: name: store_i32
1494 31 Mips/GlobalISel/instruction-select/store_4_unaligned.mir ; MIPS32-LABEL: name: store_float_align1
1495 36 Mips/GlobalISel/instruction-select/store_4_unaligned_r6.mir ; MIPS32R6-LABEL: name: store_float_align1
1496 31 Mips/GlobalISel/instruction-select/sub.mir ; MIPS32-LABEL: name: sub_i32
1497 32 Mips/GlobalISel/instruction-select/sub_vec.mir ; P5600-LABEL: name: sub_v16i8
1498 31 Mips/GlobalISel/instruction-select/trap.mir ; MIPS32-LABEL: name: f
1499 31 Mips/GlobalISel/instruction-select/truncStore_and_aExtLoad.mir ; MIPS32-LABEL: name: load_store_i8
1500 31 Mips/GlobalISel/instruction-select/var_arg.mir ; MIPS32-LABEL: name: testVaCopyArg
1501 31 Mips/GlobalISel/instruction-select/zextLoad_and_sextLoad.mir ; MIPS32-LABEL: name: load1_s8_to_zextLoad1_s32
1502 38 RISCV/GlobalISel/instruction-select/alu-rv32.mir ; RV32I-LABEL: name: add_i8_signext
1503 39 RISCV/GlobalISel/instruction-select/alu-rv64.mir ; RV64I-LABEL: name: sll_i32
1504 40 RISCV/GlobalISel/instruction-select/alu_m-rv32.mir ; RV32I-LABEL: name: mul_i32
1505 41 RISCV/GlobalISel/instruction-select/alu_m-rv64.mir ; RV64I-LABEL: name: sdiv_i32
1506 42 RISCV/GlobalISel/instruction-select/atomic-cmpxchg-rv32.mir ; RV32IA-ZABHA-LABEL: name: cmpxchg_i8
1507 43 RISCV/GlobalISel/instruction-select/atomic-cmpxchg-rv64.mir ; RV64IA-ZABHA-LABEL: name: cmpxchg_i8
1508 44 RISCV/GlobalISel/instruction-select/atomicrmw-add-sub-rv32.mir ; CHECK-LABEL: name: atomicrmw_add_i8_monotonic
1509 45 RISCV/GlobalISel/instruction-select/atomicrmw-add-sub-rv64.mir ; CHECK-LABEL: name: atomicrmw_add_i8_monotonic
1510 38 RISCV/GlobalISel/instruction-select/brcond-rv32.mir ; RV32I-LABEL: name: brcond
1511 39 RISCV/GlobalISel/instruction-select/brcond-rv64.mir ; RV64I-LABEL: name: brcond
1512 46 RISCV/GlobalISel/instruction-select/brindirect-rv32.mir ; RV32I-LABEL: name: indirectbr
1513 47 RISCV/GlobalISel/instruction-select/brindirect-rv64.mir ; RV64I-LABEL: name: indirectbr
1514 48 RISCV/GlobalISel/instruction-select/bswap-rv32.mir ; CHECK-LABEL: name: bswap_s32
1515 49 RISCV/GlobalISel/instruction-select/bswap-rv64.mir ; CHECK-LABEL: name: bswap_s64
1516 50 RISCV/GlobalISel/instruction-select/constant32.mir ; CHECK-LABEL: name: const_i32_INT_MIN
1517 51 RISCV/GlobalISel/instruction-select/constant64.mir ; CHECK-LABEL: name: const_i64_INT_MIN
1518 38 RISCV/GlobalISel/instruction-select/copy32.mir ; RV32I-LABEL: name: virt_to_phys
1519 39 RISCV/GlobalISel/instruction-select/copy64.mir ; RV64I-LABEL: name: virt_to_phys
1520 52 RISCV/GlobalISel/instruction-select/ctlz-rv32.mir ; RV32I-LABEL: name: ctlz_s32
1521 53 RISCV/GlobalISel/instruction-select/ctlz-rv64.mir ; RV64I-LABEL: name: ctlz_s32
1522 52 RISCV/GlobalISel/instruction-select/ctpop-rv32.mir ; RV32I-LABEL: name: ctpop_s32
1523 53 RISCV/GlobalISel/instruction-select/ctpop-rv64.mir ; RV64I-LABEL: name: ctpop_s64
1524 52 RISCV/GlobalISel/instruction-select/cttz-rv32.mir ; RV32I-LABEL: name: cttz_s32
1525 53 RISCV/GlobalISel/instruction-select/cttz-rv64.mir ; RV64I-LABEL: name: cttz_s32
1526 54 RISCV/GlobalISel/instruction-select/fcmp-f16-rv32.mir ; CHECK-LABEL: name: fcmp_oeq_f16
1527 55 RISCV/GlobalISel/instruction-select/fcmp-f16-rv64.mir ; CHECK-LABEL: name: fcmp_oeq_f16
1528 56 RISCV/GlobalISel/instruction-select/fcmp-rv32.mir ; CHECK-LABEL: name: fcmp_oeq_f32
1529 57 RISCV/GlobalISel/instruction-select/fcmp-rv64.mir ; CHECK-LABEL: name: fcmp_oeq_f32
1530 58 RISCV/GlobalISel/instruction-select/fp-arith-f16.mir ; CHECK-LABEL: name: fadd_f16
1531 56 RISCV/GlobalISel/instruction-select/fp-arith.mir ; CHECK-LABEL: name: fadd_f32
1532 54 RISCV/GlobalISel/instruction-select/fp-constant-f16.mir ; CHECK-LABEL: name: half_imm
1533 59 RISCV/GlobalISel/instruction-select/fp-constant.mir ; CHECK-LABEL: name: float_imm
1534 60 RISCV/GlobalISel/instruction-select/fp-ext-trunc-f16.mir ; CHECK-LABEL: name: fpext_f32
1535 56 RISCV/GlobalISel/instruction-select/fp-ext-trunc.mir ; CHECK-LABEL: name: fpext
1536 61 RISCV/GlobalISel/instruction-select/fp-load-store.mir ; CHECK-LABEL: name: fp_store_f32
1537 56 RISCV/GlobalISel/instruction-select/fp-select-rv32.mir ; CHECK-LABEL: name: fp_select_s32
1538 57 RISCV/GlobalISel/instruction-select/fp-select-rv64.mir ; CHECK-LABEL: name: fp_select_s32
1539 54 RISCV/GlobalISel/instruction-select/fptoi-f16-rv32.mir ; CHECK-LABEL: name: fptosi_s32_s16
1540 55 RISCV/GlobalISel/instruction-select/fptoi-f16-rv64.mir ; CHECK-LABEL: name: fptosi_s32_s16
1541 56 RISCV/GlobalISel/instruction-select/fptoi-rv32.mir ; CHECK-LABEL: name: fptosi_s32_s32
1542 57 RISCV/GlobalISel/instruction-select/fptoi-rv64.mir ; CHECK-LABEL: name: fptosi_s32_s32
1543 50 RISCV/GlobalISel/instruction-select/frame-index-rv32.mir ; CHECK-LABEL: name: frame_index
1544 51 RISCV/GlobalISel/instruction-select/frame-index-rv64.mir ; CHECK-LABEL: name: frame_index
1545 62 RISCV/GlobalISel/instruction-select/global-value32.mir ; RV32-PIE-LABEL: name: global_addr
1546 63 RISCV/GlobalISel/instruction-select/global-value64.mir ; RV64-PIE-LABEL: name: global_addr
1547 64 RISCV/GlobalISel/instruction-select/icmp-rv32.mir ; CHECK-LABEL: name: cmp_ult_i32
1548 65 RISCV/GlobalISel/instruction-select/icmp-rv64.mir ; CHECK-LABEL: name: cmp_ult_i64
1549 66 RISCV/GlobalISel/instruction-select/implicit-def-rv32.mir ; RV32F-LABEL: name: implicit_def_gpr
1550 67 RISCV/GlobalISel/instruction-select/implicit-def-rv64.mir ; RV64D-LABEL: name: implicit_def_gpr
1551 64 RISCV/GlobalISel/instruction-select/int-ptr-cast-rv32.mir ; CHECK-LABEL: name: ptrtoint_s32
1552 65 RISCV/GlobalISel/instruction-select/int-ptr-cast-rv64.mir ; CHECK-LABEL: name: ptrtoint_s64
1553 68 RISCV/GlobalISel/instruction-select/is-fpclass-f16-rv32.mir ; CHECK-LABEL: name: is_fpclass_f16
1554 69 RISCV/GlobalISel/instruction-select/is-fpclass-f16-rv64.mir ; CHECK-LABEL: name: is_fpclass_f16
1555 70 RISCV/GlobalISel/instruction-select/is-fpclass-rv32.mir ; CHECK-LABEL: name: is_fpclass_f32
1556 71 RISCV/GlobalISel/instruction-select/is-fpclass-rv64.mir ; CHECK-LABEL: name: is_fpclass_f32
1557 54 RISCV/GlobalISel/instruction-select/itofp-f16-rv32.mir ; CHECK-LABEL: name: sitofp_s16_s32
1558 55 RISCV/GlobalISel/instruction-select/itofp-f16-rv64.mir ; CHECK-LABEL: name: sitofp_s64_s64
1559 56 RISCV/GlobalISel/instruction-select/itofp-rv32.mir ; CHECK-LABEL: name: sitofp_s32_s32
1560 57 RISCV/GlobalISel/instruction-select/itofp-rv64.mir ; CHECK-LABEL: name: sitofp_s32_s64
1561 56 RISCV/GlobalISel/instruction-select/merge-unmerge-rv32.mir ; CHECK-LABEL: name: merge_i64
1562 52 RISCV/GlobalISel/instruction-select/minmax-rv32.mir ; RV32I-LABEL: name: smax_i32
1563 53 RISCV/GlobalISel/instruction-select/minmax-rv64.mir ; RV64I-LABEL: name: smax_i64
1564 38 RISCV/GlobalISel/instruction-select/phi-rv32.mir ; RV32I-LABEL: name: phi_i32
1565 39 RISCV/GlobalISel/instruction-select/phi-rv64.mir ; RV64I-LABEL: name: phi_i64
1566 64 RISCV/GlobalISel/instruction-select/ptradd-rv32.mir ; CHECK-LABEL: name: add_i32
1567 65 RISCV/GlobalISel/instruction-select/ptradd-rv64.mir ; CHECK-LABEL: name: add_i64
1568 72 RISCV/GlobalISel/instruction-select/ptrmask-rv32.mir ; CHECK-LABEL: name: ptrmask_p0_s32
1569 73 RISCV/GlobalISel/instruction-select/ptrmask-rv64.mir ; CHECK-LABEL: name: ptrmask_p0_s64
1570 48 RISCV/GlobalISel/instruction-select/rotate-rv32.mir ; CHECK-LABEL: name: rotl_i32
1571 49 RISCV/GlobalISel/instruction-select/rotate-rv64.mir ; CHECK-LABEL: name: rotl_i32
1572 74 RISCV/GlobalISel/instruction-select/rvv/add.mir ; RV32I-LABEL: name: test_nxv1i8
1573 75 RISCV/GlobalISel/instruction-select/rvv/anyext.mir ; RV32I-LABEL: name: anyext_nxv1i16_nxv1i8
1574 74 RISCV/GlobalISel/instruction-select/rvv/icmp.mir ; RV32I-LABEL: name: icmp_nxv1i8
1575 76 RISCV/GlobalISel/instruction-select/rvv/render-vlop-rv32.mir ; CHECK-LABEL: name: negative_vl
1576 77 RISCV/GlobalISel/instruction-select/rvv/render-vlop-rv64.mir ; CHECK-LABEL: name: negative_vl
1577 74 RISCV/GlobalISel/instruction-select/rvv/select.mir ; RV32I-LABEL: name: select_nxv1i8
1578 74 RISCV/GlobalISel/instruction-select/rvv/sext.mir ; RV32I-LABEL: name: sext_nxv1i16_nxv1i8
1579 74 RISCV/GlobalISel/instruction-select/rvv/sub.mir ; RV32I-LABEL: name: test_nxv2i8
1580 78 RISCV/GlobalISel/instruction-select/rvv/vmclr-rv32.mir ; CHECK-LABEL: name: splat_zero_nxv1i1
1581 79 RISCV/GlobalISel/instruction-select/rvv/vmclr-rv64.mir ; CHECK-LABEL: name: splat_zero_nxv1i1
1582 78 RISCV/GlobalISel/instruction-select/rvv/vscale32.mir ; CHECK-LABEL: name: test_1_s32
1583 79 RISCV/GlobalISel/instruction-select/rvv/vscale64.mir ; CHECK-LABEL: name: test_1
1584 74 RISCV/GlobalISel/instruction-select/rvv/zext.mir ; RV32I-LABEL: name: zext_nxv1i16_nxv1i8
1585 80 RISCV/GlobalISel/instruction-select/select-rv32.mir ; CHECK-LABEL: name: select_s32
1586 51 RISCV/GlobalISel/instruction-select/select-rv64.mir ; CHECK-LABEL: name: select_s32
1587 73 RISCV/GlobalISel/instruction-select/sext-rv64.mir ; CHECK-LABEL: name: sext_32_64
1588 64 RISCV/GlobalISel/instruction-select/shift-rv32.mir ; CHECK-LABEL: name: shl
1589 65 RISCV/GlobalISel/instruction-select/shift-rv64.mir ; CHECK-LABEL: name: shl
1590 64 RISCV/GlobalISel/instruction-select/trap.mir ; CHECK-LABEL: name: test_trap
1591 81 RISCV/GlobalISel/instruction-select/zba-rv32.mir ; CHECK-LABEL: name: sh1add
1592 82 RISCV/GlobalISel/instruction-select/zba-rv64.mir ; CHECK-LABEL: name: sh1add
1593 73 RISCV/GlobalISel/instruction-select/zext-rv64.mir ; CHECK-LABEL: name: zext_32_64
1594 83 RISCV/GlobalISel/instruction-select/zilsd-load-store-rv32.mir ; CHECK-LABEL: name: load_i64_zilsd
1595 84 RISCV/GlobalISel/knownbits-copy-crash.mir ; CHECK-LABEL: name: foo
1596 85 X86/GlobalISel/select-GV-32.mir # CHECK-LABEL: name:  test_global_ptrv
1597 86 X86/GlobalISel/select-GV-64.mir # CHECK-LABEL: name:  test_global_ptrv
1598 87 X86/GlobalISel/select-add-v128.mir # ALL-LABEL: name:  test_add_v16i8
1599 88 X86/GlobalISel/select-add-v256.mir # ALL-LABEL: name:  test_add_v32i8
1600 89 X86/GlobalISel/select-add-v512.mir ; ALL-LABEL: name: test_add_v64i8
1601 90 X86/GlobalISel/select-add-x32.mir ; X32-LABEL: name: test_add_i64
1602 91 X86/GlobalISel/select-add.mir # ALL-LABEL: name:            test_add_i64
1603 89 X86/GlobalISel/select-and-scalar.mir ; ALL-LABEL: name: test_and_i8
1604 89 X86/GlobalISel/select-ashr-scalar.mir ; ALL-LABEL: name: test_ashr_i64
1605 92 X86/GlobalISel/select-blsi.mir ; CHECK-LABEL: name: test_blsi32rr
1606 92 X86/GlobalISel/select-blsr.mir ; CHECK-LABEL: name: test_blsr32rr
1607 93 X86/GlobalISel/select-br.mir # CHECK-LABEL: name:  uncondbr
1608 94 X86/GlobalISel/select-brcond.mir # CHECK-LABEL: name:  test
1609 95 X86/GlobalISel/select-cmp.mir ; CHECK-LABEL: name: test_icmp_eq_i8
1610 96 X86/GlobalISel/select-constant-fold-barrier-vec256.mir ; CHECK-LABEL: name:            select_cfb_vec256
1611 97 X86/GlobalISel/select-constant-fold-barrier-vec512.mir ; CHECK-LABEL: name:            select_cfb_vec512
1612 93 X86/GlobalISel/select-constant-fold-barrier.mir ; CHECK-LABEL: name:            select_cfb_scalar_s32
1613 95 X86/GlobalISel/select-constant.mir ; CHECK-LABEL: name: const_i8
1614 98 X86/GlobalISel/select-copy.mir ; CHECK-LABEL: name: test_copy
1615 89 X86/GlobalISel/select-ext-x86-64.mir ; ALL-LABEL: name: test_zext_i1
1616 99 X86/GlobalISel/select-ext.mir ; X86-LABEL: name: test_zext_i1toi8
1617 100 X86/GlobalISel/select-extract-vec256.mir # ALL-LABEL: name:  test_extract_128_idx0
1618 101 X86/GlobalISel/select-extract-vec512.mir # ALL-LABEL: name:  test_extract_128_idx0
1619 102 X86/GlobalISel/select-fadd-scalar.mir ; SSE-LABEL: name: test_fadd_float
1620 93 X86/GlobalISel/select-fcmp.mir ; CHECK-LABEL: name: fcmp_float_oeq
1621 103 X86/GlobalISel/select-fconstant.mir ; CHECK_NOPIC64-LABEL: name: test_float
1622 102 X86/GlobalISel/select-fdiv-scalar.mir ; SSE-LABEL: name: test_fdiv_float
1623 102 X86/GlobalISel/select-fmul-scalar.mir ; SSE-LABEL: name: test_fmul_float
1624 89 X86/GlobalISel/select-fpext-scalar.mir ; ALL-LABEL: name: test
1625 89 X86/GlobalISel/select-fptrunc-scalar.mir ; ALL-LABEL: name: test_fptrunc
1626 96 X86/GlobalISel/select-freeze-vec256.mir ; CHECK-LABEL: name:            select_freeze_vec256
1627 97 X86/GlobalISel/select-freeze-vec512.mir ; CHECK-LABEL: name:            select_freeze_vec512
1628 93 X86/GlobalISel/select-freeze.mir ; CHECK-LABEL: name:            select_freeze_scalar_s32
1629 102 X86/GlobalISel/select-fsub-scalar.mir ; SSE-LABEL: name: test_fsub_float
1630 104 X86/GlobalISel/select-inc.mir # ALL:      registers:
1631 105 X86/GlobalISel/select-insert-vec256.mir ; AVX-LABEL: name: test_insert_128_idx0
1632 101 X86/GlobalISel/select-insert-vec512.mir ; ALL-LABEL: name: test_insert_128_idx0
1633 106 X86/GlobalISel/select-intrinsic-x86-flags-read-u32.mir ; CHECK-LABEL: name: read_flags
1634 107 X86/GlobalISel/select-leaf-constant.mir ; CHECK-LABEL: name: const_i32_1
1635 89 X86/GlobalISel/select-lshr-scalar.mir ; ALL-LABEL: name: test_lshr_i64
1636 102 X86/GlobalISel/select-memop-scalar-unordered.mir ; SSE-LABEL: name: test_load_i8
1637 108 X86/GlobalISel/select-memop-scalar-x32.mir ; ALL-LABEL: name: test_load_i8
1638 102 X86/GlobalISel/select-memop-scalar.mir ; SSE-LABEL: name: test_load_i16
1639 109 X86/GlobalISel/select-memop-v128.mir # ALL-LABEL: name:            test_load_v4i32_noalign
1640 110 X86/GlobalISel/select-memop-v256.mir # ALL-LABEL: name:  test_load_v8i32_noalign
1641 111 X86/GlobalISel/select-memop-v512.mir ; AVX512F-LABEL: name: test_load_v16i32_noalign
1642 105 X86/GlobalISel/select-merge-vec256.mir ; AVX-LABEL: name: test_merge
1643 101 X86/GlobalISel/select-merge-vec512.mir ; ALL-LABEL: name: test_merge_v128
1644 89 X86/GlobalISel/select-mul-scalar.mir ; ALL-LABEL: name: test_mul_i16
1645 93 X86/GlobalISel/select-mul-vec.mir ; CHECK-LABEL: name: test_mul_v8i16
1646 89 X86/GlobalISel/select-or-scalar.mir ; ALL-LABEL: name: test_or_i8
1647 89 X86/GlobalISel/select-phi.mir ; ALL-LABEL: name: test_i8
1648 95 X86/GlobalISel/select-ptr-add.mir ; CHECK-LABEL: name: test_gep_i32
1649 89 X86/GlobalISel/select-shl-scalar.mir ; ALL-LABEL: name: test_shl_i64
1650 112 X86/GlobalISel/select-sub-v128.mir # ALL-LABEL: name:  test_sub_v16i8
1651 88 X86/GlobalISel/select-sub-v256.mir # ALL-LABEL: name:  test_sub_v32i8
1652 89 X86/GlobalISel/select-sub-v512.mir ; ALL-LABEL: name: test_sub_v64i8
1653 91 X86/GlobalISel/select-sub.mir # ALL:      %0:gr64 = COPY $rdi
1654 95 X86/GlobalISel/select-trunc.mir ; CHECK-LABEL: name: trunc_i32toi1
1655 89 X86/GlobalISel/select-undef.mir ; ALL-LABEL: name: test2
1656 105 X86/GlobalISel/select-unmerge-vec256.mir ; AVX-LABEL: name: test_unmerge
1657 101 X86/GlobalISel/select-unmerge-vec512.mir ; ALL-LABEL: name: test_unmerge_v128
1658 89 X86/GlobalISel/select-xor-scalar.mir ; ALL-LABEL: name: test_xor_i8
1659 113 X86/GlobalISel/x32-select-frameIndex.mir ; CHECK-LABEL: name: allocai32
1660 114 X86/GlobalISel/x86-select-frameIndex.mir ; CHECK-LABEL: name: allocai32
1661 115 X86/GlobalISel/x86-select-inttoptr.mir ; CHECK-LABEL: name: inttoptr_p0_s32
1662 115 X86/GlobalISel/x86-select-ptrtoint.mir ; CHECK-LABEL: name: ptrtoint_s1_p0
1663 115 X86/GlobalISel/x86-select-trap.mir ; CHECK-LABEL: name: trap
1664 93 X86/GlobalISel/x86_64-select-fptosi.mir ; CHECK-LABEL: name: float_to_int8
1665 95 X86/GlobalISel/x86_64-select-frameIndex.mir ; CHECK-LABEL: name: allocai32
1666 93 X86/GlobalISel/x86_64-select-inttoptr.mir ; CHECK-LABEL: name: inttoptr_p0_s64
1667 93 X86/GlobalISel/x86_64-select-ptrtoint.mir ; CHECK-LABEL: name: ptrtoint_s1_p0
1668 93 X86/GlobalISel/x86_64-select-zext.mir ; CHECK-LABEL: name: zext_i1_to_i8
1669 116 AArch64/GlobalISel/irtranslator-hoisted-constants.ll ; PRESELECTION-LABEL: name: test
1670 117 X86/GlobalISel/regbankselect-sse-intrinsics.ll ; CHECK-LABEL: name: test_x86_sse_max_ps
1671 118 X86/GlobalISel/regbankselect-x87.ll ; X86-LABEL: name: f0
1672 119 AArch64/GlobalISel/integration-shuffle-vector.ll ; CHECK-LABEL: name: shuffle_to_concat_vector
1673 120 AArch64/GlobalISel/select-tls-macho.ll ; CHECK-LABEL: name: tls_addr
1674 121 AArch64/GlobalISel/translate-constant-dag.ll ; CHECK-LABEL: name: test_const
1675 122 AArch64/GlobalISel/varargs-ios-translator.ll ; CHECK-LABEL: name: test_varargs_sentinel
1676 123 AMDGPU/GlobalISel/atomicrmw-fmin-fmax.ll ; GFX10-LABEL: name: atomicrmw_fmax_global_f32_vv_noret
1677 124 AMDGPU/GlobalISel/buffer-atomic-fadd.f32-no-rtn.ll ; GFX908_GFX11-LABEL: name: buffer_atomic_fadd_f32_offset_no_rtn
1678 125 AMDGPU/GlobalISel/buffer-atomic-fadd.f32-rtn.ll ; GFX90A_GFX942-LABEL: name: buffer_atomic_fadd_f32_offset_rtn
1679 125 AMDGPU/GlobalISel/buffer-atomic-fadd.f64.ll ; GFX90A_GFX942-LABEL: name: buffer_atomic_fadd_f64_offset_no_rtn
1680 126 AMDGPU/GlobalISel/buffer-atomic-fadd.v2f16-no-rtn.ll ; GFX908-LABEL: name: buffer_atomic_fadd_v2f16_offset_no_rtn
1681 125 AMDGPU/GlobalISel/buffer-atomic-fadd.v2f16-rtn.ll ; GFX90A_GFX942-LABEL: name: buffer_atomic_fadd_v2f16_offset_rtn
1682 127 AMDGPU/GlobalISel/buffer-load-store-pointers.ll ; GFX9-LABEL: name: buffer_load_p0
1683 128 AMDGPU/GlobalISel/dropped_debug_info_assert.ll ; CHECK-LABEL: name: call_debug_loc
1684 129 AMDGPU/GlobalISel/flat-atomic-fadd.f32.ll ; GFX942-LABEL: name: flat_atomic_fadd_f32_no_rtn_intrinsic
1685 125 AMDGPU/GlobalISel/flat-atomic-fadd.f64.ll ; GFX90A_GFX942-LABEL: name: flat_atomic_fadd_f64_no_rtn_atomicrmw
1686 129 AMDGPU/GlobalISel/flat-atomic-fadd.v2f16.ll ; GFX942-LABEL: name: flat_atomic_fadd_v2f16_rtn
1687 130 AMDGPU/GlobalISel/global-atomic-fadd.f32-no-rtn.ll ; GFX908-LABEL: name: global_atomic_fadd_f32_no_rtn_atomicrmw
1688 131 AMDGPU/GlobalISel/global-atomic-fadd.f32-rtn.ll ; GFX90A-LABEL: name: global_atomic_fadd_f32_rtn_atomicrmw
1689 132 AMDGPU/GlobalISel/global-atomic-fadd.f64.ll ; GFX90A-LABEL: name: global_atomic_fadd_f64_no_rtn_atomicrmw
1690 126 AMDGPU/GlobalISel/global-atomic-fadd.v2f16-no-rtn.ll ; GFX908-LABEL: name: global_atomic_fadd_v2f16_no_rtn
1691 133 AMDGPU/GlobalISel/global-atomic-fadd.v2f16-rtn.ll ; GFX90A_GFX942-LABEL: name: global_atomic_fadd_v2f16_rtn
1692 134 AMDGPU/GlobalISel/lds-zero-initializer.ll ; GCN-LABEL: name: load_zeroinit_lds_global
1693 135 AMDGPU/GlobalISel/llvm.amdgcn.make.buffer.rsrc.ll ; CHECK-LABEL: name: basic_raw_buffer
1694 136 AMDGPU/GlobalISel/llvm.amdgcn.ptr.s.buffer.load.ll ; GFX6-LABEL: name: ptr_s_buffer_load_i32
1695 137 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.atomic.add.ll ; GFX8-LABEL: name: raw_buffer_atomic_add_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1696 138 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.atomic.cmpswap.ll ; GFX8-LABEL: name: raw_buffer_atomic_cmpswap_i32__vgpr_val__vgpr_cmp__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1697 139 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.atomic.fadd.ll ; GFX908-LABEL: name: raw_buffer_atomic_add_f32_noret__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1698 137 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.atomic.sub.ll ; GFX8-LABEL: name: raw_buffer_atomic_sub_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1699 137 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.atomic.swap.ll ; GFX8-LABEL: name: raw_buffer_atomic_swap_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1700 140 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.load.format.f16.ll ; PACKED-LABEL: name: raw_buffer_load_format_f16__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1701 137 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.load.format.ll ; GFX8-LABEL: name: raw_buffer_load_format_f32__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1702 137 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.load.ll ; GFX8-LABEL: name: raw_buffer_load_f32__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1703 141 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.load.tfe.ll ; GFX67-LABEL: name: raw_buffer_load_i8_tfe
1704 142 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.store.format.f16.ll ; UNPACKED-LABEL: name: raw_buffer_store_format__sgpr_rsrc__vgpr_val__vgpr_voffset__sgpr_soffset_f16
1705 143 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.store.format.f32.ll ; GFX8-LABEL: name: raw_buffer_store_format__sgpr_rsrc__vgpr_val__vgpr_voffset__sgpr_soffset_f32
1706 144 AMDGPU/GlobalISel/llvm.amdgcn.raw.buffer.store.ll ; GFX8-LABEL: name: raw_buffer_store__sgpr_rsrc__vgpr_val__vgpr_voffset__sgpr_soffset
1707 145 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.buffer.atomic.add.ll ; CHECK-LABEL: name: raw_ptr_buffer_atomic_add_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1708 145 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.buffer.atomic.cmpswap.ll ; CHECK-LABEL: name: raw_ptr_buffer_atomic_cmpswap_i32__vgpr_val__vgpr_cmp__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1709 139 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.buffer.atomic.fadd.ll ; GFX908-LABEL: name: raw_ptr_buffer_atomic_add_f32_noret__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1710 145 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.buffer.atomic.sub.ll ; CHECK-LABEL: name: raw_ptr_buffer_atomic_sub_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1711 145 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.buffer.atomic.swap.ll ; CHECK-LABEL: name: raw_ptr_buffer_atomic_swap_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1712 140 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.buffer.load.format.f16.ll ; PACKED-LABEL: name: raw_ptr_buffer_load_format_f16__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1713 145 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.buffer.load.format.ll ; CHECK-LABEL: name: raw_ptr_buffer_load_format_f32__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1714 145 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.buffer.load.ll ; CHECK-LABEL: name: raw_ptr_buffer_load_f32__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1715 142 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.buffer.store.format.f16.ll ; UNPACKED-LABEL: name: raw_ptr_buffer_store_format__sgpr_rsrc__vgpr_val__vgpr_voffset__sgpr_soffset_f16
1716 146 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.buffer.store.format.f32.ll ; CHECK-LABEL: name: raw_ptr_buffer_store_format__sgpr_rsrc__vgpr_val__vgpr_voffset__sgpr_soffset_f32
1717 145 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.buffer.store.ll ; CHECK-LABEL: name: raw_ptr_buffer_store__sgpr_rsrc__vgpr_val__vgpr_voffset__sgpr_soffset
1718 147 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.tbuffer.load.f16.ll ; UNPACKED-LABEL: name: raw_tbuffer_load_f16__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1719 148 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.tbuffer.load.ll ; CHECK-LABEL: name: raw_tbuffer_load_f32__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1720 147 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.tbuffer.store.f16.ll ; UNPACKED-LABEL: name: raw_tbuffer_store_f16__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1721 147 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.tbuffer.store.i8.ll ; UNPACKED-LABEL: name: raw_tbuffer_store_i8__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1722 148 AMDGPU/GlobalISel/llvm.amdgcn.raw.ptr.tbuffer.store.ll ; CHECK-LABEL: name: raw_tbuffer_store_f32__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1723 147 AMDGPU/GlobalISel/llvm.amdgcn.raw.tbuffer.load.f16.ll ; UNPACKED-LABEL: name: raw_tbuffer_load_v2f16__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1724 149 AMDGPU/GlobalISel/llvm.amdgcn.raw.tbuffer.load.ll ; GFX10_GFX11-LABEL: name: raw_tbuffer_load_f32__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1725 147 AMDGPU/GlobalISel/llvm.amdgcn.raw.tbuffer.store.f16.ll ; UNPACKED-LABEL: name: raw_tbuffer_store_v2f16__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1726 147 AMDGPU/GlobalISel/llvm.amdgcn.raw.tbuffer.store.i8.ll ; UNPACKED-LABEL: name: raw_tbuffer_store_i8__vgpr_rsrc__vgpr_voffset__sgpr_soffset
1727 149 AMDGPU/GlobalISel/llvm.amdgcn.raw.tbuffer.store.ll ; GFX10_GFX11-LABEL: name: raw_tbuffer_store_f32__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1728 136 AMDGPU/GlobalISel/llvm.amdgcn.s.buffer.load.ll ; GFX6-LABEL: name: s_buffer_load_i32
1729 150 AMDGPU/GlobalISel/llvm.amdgcn.softwqm.ll ; GCN-LABEL: name: softwqm_f32
1730 150 AMDGPU/GlobalISel/llvm.amdgcn.strictwqm.ll ; GCN-LABEL: name: strictwqm_f32
1731 144 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.atomic.add.ll ; GFX8-LABEL: name: struct_buffer_atomic_add_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1732 144 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.atomic.cmpswap.ll ; GFX8-LABEL: name: struct_buffer_atomic_cmpswap_i32__vgpr_val__vgpr_cmp__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1733 139 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.atomic.fadd.ll ; GFX908-LABEL: name: struct_buffer_atomic_add_f32_noret__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1734 144 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.atomic.sub.ll ; GFX8-LABEL: name: struct_buffer_atomic_sub_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1735 144 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.atomic.swap.ll ; GFX8-LABEL: name: struct_buffer_atomic_swap_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1736 147 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.load.format.f16.ll ; UNPACKED-LABEL: name: struct_buffer_load_format_f16__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1737 144 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.load.format.ll ; GFX8-LABEL: name: struct_buffer_load_format_f32__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1738 144 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.load.ll ; GFX8-LABEL: name: struct_buffer_load_f32__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1739 141 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.load.tfe.ll ; GFX67-LABEL: name: raw_buffer_load_i16_tfe
1740 147 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.store.format.f16.ll ; UNPACKED-LABEL: name: struct_buffer_store_format_f16__vgpr_val__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1741 143 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.store.format.f32.ll ; GFX8-LABEL: name: struct_buffer_store_format_f32__vgpr_val__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1742 151 AMDGPU/GlobalISel/llvm.amdgcn.struct.buffer.store.ll ; GFX8-LABEL: name: struct_buffer_store_f32_sgpr_rsrc__vgpr_val__vgpr_vindex__vgpr_voffset__sgpr_soffset
1743 145 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.buffer.atomic.add.ll ; CHECK-LABEL: name: struct_ptr_buffer_atomic_add_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1744 145 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.buffer.atomic.cmpswap.ll ; CHECK-LABEL: name: struct_ptr_buffer_atomic_cmpswap_i32__vgpr_val__vgpr_cmp__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1745 139 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.buffer.atomic.fadd.ll ; GFX908-LABEL: name: struct_ptr_buffer_atomic_add_f32_noret__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1746 145 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.buffer.atomic.sub.ll ; CHECK-LABEL: name: struct_ptr_buffer_atomic_sub_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1747 145 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.buffer.atomic.swap.ll ; CHECK-LABEL: name: struct_ptr_buffer_atomic_swap_i32__vgpr_val__sgpr_rsrc__vgpr_voffset__sgpr_soffset
1748 147 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.buffer.load.format.f16.ll ; UNPACKED-LABEL: name: struct_ptr_buffer_load_format_f16__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1749 145 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.buffer.load.format.ll ; CHECK-LABEL: name: struct_ptr_buffer_load_format_f32__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1750 145 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.buffer.load.ll ; CHECK-LABEL: name: struct_ptr_buffer_load_f32__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1751 147 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.buffer.store.format.f16.ll ; UNPACKED-LABEL: name: struct_ptr_buffer_store_format_f16__vgpr_val__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1752 146 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.buffer.store.format.f32.ll ; CHECK-LABEL: name: struct_ptr_buffer_store_format_f32__vgpr_val__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1753 152 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.buffer.store.ll ; CHECK-LABEL: name: struct_ptr_buffer_store_f32_sgpr_rsrc__vgpr_val__vgpr_vindex__vgpr_voffset__sgpr_soffset
1754 153 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.tbuffer.load.f16.ll ; PACKED-LABEL: name: struct_tbuffer_load_f16__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1755 154 AMDGPU/GlobalISel/llvm.amdgcn.struct.ptr.tbuffer.load.ll ; CHECK-LABEL: name: struct_tbuffer_load_f32__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1756 153 AMDGPU/GlobalISel/llvm.amdgcn.struct.tbuffer.load.f16.ll ; PACKED-LABEL: name: struct_tbuffer_load_v2f16__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1757 154 AMDGPU/GlobalISel/llvm.amdgcn.struct.tbuffer.load.ll ; CHECK-LABEL: name: struct_tbuffer_load_v2f32__sgpr_rsrc__vgpr_vindex__vgpr_voffset__sgpr_soffset
1758 150 AMDGPU/GlobalISel/llvm.amdgcn.wqm.ll ; GCN-LABEL: name: wqm_f32
1759 150 AMDGPU/GlobalISel/llvm.amdgcn.wwm.ll ; GCN-LABEL: name: wwm_f32
1760 155 AMDGPU/GlobalISel/trunc-brc.ll ; GFX-950-LABEL: name: s_trunc_i64_to_i32
1761 156 AArch64/GlobalISel/arm64-pcsections.ll ; CHECK-LABEL: name: val_compare_and_swap
1762 157 AMDGPU/GlobalISel/memory-legalizer-atomic-fence.ll ; GFX6-LABEL: name: system_one_as_acquire
1763 158 AMDGPU/GlobalISel/mmra.ll ; CHECK-LABEL: name: fence_loads
"""
for record in CASES.strip().splitlines():
    number, index, path, directive = record.split(" ", 3)
    label = re.sub(r"\W", "_", Path(path).stem)
    setattr(DiagnosticRoutes, f"test_p{number}_{label}", route_case(path, COMMANDS[int(index)], directive))



class DiagnosticScope(unittest.TestCase):
    mock_run = DiagnosticRoutes.mock_run
    path = "AArch64/test.mir"
    check = "; CHECK-LABEL: name: @f"

    def test_no_arbitrary_target_pipeline_or_output(self):
        for extra in ("-passes=legalizer", "-load=extra", "-o other", "-mtriple=x86_64", "-mcpu=help",
                      "-filetype=obj", "-run-pass=legalizer", "@input", "-simplify-mir", "-debug-only=x"):
            row, *_ = self.mock_run(self.path, COMMANDS[0].replace("llc ", f"llc {extra} "), self.check)
            self.assertFalse(self.calls, extra)
            self.assertNotIn("regression", row)
        for command in (COMMANDS[0].replace("2>&1", ""), COMMANDS[0] + " --input-file=other",
                        COMMANDS[0].replace("print<gisel-value-tracking>", "print<other>")):
            self.mock_run(self.path, command, self.check)
            self.assertFalse(self.calls)

    def test_failed_filecheck_keeps_diagnostic(self):
        events = [subprocess.CompletedProcess([], 0, b"compiler output", None),
                  subprocess.CompletedProcess([], 1, b"", b"failed expectation")]
        row, *_ = self.mock_run(self.path, COMMANDS[0], self.check, events=events)
        self.assertEqual(row["status"], "TOOL_ERROR")
        self.assertIn("failed expectation", row["reason"])
        self.assertNotIn("regression", row)

    def test_failed_compiler_does_not_reach_checker(self):
        events = [subprocess.CompletedProcess([], 1, b"MIR", b"")]
        row, *_ = self.mock_run(self.path, COMMANDS[0], self.check, events=events)
        self.assertEqual(len(self.calls), 1)
        self.assertEqual(row["status"], "TOOL_ERROR")
        self.assertNotIn("regression", row)
