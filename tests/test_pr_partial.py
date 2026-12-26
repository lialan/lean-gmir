"""FileCheck evidence for legalizer and bank-selection fixtures with extraction gaps."""
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_pr_infra import FILE, gisel, live_ir, live_pr


class PartialChecks(unittest.TestCase):
    def check_case(self, path, command, kind, name, checks):
        head, inside = "", ""
        if kind == "unsupported":
            head = checks[0] + "\n"
        else:
            inside = "".join("    " + check + "\n" for check in checks)
        fixture = (f"# RUN: {command}\n---\n{head}name: {name}\nbody: |\n  bb.0:\n{inside}"
                   "    %0:_(s32) = G_CONSTANT i32 7\n...\n")
        target = path.split("/")[0]
        tools = {"tree": {target: {}, "FileCheck": {}}}
        report = dict(patchedTree="tree", _tools=tools, files=[path])
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory)/Path(path).name
            file.write_text(fixture)
            def analyze():
                row, = live_pr.analyze(dict(FILE, filename=path), fixture, None, {}, report=report, path=file)
                fn = row["functions"][name]
                self.assertEqual(fn["status"], "UNSUPPORTED")
                self.assertTrue(fn["reason"].startswith(kind), fn)
                self.assertNotIn("obligation", fn)
                return row
            with patch.object(live_ir, "trusted_tool", side_effect=lambda r, rev, name: dict(path=name)), \
                    patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, b"dump", b"")) as proc:
                row = analyze()
                self.assertEqual(row.get("regression"), "PASSED", path)
                compiler, checker = proc.call_args_list
                self.assertEqual(compiler.args[0][0], target)
                expected = [a for a in gisel.llc_tokens(command)[1:] if a not in ("%s", "-o", "-")]
                self.assertEqual(compiler.args[0][1:], [*expected, str(file), "-o", "-"])
                self.assertEqual(checker.kwargs["input"], b"dump")
                self.assertEqual(checker.args[0][1], str(file))
                report.pop("_tools")
                self.assertEqual(analyze()["functions"], row["functions"])
                self.assertEqual(proc.call_count, 2)


def partial_case(path, run, kind, name, checks):
    def test(self):
        self.check_case(path, run, kind, name, checks)
    return test


# Reduced to the first unsupported CHECK sequence or out-of-body label.
# llvm-project 37a1706d0eac1774701a0a44d9fb4fa542f56fde, llvm/test/CodeGen.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
COMMANDS = r"""
llc -mtriple aarch64---  -run-pass=legalizer -mattr=+fullfp16 -global-isel %s -o -  | FileCheck %s
llc -O0 -mtriple aarch64 -run-pass=legalizer %s -o - | FileCheck %s
llc -mtriple=aarch64-- -run-pass=legalizer -O0 %s -o - | FileCheck %s
llc -mtriple=aarch64-- -run-pass=legalizer %s -o - | FileCheck %s
llc -mtriple=aarch64 -run-pass=reg-bank-select -o - %s | FileCheck %s
llc -mtriple aarch64-unknown-unknown -run-pass=reg-bank-select %s -o - | FileCheck %s
llc -mtriple=mipsel-linux-gnu -mcpu=mips32r5 -mattr=+msa,+fp64,+nan2008 -run-pass=legalizer %s -o - | FileCheck %s -check-prefixes=P5600
llc -mtriple=mipsel-linux-gnu -run-pass=legalizer %s -o - | FileCheck %s -check-prefixes=MIPS32
llc -O0 -mtriple=mipsel-linux-gnu -run-pass=legalizer %s -o - | FileCheck %s -check-prefixes=MIPS32
llc -O0 -mtriple=mipsel-linux-gnu -run-pass=legalizer %s -o - | FileCheck %s -check-prefixes=FP32
llc -O0 -mtriple=mipsel-linux-gnu -run-pass=reg-bank-select %s -o - | FileCheck %s -check-prefixes=MIPS32
llc -mtriple=mipsel-linux-gnu -mcpu=mips32r5 -mattr=+msa,+fp64,+nan2008 -run-pass=reg-bank-select %s -o - | FileCheck %s -check-prefixes=P5600
llc -mtriple=mipsel-linux-gnu -run-pass=reg-bank-select -mattr=+mips32r2 %s -o - | FileCheck %s -check-prefixes=MIPS32R2
llc -O0 -mtriple=mipsel-linux-gnu -run-pass=reg-bank-select %s -o - | FileCheck %s -check-prefixes=FP32
llc -O0 -mtriple=mipsel-linux-gnu -relocation-model=pic -run-pass=reg-bank-select %s -o - | FileCheck %s -check-prefixes=MIPS32
llc -O0 -mtriple=mipsel-linux-gnu -mcpu=mips32r5 -mattr=msa,+fp64 -mattr=nan2008 -run-pass=reg-bank-select %s -o - | FileCheck %s -check-prefixes=P5600
llc -mtriple=x86_64-linux-gnu -run-pass=legalizer %s -o - | FileCheck %s
llc -mtriple=i386-linux-gnu   -mattr=+sse2 -run-pass=legalizer %s -o - | FileCheck %s --check-prefix=X32
llc -mtriple=x86_64-linux-gnu -mattr=+avx512f -run-pass=legalizer %s -o - | FileCheck %s --check-prefix=ALL
llc -O0 -mtriple=x86_64-linux-gnu -run-pass=legalizer -o - %s | FileCheck -check-prefix=X64 %s
llc -O0 -mtriple arm64-- -run-pass=reg-bank-select %s -o - | FileCheck %s
llc %s -mtriple aarch64-- -o - -run-pass reg-bank-select | FileCheck %s
llc -mtriple arm-- -mattr=+neon -run-pass=legalizer %s -o - | FileCheck %s
llc -mtriple arm-- -run-pass=legalizer %s -o - | FileCheck %s
llc -mtriple=x86_64-linux-gnu -run-pass=legalizer %s -o - | FileCheck %s --check-prefix=ALL
llc -mtriple=x86_64-linux-gnu -mattr=+avx -run-pass=legalizer %s -o - | FileCheck %s --check-prefix=ALL
llc -mtriple=i386-linux-gnu                       -run-pass=reg-bank-select %s -o - | FileCheck %s
llc -mtriple=aarch64 -run-pass=reg-bank-select %s -o - | FileCheck %s
llc -o - -mtriple=aarch64 -run-pass=legalizer %s | FileCheck %s
llc -mtriple=arm64-apple-ios -global-isel -run-pass=legalizer %s -o - | FileCheck %s --check-prefix=CHECK-NOLSE
llc -O0 -mtriple=aarch64 -run-pass=legalizer %s -o - | FileCheck %s
llc -mtriple=aarch64-unknown-unknown -O0 -run-pass=reg-bank-select -global-isel-abort=1 %s -o - | FileCheck %s
llc -mtriple=aarch64-unknown-unknown -mattr=+lse -O0 -run-pass=reg-bank-select %s -o - | FileCheck %s
llc %s -mtriple aarch64-unknown-unknown -run-pass=reg-bank-select -o - | FileCheck %s
llc -mtriple aarch64-unknown-unknown -run-pass=reg-bank-select -mattr=+fullfp16 %s -o - | FileCheck %s
llc -mtriple=aarch64-apple-darwin -run-pass=reg-bank-select %s -o - | FileCheck %s
llc -mtriple=aarch64-unknown-unknown -O0 -run-pass=reg-bank-select %s -o - | FileCheck %s
llc -mtriple=aarch64-unknown-unknown -run-pass=reg-bank-select -global-isel-abort=1 %s -o - | FileCheck %s
llc -mtriple=amdgpu9.0a-mesa-mesa3d -run-pass=legalizer -o - %s | FileCheck -check-prefix=GCN %s
llc -mtriple=riscv32 -mattr=+m -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck -check-prefix=RV32I %s
llc -mtriple=riscv64 -mattr=+m -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck -check-prefix=RV64I %s
llc -mtriple=riscv32 -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck -check-prefix=RV32I %s
llc -mtriple=riscv64 -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck -check-prefix=RV64I %s
llc -mtriple=riscv32 -mattr=+zfh -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+zfh -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+d -run-pass=reg-bank-select -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+d -run-pass=reg-bank-select -simplify-mir %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+zfh,+d -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+d,zfh -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+d -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck -check-prefix=RV32I %s
llc -mtriple=riscv64 -mattr=+d -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck -check-prefix=RV32I %s
llc -mtriple=riscv32 -run-pass=reg-bank-select %s -o -  | FileCheck %s
llc -mtriple=riscv32 -mattr=+f -run-pass=reg-bank-select -simplify-mir %s -o -  | FileCheck -check-prefix=RV32F %s
llc -mtriple=riscv64 -mattr=+d -run-pass=reg-bank-select -simplify-mir %s -o -  | FileCheck -check-prefix=RV64D %s
llc -mtriple=riscv32 -mattr=+zfh -run-pass=reg-bank-select %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+zfh -run-pass=reg-bank-select %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+d -run-pass=reg-bank-select %s -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+d -run-pass=reg-bank-select %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+d -run-pass=reg-bank-select %s -o -  | FileCheck %s
llc -mtriple=riscv32 -mattr=+zbb -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck -check-prefix=RV32I %s
llc -mtriple=riscv64 -mattr=+zbb -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck -check-prefix=RV64I %s
llc -mtriple=riscv32 -run-pass=reg-bank-select %s -o - | FileCheck %s
llc -mtriple=riscv64 -run-pass=reg-bank-select %s -o - | FileCheck %s
llc -mtriple=riscv32 -mattr=+m,+v -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck %s
llc -mtriple=riscv64 -mattr=+m,+v -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck %s
llc -mtriple=riscv32  -run-pass=reg-bank-select  -simplify-mir %s  -o - | FileCheck -check-prefixes=RV32 %s
""".strip().splitlines()

CASES = r"""
1764 0 AArch64/GlobalISel/legalize-acos.mir non-contiguous test_v8f16.acos ; CHECK-LABEL: name:            test_v8f16.acos|; CHECK: G_UNMERGE_VALUES|; CHECK: BL &acosf
1765 0 AArch64/GlobalISel/legalize-asin.mir non-contiguous test_v8f16.asin ; CHECK-LABEL: name:            test_v8f16.asin|; CHECK: G_UNMERGE_VALUES|; CHECK: BL &asinf
1766 0 AArch64/GlobalISel/legalize-atan.mir non-contiguous test_v8f16.atan ; CHECK-LABEL: name:            test_v8f16.atan|; CHECK: G_UNMERGE_VALUES|; CHECK: BL &atanf
1767 1 AArch64/GlobalISel/legalize-constant.mir non-contiguous test_constant ; CHECK-LABEL: name: test_constant|; CHECK: [[C:%[0-9]+]]:_(i32) = G_CONSTANT i32 0|; CHECK: $w0 = COPY [[C]](i32)
1768 0 AArch64/GlobalISel/legalize-cos.mir non-contiguous test_v8f16.cos ; CHECK-LABEL: name:            test_v8f16.cos|; CHECK: G_UNMERGE_VALUES|; CHECK: BL &cosf
1769 0 AArch64/GlobalISel/legalize-cosh.mir non-contiguous test_v8f16.cosh ; CHECK-LABEL: name:            test_v8f16.cosh|; CHECK: G_UNMERGE_VALUES|; CHECK: BL &coshf
1770 2 AArch64/GlobalISel/legalize-load-store-vector-of-ptr-debugloc.mir non-contiguous test_debugloc ; CHECK-LABEL: name: test_debugloc|; CHECK: liveins: $q0, $x0|; CHECK: [[COPY:%[0-9]+]]:_(<2 x p0>) = COPY $q0
1771 0 AArch64/GlobalISel/legalize-log.mir non-contiguous test_v8f16.log ; CHECK-LABEL: name:            test_v8f16.log|; CHECK: G_UNMERGE_VALUES|; CHECK: BL &logf
1772 0 AArch64/GlobalISel/legalize-log10.mir non-contiguous test_v8f16.log10 ; CHECK-LABEL: name:            test_v8f16.log10|; CHECK: G_UNMERGE_VALUES|; CHECK: BL &log10
1773 0 AArch64/GlobalISel/legalize-log2.mir non-contiguous test_v8f16.log2 ; CHECK-LABEL: name:            test_v8f16.log2|; CHECK: G_UNMERGE_VALUES|; CHECK-DAG: BL &log2
1774 3 AArch64/GlobalISel/legalize-memlib-debug-loc.mir non-contiguous test_memset_debug ; CHECK-LABEL: name: test_memset_debug|; CHECK: BL &memset, csr_aarch64_aapcs_thisreturn, implicit-def dead $lr, implicit $sp, implicit $x0, implicit $w1, implicit $x2, debug-location !11|; CHECK: RET_ReallyLR debug-location !12
1775 2 AArch64/GlobalISel/legalize-shift-imm-promote-dloc.mir non-contiguous test_shl_imm_promote_debug ; CHECK-LABEL: name: test_shl_imm_promote_debug|; CHECK: liveins: $w0, $w1|; CHECK: [[COPY:%[0-9]+]]:_(p0) = COPY $x0
1776 0 AArch64/GlobalISel/legalize-tan.mir non-contiguous test_v8f16.tan ; CHECK-LABEL: name:            test_v8f16.tan|; CHECK: G_UNMERGE_VALUES|; CHECK: BL &tanf
1777 0 AArch64/GlobalISel/legalize-tanh.mir non-contiguous test_v8f16.tanh ; CHECK-LABEL: name:            test_v8f16.tanh|; CHECK: G_UNMERGE_VALUES|; CHECK: BL &tanhf
1778 4 AArch64/GlobalISel/reg-bank-128bit.mir non-contiguous test_large_merge ; CHECK-LABEL: name: test_large_merge|; CHECK: registers:|; CHECK:       - { id: 0, class: gpr
1779 5 AArch64/GlobalISel/regbank-insert-vector-elt.mir non-contiguous v4s32_fpr ; CHECK-LABEL: name: v4s32_fpr|; CHECK: liveins: $q1, $s0|; CHECK: [[COPY:%[0-9]+]]:fpr(i32) = COPY $s0
1780 6 Mips/GlobalISel/legalizer/add_vec.mir non-contiguous add_v16i8 ; P5600-LABEL: name: add_v16i8|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1781 6 Mips/GlobalISel/legalizer/add_vec_builtin.mir non-contiguous add_v16i8_builtin ; P5600-LABEL: name: add_v16i8_builtin|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1782 7 Mips/GlobalISel/legalizer/bitreverse.mir non-contiguous bitreverse_i32 ; MIPS32-LABEL: name: bitreverse_i32|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:_(s32) = COPY $r4
1783 8 Mips/GlobalISel/legalizer/branch.mir non-contiguous Unconditional_branch ; MIPS32-LABEL: name: Unconditional_branch|; MIPS32: bb.0.entry:|; MIPS32:   successors: %bb.2(0x80000000)
1784 7 Mips/GlobalISel/legalizer/bswap.mir non-contiguous bswap_i32 ; MIPS32-LABEL: name: bswap_i32|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:_(s32) = COPY $r4
1785 9 Mips/GlobalISel/legalizer/ceil_and_floor.mir non-contiguous ceil_f32 ; FP32-LABEL: name: ceil_f32|; FP32: liveins: $f12|; FP32: [[COPY:%[0-9]+]]:_(s32) = COPY $f12
1786 9 Mips/GlobalISel/legalizer/fabs.mir non-contiguous fabs_f32 ; FP32-LABEL: name: fabs_f32|; FP32: liveins: $f12|; FP32: [[COPY:%[0-9]+]]:_(s32) = COPY $f12
1787 6 Mips/GlobalISel/legalizer/fabs_vec.mir non-contiguous fabs_v4f32 ; P5600-LABEL: name: fabs_v4f32|; P5600: liveins: $r4, $r5|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1788 6 Mips/GlobalISel/legalizer/fabs_vec_builtin.mir non-contiguous fabs_v4f32_builtin ; P5600-LABEL: name: fabs_v4f32_builtin|; P5600: liveins: $r4, $r5|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1789 9 Mips/GlobalISel/legalizer/fcmp.mir non-contiguous oeq_s ; FP32-LABEL: name: oeq_s|; FP32: liveins: $f12, $f14|; FP32: [[COPY:%[0-9]+]]:_(s32) = COPY $f12
1790 8 Mips/GlobalISel/legalizer/fence.mir non-contiguous atomic_load_i32 ; MIPS32-LABEL: name: atomic_load_i32|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1791 9 Mips/GlobalISel/legalizer/float_arithmetic_operations.mir non-contiguous float_add ; FP32-LABEL: name: float_add|; FP32: liveins: $f12, $f14|; FP32: [[COPY:%[0-9]+]]:_(s32) = COPY $f12
1792 9 Mips/GlobalISel/legalizer/float_constants.mir non-contiguous e_single_precision ; FP32-LABEL: name: e_single_precision|; FP32: [[C:%[0-9]+]]:_(s32) = G_FCONSTANT float f0x402DF854|; FP32: $f0 = COPY [[C]](s32)
1793 6 Mips/GlobalISel/legalizer/floating_point_vec_arithmetic_operations.mir non-contiguous fadd_v4f32 ; P5600-LABEL: name: fadd_v4f32|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1794 6 Mips/GlobalISel/legalizer/floating_point_vec_arithmetic_operations_builtin.mir non-contiguous fadd_v4f32_builtin ; P5600-LABEL: name: fadd_v4f32_builtin|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1795 9 Mips/GlobalISel/legalizer/fpext_and_fptrunc.mir non-contiguous fpext ; FP32-LABEL: name: fpext|; FP32: liveins: $f12|; FP32: [[COPY:%[0-9]+]]:_(s32) = COPY $f12
1796 9 Mips/GlobalISel/legalizer/fsqrt.mir non-contiguous sqrt_f32 ; FP32-LABEL: name: sqrt_f32|; FP32: liveins: $f12|; FP32: [[COPY:%[0-9]+]]:_(s32) = COPY $f12
1797 6 Mips/GlobalISel/legalizer/fsqrt_vec.mir non-contiguous sqrt_v4f32 ; P5600-LABEL: name: sqrt_v4f32|; P5600: liveins: $r4, $r5|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1798 6 Mips/GlobalISel/legalizer/fsqrt_vec_builtin.mir non-contiguous fsqrt_v4f32_builtin ; P5600-LABEL: name: fsqrt_v4f32_builtin|; P5600: liveins: $r4, $r5|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1799 8 Mips/GlobalISel/legalizer/global_address.mir non-contiguous main ; MIPS32-LABEL: name: main|; MIPS32: [[GV:%[0-9]+]]:_(p0) = G_GLOBAL_VALUE @.str|; MIPS32: [[COPY:%[0-9]+]]:_(p0) = COPY [[GV]](p0)
1800 8 Mips/GlobalISel/legalizer/inttoptr_and_ptrtoint.mir non-contiguous inttoptr ; MIPS32-LABEL: name: inttoptr|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:_(s32) = COPY $r4
1801 6 Mips/GlobalISel/legalizer/mul_vec.mir non-contiguous mul_v16i8 ; P5600-LABEL: name: mul_v16i8|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1802 6 Mips/GlobalISel/legalizer/mul_vec_builtin.mir non-contiguous mul_v16i8_builtin ; P5600-LABEL: name: mul_v16i8_builtin|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1803 8 Mips/GlobalISel/legalizer/phi.mir non-contiguous phi_i1 ; MIPS32-LABEL: name: phi_i1|; MIPS32: bb.0.entry:|; MIPS32:   successors: %bb.1(0x40000000), %bb.2(0x40000000)
1804 8 Mips/GlobalISel/legalizer/pointers.mir non-contiguous ptr_arg_in_regs ; MIPS32-LABEL: name: ptr_arg_in_regs|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1805 8 Mips/GlobalISel/legalizer/rem_and_div.mir non-contiguous sdiv_i8 ; MIPS32-LABEL: name: sdiv_i8|; MIPS32: liveins: $r4, $r5|; MIPS32: [[COPY:%[0-9]+]]:_(s32) = COPY $r4
1806 6 Mips/GlobalISel/legalizer/rem_and_div_vec.mir non-contiguous sdiv_v16i8 ; P5600-LABEL: name: sdiv_v16i8|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1807 6 Mips/GlobalISel/legalizer/rem_and_div_vec_builtin.mir non-contiguous sdiv_v16i8_builtin ; P5600-LABEL: name: sdiv_v16i8_builtin|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1808 9 Mips/GlobalISel/legalizer/sitofp_and_uitofp.mir non-contiguous i64tof32 ; FP32-LABEL: name: i64tof32|; FP32: liveins: $r4, $r5|; FP32: [[COPY:%[0-9]+]]:_(s32) = COPY $r4
1809 8 Mips/GlobalISel/legalizer/stack_args.mir non-contiguous g ; MIPS32-LABEL: name: g|; MIPS32: liveins: $r4, $r5, $r6, $r7|; MIPS32: [[COPY:%[0-9]+]]:_(s32) = COPY $r4
1810 6 Mips/GlobalISel/legalizer/sub_vec.mir non-contiguous sub_v16i8 ; P5600-LABEL: name: sub_v16i8|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1811 6 Mips/GlobalISel/legalizer/sub_vec_builtin.mir non-contiguous sub_v16i8_builtin ; P5600-LABEL: name: sub_v16i8_builtin|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1812 8 Mips/GlobalISel/legalizer/trunc.mir non-contiguous trunc ; MIPS32-LABEL: name: trunc|; MIPS32: liveins: $r4, $r5|; MIPS32: [[COPY:%[0-9]+]]:_(s32) = COPY $r4
1813 8 Mips/GlobalISel/legalizer/var_arg.mir non-contiguous testVaCopyArg ; MIPS32-LABEL: name: testVaCopyArg|; MIPS32: liveins: $r4, $r5, $r6, $r7|; MIPS32: [[COPY:%[0-9]+]]:_(p0) = COPY $r4
1814 8 Mips/GlobalISel/legalizer/zext_and_sext.mir non-contiguous zext ; MIPS32-LABEL: name: zext|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:_(s32) = COPY $r4
1815 10 Mips/GlobalISel/regbankselect/TypeInfoforMF_skipCopies.mir non-contiguous skipCopiesOutgoing ; MIPS32-LABEL: name: skipCopiesOutgoing|; MIPS32: liveins: $r4, $r5, $r6|; MIPS32: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1816 10 Mips/GlobalISel/regbankselect/add.mir non-contiguous add_i32 ; MIPS32-LABEL: name: add_i32|; MIPS32: liveins: $r4, $r5|; MIPS32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1817 11 Mips/GlobalISel/regbankselect/add_vec.mir non-contiguous add_v16i8 ; P5600-LABEL: name: add_v16i8|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1818 10 Mips/GlobalISel/regbankselect/bitwise.mir non-contiguous and_i32 ; MIPS32-LABEL: name: and_i32|; MIPS32: liveins: $r4, $r5|; MIPS32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1819 10 Mips/GlobalISel/regbankselect/branch.mir non-contiguous Unconditional_branch ; MIPS32-LABEL: name: Unconditional_branch|; MIPS32: bb.0.entry:|; MIPS32:   successors: %bb.2(0x80000000)
1820 10 Mips/GlobalISel/regbankselect/brindirect.mir non-contiguous indirectbr ; MIPS32-LABEL: name: indirectbr|; MIPS32: bb.0.entry:|; MIPS32:   successors: %bb.1(0x40000000), %bb.2(0x40000000)
1821 12 Mips/GlobalISel/regbankselect/bswap.mir non-contiguous bswap_i32 ; MIPS32R2-LABEL: name: bswap_i32|; MIPS32R2: liveins: $r4|; MIPS32R2: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1822 10 Mips/GlobalISel/regbankselect/ctlz.mir non-contiguous ctlz_i32 ; MIPS32-LABEL: name: ctlz_i32|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1823 13 Mips/GlobalISel/regbankselect/fabs.mir non-contiguous fabs_f32 ; FP32-LABEL: name: fabs_f32|; FP32: liveins: $f12|; FP32: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f12
1824 11 Mips/GlobalISel/regbankselect/fabs_vec.mir non-contiguous fabs_v4f32 ; P5600-LABEL: name: fabs_v4f32|; P5600: liveins: $r4, $r5|; P5600: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1825 13 Mips/GlobalISel/regbankselect/fcmp.mir non-contiguous oeq_s ; FP32-LABEL: name: oeq_s|; FP32: liveins: $f12, $f14|; FP32: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f12
1826 10 Mips/GlobalISel/regbankselect/fence.mir non-contiguous atomic_load_i32 ; MIPS32-LABEL: name: atomic_load_i32|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1827 13 Mips/GlobalISel/regbankselect/float_args.mir non-contiguous float_in_fpr ; FP32-LABEL: name: float_in_fpr|; FP32: liveins: $f12, $f14|; FP32: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f14
1828 13 Mips/GlobalISel/regbankselect/float_arithmetic_operations.mir non-contiguous float_add ; FP32-LABEL: name: float_add|; FP32: liveins: $f12, $f14|; FP32: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f12
1829 13 Mips/GlobalISel/regbankselect/float_constants.mir non-contiguous e_single_precision ; FP32-LABEL: name: e_single_precision|; FP32: [[C:%[0-9]+]]:fprb(s32) = G_FCONSTANT float f0x402DF854|; FP32: $f0 = COPY [[C]](s32)
1830 11 Mips/GlobalISel/regbankselect/floating_point_vec_arithmetic_operations.mir non-contiguous fadd_v4f32 ; P5600-LABEL: name: fadd_v4f32|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1831 13 Mips/GlobalISel/regbankselect/fpext_and_fptrunc.mir non-contiguous fpext ; FP32-LABEL: name: fpext|; FP32: liveins: $f12|; FP32: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f12
1832 13 Mips/GlobalISel/regbankselect/fptosi_and_fptoui.mir non-contiguous f32toi32 ; FP32-LABEL: name: f32toi32|; FP32: liveins: $f12|; FP32: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f12
1833 13 Mips/GlobalISel/regbankselect/fsqrt.mir non-contiguous sqrt_f32 ; FP32-LABEL: name: sqrt_f32|; FP32: liveins: $f12|; FP32: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f12
1834 11 Mips/GlobalISel/regbankselect/fsqrt_vec.mir non-contiguous sqrt_v4f32 ; P5600-LABEL: name: sqrt_v4f32|; P5600: liveins: $r4, $r5|; P5600: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1835 10 Mips/GlobalISel/regbankselect/global_address.mir non-contiguous main ; MIPS32-LABEL: name: main|; MIPS32: [[GV:%[0-9]+]]:gprb(p0) = G_GLOBAL_VALUE @.str|; MIPS32: [[COPY:%[0-9]+]]:gprb(p0) = COPY [[GV]](p0)
1836 14 Mips/GlobalISel/regbankselect/global_address_pic.mir non-contiguous call_global ; MIPS32-LABEL: name: call_global|; MIPS32: liveins: $r4, $r5, $r25, $r2|; MIPS32: [[ADDu:%[0-9]+]]:gpr32 = ADDu $r2, $r25
1837 10 Mips/GlobalISel/regbankselect/icmp.mir non-contiguous ne_i32 ; MIPS32-LABEL: name: ne_i32|; MIPS32: liveins: $r4, $r5|; MIPS32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1838 10 Mips/GlobalISel/regbankselect/implicit_def.mir non-contiguous g_i32 ; MIPS32-LABEL: name: g_i32|; MIPS32: [[DEF:%[0-9]+]]:gprb(s32) = G_IMPLICIT_DEF|; MIPS32: ADJCALLSTACKDOWN 16, 0, implicit-def $r29, implicit $r29
1839 10 Mips/GlobalISel/regbankselect/inttoptr_and_ptrtoint.mir non-contiguous inttoptr ; MIPS32-LABEL: name: inttoptr|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1840 10 Mips/GlobalISel/regbankselect/jump_table_and_brjt.mir non-contiguous mod4_0_to_11 ; MIPS32-LABEL: name: mod4_0_to_11|; MIPS32: bb.0.entry:|; MIPS32:   successors: %bb.6(0x40000000), %bb.1(0x40000000)
1841 15 Mips/GlobalISel/regbankselect/load_store_vec.mir non-contiguous load_store_v16i8 ; P5600-LABEL: name: load_store_v16i8|; P5600: liveins: $r4, $r5|; P5600: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1842 10 Mips/GlobalISel/regbankselect/mul.mir non-contiguous mul_i32 ; MIPS32-LABEL: name: mul_i32|; MIPS32: liveins: $r4, $r5|; MIPS32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1843 11 Mips/GlobalISel/regbankselect/mul_vec.mir non-contiguous mul_v16i8 ; P5600-LABEL: name: mul_v16i8|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1844 10 Mips/GlobalISel/regbankselect/phi.mir non-contiguous phi_i32 ; MIPS32-LABEL: name: phi_i32|; MIPS32: bb.0.entry:|; MIPS32:   successors: %bb.1(0x40000000), %bb.2(0x40000000)
1845 10 Mips/GlobalISel/regbankselect/pointers.mir non-contiguous ptr_arg_in_regs ; MIPS32-LABEL: name: ptr_arg_in_regs|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1846 10 Mips/GlobalISel/regbankselect/rem_and_div.mir non-contiguous sdiv_i32 ; MIPS32-LABEL: name: sdiv_i32|; MIPS32: liveins: $r4, $r5|; MIPS32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1847 11 Mips/GlobalISel/regbankselect/rem_and_div_vec.mir non-contiguous sdiv_v16i8 ; P5600-LABEL: name: sdiv_v16i8|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1848 10 Mips/GlobalISel/regbankselect/select.mir non-contiguous select_i32 ; MIPS32-LABEL: name: select_i32|; MIPS32: liveins: $r4, $r5, $r6|; MIPS32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1849 13 Mips/GlobalISel/regbankselect/sitofp_and_uitofp.mir non-contiguous i32tof32 ; FP32-LABEL: name: i32tof32|; FP32: liveins: $r4|; FP32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1850 10 Mips/GlobalISel/regbankselect/stack_args.mir non-contiguous g ; MIPS32-LABEL: name: g|; MIPS32: liveins: $r4, $r5, $r6, $r7|; MIPS32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1851 10 Mips/GlobalISel/regbankselect/sub.mir non-contiguous sub_i32 ; MIPS32-LABEL: name: sub_i32|; MIPS32: liveins: $r4, $r5|; MIPS32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1852 11 Mips/GlobalISel/regbankselect/sub_vec.mir non-contiguous sub_v16i8 ; P5600-LABEL: name: sub_v16i8|; P5600: liveins: $r4, $r5, $r6|; P5600: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1853 10 Mips/GlobalISel/regbankselect/test_TypeInfoforMF.mir non-contiguous outgoing_gpr ; MIPS32-LABEL: name: outgoing_gpr|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1854 10 Mips/GlobalISel/regbankselect/truncStore_and_aExtLoad.mir non-contiguous load_store_i8 ; MIPS32-LABEL: name: load_store_i8|; MIPS32: liveins: $r4, $r5|; MIPS32: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1855 10 Mips/GlobalISel/regbankselect/var_arg.mir non-contiguous testVaCopyArg ; MIPS32-LABEL: name: testVaCopyArg|; MIPS32: liveins: $r4, $r5, $r6, $r7|; MIPS32: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1856 10 Mips/GlobalISel/regbankselect/zextLoad_and_sextLoad.mir non-contiguous load1_s8_to_zextLoad1_s32 ; MIPS32-LABEL: name: load1_s8_to_zextLoad1_s32|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1857 10 Mips/GlobalISel/regbankselect/zext_and_sext.mir non-contiguous zext ; MIPS32-LABEL: name: zext|; MIPS32: liveins: $r4|; MIPS32: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1858 16 X86/GlobalISel/legalize-ashr-scalar.mir non-contiguous test_ashr ; CHECK-LABEL: name: test_ashr|; CHECK: liveins: $rdi, $rsi|; CHECK: RET 0
1859 17 X86/GlobalISel/legalize-constant.mir non-contiguous test_constant ; X32-LABEL: name: test_constant|; X32: [[C:%[0-9]+]]:_(s32) = G_CONSTANT i32 1|; X32: $eax = COPY [[C]](s32)
1860 18 X86/GlobalISel/legalize-insert-vec512.mir non-contiguous test_insert_128 ; ALL-LABEL: name: test_insert_128|; ALL: [[COPY:%[0-9]+]]:_(<16 x s32>) = COPY $zmm0|; ALL: [[COPY1:%[0-9]+]]:_(<4 x s32>) = COPY $xmm1
1861 16 X86/GlobalISel/legalize-lshr-scalar.mir non-contiguous test_lshr ; CHECK-LABEL: name: test_lshr|; CHECK: liveins: $rdi, $rsi|; CHECK: RET 0
1862 19 X86/GlobalISel/legalize-memop-scalar-64.mir non-contiguous test_memop_s8tos32 ; X64-LABEL: name: test_memop_s8tos32|; X64: [[DEF:%[0-9]+]]:_(p0) = IMPLICIT_DEF|; X64: [[LOAD:%[0-9]+]]:_(s8) = G_LOAD [[DEF]](p0) :: (load (s1))
1863 16 X86/GlobalISel/legalize-shl-scalar.mir non-contiguous test_shl ; CHECK-LABEL: name: test_shl|; CHECK: liveins: $rdi, $rsi|; CHECK: RET 0
1864 20 AArch64/GlobalISel/regbankselect-dbg-value.mir unsupported test_dbg_value # CHECK-LABEL: name: test_dbg_value
1865 21 AArch64/GlobalISel/regbankselect-reg_sequence.mir unsupported foo # CHECK-LABEL: foo
1866 22 ARM/GlobalISel/arm-legalize-binops-neon.mir unsupported test_add_s64 # CHECK-LABEL: name: test_add_s64
1867 23 ARM/GlobalISel/arm-legalize-binops.mir unsupported test_add_s8 # CHECK-LABEL: name: test_add_s8
1868 23 ARM/GlobalISel/arm-legalize-casts.mir unsupported test_inttoptr_s32 # CHECK-LABEL: name: test_inttoptr_s32
1869 23 ARM/GlobalISel/arm-legalize-cmp.mir unsupported test_icmp_s8 # CHECK-LABEL: name: test_icmp_s8
1870 23 ARM/GlobalISel/arm-legalize-consts.mir unsupported test_constants # CHECK-LABEL: name: test_constants
1871 23 ARM/GlobalISel/arm-legalize-control-flow.mir unsupported test_brcond # CHECK-LABEL: name: test_brcond
1872 23 ARM/GlobalISel/arm-legalize-exts.mir unsupported test_zext_s16_to_s32 # CHECK-LABEL: name: test_zext_s16_to_s32
1873 23 ARM/GlobalISel/arm-legalize-globals.mir unsupported test_global_variable # CHECK-LABEL: name: test_global_variable
1874 23 ARM/GlobalISel/arm-legalize-load-store.mir unsupported test_legal_loads_stores # CHECK-LABEL: name: test_legal_loads_stores
1875 23 ARM/GlobalISel/arm-legalize-select.mir unsupported test_select_s32 # CHECK-LABEL: name: test_select_s32
1876 23 ARM/GlobalISel/arm-legalizer.mir unsupported test_constants_s64 # CHECK-LABEL: name: test_constants_s64
1877 24 X86/GlobalISel/legalize-brcond.mir unsupported test # ALL-LABEL: name:  test
1878 25 X86/GlobalISel/legalize-insert-vec256.mir unsupported test_insert_128 # ALL-LABEL: name:  test_insert_128
1879 24 X86/GlobalISel/legalize-mul-v128.mir unsupported test_mul_v8i16 # ALL-LABEL: name:  test_mul_v8i16
1880 24 X86/GlobalISel/legalize-mul-v256.mir unsupported test_mul_v16i16 # ALL-LABEL: name:  test_mul_v16i16
1881 24 X86/GlobalISel/legalize-mul-v512.mir unsupported test_mul_v32i16 # ALL-LABEL: name:  test_mul_v32i16
1882 26 X86/GlobalISel/regbankselect-X32.mir unsupported test_uadde_i32 # CHECK-LABEL: name:  test_uadde_i32
1883 16 X86/GlobalISel/x86_64-legalize-GV.mir unsupported test_global_ptrv # CHECK-LABEL: name:  test_global_ptrv
1884 27 AArch64/GlobalISel/arm64-saddlp1d-uaddlp1d.mir expected saddlp1d ; CHECK-LABEL: name: saddlp1d|; CHECK: liveins: $x0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gpr(p0) = COPY $x0
1885 28 AArch64/GlobalISel/artifact-combine-unmerge.mir expected test_fpr_gpr ; CHECK-LABEL: name: test_fpr_gpr|; CHECK: [[COPY:%[0-9]+]]:fpr(i32) = COPY $w0
1886 29 AArch64/GlobalISel/legalize-cmpxchg-128.mir expected compare_swap_128 ; CHECK-NOLSE-LABEL: name: compare_swap_128|; CHECK-NOLSE: liveins: $x0_x1, $x1, $x0, $x1, $x2, $x3, $x4|; CHECK-NOLSE-NEXT: {{  $}}|; CHECK-NOLSE-NEXT: [[COPY:%[0-9]+]]:gpr64(p0) = COPY $x0
1887 30 AArch64/GlobalISel/legalize-ext.mir expected test_zext_v8s16_from_v8s8 ; CHECK-LABEL: name: test_zext_v8s16_from_v8s8|; CHECK: liveins: $d0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fpr(<8 x i8>) = COPY $d0
1888 27 AArch64/GlobalISel/regbank-assert-align.mir expected gpr ; CHECK-LABEL: name: gpr|; CHECK: liveins: $x0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: %copy:gpr(p0) = COPY $x0
1889 27 AArch64/GlobalISel/regbank-assert-sext.mir expected gpr_vector ; CHECK-LABEL: name: gpr_vector|; CHECK: liveins: $x0, $x1|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: %copy:gpr(<2 x i32>) = COPY $x0
1890 27 AArch64/GlobalISel/regbank-assert-zext.mir expected fpr ; CHECK-LABEL: name: fpr|; CHECK: liveins: $s0, $s1|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: %copy:fpr(i32) = COPY $s0
1891 27 AArch64/GlobalISel/regbank-ceil.mir expected load_gets_fpr ; CHECK-LABEL: name: load_gets_fpr|; CHECK: liveins: $x0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: %ptr:gpr(p0) = COPY $x0
1892 27 AArch64/GlobalISel/regbank-dup.mir expected v4s32_gpr ; CHECK-LABEL: name: v4s32_gpr|; CHECK: liveins: $w0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gpr(i32) = COPY $w0|; CHECK-NEXT: [[DUP:%[0-9]+]]:fpr(<4 x i32>) = G_SPLAT_VECTOR [[COPY]](i32)
1893 31 AArch64/GlobalISel/regbank-extract-vector-elt.mir expected v4s32_gpr ; CHECK-LABEL: name: v4s32_gpr|; CHECK: liveins: $q0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fpr(<4 x i32>) = COPY $q0
1894 32 AArch64/GlobalISel/regbank-extract.mir expected extract_s64_s128 ; CHECK-LABEL: name: extract_s64_s128|; CHECK: liveins: $q0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fpr(i128) = COPY $q0
1895 27 AArch64/GlobalISel/regbank-fcmp.mir expected vector ; CHECK-LABEL: name: vector|; CHECK: liveins: $q0, $q1|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: %x:fpr(<2 x f64>) = COPY $q0
1896 33 AArch64/GlobalISel/regbank-fma.mir expected fma_f32 ; CHECK-LABEL: name: fma_f32|; CHECK: liveins: $s0, $s1, $s2|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fpr(f32) = COPY $s0
1897 27 AArch64/GlobalISel/regbank-fmaximum.mir expected direct ; CHECK-LABEL: name: direct|; CHECK: %a:fpr(f32) = COPY $s0
1898 27 AArch64/GlobalISel/regbank-fminimum.mir expected fed_by_load ; CHECK-LABEL: name: fed_by_load|; CHECK: %ptr_a:gpr(p0) = COPY $x0
1899 20 AArch64/GlobalISel/regbank-fp-use-def.mir expected load_only_uses_fp ; CHECK-LABEL: name: load_only_uses_fp|; CHECK: liveins: $x0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gpr(p0) = COPY $x0
1900 33 AArch64/GlobalISel/regbank-intrinsic-trunc.mir expected test_f32.intrinsic_trunc ; CHECK-LABEL: name: test_f32.intrinsic_trunc|; CHECK: liveins: $s0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fpr(f32) = COPY $s0
1901 27 AArch64/GlobalISel/regbank-intrinsic.mir expected uaddlv_fpr ; CHECK-LABEL: name: uaddlv_fpr|; CHECK: liveins: $q0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: %copy:fpr(<16 x i8>) = COPY $q0
1902 27 AArch64/GlobalISel/regbank-llround.mir expected no_cross_bank_copies_needed ; CHECK-LABEL: name: no_cross_bank_copies_needed|; CHECK: liveins: $d0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: %fpr:fpr(f64) = COPY $d0
1903 27 AArch64/GlobalISel/regbank-lround.mir expected source_needs_copy ; CHECK-LABEL: name: source_needs_copy|; CHECK: liveins: $x0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: %gpr:gpr(f64) = COPY $x0
1904 27 AArch64/GlobalISel/regbank-maxnum.mir expected fp_inputs ; CHECK-LABEL: name: fp_inputs|; CHECK: liveins: $s0, $s1|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: %lhs:fpr(f32) = COPY $s0
1905 27 AArch64/GlobalISel/regbank-minnum.mir expected gp_inputs ; CHECK-LABEL: name: gp_inputs|; CHECK: liveins: $w0, $w1|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: %lhs:gpr(f32) = COPY $w0
1906 34 AArch64/GlobalISel/regbank-nearbyint.mir expected test_v4f16.nearbyint ; CHECK-LABEL: name: test_v4f16.nearbyint|; CHECK: liveins: $d0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fpr(<4 x f16>) = COPY $d0
1907 35 AArch64/GlobalISel/regbank-select.mir expected select_f32 ; CHECK-LABEL: name: select_f32|; CHECK: liveins: $s0, $s1, $w0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gpr(i32) = COPY $w0|; CHECK-NEXT: [[COPY1:%[0-9]+]]:fpr(i32) = COPY $s0
1908 36 AArch64/GlobalISel/regbank-trunc-s128.mir expected trunc_s64_s128 ; CHECK-LABEL: name: trunc_s64_s128|; CHECK: liveins: $q0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fpr(i128) = COPY $q0
1909 20 AArch64/GlobalISel/regbankselect-build-vector.mir expected build_vec_f16 ; CHECK-LABEL: name: build_vec_f16|; CHECK: liveins: $w0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gpr(i32) = COPY $w0|; CHECK-NEXT: [[TRUNC:%[0-9]+]]:gpr(i16) = G_TRUNC [[COPY]](i32)|; CHECK-NEXT: [[COPY1:%[0-9]+]]:fpr(i16) = COPY [[TRUNC]](i16)
1910 37 AArch64/GlobalISel/regbankselect-reductions.mir expected fadd_v2s32 ; CHECK-LABEL: name: fadd_v2s32|; CHECK: liveins: $d0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fpr(<2 x f32>) = COPY $d0
1911 20 AArch64/GlobalISel/regbankselect-unmerge-vec.mir expected unmerge ; CHECK-LABEL: name: unmerge|; CHECK: liveins: $q0|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fpr(<2 x i64>) = COPY $q0
1912 38 AMDGPU/GlobalISel/legalize-amdgcn.workitem.id.mir expected test_workitem_id_x_unpacked ; GCN-LABEL: name: test_workitem_id_x_unpacked|; GCN: liveins: $vgpr0|; GCN-NEXT: {{  $}}|; GCN-NEXT: [[COPY:%[0-9]+]]:vgpr_32(i32) = COPY $vgpr0
1913 10 Mips/GlobalISel/regbankselect/load.mir expected load_i32 ; MIPS32-LABEL: name: load_i32|; MIPS32: liveins: $r4|; MIPS32-NEXT: {{  $}}|; MIPS32-NEXT: [[COPY:%[0-9]+]]:gprb(p0) = COPY $r4
1914 10 Mips/GlobalISel/regbankselect/store.mir expected store_i32 ; MIPS32-LABEL: name: store_i32|; MIPS32: liveins: $r4, $r5|; MIPS32-NEXT: {{  $}}|; MIPS32-NEXT: [[COPY:%[0-9]+]]:gprb(s32) = COPY $r4
1915 39 RISCV/GlobalISel/regbankselect/alu-rv32.mir expected add_i32 ; RV32I-LABEL: name: add_i32|; RV32I: liveins: $x10, $x11|; RV32I-NEXT: {{  $}}|; RV32I-NEXT: [[COPY:%[0-9]+]]:gprb(s32) = COPY $x10
1916 40 RISCV/GlobalISel/regbankselect/alu-rv64.mir expected add_i64 ; RV64I-LABEL: name: add_i64|; RV64I: liveins: $x10, $x11|; RV64I-NEXT: {{  $}}|; RV64I-NEXT: [[COPY:%[0-9]+]]:gprb(s64) = COPY $x10
1917 41 RISCV/GlobalISel/regbankselect/copy-rv32.mir expected virt_to_phys ; RV32I-LABEL: name: virt_to_phys|; RV32I: [[C:%[0-9]+]]:gprb(s32) = G_CONSTANT i32 1
1918 42 RISCV/GlobalISel/regbankselect/copy-rv64.mir expected virt_to_phys ; RV64I-LABEL: name: virt_to_phys|; RV64I: [[C:%[0-9]+]]:gprb(s64) = G_CONSTANT i64 1
1919 42 RISCV/GlobalISel/regbankselect/ext-trunc-rv64.mir expected anyext_i32_i64 ; RV64I-LABEL: name: anyext_i32_i64|; RV64I: liveins: $x10|; RV64I-NEXT: {{  $}}|; RV64I-NEXT: [[COPY:%[0-9]+]]:gprb(s64) = COPY $x10
1920 43 RISCV/GlobalISel/regbankselect/fcmp-f16-rv32.mir expected fcmp_f16 ; CHECK-LABEL: name: fcmp_f16|; CHECK: liveins: $f10_h, $f11_h|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s16) = COPY $f10_h
1921 44 RISCV/GlobalISel/regbankselect/fcmp-f16-rv64.mir expected fcmp_f16 ; CHECK-LABEL: name: fcmp_f16|; CHECK: liveins: $f10_h, $f11_h|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s16) = COPY $f10_h
1922 45 RISCV/GlobalISel/regbankselect/fcmp-rv32.mir expected fcmp_f32 ; CHECK-LABEL: name: fcmp_f32|; CHECK: liveins: $f10_f, $f11_f|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f10_f
1923 46 RISCV/GlobalISel/regbankselect/fcmp-rv64.mir expected fcmp_f32 ; CHECK-LABEL: name: fcmp_f32|; CHECK: liveins: $f10_f, $f11_f|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f10_f
1924 47 RISCV/GlobalISel/regbankselect/fp-arith-f16.mir expected fadd_f16 ; CHECK-LABEL: name: fadd_f16|; CHECK: liveins: $f10_h, $f11_h|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s16) = COPY $f10_h
1925 45 RISCV/GlobalISel/regbankselect/fp-arith.mir expected fadd_f32 ; CHECK-LABEL: name: fadd_f32|; CHECK: liveins: $f10_f, $f11_f|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f10_f
1926 48 RISCV/GlobalISel/regbankselect/fp-ext-trunc-f16.mir expected fpext_f32 ; CHECK-LABEL: name: fpext_f32|; CHECK: liveins: $f10_h|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s16) = COPY $f10_h
1927 45 RISCV/GlobalISel/regbankselect/fp-ext-trunc.mir expected fpext ; CHECK-LABEL: name: fpext|; CHECK: liveins: $f10_f|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f10_f
1928 49 RISCV/GlobalISel/regbankselect/fp-select-rv32.mir expected fp_select_s32 ; RV32I-LABEL: name: fp_select_s32|; RV32I: liveins: $x10, $f10_f, $f11_f|; RV32I-NEXT: {{  $}}|; RV32I-NEXT: [[COPY:%[0-9]+]]:gprb(s32) = COPY $x10
1929 50 RISCV/GlobalISel/regbankselect/fp-select-rv64.mir expected fp_select_s32 ; RV32I-LABEL: name: fp_select_s32|; RV32I: liveins: $x10, $f10_f, $f11_f|; RV32I-NEXT: {{  $}}|; RV32I-NEXT: [[COPY:%[0-9]+]]:gprb(s64) = COPY $x10
1930 43 RISCV/GlobalISel/regbankselect/fptoi-f16-rv32.mir expected fptosi_s32_s16 ; CHECK-LABEL: name: fptosi_s32_s16|; CHECK: liveins: $f10_h|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s16) = COPY $f10_h
1931 44 RISCV/GlobalISel/regbankselect/fptoi-f16-rv64.mir expected fptosi_s32_s16 ; CHECK-LABEL: name: fptosi_s32_s16|; CHECK: liveins: $f10_h|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s16) = COPY $f10_h
1932 45 RISCV/GlobalISel/regbankselect/fptoi-rv32.mir expected fptosi_s32_s32 ; CHECK-LABEL: name: fptosi_s32_s32|; CHECK: liveins: $f10_f|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f10_f
1933 46 RISCV/GlobalISel/regbankselect/fptoi-rv64.mir expected fptosi_s32_s32 ; CHECK-LABEL: name: fptosi_s32_s32|; CHECK: liveins: $f10_f|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f10_f
1934 51 RISCV/GlobalISel/regbankselect/frame-index.mir expected frame_index ; CHECK-LABEL: name: frame_index|; CHECK: [[FRAME_INDEX:%[0-9]+]]:gprb(p0) = G_FRAME_INDEX %stack.0.x
1935 41 RISCV/GlobalISel/regbankselect/global-rv32.mir expected test_global ; RV32I-LABEL: name: test_global|; RV32I: [[GV:%[0-9]+]]:gprb(p0) = G_GLOBAL_VALUE @var
1936 42 RISCV/GlobalISel/regbankselect/global-rv64.mir expected test_global ; RV64I-LABEL: name: test_global|; RV64I: [[GV:%[0-9]+]]:gprb(p0) = G_GLOBAL_VALUE @var
1937 52 RISCV/GlobalISel/regbankselect/implicit-def-rv32.mir expected implicit_def_gpr ; RV32F-LABEL: name: implicit_def_gpr|; RV32F: [[DEF:%[0-9]+]]:gprb(s32) = G_IMPLICIT_DEF
1938 53 RISCV/GlobalISel/regbankselect/implicit-def-rv64.mir expected implicit_def_gpr ; RV64D-LABEL: name: implicit_def_gpr|; RV64D: [[DEF:%[0-9]+]]:gprb(s64) = G_IMPLICIT_DEF
1939 54 RISCV/GlobalISel/regbankselect/is-fpclass-f16-rv32.mir expected is_fpclass_f16 ; CHECK-LABEL: name: is_fpclass_f16|; CHECK: liveins: $f10_h|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s16) = COPY $f10_h
1940 55 RISCV/GlobalISel/regbankselect/is-fpclass-f16-rv64.mir expected is_fpclass_f16 ; CHECK-LABEL: name: is_fpclass_f16|; CHECK: liveins: $f10_h|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s16) = COPY $f10_h
1941 56 RISCV/GlobalISel/regbankselect/is-fpclass-rv32.mir expected is_fpclass_f32 ; CHECK-LABEL: name: is_fpclass_f32|; CHECK: liveins: $f10_f|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f10_f
1942 57 RISCV/GlobalISel/regbankselect/is-fpclass-rv64.mir expected is_fpclass_f32 ; CHECK-LABEL: name: is_fpclass_f32|; CHECK: liveins: $f10_f|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:fprb(s32) = COPY $f10_f
1943 43 RISCV/GlobalISel/regbankselect/itofp-f16-rv32.mir expected sitofp_s16_s32 ; CHECK-LABEL: name: sitofp_s16_s32|; CHECK: liveins: $x10|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gprb(s32) = COPY $x10
1944 44 RISCV/GlobalISel/regbankselect/itofp-f16-rv64.mir expected sitofp_s16_s64 ; CHECK-LABEL: name: sitofp_s16_s64|; CHECK: liveins: $x10|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gprb(s64) = COPY $x10
1945 45 RISCV/GlobalISel/regbankselect/itofp-rv32.mir expected sitofp_s32_s32 ; CHECK-LABEL: name: sitofp_s32_s32|; CHECK: liveins: $x10|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gprb(s32) = COPY $x10
1946 46 RISCV/GlobalISel/regbankselect/itofp-rv64.mir expected sitofp_s32_s64 ; CHECK-LABEL: name: sitofp_s32_s64|; CHECK: liveins: $x10|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gprb(s64) = COPY $x10
1947 41 RISCV/GlobalISel/regbankselect/load-rv32.mir expected load_i8 ; RV32I-LABEL: name: load_i8|; RV32I: liveins: $x10|; RV32I-NEXT: {{  $}}|; RV32I-NEXT: [[COPY:%[0-9]+]]:gprb(p0) = COPY $x10
1948 42 RISCV/GlobalISel/regbankselect/load-rv64.mir expected load_i8 ; RV64I-LABEL: name: load_i8|; RV64I: liveins: $x10|; RV64I-NEXT: {{  $}}|; RV64I-NEXT: [[COPY:%[0-9]+]]:gprb(p0) = COPY $x10
1949 58 RISCV/GlobalISel/regbankselect/merge-unmerge-rv32.mir expected merge_i64 ; CHECK-LABEL: name: merge_i64|; CHECK: liveins: $x10|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gprb(s32) = COPY $x10
1950 59 RISCV/GlobalISel/regbankselect/minmax-rv32.mir expected smax_i32 ; RV32I-LABEL: name: smax_i32|; RV32I: [[COPY:%[0-9]+]]:gprb(s32) = COPY $x10
1951 60 RISCV/GlobalISel/regbankselect/minmax-rv64.mir expected smax_i64 ; RV64I-LABEL: name: smax_i64|; RV64I: [[COPY:%[0-9]+]]:gprb(s64) = COPY $x10
1952 41 RISCV/GlobalISel/regbankselect/phi-rv32.mir expected phi_i32 ; RV32I-LABEL: name: phi_i32|; RV32I: bb.0:|; RV32I-NEXT:   liveins: $x10, $x11, $x12|; RV32I-NEXT: {{  $}}|; RV32I-NEXT:   [[COPY:%[0-9]+]]:gprb(s32) = COPY $x10
1953 42 RISCV/GlobalISel/regbankselect/phi-rv64.mir expected phi_i64 ; RV64I-LABEL: name: phi_i64|; RV64I: bb.0:|; RV64I-NEXT:   liveins: $x10, $x11, $x12|; RV64I-NEXT: {{  $}}|; RV64I-NEXT:   [[COPY:%[0-9]+]]:gprb(s64) = COPY $x10
1954 61 RISCV/GlobalISel/regbankselect/ptrmask-rv32.mir expected ptrmask_p0_s32 ; CHECK-LABEL: name: ptrmask_p0_s32|; CHECK: liveins: $x10, $x11|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gprb(p0) = COPY $x10
1955 62 RISCV/GlobalISel/regbankselect/ptrmask-rv64.mir expected ptrmask_p0_s64 ; CHECK-LABEL: name: ptrmask_p0_s64|; CHECK: liveins: $x10, $x11|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gprb(p0) = COPY $x10
1956 63 RISCV/GlobalISel/regbankselect/rvv/add.mir expected vadd_vv_nxv1i8 ; CHECK-LABEL: name: vadd_vv_nxv1i8|; CHECK: liveins: $v8, $v9|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:vrb(<vscale x 1 x s8>) = COPY $v8
1957 63 RISCV/GlobalISel/regbankselect/rvv/anyext.mir expected anyext_nxv1i16_nxv1i8 ; CHECK-LABEL: name: anyext_nxv1i16_nxv1i8|; CHECK: liveins: $v8|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:vrb(<vscale x 1 x s8>) = COPY $v8
1958 63 RISCV/GlobalISel/regbankselect/rvv/implicit-def.mir expected implicitdef_nxv1i8 ; CHECK-LABEL: name: implicitdef_nxv1i8|; CHECK: [[DEF:%[0-9]+]]:vrb(<vscale x 1 x s8>) = G_IMPLICIT_DEF
1959 63 RISCV/GlobalISel/regbankselect/rvv/load.mir expected vload_nx1i8 ; CHECK-LABEL: name: vload_nx1i8|; CHECK: liveins: $x10|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gprb(p0) = COPY $x10
1960 63 RISCV/GlobalISel/regbankselect/rvv/select.mir expected select_nxv1i8 ; CHECK-LABEL: name: select_nxv1i8|; CHECK: [[DEF:%[0-9]+]]:vrb(<vscale x 1 x s1>) = G_IMPLICIT_DEF
1961 63 RISCV/GlobalISel/regbankselect/rvv/sext.mir expected sext_nxv1i16_nxv1i8 ; CHECK-LABEL: name: sext_nxv1i16_nxv1i8|; CHECK: liveins: $v8|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:vrb(<vscale x 1 x s8>) = COPY $v8
1962 63 RISCV/GlobalISel/regbankselect/rvv/splatvector-rv32.mir expected splat_zero_nxv1i8 ; CHECK-LABEL: name: splat_zero_nxv1i8|; CHECK: [[C:%[0-9]+]]:gprb(s32) = G_CONSTANT i32 0
1963 63 RISCV/GlobalISel/regbankselect/rvv/store.mir expected vstore_nx1i8 ; CHECK-LABEL: name: vstore_nx1i8|; CHECK: liveins: $v8, $x10|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:gprb(p0) = COPY $x10
1964 63 RISCV/GlobalISel/regbankselect/rvv/sub.mir expected vsub_vv_nxv1i8 ; CHECK-LABEL: name: vsub_vv_nxv1i8|; CHECK: liveins: $v8, $v9|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:vrb(<vscale x 1 x s8>) = COPY $v8
1965 63 RISCV/GlobalISel/regbankselect/rvv/vmclr-rv32.mir expected splat_zero_nxv1i1 ; CHECK-LABEL: name: splat_zero_nxv1i1|; CHECK: [[C:%[0-9]+]]:gprb(s32) = G_CONSTANT i32 -1
1966 64 RISCV/GlobalISel/regbankselect/rvv/vmclr-rv64.mir expected splat_zero_nxv1i1 ; CHECK-LABEL: name: splat_zero_nxv1i1|; CHECK: [[C:%[0-9]+]]:gprb(s64) = G_CONSTANT i64 -1
1967 63 RISCV/GlobalISel/regbankselect/rvv/vscale-rv32.mir expected test_s32 ; CHECK-LABEL: name: test_s32|; CHECK: [[READ_VLENB:%[0-9]+]]:gprb(s32) = G_READ_VLENB
1968 64 RISCV/GlobalISel/regbankselect/rvv/vscale-rv64.mir expected test ; CHECK-LABEL: name: test|; CHECK: [[READ_VLENB:%[0-9]+]]:gprb(s64) = G_READ_VLENB
1969 63 RISCV/GlobalISel/regbankselect/rvv/zext.mir expected zext_nxv1i16_nxv1i8 ; CHECK-LABEL: name: zext_nxv1i16_nxv1i8|; CHECK: liveins: $v8|; CHECK-NEXT: {{  $}}|; CHECK-NEXT: [[COPY:%[0-9]+]]:vrb(<vscale x 1 x s8>) = COPY $v8
1970 41 RISCV/GlobalISel/regbankselect/select-rv32.mir expected select_i32 ; RV32I-LABEL: name: select_i32|; RV32I: liveins: $x10, $x11, $x12|; RV32I-NEXT: {{  $}}|; RV32I-NEXT: [[COPY:%[0-9]+]]:gprb(s32) = COPY $x10
1971 42 RISCV/GlobalISel/regbankselect/select-rv64.mir expected select_i64 ; RV64I-LABEL: name: select_i64|; RV64I: liveins: $x10, $x11, $x12|; RV64I-NEXT: {{  $}}|; RV64I-NEXT: [[COPY:%[0-9]+]]:gprb(s64) = COPY $x10
1972 41 RISCV/GlobalISel/regbankselect/store-rv32.mir expected store_i8 ; RV32I-LABEL: name: store_i8|; RV32I: liveins: $x10, $x11|; RV32I-NEXT: {{  $}}|; RV32I-NEXT: [[COPY:%[0-9]+]]:gprb(s32) = COPY $x10
1973 42 RISCV/GlobalISel/regbankselect/store-rv64.mir expected store_i8 ; RV64I-LABEL: name: store_i8|; RV64I: liveins: $x10, $x11|; RV64I-NEXT: {{  $}}|; RV64I-NEXT: [[COPY:%[0-9]+]]:gprb(s64) = COPY $x10
1974 65 RISCV/GlobalISel/regbankselect/vec-args-ret.mir expected test_ret_nxv1i8 ; RV32-LABEL: name: test_ret_nxv1i8|; RV32: liveins: $v8|; RV32-NEXT: {{  $}}|; RV32-NEXT: [[COPY:%[0-9]+]]:vrb(<vscale x 1 x s8>) = COPY $v8
"""
for record in CASES.strip().splitlines():
    number, index, path, kind, name, checks = record.split(" ", 5)
    label = re.sub(r"\W", "_", Path(path).stem)
    setattr(PartialChecks, f"test_p{number}_{label}",
            partial_case(path, COMMANDS[int(index)], kind, name, checks.split("|")))
