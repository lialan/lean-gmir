"""Changes to the LLVM module embedded in a MIR fixture."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_pr_infra import FILE, MIR, PR, gisel, live_ir, live_pr, test_live_pr
import live_checks


def fixture(module, *names):
    ir = "--- |\n" + "".join("  " + s + "\n" for s in module.splitlines()) + "...\n"
    run, body = MIR.split("\n", 1)
    return run + "\n" + ir + "".join(body.replace("identity", name) for name in names)


def changed(old, new):
    return live_pr.changed_functions(test_live_pr.Frontend.change(old, new), new)


class Owners(unittest.TestCase):
    def check_body(self, path, name, definition):
        peer = "define void @unchanged() { ret void }\n"
        stub = definition.partition("{")[0] + "{ unreachable }"
        old, new = [fixture(peer + ir, name, "unchanged") for ir in (stub, definition)]
        for a, b in ((old, new), (new, old)):
            self.assertEqual(list(changed(a, b)), [name], path)
        self.assertFalse(changed(new, new.replace("define ", "define  ")), path)


def owner_case(path, name, definition):
    def test(self):
        self.check_body(path, name, definition)
    return test


# Reduced IR fragments from llvm-project at 37a1706d0eac1774701a0a44d9fb4fa542f56fde.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# One case per distinct source file and body after folding local SSA names.
# Test indexing only. Declarations and parent module context are omitted.
OWNERS = r"""
1201 AArch64/GlobalISel/combine-anyext-crash.mir test_anyext_crash define void @test_anyext_crash() { entry: br label %block2 block2: %0 = trunc i16 0 to i8 %1 = uitofp i8 %0 to double br label %block2 }
1202 AArch64/GlobalISel/fp128-legalize-crash-pr35690.mir x define fp128 @x(fp128 %a) { entry: %a.addr = alloca fp128, align 16 store fp128 %a, ptr %a.addr, align 16 %0 = load fp128, ptr %a.addr, align 16 %sub = fsub fp128 0xL00000000000000008000000000000000, %0 ret fp128 %sub }
1203 AArch64/GlobalISel/inline-memcpy-forced.mir test_memcpy_inline define void @test_memcpy_inline(ptr nocapture %dst, ptr nocapture readonly %src) local_unnamed_addr { entry: %0 = bitcast ptr %dst to ptr %1 = bitcast ptr %src to ptr tail call void @llvm.memcpy.inline.p0.p0.i64(ptr align 4 %0, ptr align 4 %1, i64 143, i1 false) ret void }
1204 AArch64/GlobalISel/inline-memset-forced.mir test_memset_inline define void @test_memset_inline(ptr nocapture %dst, i8 %val) local_unnamed_addr { entry: tail call void @llvm.memset.inline.p0.i64(ptr align 4 %dst, i8 %val, i64 143, i1 false) ret void }
1205 AArch64/GlobalISel/inline-small-memcpy.mir test_small_memcpy define void @test_small_memcpy(ptr nocapture %dst, ptr nocapture readonly %src) { entry: %0 = bitcast ptr %dst to ptr %1 = bitcast ptr %src to ptr tail call void @llvm.memcpy.p0.p0.i64(ptr align 4 %0, ptr align 4 %1, i64 32, i1 false) ret void }
1206 AArch64/GlobalISel/inline-small-memset.mir test_small_memset define void @test_small_memset(ptr nocapture %dst) { entry: tail call void @llvm.memset.p0.i64(ptr align 4 %dst, i8 12, i64 32, i1 false) ret void }
1207 AArch64/GlobalISel/legalize-ceil.mir test_v8f16.ceil define <8 x half> @test_v8f16.ceil(<8 x half> %a) { ret <8 x half> %a }
1208 AArch64/GlobalISel/legalize-dyn-alloca.mir test_simple_alloca define ptr @test_simple_alloca(i32 %numelts) { %addr = alloca i8, i32 %numelts ret ptr %addr }
1209 AArch64/GlobalISel/legalize-global-pic.mir test_global define ptr @test_global() { ret ptr undef }
1210 AArch64/GlobalISel/legalize-load-store-vector-of-ptr.mir store_v2p0 define void @store_v2p0(<2 x ptr> %v, ptr %ptr) { store <2 x ptr> %v, ptr %ptr ret void }
1211 AArch64/GlobalISel/legalize-sext-128.mir foo define i1 @foo(i64) { %a = sext i64 %0 to i128 %b = icmp sle i128 %a, 0 ret i1 %b }
1212 AArch64/GlobalISel/legalize-sqrt.mir test_v4f16.sqrt define <4 x half> @test_v4f16.sqrt(<4 x half> %a) { ret <4 x half> %a }
1213 AArch64/GlobalISel/localizer.mir intrablock_with_globalvalue define i32 @intrablock_with_globalvalue() { entry: %0 = load i32, ptr @var1, align 4 %cmp = icmp eq i32 %0, 1 br i1 %cmp, label %if.then, label %if.end if.then: store i32 2, ptr @var2, align 4 store i32 3, ptr @var1, align 4 store i32 2, ptr @var3, align 4 store i32 3, ptr @var1, align 4 br label %if.end if.end: ret i32 0 }
1214 AArch64/GlobalISel/non-pow-2-extload-combine.mir ld_zext_i24 define i32 @ld_zext_i24(ptr %ptr, ptr %ptr2) { %load = load i24, ptr %ptr, align 1 %ext = zext i24 %load to i32 ret i32 %ext }
1215 AArch64/GlobalISel/phi-mir-debugify.mir legalize_phi define i32 @legalize_phi(i32 %argc) { entry: ret i32 0 }
1216 AArch64/GlobalISel/prelegalizercombiner-extending-loads-cornercases.mir multiple_copies define void @multiple_copies(ptr %addr) { entry: br i1 0, label %if, label %else if: br label %exit else: br label %exit exit: ret void }
1217 AArch64/GlobalISel/prelegalizercombiner-extending-loads-s1.mir test define i8 @test(ptr %ptr) { ret i8 undef }
1218 AArch64/GlobalISel/regbankselect-default.mir test_frame_index_p0 define void @test_frame_index_p0() { %ptr0 = alloca i64 ret void }
1219 AArch64/GlobalISel/regbankselect-fp-loads.mir fp_load_phi define float @fp_load_phi() { ret float undef }
1220 AArch64/GlobalISel/store-merging.mir test_simple_2xs8 define void @test_simple_2xs8(ptr %ptr) { %addr11 = bitcast ptr %ptr to ptr store i8 4, ptr %addr11, align 1 %addr2 = getelementptr i8, ptr %ptr, i64 1 store i8 5, ptr %addr2, align 1 ret void }
1221 AMDGPU/GlobalISel/legalize-block-addr.mir test_blockaddress define void @test_blockaddress() { store ptr blockaddress(@test_blockaddress, %block), ptr @addr indirectbr ptr blockaddress(@test_blockaddress, %block), [label %block] block: ret void }
1222 AMDGPU/GlobalISel/no-cse-nonlocal-convergent-instrs.mir no_cse define amdgpu_kernel void @no_cse(ptr addrspace(1), i32, i1) { entry: unreachable if.then: unreachable if.then.if.then: unreachable if.then.phi: unreachable exit: unreachable }
1223 AMDGPU/GlobalISel/regbankselect-amdgcn-exp.mir exp_s define amdgpu_ps void @exp_s(float inreg %v0, float inreg %v1, float inreg %v2, float inreg %v3) { call void @llvm.amdgcn.exp.f32(i32 0, i32 15, float %v0, float %v1, float %v2, float %v3, i1 false, i1 false) ret void }
1224 AMDGPU/GlobalISel/regbankselect.mir load_global_uniform_invariant define amdgpu_kernel void @load_global_uniform_invariant(ptr addrspace(1) %ptr1) { %tmp0 = load i32, ptr addrspace(1) %ptr1 ret void }
1225 Mips/GlobalISel/legalizer/brindirect.mir indirectbr define i32 @indirectbr(ptr %addr) { entry: indirectbr ptr %addr, [label %L1, label %L2] L1: ret i32 0 L2: ret i32 1 }
1226 Mips/GlobalISel/legalizer/dyn_stackalloc.mir Print_c_N_times define void @Print_c_N_times(i8 %c, i32 %N) { entry: %add = add i32 %N, 1 %vla = alloca i8, i32 %add, align 1 call void @llvm.memset.p0.i32(ptr align 1 %vla, i8 %c, i32 %N, i1 false) %arrayidx = getelementptr inbounds i8, ptr %vla, i32 %N store i8 0, ptr %arrayidx, align 1 %call = call i32 @puts(ptr %vla) ret void }
1227 Mips/GlobalISel/legalizer/load_4_unaligned.mir load_float_align1 define float @load_float_align1() { entry: %0 = load float, ptr @float_align1, align 1 ret float %0 }
1228 Mips/GlobalISel/legalizer/store_4_unaligned.mir store_float_align1 define void @store_float_align1(float %a) { entry: store float %a, ptr @float_align1, align 1 ret void }
1229 Mips/GlobalISel/legalizer/store_split_because_of_memsize_or_align.mir store3align1 define void @store3align1(ptr %S, i32 signext %a) { entry: %0 = bitcast ptr %S to ptr %1 = trunc i32 %a to i24 store i24 %1, ptr %0, align 1 ret void }
1230 Mips/GlobalISel/mips-prelegalizer-combiner/inline-memcpy.mir test_memcpy_inline define void @test_memcpy_inline(ptr nocapture %dst, ptr nocapture readonly %src) local_unnamed_addr { entry: %0 = bitcast ptr %dst to ptr %1 = bitcast ptr %src to ptr tail call void @llvm.memcpy.inline.p0.p0.i64(ptr align 4 %0, ptr align 4 %1, i64 2, i1 false) ret void }
1231 Mips/GlobalISel/mips-prelegalizer-combiner/inline-memset.mir test_memset_inline define void @test_memset_inline(ptr nocapture %dst, i8 %val) local_unnamed_addr { entry: tail call void @llvm.memset.inline.p0.i64(ptr align 4 %dst, i8 %val, i64 2, i1 false) ret void }
1232 Mips/GlobalISel/regbankselect/load_4_unaligned.mir load_float_align4 define float @load_float_align4() { entry: %0 = load float, ptr @float_align4, align 4 ret float %0 }
1233 Mips/GlobalISel/regbankselect/store_4_unaligned.mir store_float_align4 define void @store_float_align4(float %a) { entry: store float %a, ptr @float_align4, align 4 ret void }
1234 RISCV/GlobalISel/legalizer/legalize-frame-index-rv32.mir alloca32 define ptr @alloca32() { entry: %ptr0 = alloca i32, align 4 ret ptr %ptr0 }
1235 RISCV/GlobalISel/legalizer/legalize-frame-index-rv64.mir alloca64 define ptr @alloca64() { entry: %ptr0 = alloca i64, align 4 ret ptr %ptr0 }
1236 RISCV/GlobalISel/legalizer/legalize-global-rv32.mir test_global define ptr @test_global() { ret ptr @var }
1237 RISCV/GlobalISel/legalizer/legalize-jump-table-brjt-medium-rv64.mir jt_test define i32 @jt_test(i32 signext %in) { entry: %0 = sext i32 %in to i64 switch i64 %0, label %default [ i64 1, label %bb1 i64 2, label %bb2 i64 3, label %bb3 i64 4, label %bb4 i64 5, label %bb5 i64 6, label %bb6 ] bb1: ret i32 4 bb2: ret i32 3 bb3: ret i32 2 bb4: ret i32 1 bb5: ret i32 100 bb6: ret i32 200 default: ret i32 1000 }
1238 X86/GlobalISel/legalize-add-v128.mir test_add_v16i8 define void @test_add_v16i8() { %ret = add <16 x i8> undef, undef ret void }
1239 X86/GlobalISel/legalize-add-v256.mir test_add_v32i8 define void @test_add_v32i8() { %ret = add <32 x i8> undef, undef ret void }
1240 X86/GlobalISel/legalize-and-v128.mir test_and_v16i8 define void @test_and_v16i8() { %ret = and <16 x i8> undef, undef ret void }
1241 X86/GlobalISel/legalize-and-v256.mir test_and_v32i8 define void @test_and_v32i8() { %ret = and <32 x i8> undef, undef ret void }
1242 X86/GlobalISel/legalize-cmp.mir test_cmp_i8 define i32 @test_cmp_i8(i8 %a, i8 %b) { %r = icmp ult i8 %a, %b %res = zext i1 %r to i32 ret i32 %res }
1243 X86/GlobalISel/legalize-ext-x86-64.mir test_sext_i1 define i64 @test_sext_i1(i8 %a) { %val = trunc i8 %a to i1 %r = sext i1 %val to i64 ret i64 %r }
1244 X86/GlobalISel/legalize-ext.mir test_zext_i1toi8 define i8 @test_zext_i1toi8(i1 %a) { %r = zext i1 %a to i8 ret i8 %r }
1245 X86/GlobalISel/legalize-fadd-scalar.mir test_fadd_float define float @test_fadd_float(float %arg1, float %arg2) { %ret = fadd float %arg1, %arg2 ret float %ret }
1246 X86/GlobalISel/legalize-fcmp.mir fcmp_float_oeq define i1 @fcmp_float_oeq(float %x, float %y) { %1 = fcmp oeq float %x, %y ret i1 %1 }
1247 X86/GlobalISel/legalize-fdiv-scalar.mir test_fdiv_float define float @test_fdiv_float(float %arg1, float %arg2) { %ret = fdiv float %arg1, %arg2 ret float %ret }
1248 X86/GlobalISel/legalize-fmul-scalar.mir test_fmul_float define float @test_fmul_float(float %arg1, float %arg2) { %ret = fmul float %arg1, %arg2 ret float %ret }
1249 X86/GlobalISel/legalize-fpext-scalar.mir test define double @test(float %a) { entry: %conv = fpext float %a to double ret double %conv }
1250 X86/GlobalISel/legalize-fptrunc-scalar.mir test_fptrunc define float @test_fptrunc(double %in) { %res = fptrunc double %in to float ret float %res }
1251 X86/GlobalISel/legalize-fsub-scalar.mir test_fsub_float define float @test_fsub_float(float %arg1, float %arg2) { %ret = fsub float %arg1, %arg2 ret float %ret }
1252 X86/GlobalISel/legalize-mul-scalar.mir test_mul_i8 define i8 @test_mul_i8(i8 %arg1, i8 %arg2) { %ret = mul i8 %arg1, %arg2 ret i8 %ret }
1253 X86/GlobalISel/legalize-or-v128.mir test_or_v16i8 define void @test_or_v16i8() { %ret = or <16 x i8> undef, undef ret void }
1254 X86/GlobalISel/legalize-or-v256.mir test_or_v32i8 define void @test_or_v32i8() { %ret = or <32 x i8> undef, undef ret void }
1255 X86/GlobalISel/legalize-ptr-add-32.mir test_gep_i32c define void @test_gep_i32c(ptr %addr) { %arrayidx = getelementptr i32, ptr undef, i32 5 ret void }
1256 X86/GlobalISel/legalize-ptr-add-64.mir test_gep_i64c define void @test_gep_i64c(ptr %addr) { %arrayidx = getelementptr i32, ptr undef, i64 5 ret void }
1257 X86/GlobalISel/legalize-sub-v128.mir test_sub_v16i8 define void @test_sub_v16i8() { %ret = sub <16 x i8> undef, undef ret void }
1258 X86/GlobalISel/legalize-sub-v256.mir test_sub_v32i8 define void @test_sub_v32i8() { %ret = sub <32 x i8> undef, undef ret void }
1259 X86/GlobalISel/legalize-sub-v512.mir test_sub_v64i8 define void @test_sub_v64i8() { %ret = sub <64 x i8> undef, undef ret void }
1260 X86/GlobalISel/legalize-xor-v128.mir test_xor_v16i8 define void @test_xor_v16i8() { %ret = xor <16 x i8> undef, undef ret void }
1261 X86/GlobalISel/legalize-xor-v256.mir test_xor_v32i8 define void @test_xor_v32i8() { %ret = xor <32 x i8> undef, undef ret void }
1262 X86/GlobalISel/regbankselect-AVX2.mir test_load_v8i32_noalign define <8 x i32> @test_load_v8i32_noalign(ptr %p1) { %r = load <8 x i32>, ptr %p1, align 1 ret <8 x i32> %r }
1263 X86/GlobalISel/regbankselect-AVX512.mir test_load_v16i32_noalign define <16 x i32> @test_load_v16i32_noalign(ptr %p1) { %r = load <16 x i32>, ptr %p1, align 1 ret <16 x i32> %r }
1264 X86/GlobalISel/regbankselect-X86_64.mir test_add_i8 define i8 @test_add_i8(i8 %arg1, i8 %arg2) { %ret = add i8 %arg1, %arg2 ret i8 %ret }
1265 X86/GlobalISel/x86-legalize-GV.mir test_global_ptrv define ptr @test_global_ptrv() { entry: ret ptr @g_int }
1266 X86/GlobalISel/x86-legalize-inttoptr.mir inttoptr_p0_s32 define ptr @inttoptr_p0_s32(i32 %val) { entry: %0 = inttoptr i32 %val to ptr ret ptr %0 }
1267 X86/GlobalISel/x86-legalize-ptrtoint.mir ptrtoint_s1_p0 define i1 @ptrtoint_s1_p0(ptr %p) { entry: %0 = ptrtoint ptr %p to i1 ret i1 %0 }
1268 X86/GlobalISel/x86_64-legalize-fptosi.mir float_to_int8 define signext i8 @float_to_int8(float %val) { entry: %conv = fptosi float %val to i8 ret i8 %conv }
1269 X86/GlobalISel/x86_64-legalize-inttoptr.mir inttoptr_p0_s64 define ptr @inttoptr_p0_s64(i64 %val) { entry: %0 = inttoptr i64 %val to ptr ret ptr %0 }
1270 X86/GlobalISel/x86_64-legalize-ptrtoint.mir ptrtoint_s8_p0 define i8 @ptrtoint_s8_p0(ptr %p) { entry: %0 = ptrtoint ptr %p to i8 ret i8 %0 }
1271 X86/GlobalISel/x86_64-legalize-zext.mir zext_i1_to_i16 define i16 @zext_i1_to_i16(i1 %val) { %res = zext i1 %val to i16 ret i16 %res }
1272 AArch64/early-ifcvt-likely-predictable.mir biased_branch define i32 @biased_branch(i32 %x, i32 %y) { ret i32 0 }
1273 AArch64/early-ifcvt-remarks.mir data_dependent_branch define i32 @data_dependent_branch(ptr %p, i32 %x, i32 %y) { ret i32 0 }
1274 AArch64/elim-dead-mi.mir main define dso_local i32 @main() local_unnamed_addr { %scevgep = getelementptr i8, ptr getelementptr inbounds ([3 x i8], ptr @c, i64 0, i64 1), i64 0 ret i32 0 }
1275 AArch64/fuse-addr-mode.mir fuse_shift_add_into_addr_mode define dso_local i64 @fuse_shift_add_into_addr_mode()  { entry: ret i64 0 }
1276 AArch64/irg-nomem.mir f define void @f(ptr nocapture %x) "target-features"="+mte" { entry: store i64 1, ptr %x, align 8 %0 = tail call ptr @llvm.aarch64.irg(ptr null, i64 0) %1 = tail call ptr @llvm.aarch64.irg.sp(i64 0) %arrayidx1 = getelementptr inbounds i64, ptr %x, i64 1 store i64 1, ptr %arrayidx1, align 8 ret void }
1277 AArch64/ldst-opt-non-imm-offset.mir test define i32 @test() { entry: store i32 0, ptr @g, align 4 %0 = load i32, ptr undef, align 4 ret i32 %0 }
1278 AArch64/ldst-opt-zr-clobber.mir no-clobber-zr define i1 @no-clobber-zr(ptr %p, i64 %x) { ret i1 0 }
1279 AArch64/loh-adrp-add-ldr-clobber.mir adrp_add_ldr define i32 @adrp_add_ldr() { ret i32 0 }
1280 AArch64/machine-combiner-reassociate-ops-in-different-blocks.mir reassoicate_some_inputs_in_different_block define float @reassoicate_some_inputs_in_different_block(ptr %a, i1 %c) { ret float undef }
1281 AArch64/machine-outliner-mapper-debug-output.mir block_addr_fn define void @block_addr_fn() noredzone { entry: br label %label label: call void @block_addr_fn(ptr blockaddress(@block_addr_fn, %label)) ret void }
1282 AArch64/movimm-wzr.mir test_mov_0 define i32 @test_mov_0() { ret i32 42 }
1283 AArch64/sched-postidxalias.mir post define ptr @post(ptr %p, i32 %d1, i32 %d2) { entry: %d3 = mul i32 %d1, %d2 %q = getelementptr i64, ptr %p, i64 3 %r = getelementptr i64, ptr %p, i64 3 store i32 %d3, ptr %p, align 8 %0 = load i32, ptr %r, align 8 store i32 %d1, ptr %p, align 8 %add.ptr = getelementptr inbounds i8, ptr %p, i64 24 ret ptr %add.ptr }
1284 AArch64/settag-merge.mir stg16_store_128 define void @stg16_store_128() "target-features"="+mte" { entry: %a = alloca i8, i32 16, align 16 %b = alloca i8, i32 128, align 16 call void @llvm.aarch64.settag(ptr %a, i64 16) store i8 42, ptr %a call void @llvm.aarch64.settag(ptr %b, i64 128) ret void }
1285 AArch64/sink-and-fold-unique-operand.mir f define void @f(i32 %c) { entry: %promoted1 = sext i32 %c to i64 %sub = add nsw i64 %promoted1, -2 %promoted = sext i32 %c to i64 %add = add nsw i64 %promoted, 2 %add.i = add nsw i64 %add, %sub %0 = inttoptr i64 %add.i to ptr store i16 0, ptr %0, align 2 ret void }
1286 AArch64/spill-fold.mir test_subreg_spill_fold define i64 @test_subreg_spill_fold() { ret i64 0 }
1287 AArch64/split-deadloop.mir foo define void @foo(ptr %0, i32 %1) gc "statepoint-example" personality ptr null { bci_0: unreachable bci_19: unreachable bci_10: unreachable }
1288 AArch64/stp-opt-with-renaming-ld3.mir test_ld3 define void @test_ld3(ptr %a1) { entry: %s1 = alloca i64 ret void }
1289 AArch64/zext-reg-coalesce.mir bug_e define i64 @bug_e(i32 %i32) local_unnamed_addr { ret i64 0 }
1290 AMDGPU/load-store-opt-dlc.mir test1 define amdgpu_kernel void @test1(ptr addrspace(1) %out) { %out.gep.1 = getelementptr i32, ptr addrspace(1) %out, i32 1 store i32 123, ptr addrspace(1) %out.gep.1 store i32 456, ptr addrspace(1) %out ret void }
1291 AMDGPU/schedule-barrier-latency.mir test_workgroup define amdgpu_cs void @test_workgroup() { fence syncscope("workgroup") acq_rel fence syncscope("wavefront") acq_rel ret void }
1292 AMDGPU/wqm-propagate-for-execz-side-effect.mir execz_side_effect_wqm_propagation define amdgpu_ps float @execz_side_effect_wqm_propagation(float %FragCoordY, i32 %arg, i1 %arg1) { .entry: ret float poison }
1293 ARM/cmp1-peephole-thumb.mir f define i32 @f(i32 %a, i32 %b) { entry: %mul = mul nsw i32 %b, %a %cmp = icmp eq i32 %mul, 0 %conv = zext i1 %cmp to i32 ret i32 %conv }
1294 ARM/const-load-align-thumb.mir main define hidden i32 @main() { entry: %P5 = alloca half, align 2 store half 0xH3FE0, ptr %P5, align 2 %0 = load half, ptr %P5, align 2 call void @z_bar(half %0) ret i32 0 }
1295 ARM/ifcvt-diamond-unanalyzable-common.mir fn1 define dso_local ptr @fn1() { entry: br label %l_yes l_yes: ret ptr blockaddress(@fn1, %l_yes) }
1296 ARM/ifcvt-size.mir fn1 define void @fn1() minsize { entry: unreachable if.then: unreachable if.else: unreachable if.end: unreachable }
1297 ARM/imm-peephole-arm.mir foo define i32 @foo(i32 %in) { ret i32 undef }
1298 ARM/machine-verifier.mir inc define i32 @inc(i32 %a) { entry: ret i32 %a }
1299 ARM/movc-peephole.mir test define i32 @test(i32 %x, i32 %y) { ret i32 undef }
1300 ARM/noreturn-csr-skip.mir noret define void @noret() noreturn nounwind { start: %p = alloca i32 store i32 42, ptr %p unreachable }
1301 ARM/register-scavenger-exceptions.mir _Z3foov define hidden void @_Z3foov(i32 %P0, ...) { entry: %V1 = alloca [4075 x i8], align 8 %tmp3 = alloca i8, i32 undef, align 8 unreachable }
1302 ARM/stack_frame_offset.mir testpos define i32 @testpos() { entry: %a = alloca i32, align 4 call void @other(ptr %a) %b = load i32, ptr %a, align 4 ret i32 %b }
1303 ARM/tldrlit_ga_size.mir f_pcrel define ptr @f_pcrel() { entry: ret ptr @.str }
1304 ARM/vldm-liveness.mir foo define arm_aapcs_vfpcc <4 x float> @foo(ptr %ptr) { ret <4 x float> undef }
1305 RISCV/determine-callee-saves-gpr.mir calls_unwind_init define void @calls_unwind_init() { entry: call void @llvm.eh.unwind.init() ret void }
1306 RISCV/fold-addi-loadstore-cpi.mir udiv64_constant_add define i64 @udiv64_constant_add(i64 %a) nounwind { %1 = udiv i64 %a, 7 ret i64 %1 }
1307 RISCV/live-sp.mir test1 define void @test1() { entry: %a = alloca i32, align 4 %0 = call ptr @llvm.returnaddress(i32 0) %1 = ptrtoint ptr %0 to i64 %conv = trunc i64 %1 to i32 store i32 %conv, ptr %a, align 4 %2 = load i32, ptr %a, align 4 call void (i32, ...) @vararg(i32 signext 0, i32 signext %2) ret void }
1308 RISCV/machineoutliner-pcrel-lo.mir foo2 define i32 @foo2(i32 %a, i32 %b) comdat { ret i32 0 }
1309 RISCV/machineoutliner.mir dont_outline_0 define linkonce_odr i32 @dont_outline_0(i32 %a, i32 %b) { ret i32 0 }
1310 RISCV/make-compressible-zilsd.mir store_common_value_double define void @store_common_value_double(ptr %a, ptr %b, ptr %c, i32 %d, double %e, double %f) optsize { entry: store double %f, ptr %a, align 8 store double %f, ptr %b, align 8 store double %f, ptr %c, align 8 ret void }
1311 RISCV/rvv/sifive-xsfmm-vset-insert.mir consecutive_xsfmm define void @consecutive_xsfmm(<vscale x 32 x half> %tile, i64 %tm, i64 %tn, i64 %tk, ptr %base) { entry: tail call void @llvm.riscv.sf.mm.f.f.i64.nxv32f16(i64 0, <vscale x 32 x half> %tile, <vscale x 32 x half> %tile, i64 %tm, i64 %tn, i64 %tk, i64 2) call void @llvm.riscv.sf.vste16.i64(i64 0, ptr %base, i64 %tn) ret void }
1312 RISCV/rvv/stack-coloring-scalablevec.mir dont_merge define dso_local void @dont_merge() { entry: %buf1 = alloca <4 x i32> %buf2 = alloca <vscale x 4 x i32> ret void }
1313 RISCV/stack-slot-coloring.mir main define dso_local i32 @main() local_unnamed_addr { entry: %a = alloca i32, align 4 ret i32 0 }
1314 RISCV/xqcilsm-lwmi-swmi-multiple.mir setwmi define void @setwmi(ptr %a, ptr %b, ptr %c, ptr %d) { entry: store i32 0, ptr %a, align 4 store i32 0, ptr %b, align 4 store i32 0, ptr %c, align 4 store i32 0, ptr %d, align 4 ret void }
1315 RISCV/zilsd-ldst-opt-postra.mir expand_pseudold_valid define i32 @expand_pseudold_valid(ptr %0) { %2 = load i32, ptr %0, align 4 %3 = getelementptr inbounds i32, ptr %0, i32 1 %4 = load i32, ptr %3, align 4 %5 = add i32 %2, %4 ret i32 %5 }
1316 RISCV/zilsd-ldst-opt-prera.mir basic_store_combine define void @basic_store_combine(ptr %0, i32 %1, i32 %2) { store i32 %1, ptr %0, align 4 %4 = getelementptr inbounds i32, ptr %0, i32 1 store i32 %2, ptr %4, align 4 ret void }
1317 RISCV/zilsd-regalloc-hints.mir test_load_pair_hints define i32 @test_load_pair_hints(ptr %p) { %v1 = load i32, ptr %p, align 4 %p2 = getelementptr inbounds i8, ptr %p, i32 4 %v2 = load i32, ptr %p2, align 4 %sum = add i32 %v1, %v2 ret i32 %sum }
1318 X86/apx/foldmemory.mir fold_with_physical_reg define fastcc void @fold_with_physical_reg(i64 %arg1) "target-features"="+ndd" { %alloc = alloca i8, i64 %arg1, align 16 ret void }
1319 X86/apx/reloc.mir mov define i32 @mov() { entry: ret i32 undef }
1320 X86/cf-opt-memops.mir initoutput define dso_local void @initoutput() local_unnamed_addr { entry: %call1 = tail call i32 (ptr, ...) @printf(ptr nonnull dereferenceable(1) @.str.8, ptr @.str.9, ptr @.str.10, ptr @.str.11, ptr @.str.12, ptr @.str.13, ptr @.str.14, ptr @.str.15, ptr @.str.16) ret void }
1321 X86/cfi-inserter-verify-inconsistent-csr.mir inconsistentCSR define void @inconsistentCSR() { entry: br label %then then: br label %end end: ret void }
1322 X86/cfi-inserter-verify-inconsistent-loc.mir inconsistentlocs define void @inconsistentlocs() { bb.end: ret void }
1323 X86/distancemap.mir func16 define signext i16 @func16(i16 signext %x, i16 signext %y, i16 signext %z) nounwind { %a = mul i16 %y, %z %tmp = call i16 @llvm.sadd.sat.i16(i16 %x, i16 %a) ret i16 %tmp }
1324 X86/early-tail-dup-computed-goto.mir computed_goto define void @computed_goto() { start: ret void bb1: ret void bb2: ret void bb3: ret void bb4: ret void }
1325 X86/expand-vr64-gr64-copy.mir test_paddw define <2 x i32> @test_paddw(<2 x i32> %a) nounwind readnone { entry: %0 = bitcast <2 x i32> %a to <1 x i64> %1 = tail call <1 x i64> @llvm.x86.mmx.padd.w(<1 x i64> %0, <1 x i64> %0) %2 = bitcast <1 x i64> %1 to <2 x i32> ret <2 x i32> %2 }
1326 X86/fixup-bw-copy.mir test_movb_killed define i8 @test_movb_killed(i8 %a0) { ret i8 %a0 }
1327 X86/fixup-bw-inst.mir test4 define i16 @test4() { entry: %t1 = zext i1 undef to i16 %t2 = or i16 undef, %t1 ret i16 %t2 }
1328 X86/lea-fixup-blockaddress.mir square define i32 @square(i32 %0) local_unnamed_addr { %blub = getelementptr i8, ptr blockaddress(@square, %2), i32 %0 indirectbr ptr %blub, [label %2] 2: ret i32 0 }
1329 X86/lea-fixup-debug-instrs.mir debug_instrs_do_not_count define i64 @debug_instrs_do_not_count(i64 %a, i64 %b) { entry: ret i64 0 }
1330 X86/lzcnt-cmp-null-deref.mir flags_clobbered_after_cmp define i32 @flags_clobbered_after_cmp(i64 %x) { ret i32 0 }
1331 X86/peephole-fold-testrr.mir atomic define i32 @atomic(ptr %arg) { %load = load atomic ptr, ptr %arg unordered, align 8 %cmp = icmp eq ptr %load, null %zext = zext i1 %cmp to i32 ret i32 %zext }
1332 X86/peephole-nofold-tpoff-x86.mir foo_nopic define i32 @foo_nopic() { %1 = tail call ptr @llvm.threadlocal.address.p0(ptr nonnull @x) %cmp = icmp eq ptr %1, null %zext = zext i1 %cmp to i32 ret i32 %zext }
1333 X86/peephole-test-after-add.mir test_erased define i64 @test_erased(ptr %0, i64 %1, i64 %2) { %4 = load i64, ptr %0, align 8 %5 = and i64 %4, 3 %6 = icmp eq i64 %5, 0 %7 = select i1 %6, i64 %1, i64 %5 store i64 %7, ptr %0, align 8 ret i64 %5 }
1334 X86/regalloc-csr-alias.mir bl_used define i8 @bl_used() { ret i8 0 }
1335 X86/regallocfast-tied.mir tied_early_clobber_shared_use define i32 @tied_early_clobber_shared_use(i32 %a) { ret i32 0 }
1336 X86/statepoint-fixup-copy-prop.mir test_cp define ptr addrspace(1) @test_cp(i64 %a, i64 %b, i64 %c, ptr addrspace(1) %p) gc "statepoint-example" { ret ptr addrspace(1) undef }
1337 X86/tail-call-conditional.mir test define i64 @test(i64 %arg, ptr %arg1) optsize { %tmp = icmp ult i64 %arg, 100 br i1 %tmp, label %1, label %4 %tmp3 = icmp ult i64 %arg, 10 br i1 %tmp3, label %2, label %3 %tmp5 = tail call i64 @f1(ptr %arg1, i64 %arg) ret i64 %tmp5 %tmp7 = tail call i64 @f2(ptr %arg1, i64 %arg) ret i64 %tmp7 ret i64 123 }
1338 X86/win64-eh-unwindv2-push-pop-stack-alloc.mir push_pop_same define void @push_pop_same() { %small_alloca = alloca i32, align 4 ret void }
1339 X86/x87-reg-usage.mir f1 define void @f1(ptr %a, ptr %b) { %1 = load float, ptr %a, align 4 %2 = load float, ptr %b, align 4 %sub = fsub float %1, %2 store float %sub, ptr %a, align 4 ret void }
1340 X86/xray-debug-instruction-threshold.mir without_debug define i32 @without_debug(i32 %x) noinline uwtable "xray-instruction-threshold"="4" { entry: %result = add i32 %x, 1 ret i32 %result }
1341 X86/xray-multiplerets-in-blocks.mir foo define i32 @foo() noinline uwtable "function-instrument"="xray-always" { ret i32 0 ret i32 1 }
"""
for record in OWNERS.strip().splitlines():
    number, path, name, definition = record.split(" ", 3)
    setattr(Owners, f"test_p{number}_embedded_{Path(path).stem.replace('-', '_').replace('.', '_')}",
            owner_case(path, name, definition))


class Dependencies(unittest.TestCase):
    original = "define void @identity() { ret void }\n"
    peer = "define void @peer() { ret void }\n"

    def select(self, ir, before, after, both=False, *, operand=""):
        old = fixture(ir + "\n" + self.peer, "identity", "peer")
        if operand:
            old = old.replace("  bb.0:", "  bb.0:\n    " + operand, 1)
        new = old.replace(before, after, 1)
        self.assertNotEqual(old, new)
        for x, y in ((old, new), (new, old)):
            self.assertEqual(list(changed(x, y)), ["identity", "peer"] if both else ["identity"])
        self.assertFalse(changed(old, old.replace("ret void", "ret void ; note\n  ", 1)))

    def test_p1342_calling_convention(self):
        self.select(self.original, "define void", "define fastcc void")

    def test_p1343_parameter_annotation(self):
        self.select(self.original.replace("()", "(ptr %x)"), "ptr %x", "ptr noundef %x")

    def test_p1344_quoted_name(self):
        self.select(self.original.replace("identity", r'"i\64entity"'), "() {", "() cold {")

    def test_p1345_shared_attribute_group(self):
        ir = self.original.replace("() {", "() #0 {") + 'attributes #0 = { "target-cpu"="generic" }'
        self.select(ir, "generic", "cortex-a55")

    def test_p1346_changed_call_attributes(self):
        ir = "define void @identity() { call void @f() #1 ret void }\ndeclare void @f()\nattributes #1 = { nounwind }"
        self.select(ir, "nounwind", "nounwind cold")

    def test_p1347_fp_environment(self):
        self.select(self.original, "() {", '() "no-nans-fp-math"="true" {')

    def test_p1348_ir_owner_removed(self):
        self.select(self.original, self.original.rstrip(), "; gone")

    def test_p1349_ir_owner_renamed(self):
        self.select(self.original, "@identity", "@renamed")

    def test_p1350_global_initializer(self):
        ir = "@x = global i32 0\ndefine ptr @identity() { ret ptr @x }"
        self.select(ir, "i32 0", "i32 1")

    def test_p1351_global_alias(self):
        ir = "@x = global i32 0\n@y = alias i32, ptr @x\ndefine ptr @identity() { ret ptr @y }"
        self.select(ir, "i32 0", "i32 1")

    def test_p1352_callee_interface(self):
        ir = "define void @f() { ret void }\ndefine void @identity() { call void @f() ret void }"
        self.select(ir, "@f() {", "@f() nounwind {")

    def test_p1353_attached_node(self):
        ir = self.original.replace("() {", "() !custom !0 {") + "!0 = !{i32 21}"
        self.select(ir, "21", "22")

    def test_p1354_metadata_cycle(self):
        ir = self.original.replace("() {", "() !custom !0 {") + "!0 = !{!1}\n!1 = distinct !{!0, i32 4}"
        self.select(ir, "i32 4", "i32 5")

    def test_p1355_machine_global_only(self):
        self.select(self.original + "@x = global i32 0", "i32 0", "i32 2",
                    operand="%9:_(p0) = G_GLOBAL_VALUE @x")

    def test_p1356_machine_callee_only(self):
        ir = self.original + "define void @callee() { ret void }"
        self.select(ir, "@callee() {", "@callee() nounwind {", operand="BL @callee, csr_aarch64_aapcs")

    def test_p1357_machine_metadata_only(self):
        self.select(self.original + "!2 = !{i32 7}", "i32 7", "i32 8",
                    operand="%9:_(s32) = G_CONSTANT i32 2, debug-location !2")

    def test_p1358_quoted_machine_global(self):
        ir = self.original + '@"a b" = global i32 0'
        self.select(ir, "i32 0", "i32 2", operand='%9:_(p0) = G_GLOBAL_VALUE @"a b"')

    def test_p1359_machine_metadata_alias(self):
        self.select(self.original + "!2 = !{!3}\n!3 = !{i32 7}", "i32 7", "i32 8",
                    operand="DBG_LABEL !2")

    def test_p1360_module_flag(self):
        ir = self.original + '!llvm.module.flags = !{!0}\n!0 = !{i32 1, !"wchar_size", i32 4}'
        self.select(ir, "i32 4", "i32 2", True)

    def test_p1361_module_asm(self):
        self.select(self.original + 'module asm "nop"', "nop", "nop; nop", True)

    def test_p1362_referenced_type(self):
        self.select("%T = type { i32 }\n" + self.original, "i32", "i64", True)

    def test_p1363_shared_declaration(self):
        self.select(self.original + "declare void @f()", "@f()", "@f() cold", True)

    def test_p1364_comdat_kind(self):
        self.select("$c = comdat any\n" + self.original, "any", "largest", True)

    def test_p1365_special_global(self):
        ir = self.original + "@llvm.used = appending global [1 x ptr] [ptr @identity]"
        self.select(ir, "@llvm.used", "@llvm.compiler.used", True)

    def test_p1366_shared_source_name(self):
        self.select('source_filename = "a"\n' + self.original, '"a"', '"b"', True)

    def test_p1367_same_line_peer(self):
        old = fixture(self.original.strip() + " " + self.peer, "identity", "peer")
        self.assertEqual(list(changed(old, old.replace("@peer()", "@peer() cold"))), ["peer"])

    def test_p1368_mixed_module_and_mir_edit(self):
        old = fixture(self.original + self.peer, "identity", "peer")
        new = old.replace("@peer()", "@peer() cold").replace("i32 0", "i32 1", 1)
        self.assertEqual(list(changed(old, new)), ["identity", "peer"])

    def test_p1369_unchanged_unresolved_attribute(self):
        ir = self.original.replace("() {", "() #0 {")
        self.select(ir, "define void", "define internal void")

    def test_p1370_owner_obligation(self):
        old = fixture(self.original + self.peer, "identity", "peer")
        new = old.replace("@peer()", "@peer() cold")
        row, = live_pr.analyze(test_live_pr.Frontend.change(old, new), new, None, {})
        self.assertIn("obligation", row["functions"]["peer"])
        self.assertNotIn("identity", row["functions"])

    def test_attribute_renumbering_and_module_comments(self):
        ir = self.original.replace("() {", "() #0 {") + "attributes #0 = { cold }"
        old = fixture(ir, "identity")
        self.assertFalse(changed(old, old.replace("#0", "#1")))
        self.assertFalse(changed(old, old.replace("define", "; note\n  define")))
