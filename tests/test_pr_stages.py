"""Full-command regressions for diagnostic-only MIR pass coverage."""
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_pr_infra import command_rows, gisel, live_ir, live_pr
import compilers
import live_checks
from worker import HEADER


class MIRStages(unittest.TestCase):
    def route(self, relative, command):
        target = relative.split("/")[0]
        prefix, *others = live_pr.filecheck_prefixes(command).split(",")
        extra = "".join(f"    ; {key}: COPY\n" for key in others)
        # A sparse expectation cannot stand in for a complete SSA rewrite.
        src = (f"# RUN: {command}\n---\nname: f\nbody: |\n  bb.0:\n"
               f"    ; {prefix}-LABEL: name: f\n    ; {prefix}: bb.0:\n    ; {prefix}: COPY\n"
               f"{extra}    %0:_(s32) = G_CONSTANT i32 7\n...\n")
        report = dict(patchedTree="tree", _tools={"tree": {target: {}, "FileCheck": {}}})
        item = dict(filename=relative, status="added")
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/Path(relative).name
            path.write_text(src)
            with patch.object(live_ir, "trusted_tool", side_effect=lambda r, rev, name: dict(path=name)), \
                    patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, b"dump", b"")) as proc:
                row, = live_pr.analyze(item, src, None, {}, report=report, path=path)
                self.assertEqual(row.get("regression"), "PASSED", command)
                self.assertEqual(row["functions"]["f"]["status"], "UNSUPPORTED")
                self.assertNotIn("obligation", row["functions"]["f"])
                llc, checker = proc.call_args_list
                args = [arg for arg in gisel.llc_tokens(command)[1:] if arg not in ("%s", "-o", "-")]
                self.assertEqual(llc.args[0], [target, *args, str(path), "-o", "-"])
                checks = shlex.split(command.partition("|")[2])[1:]
                self.assertEqual(checker.args[0], ["FileCheck", str(path), *(a for a in checks if a != "%s")])
                self.assertEqual(checker.kwargs["input"], b"dump")
                plain, = live_pr.analyze(item, src, None, {})
                self.assertEqual(plain["functions"], row["functions"])
                self.assertEqual(proc.call_count, 2)


def stage_case(relative, command):
    def test(self):
        self.route(relative, command)
    return test


# Original RUN lines under llvm/test/CodeGen at worker.HEADER["llvm"].
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
CASES = r"""
2001 AArch64/large-stack-offset-calcs.mir llc -mtriple=arm64-apple-ios -run-pass=prolog-epilog %s -o - | FileCheck %s
2002 AArch64/GlobalISel/lifetime-marker-no-dce.mir llc -mtriple aarch64 -run-pass=aarch64-prelegalizer-combiner -global-isel %s -o - | FileCheck %s
2003 X86/apx/ndd-false-deps.mir llc %s -mtriple=x86_64-unknown -mattr=+ndd,+egpr -passes=break-false-deps -o - | FileCheck --check-prefixes=CHECK,RCDEFAULT %s
2004 AMDGPU/bug-multi-operands-to-update-after-fold.mir llc -mtriple=amdgpu10.31-amd-hsa -run-pass=si-fold-operands -o - %s | FileCheck %s
2005 X86/regallocfast-dead-super-def-live-sub-def.mir llc -mtriple=x86_64-- -run-pass=regallocfast -o - %s | FileCheck %s
2006 X86/peephole-valuetracker-undef.mir llc -mtriple=x86_64-- -run-pass=peephole-opt -o - %s | FileCheck %s
2007 AMDGPU/GlobalISel/postlegalizer-combiner-unmerge-undef.mir llc -mtriple=amdgpu9.00-amd-amdhsa -run-pass=amdgpu-postlegalizer-combiner -o - %s | FileCheck %s
2008 AMDGPU/GlobalISel/amdgpu-prelegalizer-combiner-crash.mir llc -mtriple=amdgpu10.30 -passes=amdgpu-prelegalizer-combiner %s -o - | FileCheck -check-prefix=GCN %s
2009 AMDGPU/cluster-flat-loads.mir llc -mtriple=amdgpu9.00 -passes=machine-scheduler %s -o - | FileCheck -check-prefix=GCN %s
2010 AArch64/machine-outliner-only-unsafe-ranges.mir llc %s -mtriple aarch64 -run-pass=machine-outliner -o - | FileCheck %s
2011 AMDGPU/asyncmark-waitcnt.mir llc -mtriple=amdgpu10.10 -run-pass=si-insert-waitcnts -o - %s | FileCheck %s
2012 AArch64/seqpaircopy.mir llc -o - %s -mtriple=aarch64-- -mattr=+v8.1a -passes=post-ra-pseudos | FileCheck %s
2013 AMDGPU/sdwa-stack.mir llc -mtriple=amdgpu10.10 -run-pass=si-peephole-sdwa -o - %s | FileCheck -check-prefix=GCN %s
2014 AArch64/GlobalISel/postlegalizer-combiner-undef.mir llc -mtriple aarch64 -run-pass=aarch64-postlegalizer-combiner %s -o - | FileCheck %s
2015 AArch64/expand-subs-pseudo.mir llc -passes=aarch64-expand-pseudo -mtriple=aarch64-unknown-linux-gnu -o - %s | FileCheck %s
2016 AMDGPU/fix-sgpr-copies-nophis.mir llc -mtriple=amdgpu10.10-amd-amdhsa -passes=si-fix-sgpr-copies -o - %s | FileCheck %s
2017 AMDGPU/GlobalISel/regbankcombiner-redundant-and.mir llc -mtriple=amdgpu10.10-amd-mesa3d -run-pass=amdgpu-regbank-combiner %s -o - | FileCheck %s
2018 AMDGPU/dpp_combine_gfx1250.mir llc -mtriple=amdgpu12.50 -run-pass=gcn-dpp-combine -o - %s | FileCheck %s -check-prefix=GFX1250
2019 AArch64/GlobalISel/postlegalizer-lowering-truncstore.mir llc -mtriple aarch64 -run-pass=aarch64-postlegalizer-lowering -global-isel %s -o - | FileCheck %s
2020 AMDGPU/coalescer-identical-values-undef.mir llc -mtriple=amdgpu6.00--amdpal -run-pass=register-coalescer -o - %s | FileCheck %s
2021 X86/machine-cp-debug.mir llc -mtriple=x86_64-unknown-linux-gnu -run-pass=machine-cp %s -o - | FileCheck %s
2022 RISCV/make-compressible-for-store-address.mir llc -o - %s -mtriple=riscv64 -mattr=+c -simplify-mir  -run-pass=riscv-make-compressible | FileCheck %s
2023 AArch64/machine-combiner-subregs.mir llc -mtriple=aarch64-gnu-linux -mcpu=neoverse-n2 -run-pass=machine-combiner -o - %s | FileCheck %s
2024 AArch64/mipeephole-undef-operand.mir llc -mtriple=aarch64 -run-pass=aarch64-mi-peephole-opt -o - %s | FileCheck %s
2025 X86/implicit-use-spill.mir llc -run-pass=greedy -mtriple=x86_64-apple-macosx -o - %s | FileCheck %s
2026 RISCV/MachineSink-implicit-x0.mir llc -mtriple=riscv32 %s -passes=machine-sink -o - | FileCheck %s
2027 AMDGPU/optimize-exec-masking-strip-terminator-bits.mir llc -mtriple=amdgpu8.03 -run-pass=si-optimize-exec-masking -o - %s | FileCheck %s
2028 AMDGPU/shrink-instructions-illegal-fold.mir llc -mtriple=amdgpu9.00 -passes=si-shrink-instructions %s -o - | FileCheck %s
2029 AArch64/sve-pfalse-machine-cse.mir llc -passes=machine-cse -mtriple=aarch64 -mattr=+sve -o - %s | FileCheck %s
2030 AMDGPU/local-stack-alloc-sort-framerefs.mir llc -mtriple=amdgpu9.50-amd-amdhsa -run-pass=localstackalloc -o - %s | FileCheck %s
2031 AMDGPU/postra-machine-sink.mir llc -mtriple=amdgpu9.08 -run-pass=postra-machine-sink -o - %s | FileCheck %s
2032 AMDGPU/sreg-xnull-regclass-bitwidth.mir llc -mtriple=amdgpu9.0a-amd-amdhsa -passes=postmisched -o - %s | FileCheck %s
2033 AMDGPU/load-store-opt-addc0.mir llc -mtriple=amdgpu9.00 -run-pass=si-load-store-opt -o - %s | FileCheck --check-prefix=GCN %s
2034 X86/AMX/amx-fastconfig-debug-use.mir llc -mtriple=x86_64-- -mattr=+amx-int8,avx512f -passes=x86-fast-pre-tile-config -o - %s | FileCheck %s
2035 X86/inst-tuning-movpd.mir llc %s -mtriple=x86_64-- -mattr=+no-bypass-delay-mov -run-pass=x86-fixup-inst-tuning -o - | FileCheck %s --check-prefixes=CHECK,NODELAY
2036 AMDGPU/machinelicm-convergent.mir llc -mtriple=amdgpu6.00  -passes=early-machinelicm -o - %s | FileCheck %s
2037 AMDGPU/hazard-flat-instruction-valu-check.mir llc -mtriple=amdgpu9.42 -passes=post-RA-hazard-rec %s -o - | FileCheck -check-prefix=GCN %s
2038 AArch64/aarch64-condopt-nzcvdef.mir llc -mtriple=aarch64-linux-gnu -passes=aarch64-condopt %s -o - | FileCheck %s
2039 AMDGPU/power-sched-no-instr-sunit.mir llc -mtriple=amdgpu9.08 %s -run-pass=post-RA-sched -o - | FileCheck -check-prefix=GCN %s
2040 AMDGPU/si-pre-emit-peephole-unpack-dst-flags.mir llc -mtriple=amdgpu9.42-amd-amdhsa -run-pass=si-pre-emit-peephole -o - %s | FileCheck %s
2041 RISCV/sextw-removal-debug.mir llc %s -mtriple=riscv64 -passes=riscv-opt-w-instrs -o - | FileCheck %s
2042 RISCV/rvv/allone-masked-to-unmasked.mir llc %s -o - -mtriple=riscv64 -mattr=+v -passes=riscv-vector-peephole | FileCheck %s
2043 AArch64/entry-pstate-sm-debug-use.mir llc -mtriple=aarch64-unknown-linux-gnu -run-pass=finalize-isel %s -o - | FileCheck %s
2044 AMDGPU/optimize-exec-mask-pre-ra-no-fold-exec-copy.mir llc -mtriple=amdgpu9.00 -run-pass=si-optimize-exec-masking-pre-ra -o - %s | FileCheck %s
2045 AMDGPU/spill-sgpr-csr-live-ins.mir llc -mtriple=amdgpu7.00-amd-amdhsa -run-pass=si-lower-sgpr-spills -o - %s | FileCheck %s
2046 ARM/PR32721_ifcvt_triangle_unanalyzable.mir llc -mtriple=armv7-apple-ios -run-pass=if-converter %s -o - | FileCheck %s
2047 ARM/tail-dup-bundle.mir llc -o - %s -run-pass=block-placement -mtriple=thumbv7k-apple-ios8.0.0 -O3 | FileCheck %s
2048 AMDGPU/early-tailduplicator-nophis.mir llc -mtriple=amdgpu9.00-amd-amdhsa -passes=early-tailduplication -o - %s | FileCheck %s
2049 RISCV/pr153598.mir llc -mtriple=riscv32 -mattr=+zcmp -run-pass=riscv-move-merge %s -o - | FileCheck %s
2050 AMDGPU/opt-vgpr-live-range-verifier-error.mir llc -mtriple=amdgpu9.0a-amd-amdhsa -passes=si-opt-vgpr-liverange -o - %s | FileCheck %s
2051 X86/GlobalISel/prelegalizer-combiner-ptr-add.mir llc -mtriple x86_64 -run-pass=x86-prelegalizer-combiner %s -o - | FileCheck %s
2052 AMDGPU/readlane_exec0.mir llc -o - %s -mtriple=amdgpu8.03 -passes=si-late-branch-lowering | FileCheck -check-prefix=GCN %s
2053 AMDGPU/si-i1-copies.mir llc -mtriple=amdgpu6.00 -run-pass=si-i1-copies %s -o - | FileCheck -check-prefixes=GCN %s
2054 RISCV/rvv/vlopt-volatile-ld.mir llc %s -o - -mtriple=riscv64 -mattr=+v -run-pass=riscv-vl-optimizer | FileCheck %s
2055 AArch64/GlobalISel/postselectopt-constrain-new-regop.mir llc -mtriple aarch64 -passes=aarch64-post-select-optimize %s -o - | FileCheck %s
2056 X86/flags-copy-lowering-unreachable.mir llc -mtriple=x86_64-- -run-pass=x86-flags-copy-lowering -o - %s | FileCheck %s
2057 X86/avoid-sfb-offset.mir llc -o - %s -mtriple=x86_64-- -passes=x86-avoid-sfb | FileCheck %s
2058 X86/win64-eh-unwindv2-too-many-epilogs.mir llc -mtriple=x86_64-pc-windows-msvc -o - %s  -passes=x86-wineh-unwindv2 | FileCheck %s  -check-prefixes=ALLOWMORE,CHECK
2059 X86/xray-empty-firstmbb.mir llc -passes=xray-instrumentation -mtriple=x86_64-unknown-linux-gnu -o - %s | FileCheck %s
2060 AMDGPU/GlobalISel/localizer-wrong-insert-point.mir llc -mtriple=amdgpu10.31 -run-pass=localizer -o - %s | FileCheck %s
2061 AMDGPU/GlobalISel/divergence-temporal-divergent-reg.mir llc -mtriple=amdgpu10.10-mesa-amdpal -run-pass=amdgpu-global-isel-divergence-lowering %s -o - | FileCheck -check-prefix=GFX10 %s
2062 AMDGPU/hard-clauses-gfx13.mir llc -mtriple=amdgpu13.10 -passes=si-insert-hard-clauses %s -o - | FileCheck %s
2063 AMDGPU/wqm-terminators.mir llc -mtriple=amdgpu10.10 -passes=si-wqm -o -  %s | FileCheck %s
2064 AMDGPU/vopd-dot2-commute-imm-src1.mir llc -mtriple=amdgpu12.00 -run-pass=gcn-create-vopd %s -o - | FileCheck -check-prefix=GFX12 %s
2065 X86/compress-evex-vpmov-kill.mir llc %s -mtriple=x86_64-unknown -mattr=+avx512vl,+avx512dq  -run-pass=x86-compress-evex -o - | FileCheck %s
2066 X86/tailcall-pseudo.mir llc -mtriple=i386-apple-darwin -o - -passes=x86-expand-pseudo %s | FileCheck %s
2067 AArch64/GlobalISel/store-merging-debug.mir llc -mtriple=aarch64-apple-ios -global-isel -global-isel-abort=1 -run-pass=load-store-opt %s -o - | FileCheck %s
2068 AArch64/machine-zero-copy-remove.mir llc -mtriple=aarch64--linux-gnu -passes=aarch64-copyelim %s -o - | FileCheck %s
2069 AArch64/sme-abi-eh-liveins.mir llc -mtriple=aarch64 -mattr=+sve -mattr=+sme -run-pass=aarch64-machine-sme-abi %s -o - | FileCheck %s
2070 X86/twoaddr-mul2.mir llc -mtriple=x86_64-unknown -mcpu=haswell -run-pass=two-address-instruction %s -o - | FileCheck %s
2071 AMDGPU/combine-sreg64-inits.mir llc -mtriple=amdgpu6.00 -run-pass=amdgpu-pre-ra-optimizations %s -o - | FileCheck -check-prefix=GCN %s
2072 AMDGPU/bundle-breaks-phy-liveness.mir llc -mtriple=amdgpu12.00 -run-pass=si-post-ra-bundler %s -o - | FileCheck -check-prefix=GCN-BUNDLE %s
2073 AMDGPU/hazard-setreg-vgpr-msb-gfx1250.mir llc -mtriple=amdgpu12.50 -run-pass=amdgpu-lower-vgpr-encoding -o - %s | FileCheck %s
2074 AMDGPU/smem-no-clause-coalesced.mir llc -mtriple=amdgpu9.02 -o - %s -passes="si-form-memory-clauses" | FileCheck -check-prefix=XNACK %s
2075 AMDGPU/si-pre-allocate-wwm-regs-preserve-rci.mir llc -mtriple=amdgpu9.0a-amd-amdhsa  -passes=si-pre-allocate-wwm-regs -o - %s | FileCheck %s --check-prefix=MIR
2076 ARM/load_store_opt_clobber_cpsr.mir llc -mtriple=thumbv6m--eabi -run-pass=arm-ldst-opt %s -o - | FileCheck %s
2077 Mips/GlobalISel/mips-prelegalizer-combiner/truncStore_and_aExtLoad.mir llc -O0 -mtriple=mipsel-linux-gnu -run-pass=mips-prelegalizer-combiner %s -o - | FileCheck %s -check-prefixes=MIPS32
2078 RISCV/expand-atomic-pseudo.mir llc -mtriple=riscv32 -mattr=+a -passes=riscv-expand-pseudo-atomics  %s -o - | FileCheck %s
2079 RISCV/expand-pseudo.mir llc -mtriple=riscv32 -mattr=+d -passes=riscv-expand-pseudo-pre-emit %s -o -  | FileCheck %s --check-prefixes=RV32
2080 RISCV/postra-expand-pseudo.mir llc -mtriple=riscv32 -passes=riscv-expand-pseudo-post-ra %s -o -  | FileCheck %s
"""


def stage_commands():
    for number, relative, command in command_rows(CASES, 2):
        stage, = [arg.partition("=")[2] for arg in gisel.llc_tokens(command)
                  if arg.startswith(("-run-pass=", "-passes="))]
        yield number, relative, command, stage


for number, relative, command, stage in stage_commands():
    label = re.sub(r"\W", "_", stage)
    setattr(MIRStages, f"test_p{number}_{label}", stage_case(relative, command))


class Scope(unittest.TestCase):
    def test_one_case_per_pass(self):
        rows = list(stage_commands())
        for index in (0, 1, 3):
            self.assertEqual(len({row[index] for row in rows}), len(rows))

    def test_no_pipeline_injection_or_manager_switch(self):
        cmd = "llc -mtriple=amdgpu9.00 -run-pass=si-fold-operands %s -o -"
        for bad in (cmd.replace("amdgpu9.00", "x86_64"), cmd.replace("si-fold", "other"),
                    cmd.replace(" %s", ",machine-cse %s"), cmd.replace(" %s", " -passes=si-fold-operands %s"),
                    cmd.replace(" %s", " -load=plugin %s"), cmd.replace("-o -", "-o file"),
                    cmd.replace("-o -", "-o - 2>&1"), cmd.replace("-o -", "-o - -O2 -O3")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                live_checks.snapshot_flags(gisel.llc_tokens(bad), True)


@unittest.skipUnless(os.environ.get("GMIR_PR_TOOLS"), "provide the trusted pinned tool pair for LLVM replay")
class PinnedStages(unittest.TestCase):
    def test_upstream_filecheck_and_preserved_gaps(self):
        rev = HEADER["llvm"]
        report = dict(patchedTree=rev, _tools=json.loads(Path(os.environ["GMIR_PR_TOOLS"]).read_text()))
        with tempfile.TemporaryDirectory() as d:
            for number, relative, command, stage in stage_commands():
                with self.subTest(case=number, stage=stage):
                    name = "llvm/test/CodeGen/" + relative
                    path = Path(d)/Path(name).name
                    path.write_bytes(compilers.git("cat-file", "blob", rev + ":" + name))
                    src = path.read_text()
                    self.assertIn(command, gisel.runs(src, mir=True, filecheck=True))
                    item = dict(filename=name, status="added")
                    # Isolate this upstream RUN from unrelated siblings in the same file.
                    with patch.object(gisel, "runs", return_value=[command]):
                        old, = live_pr.analyze(item, src, None, {})
                        row, = live_pr.analyze(item, src, None, {}, report=report, path=path)
                    self.assertEqual(row.get("regression"), "PASSED", row.get("reason"))
                    self.assertEqual(row["functions"], old["functions"])
                    self.assertEqual(row.get("status"), old.get("status"))
                    self.assertNotIn("passCompatibility", row)
                    args = [a.replace("%s", str(path)) for a in shlex.split(command.partition("|")[0])[1:]]
                    out = subprocess.run([row["compiler"]["path"], *args], capture_output=True, timeout=30, cwd=d)
                    self.assertEqual(out.returncode, 0, out.stderr)
                    self.assertEqual(row["fileCheckInputSHA256"], hashlib.sha256(out.stdout).hexdigest())
                    self.assertEqual(row["fileCheckExit"], 0)
