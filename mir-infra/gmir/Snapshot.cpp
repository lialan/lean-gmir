//===- Snapshot.cpp - GlobalISel diagnostic pipelines --------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Driver.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"

namespace mir {
namespace {
struct Profile {
  StringLiteral Target;
  StringLiteral Manager;
  StringLiteral Stages;
};
} // namespace

// Diagnostic snapshots keep the exact pass manager and target. No profile
// here identifies a proof boundary or authorizes a simplified pipeline.
constexpr Profile SinglePasses[] = {
    {"AArch64", "passes",
     "aarch64-condopt aarch64-copyelim aarch64-expand-pseudo "
     "aarch64-mi-peephole-opt aarch64-post-select-optimize "
     "aarch64-postlegalizer-combiner aarch64-postlegalizer-lowering "
     "early-machinelicm greedy load-store-opt localizer localstackalloc "
     "machine-cp machine-cse machine-scheduler peephole-opt post-ra-pseudos "
     "postmisched postra-machine-sink regallocfast"},
    {"AArch64", "run-pass",
     "aarch64-condopt aarch64-copyelim aarch64-expand-pseudo "
     "aarch64-machine-sme-abi aarch64-mi-peephole-opt "
     "aarch64-post-select-optimize aarch64-postlegalizer-combiner "
     "aarch64-postlegalizer-lowering aarch64-prelegalizer-combiner "
     "block-placement early-machinelicm early-tailduplication finalize-isel "
     "greedy load-store-opt localizer localstackalloc machine-combiner "
     "machine-cp machine-cse machine-outliner machine-scheduler peephole-opt "
     "post-ra-pseudos postra-machine-sink prolog-epilog register-coalescer "
     "two-address-instruction"},
    {"AMDGPU", "passes",
     "amdgpu-pre-ra-optimizations amdgpu-prelegalizer-combiner "
     "amdgpu-regbank-combiner early-machinelicm early-tailduplication "
     "finalize-isel gcn-dpp-combine machine-cp machine-cse machine-scheduler "
     "post-RA-hazard-rec post-RA-sched post-ra-pseudos postmisched "
     "postra-machine-sink prolog-epilog regallocfast si-fix-sgpr-copies "
     "si-fold-operands si-form-memory-clauses si-i1-copies "
     "si-insert-hard-clauses si-insert-waitcnts si-late-branch-lowering "
     "si-load-store-opt si-opt-vgpr-liverange si-optimize-exec-masking "
     "si-optimize-exec-masking-pre-ra si-peephole-sdwa si-post-ra-bundler "
     "si-pre-allocate-wwm-regs si-pre-emit-peephole si-shrink-instructions "
     "si-wqm"},
    {"AMDGPU", "run-pass",
     "amdgpu-global-isel-divergence-lowering amdgpu-lower-vgpr-encoding "
     "amdgpu-postlegalizer-combiner amdgpu-pre-ra-optimizations "
     "amdgpu-prelegalizer-combiner amdgpu-regbank-combiner block-placement "
     "early-machinelicm early-tailduplication finalize-isel gcn-create-vopd "
     "gcn-dpp-combine greedy localizer localstackalloc machine-cp machine-cse "
     "machine-scheduler machine-sink peephole-opt post-RA-hazard-rec "
     "post-RA-sched post-ra-pseudos postmisched postra-machine-sink "
     "prolog-epilog regallocfast register-coalescer si-fix-sgpr-copies "
     "si-fold-operands si-form-memory-clauses si-i1-copies "
     "si-insert-hard-clauses si-insert-waitcnts si-late-branch-lowering "
     "si-load-store-opt si-lower-sgpr-spills si-opt-vgpr-liverange "
     "si-optimize-exec-masking si-optimize-exec-masking-pre-ra "
     "si-peephole-sdwa si-post-ra-bundler si-pre-allocate-wwm-regs "
     "si-pre-emit-peephole si-shrink-instructions si-wqm "
     "two-address-instruction"},
    {"ARM", "passes",
     "arm-ldst-opt machine-cp machine-sink postmisched regallocfast"},
    {"ARM", "run-pass",
     "arm-ldst-opt block-placement if-converter machine-cp machine-outliner "
     "machine-sink peephole-opt postmisched prolog-epilog regallocfast"},
    {"Mips", "run-pass",
     "block-placement greedy machine-cp mips-prelegalizer-combiner"},
    {"RISCV", "passes",
     "finalize-isel machine-sink post-ra-pseudos riscv-expand-pseudo-atomics "
     "riscv-expand-pseudo-post-ra riscv-expand-pseudo-pre-emit "
     "riscv-opt-w-instrs riscv-vector-peephole riscv-vl-optimizer"},
    {"RISCV", "run-pass",
     "early-machinelicm finalize-isel machine-combiner machine-cp "
     "machine-outliner machine-scheduler machine-sink peephole-opt "
     "post-ra-pseudos prolog-epilog register-coalescer "
     "riscv-expand-pseudo-atomics riscv-expand-pseudo-post-ra "
     "riscv-expand-pseudo-pre-emit riscv-make-compressible riscv-move-merge "
     "riscv-opt-w-instrs riscv-vector-peephole riscv-vl-optimizer"},
    {"X86", "passes",
     "break-false-deps machine-combiner machine-cse post-RA-sched "
     "post-ra-pseudos postra-machine-sink regallocfast x86-avoid-sfb "
     "x86-compress-evex x86-expand-pseudo x86-fast-pre-tile-config "
     "x86-flags-copy-lowering x86-wineh-unwindv2 xray-instrumentation"},
    {"X86", "run-pass",
     "block-placement break-false-deps early-machinelicm early-tailduplication "
     "finalize-isel greedy machine-combiner machine-cp machine-outliner "
     "machine-scheduler machine-sink peephole-opt post-RA-sched "
     "post-ra-pseudos postra-machine-sink prolog-epilog regallocfast "
     "register-coalescer two-address-instruction x86-avoid-sfb "
     "x86-compress-evex x86-expand-pseudo x86-fast-pre-tile-config "
     "x86-fixup-inst-tuning x86-flags-copy-lowering x86-prelegalizer-combiner "
     "x86-wineh-unwindv2 xray-instrumentation"},
};

// Each row lists a complete pipeline followed by its sorted extra switches.
constexpr Profile Pipelines[] = {
    {"AArch64", "passes", R"(
aarch64-ccmp aarch64-stress-ccmp
early-ifcvt stress-early-ifcvt
machine-cse
machine-sink<enable-sink-fold>
machinelicm
prolog-epilog
register-coalescer verify-coalescing
require<profile-summary>,function(machine-function(block-placement)) O3
require<profile-summary>,function(machine-function(branch-folder<enable-tail-merge>))
require<profile-summary>,function(machine-function(instruction-select))
shrink-wrap
two-address-instruction verify-each
)"},
    {"AArch64", "run-pass", R"(
aarch64-O0-prelegalizer-combiner O0 global-isel=1
aarch64-ccmp
aarch64-ccmp aarch64-stress-ccmp
aarch64-expand-pseudo emit-call-site-info verify-machineinstrs
aarch64-falkor-hwpf-fix-late
aarch64-jump-tables
aarch64-ldst-opt
aarch64-ldst-opt O2
aarch64-ldst-opt aarch64-load-store-renaming=true
aarch64-ldst-opt aarch64-sve-vector-bits-max=128 aarch64-sve-vector-bits-min=128
aarch64-ldst-opt debugify-and-strip-all-safe verify-machineinstrs
aarch64-ldst-opt lsr-preferred-addressing-mode=preindexed
aarch64-post-coalescer
aarch64-post-coalescer force-streaming
aarch64-postlegalizer-combiner global-isel
aarch64-postlegalizer-combiner verify-machineinstrs
aarch64-prelegalizer-combiner code-model=small
aarch64-prelegalizer-combiner debugify-and-strip-all-safe global-isel verify-machineinstrs
aarch64-prelegalizer-combiner debugify-and-strip-all-safe verify-machineinstrs
aarch64-prelegalizer-combiner denormal-fp-math=ieee
aarch64-ptrue-coalesce aarch64-enable-ptrue-coalescing
aarch64-srlt-define-superregs enable-subreg-liveness
branch-folder
cfi-fixup
early-ifcvt
early-ifcvt early-ifcvt-max-region-instrs=3 enable-early-ifcvt-data-dependent verify-machine-dom-info
early-ifcvt enable-early-ifcvt-data-dependent verify-machine-dom-info
early-ifcvt stress-early-ifcvt
greedy aarch64-stack-hazard-size=0
greedy stress-regalloc=4 verify-regalloc
greedy verify-regalloc
greedy,machinelicm
greedy,virt-reg-rewriter
greedy,virt-reg-rewriter aarch64-enable-subreg-liveness-tracking
greedy,virt-reg-rewriter debugify-and-strip-all-safe=0
init-undef aarch64-enable-subreg-liveness-tracking=false
instruction-select debugify-and-strip-all-safe verify-machineinstrs
legalizer O0 code-model=large
legalizer O0 debugify-and-strip-all-safe global-isel-abort=1
legalizer O0 debugify-and-strip-all-safe verify-machineinstrs
legalizer aarch64-neon-syntax=apple
legalizer debugify-and-strip-all-safe verify-machineinstrs
live-debug-values
machine-combiner aarch64-search-limit=2
machine-combiner acc-max-width=2
machine-combiner machine-combiner-verify-pattern-order=true
machine-cp enable-spill-copy-elim
machine-cp mcp-use-is-copy-instr
machine-cp,aarch64-redundantcondbranch mcp-use-is-copy-instr
machine-outliner enable-machine-outliner
machine-outliner machine-outliner-reruns=1
machine-outliner outliner-benefit-threshold=10
machine-outliner outliner-leaf-descendants=false
machine-outliner verify-machineinstrs
machine-scheduler enable-subreg-liveness force-streaming
machine-sink
machine-sink aarch64-enable-sink-fold=true
machine-sink aarch64-enable-sink-fold=true verify-machineinstrs
machinelicm
mir-debugify debugify-and-strip-all-safe=0 verify-machineinstrs
mir-strip-debug,early-tailduplication mir-strip-debugify-only=0
mir-strip-debug,prolog-epilog,machine-outliner mir-strip-debugify-only=0 verify-machineinstrs
patchable-function
pipeliner
pipeliner pipeliner-mve-cg
post-ra-pseudos verify-machineinstrs
postmisched
postra-machine-sink opt-bisect-limit=0
prolog-epilog aarch64-split-sve-objects aarch64-stack-hazard-in-non-streaming aarch64-streaming-hazard-size=1024
prolog-epilog aarch64-stack-hazard-size=1024
prolog-epilog frame-pointer=none
prolog-epilog,aarch64-expand-pseudo
reg-bank-select O0 debugify-and-strip-all-safe verify-machineinstrs
reg-bank-select,instruction-select
regallocfast
regallocfast regalloc-fast-tied
regallocfast,prolog-epilog
register-coalescer terminal-rule=1
register-coalescer verify-coalescing
shrink-wrap
tailduplication tail-dup-size=4
virtregmap
)"},
    {"AMDGPU", "passes", R"(
amdgpu-global-isel-divergence-lowering verify-each
amdgpu-insert-delay-alu
amdgpu-postlegalizer-combiner verify-each
amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter
amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter,post-RA-hazard-rec amdgpu-anti-hints-rules=mfma-war
amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter,post-RA-hazard-rec,si-insert-waitcnts amdgpu-anti-hints-for-addr=true amdgpu-anti-hints-rules=mem-addr-war amdgpu-expert-scheduling-mode=true
amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter,post-RA-hazard-rec,si-insert-waitcnts amdgpu-anti-hints-for-va-vdst=true amdgpu-anti-hints-rules=va-vdst-war amdgpu-expert-scheduling-mode=true
amdgpu-pre-ra-optimizations,two-address-instruction,greedy,virt-reg-rewriter,post-RA-hazard-rec amdgpu-anti-hints-rules=swmmac-war-index
amdgpu-pre-ra-optimizations,two-address-instruction,greedy,virt-reg-rewriter,post-RA-hazard-rec,si-insert-waitcnts amdgpu-anti-hints-for-addr=true amdgpu-anti-hints-for-va-vdst=true amdgpu-expert-scheduling-mode=true
amdgpu-prepare-agpr-alloc
branch-relaxation amdgpu-s-branch-bits=5
detect-dead-lanes
early-machinelicm
finalizebundle-test
function(machine-function(machine-sink))
greedy,amdgpu-mark-last-scratch-load
greedy,virt-reg-rewriter,post-RA-hazard-rec
greedy<sgpr>
greedy<sgpr>,virt-reg-rewriter
greedy<sgpr>,virt-reg-rewriter<no-clear-vregs> enable-new-pm stress-regalloc=4 verify-regalloc
greedy<vgpr> stress-regalloc=4 verify-regalloc
greedy<wwm> stress-regalloc=2
greedy<wwm> stress-regalloc=3 verify-regalloc
greedy<wwm> verify-regalloc
machine-scheduler amdgpu-use-amdgpu-trackers misched-prera-direction=topdown verify-misched
machine-scheduler verify-misched
peephole-opt
post-RA-hazard-rec
post-RA-hazard-rec amdgpu-xnack=false
postmisched,gcn-create-vopd
process-implicit-defs
regallocfast,si-lower-sgpr-spills
register-coalescer verify-coalescing
register-coalescer,rename-independent-subregs
rename-independent-subregs,amdgpu-rewrite-partial-reg-uses
require<live-intervals>,phi-node-elimination
require<live-intervals>,phi-node-elimination verify-each
require<live-intervals>,phi-node-elimination,two-address-instruction verify-each
require<live-intervals>,si-lower-control-flow
require<live-intervals>,two-address-instruction verify-each
require<profile-summary>,function(machine-function(block-placement<tail-merge>))
si-fix-vgpr-copies,si-optimize-exec-masking
si-fold-operands
si-fold-operands,si-shrink-instructions
si-form-memory-clauses amdgpu-xnack=true
si-insert-hard-clauses
si-insert-waitcnts
si-lower-sgpr-spills amdgpu-spill-sgpr-to-vgpr=true
si-mode-register
si-pre-emit-peephole
si-shrink-instructions
two-address-instruction verify-each
)"},
    {"AMDGPU", "run-pass", R"(
amdgpu-insert-delay-alu
amdgpu-postlegalizer-combiner denormal-fp-math=preserve-sign
amdgpu-prelegalizer-combiner denormal-fp-math=preserve-sign
amdgpu-reg-bank-legalize
amdgpu-reg-bank-select
amdgpu-reg-bank-select,amdgpu-reg-bank-legalize amdgpu-global-isel-new-legality
amdgpu-reg-bank-select,amdgpu-reg-bank-legalize amdgpu-mfma-vgpr-form=0
amdgpu-reg-bank-select,amdgpu-reg-bank-legalize regbankselect-fast
amdgpu-reg-bank-select,amdgpu-reg-bank-legalize regbankselect-greedy
amdgpu-wait-sgpr-hazards
block-placement tail-dup-placement-threshold=2
branch-folder
branch-relaxation amdgpu-s-branch-bits=5
dead-mi-elimination
detect-dead-lanes
early-machinelicm,si-wqm
gcn-create-vopd,amdgpu-insert-delay-alu
greedy amdgpu-vgpr-index-mode stress-regalloc=16
greedy stress-regalloc=2
greedy verify-regalloc
greedy,amdgpu-nsa-reassign,virt-reg-rewriter,si-shrink-instructions
greedy,amdgpu-rewrite-agpr-copy-mfma
greedy,virt-reg-rewriter
greedy,virt-reg-rewriter stress-regalloc=3
greedy,virt-reg-rewriter verify-regalloc
greedy,virt-reg-rewriter,post-RA-sched
greedy,virt-reg-rewriter,stack-slot-coloring stress-regalloc=1
instruction-select amdgpu-vgpr-index-mode
instruction-select denormal-fp-math-f32=ieee
instruction-select,machineverifier
liveintervals
liveintervals,phi-node-elimination
liveintervals,si-lower-control-flow
liveintervals,si-lower-control-flow,si-lower-control-flow
liveintervals,two-address-instruction
liveintervals,two-address-instruction,register-coalescer
liveintervals,two-address-instruction,register-coalescer verify-coalescing
liveintervals,virtregmap,si-lower-wwm-copies
machine-loops,liveintervals,phi-node-elimination no-phi-elim-live-out-early-exit
machine-scheduler amdgpu-barrier-signal-wait-latency=0 amdgpu-sched-strategy=coexec verify-misched
machine-scheduler amdgpu-block-carried-latency=fence amdgpu-sched-strategy=coexec
machine-scheduler amdgpu-block-carried-latency=fence amdgpu-sched-strategy=coexec verify-misched
machine-scheduler amdgpu-disable-unclustered-high-rp-reschedule
machine-scheduler amdgpu-rewrite-mfma-form-sched-stage=true
machine-scheduler amdgpu-sched-strategy=coexec amdgpu-stress-agpr=8
machine-scheduler amdgpu-sched-strategy=max-ilp verify-misched
machine-scheduler amdgpu-stress-vgpr=3
machine-scheduler misched-cluster=false misched-prera-direction=topdown schedmodel=1
machine-scheduler misched-cluster=false verify-misched
machine-scheduler verify-misched
machine-sink sink-insts-to-avoid-spills=1
machineverifier
mir-debugify,si-optimize-exec-masking,mir-strip-debug verify-machineinstrs
peephole-opt debugify-and-strip-all-safe verify-machineinstrs
peephole-opt,si-fold-operands
pipeliner pipeliner-force-ii=8
post-RA-hazard-rec amdgpu-xnack=true
post-RA-hazard-rec,amdgpu-lower-vgpr-encoding
post-RA-hazard-rec,amdgpu-wait-sgpr-hazards
post-RA-sched amdgpu-xnack=false
post-ra-pseudos,si-shrink-instructions
postmisched amdgpu-sched-strategy=coexec
postmisched misched-cluster=false verify-misched
postmisched misched-postra-direction=bottomup verify-misched
postmisched,gcn-create-vopd
postmisched,gcn-create-vopd,amdgpu-lower-vgpr-encoding
postmisched,post-RA-hazard-rec
postmisched,post-RA-hazard-rec misched-postra-direction=topdown verify-misched
postmisched,post-RA-hazard-rec verify-misched
process-implicit-defs asm-verbose=0
prolog-epilog amdgpu-spill-sgpr-to-vgpr=0
prolog-epilog amdgpu-spill-vgpr-to-agpr=0
prolog-epilog,machine-cp
prolog-epilog,post-ra-pseudos
regallocfast,prolog-epilog
regallocfast,si-lower-sgpr-spills
register-coalescer verify-coalescing
register-coalescer verify-machineinstrs
register-coalescer,rename-independent-subregs
si-fix-sgpr-copies verify-machine-dom-info
si-fix-sgpr-copies verify-machineinstrs
si-fix-sgpr-copies,liveintervals,phi-node-elimination
si-fix-sgpr-copies,si-fold-operands,dead-mi-elimination
si-fix-sgpr-copies,si-i1-copies
si-fold-operands,dead-mi-elimination
si-fold-operands,si-shrink-instructions
si-form-memory-clauses amdgpu-xnack=true
si-form-memory-clauses,greedy,virt-reg-rewriter
si-insert-hard-clauses debugify-and-strip-all-safe verify-machineinstrs
si-insert-waitcnts O2
si-insert-waitcnts amdgpu-expert-scheduling-mode
si-insert-waitcnts debugify-and-strip-all-safe verify-machineinstrs
si-insert-waitcnts verify-machineinstrs
si-insert-waitcnts,post-RA-hazard-rec
si-load-store-opt verify-machineinstrs
si-lower-control-flow
si-lower-control-flow amdgpu-remove-redundant-endcf
si-lower-sgpr-spills amdgpu-spill-sgpr-to-vgpr=true
si-lower-sgpr-spills,greedy,si-lower-wwm-copies,virt-reg-rewriter,prolog-epilog
si-memory-legalizer
si-mode-register
si-opt-vgpr-liverange,phi-node-elimination
si-post-ra-16bit-mov-folding
si-pre-allocate-wwm-regs amdgpu-prealloc-sgpr-spill-vgprs
si-shrink-instructions debugify-and-strip-all-safe verify-machineinstrs
)"},
    {"ARM", "passes", R"(
arm-prera-ldst-opt
post-RA-sched
)"},
    {"ARM", "run-pass", R"(
arm-cp-islands
arm-cp-islands verify-machine-dom-info
arm-prera-ldst-opt
arm-pseudo
arm-pseudo float-abi=hard
block-placement force-loop-cold-block
branch-folder
live-debug-values
liveintervals,two-address-instruction
reg-bank-select debugify-and-strip-all-safe=0
register-coalescer
register-coalescer verify-coalescing
)"},
    {"Mips", "run-pass", R"(
mips-delay-slot-filler
mips-micromips-reduce-size
register-coalescer verify-coalescing
)"},
    {"RISCV", "passes", R"(
init-undef,verify enable-subreg-liveness
)"},
    {"RISCV", "run-pass", R"(
branch-relaxation
finalize-isel riscv-v-vector-bits-min=128
greedy,virt-reg-rewriter,stack-slot-coloring
init-undef
init-undef enable-subreg-liveness
legalizer code-model=small
liveintervals,riscv-insert-vsetvli
liveintervals,two-address-instruction,register-coalescer verify-coalescing
machine-cp mcp-use-is-copy-instr
mir-strip-debug,machine-outliner mir-strip-debugify-only=0 verify-machineinstrs
phi-node-elimination,register-coalescer,riscv-insert-vsetvli
post-ra-pseudos,riscv-move-merge
riscv-copyelim
riscv-expand-pseudo-pre-ra
riscv-fold-mem-offset
riscv-insert-vsetvli
riscv-load-store-opt
riscv-merge-base-offset
riscv-prelegalizer-combiner denormal-fp-math=ieee
riscv-vmv0-elimination
)"},
    {"X86", "passes", R"(
dead-mi-elimination
fentry-insert
fixup-statepoint-caller-saved fixup-allow-gcptr-in-csr=false
implicit-null-checks
machine-sink
opt-phis
process-implicit-defs
process-implicit-defs,unreachable-mbb-elimination
register-coalescer O0
register-coalescer enable-subreg-liveness verify-coalescing
require<live-intervals>,phi-node-elimination verify-each
require<live-intervals>,phi-node-elimination,two-address-instruction verify-each
require<live-intervals>,two-address-instruction
require<profile-summary>,function(machine-function(block-placement)) O3
require<profile-summary>,function(machine-function(branch-folder<enable-tail-merge>))
require<profile-summary>,function(machine-function(x86-fixup-leas))
require<slot-indexes>,early-machinelicm
reset-machine-function emit-call-site-info
stack-coloring
x86-cf-opt
x86-domain-reassignment
x86-insert-x87-wait
x86-prelegalizer-combiner-pass
)"},
    {"X86", "run-pass", R"(
X86-postlegalizer-combiner
block-placement emit-call-site-info tail-dup-placement-threshold=4
block-placement profile-likely-prob=80
branch-folder
branch-folder O3
early-machinelicm hoist-const-stores
early-tailduplication tail-dup-pred-size=3 tail-dup-succ-size=3
fixup-statepoint-caller-saved
fixup-statepoint-caller-saved fixup-allow-gcptr-in-csr=false
greedy O3
greedy stress-regalloc=2 verify-regalloc
implicit-null-checks
liveintervals,phi-node-elimination
liveintervals,phi-node-elimination verify-machineinstrs
liveintervals,two-address-instruction
machine-cse
machine-scheduler verify-misched
machine-sink machine-sink-load-instrs-threshold=2
machinelicm
opt-phis
postmisched enable-post-misched
process-implicit-defs
reg-bank-select,instruction-select
register-coalescer O0 verify-coalescing
register-coalescer enable-subreg-liveness verify-coalescing
register-coalescer verify-coalescing
scavenger-test
shrink-wrap
stack-coloring
stack-coloring no-stack-coloring=false
tailduplication tail-dup-pred-size=1 tail-dup-succ-size=1
x86-cf-opt
x86-domain-reassignment
x86-fast-pre-tile-config,regallocfast,x86-fast-tile-config
x86-fixup-leas
x86-flags-copy-lowering x86-enable-apx-for-relocation=true
x86-fp-stackifier O2
x86-optimize-leas
x86-return-thunks
)"},
};

constexpr std::pair<StringLiteral, StringLiteral> IRSwitches[] = {
    {"AArch64",
     "aarch64-elf-ldtls-generation=1 aarch64-enable-atomic-cfg-tidy=0 "
     "aarch64-enable-collect-loh=0 aarch64-enable-collect-loh=false "
     "aarch64-enable-gisel-sve aarch64-enable-gisel-sve=1 "
     "aarch64-enable-gisel-sve=true aarch64-enable-sink-fold=true "
     "aarch64-min-jump-table-entries=1 aarch64-min-jump-table-entries=4 "
     "aarch64-neon-syntax=apple arm64ec-generate-thunks=false "
     "asm-verbose=false code-model=tiny disable-expand-reductions "
     "enable-machine-outliner fast-isel=0 force-legal-indexing "
     "relocation-model=pic relocation-model=static tailcallopt "
     "trap-unreachable=false use-constant-int-for-fixed-length-splat=false "
     "use-constant-int-for-scalable-splat"},
    {"AMDGPU", "amdgpu-codegenprepare-disable-idiv-expansion "
               "amdgpu-codegenprepare-mul24=0 amdgpu-enable-delay-alu=0 "
               "amdgpu-enable-lower-module-lds=0 amdgpu-enable-vopd=0 "
               "amdgpu-ir-lower-kernel-arguments=0 amdgpu-memcpy-loop-unroll=2 "
               "amdgpu-xnack=false fast-isel=0 mem-intrinsic-expand-size=3 "
               "mem-intrinsic-expand-size=35 regbankselect-fast "
               "regbankselect-greedy show-mc-encoding stress-regalloc=10"},
    {"ARM", "enable-arm-gisel-bigendian float-abi=hard"},
    {"Mips", "relocation-model=pic"},
    {"RISCV", "fast-isel=0 target-abi=ilp32 target-abi=ilp32f target-abi=lp64"},
    {"X86", "enable-new-pm fast-isel=0 relocation-model=pic trap-unreachable"},
};

static bool listed(StringRef Words, StringRef Value) {
  return !Value.empty() && llvm::is_contained(llvm::split(Words, ' '), Value);
}

static Strings switches(const O &Options, StringRef Common,
                        StringRef Manager = {}) {
  Strings Result;
  for (const auto &Entry : Options) {
    StringRef Key = Entry.first;
    if (Key == Manager || listed(Common, Key))
      continue;
    auto Value = Entry.second.getAsString();
    Result.push_back(Value ? (Key + "=" + *Value).str() : Key.str());
  }
  llvm::sort(Result);
  return Result;
}

static bool matchesPipeline(StringRef Target, StringRef Manager,
                            StringRef Stage, const O &Options) {
  auto Extra = switches(Options, "mtriple mattr mcpu simplify-mir x", Manager);
  for (const auto &Profile : Pipelines) {
    if (Profile.Target != Target || Profile.Manager != Manager)
      continue;
    for (StringRef Row : llvm::split(Profile.Stages, '\n')) {
      auto [Pass, Controls] = Row.split(' ');
      if (!Pass.empty() && Pass == Stage &&
          llvm::equal(llvm::split(Controls, ' '), Extra))
        return true;
    }
  }
  return false;
}

static StringRef checkMIR(StringRef Target, const O &Options, bool Merged,
                          bool Output) {
  auto Only = [&](StringRef Allowed) {
    return llvm::all_of(Options, [&](const auto &Entry) {
      return listed(Allowed, Entry.first);
    });
  };
  if (Options.getString("passes") == "print<gisel-value-tracking>") {
    if (!listed("AArch64 AMDGPU", Target) || !Merged ||
        (Output ? Options.get("filetype") != nullptr
                : Options.getString("filetype") != "null") ||
        !Only("mtriple mattr passes filetype"))
      return "unsupported analysis printer";
    return {};
  }
  StringRef Manager = Options.get("passes") ? "passes" : "run-pass";
  StringRef Stage = Options.getString(Manager).value_or("");
  if (Options.get("x") && Options.getString("x") != "mir")
    return "expected MIR language";
  if (matchesPipeline(Target, Manager, Stage, Options))
    return Output && !Merged ? "" : "expected stdout snapshot";

  std::string Allowed = "mtriple mattr O0 mcpu relocation-model simplify-mir ";
  Allowed += Manager;
  if (Manager == "run-pass" &&
      listed("legalizer reg-bank-select regbankselect instruction-select",
             Stage)) {
    Allowed += " global-isel global-isel-abort verify-machineinstrs "
               "pass-remarks-missed";
    if (Stage == "legalizer") {
      Allowed += " enable-cse-in-legalizer";
      if (Target == "AMDGPU")
        Allowed += " amdhsa-code-object-version allow-ginsert-as-artifact";
      if (Target == "ARM")
        Allowed += " float-abi";
    } else if (Stage == "instruction-select") {
      Allowed += " code-model";
      if (Target == "AMDGPU")
        Allowed += " disable-gisel-legality-check";
    } else {
      Allowed += " regbankselect-fast regbankselect-greedy";
      if (Target == "RISCV")
        Allowed += " disable-gisel-legality-check";
    }
    if (Target == "AMDGPU" && listed("instruction-select legalizer", Stage))
      Allowed += " amdgpu-global-isel-new-legality";
  } else if (Target == "AMDGPU" &&
             Stage == "amdgpu-reg-bank-select,amdgpu-reg-bank-legalize") {
    if (Manager == "passes")
      Allowed += " verify-each";
  } else {
    if (llvm::none_of(SinglePasses, [&](const Profile &Entry) {
          return Entry.Target == Target && Entry.Manager == Manager &&
                 listed(Entry.Stages, Stage);
        }))
      return "unsupported snapshot pass";
    if (listed("aarch64-prelegalizer-combiner aarch64-postlegalizer-lowering "
               "load-store-opt",
               Stage))
      Allowed += " global-isel global-isel-abort";
    if (Stage == "block-placement")
      Allowed += " O3";
    if (Stage == "machine-cp")
      Allowed += " O1";
  }
  if (Merged != (Options.get("pass-remarks-missed") != nullptr))
    return "unexpected diagnostic stream";
  if (Merged && !Output) {
    if (Options.getString("filetype") != "null")
      return "expected null remark output";
    Allowed += " filetype";
  } else if (!Output) {
    return "expected stdout snapshot";
  }
  return Only(Allowed) ? "" : "unsupported MIR snapshot";
}

static StringRef checkIR(StringRef Target, const O &Options, bool Merged,
                         bool Stdin, bool Output) {
  bool Before = Options.get("stop-before");
  bool After = Options.get("stop-after");
  if ((Before && After) || !Options.get("global-isel"))
    return "unsupported IR capture";
  StringRef Stage =
      Options.getString(Before ? "stop-before" : "stop-after").value_or("");
  if ((!Before && !After) || (Before && Stage == "legalizer") ||
      (After &&
       (listed("ir-translator legalizer localizer", Stage) ||
        (Target == "AArch64" &&
         listed("aarch64-prelegalizer-combiner aarch64-postlegalizer-combiner",
                Stage)) ||
        (Target == "AMDGPU" && Stage == "amdgpu-reg-bank-legalize") ||
        (Target == "RISCV" && Stage == "riscv-prelegalizer-combiner")))) {
    if (Merged || (!Stdin && !Output))
      return "expected GlobalISel stdout";
    auto Extra = switches(
        Options, "mtriple mattr stop-before stop-after O0 O1 O2 O3 mcpu "
                 "global-isel global-isel-abort verify-machineinstrs");
    for (const auto &Entry : IRSwitches)
      if (Entry.first == Target && llvm::all_of(Extra, [&](StringRef Flag) {
            return listed(Entry.second, Flag);
          }))
        return {};
    return "unsupported IR switch";
  }
  if (Stage != "instruction-select" &&
      !(After &&
        (listed("reg-bank-select regbankselect finalize-isel", Stage) ||
         (Target == "AArch64" && Stage == "aarch64-expand-pseudo") ||
         (Target == "AMDGPU" && Stage == "si-memory-legalizer"))))
    return "unsupported snapshot cut";
  for (const auto &Entry : Options) {
    StringRef Key = Entry.first;
    if (Key == "amdgpu-atomic-optimizer-strategy" && Target == "AMDGPU")
      continue;
    if (!listed("mtriple mattr stop-before stop-after O0 global-isel "
                "global-isel-abort",
                Key))
      return "unsupported IR capture";
  }
  return {};
}

StringRef checkSnapshot(StringRef Target, const O &Options, bool MIR,
                        bool Merged, bool Stdin, bool Output) {
  if (llvm::count_if(Options, [](const auto &Entry) {
        return listed("O0 O1 O2 O3", Entry.first);
      }) > 1)
    return "multiple optimization levels";
  if (!MIR)
    return checkIR(Target, Options, Merged, Stdin, Output);
  if (Stdin)
    return "expected MIR file";
  return checkMIR(Target, Options, Merged, Output);
}
} // namespace mir
