//===- RunOptions.cpp - Restricted llc arguments for GlobalISel tests -----===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Driver.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Regex.h"
#include "llvm/TargetParser/Triple.h"
#include <algorithm>
#include <set>

namespace mir {
namespace {
// These complete pipelines describe FileCheck endpoints only. Never pass the
// extracted stage to llc in place of the original pipeline.
struct Pipeline {
  StringLiteral Spelling;
  StringLiteral Targets;
  StringLiteral Stage;
};
} // namespace

constexpr Pipeline CheckPipelines[] = {
    {"require<profile-summary>,function(machine-function(branch-folder<enable-"
     "tail-merge>))",
     "arm x86", "branch-folder"},
    {"greedy<wwm>", "amd", "greedy"},
    {"greedy<sgpr>", "amd", "greedy"},
    {"greedy<vgpr>", "amd", "greedy"},
    {"greedy<sgpr>,virt-reg-rewriter", "amd", "greedy,virt-reg-rewriter"},
    {"greedy<sgpr>,virt-reg-rewriter<no-clear-vregs>", "amd",
     "greedy,virt-reg-rewriter"},
    {"require<slot-indexes>,early-machinelicm", "x86", "early-machinelicm"},
    {"require<slot-indexes>,si-pre-emit-peephole,require<slot-indexes>", "amd",
     "si-pre-emit-peephole"},
    {"machine-function(verify)", "amd", "verify"},
    {"machine-sink<enable-sink-fold>", "arm", "machine-sink"},
    {"require<profile-summary>,function(machine-function(instruction-select))",
     "arm", "instruction-select"},
    {"require<profile-summary>,function(machine-function(block-placement))",
     "arm x86", "block-placement"},
    {"require<profile-summary>,function(machine-function(block-placement<tail-"
     "merge>))",
     "amd", "block-placement"},
    {"require<profile-summary>,function(machine-function(x86-fixup-bw-insts))",
     "x86", "x86-fixup-bw-insts"},
    {"require<profile-summary>,function(machine-function(x86-fixup-leas))",
     "x86", "x86-fixup-leas"},
    {"require<libcall-lowering-info>,function(machine-function(aarch64-"
     "prelegalizer-combiner))",
     "arm", "aarch64-prelegalizer-combiner"},
    {"require<libcall-lowering-info>,function(machine-function(aarch64-O0-"
     "prelegalizer-combiner))",
     "arm", "aarch64-O0-prelegalizer-combiner"},
    {"require<live-intervals>,two-address-instruction", "amd x86",
     "two-address-instruction"},
    {"require<live-intervals>,phi-node-elimination", "amd x86",
     "phi-node-elimination"},
    {"require<live-intervals>,phi-node-elimination,two-address-instruction",
     "amd x86", "phi-node-elimination,two-address-instruction"},
    {"require<live-intervals>,require<virtregmap>,si-lower-wwm-copies", "amd",
     "si-lower-wwm-copies"},
    {"require<live-intervals>,si-lower-control-flow", "amd",
     "si-lower-control-flow"},
    {"function(machine-function(machine-sink))", "amd", "machine-sink"},
    {"mir-debugify,function(machine-function(machine-sink)),mir-strip-debug",
     "x86", "machine-sink"},
};
constexpr std::pair<StringLiteral, StringLiteral> LegacySequences[] = {
    {"liveintervals,two-address-instruction", "amd"},
    {"greedy,amdgpu-mark-last-scratch-load", "amd"},
    {"greedy,virt-reg-rewriter", "arm arm32"},
    {"liveintervals,si-lower-control-flow", "amd"},
    {"machine-outliner,aarch64-ptrauth", "arm"},
    {"process-implicit-defs,unreachable-mbb-elimination", "x86"},
    {"prolog-epilog,machine-outliner", "arm arm32"},
    {"stack-protector,prolog-epilog", "arm32"},
    {"register-coalescer,regallocbasic,virt-reg-rewriter", "x86"},
};
constexpr StringLiteral BooleanControls[] = {
    "aarch64-elf-ldtls-generation",
    "aarch64-enable-atomic-cfg-tidy",
    "aarch64-enable-ccmp",
    "aarch64-enable-collect-loh",
    "aarch64-enable-gisel-sve",
    "aarch64-enable-sink-fold",
    "aarch64-postlegalizer-consecutive-memops",
    "aarch64-redzone",
    "aarch64-stress-ccmp",
    "aarch64-use-featcpa-codegen",
    "amdgpu-bypass-slow-div",
    "amdgpu-codegenprepare-disable-fdiv-expansion",
    "amdgpu-codegenprepare-disable-idiv-expansion",
    "amdgpu-codegenprepare-fdiv-expansion",
    "amdgpu-codegenprepare-idiv-expansion",
    "amdgpu-codegenprepare-mul24",
    "amdgpu-dpp-combine",
    "amdgpu-enable-delay-alu",
    "amdgpu-enable-lower-module-lds",
    "amdgpu-enable-object-linking",
    "amdgpu-enable-remove-incompatible-functions",
    "amdgpu-enable-uniform-intrinsic-combine",
    "amdgpu-enable-vopd",
    "amdgpu-global-isel-new-legality",
    "amdgpu-ir-lower-kernel-arguments",
    "amdgpu-load-store-vectorizer",
    "amdgpu-mfma-vgpr-form",
    "amdgpu-sdwa-peephole",
    "amdgpu-vgpr-index-mode",
    "amdgpu-xnack",
    "arm64ec-generate-thunks",
    "asm-verbose",
    "cgp-delete-phis",
    "debugify-and-strip-all-safe",
    "disable-expand-reductions",
    "disable-promote-alloca-to-lds",
    "disable-promote-alloca-to-vector",
    "disable-strictnode-mutation",
    "emulated-tls",
    "enable-arm-gisel-bigendian",
    "enable-cse-in-ir-translator",
    "enable-cse-in-legalizer",
    "enable-ipra",
    "enable-misched",
    "enable-new-pm",
    "enable-post-misched",
    "force-legal-indexing",
    "lower-interleaved-accesses",
    "misched-cluster",
    "show-mc-encoding",
    "tailcallopt",
    "trap-unreachable",
    "use-constant-int-for-fixed-length-splat",
    "use-constant-int-for-scalable-splat",
    "verify-machineinstrs",
};

namespace {
struct Option {
  StringLiteral Key;
  StringLiteral Values;
  bool Bare = false;
};
struct PassOption {
  Option Flag;
  StringLiteral Passes;
};
} // namespace

constexpr Option CodeGenOptions[] = {
    {"global-isel-abort", "0 1 2"},
    {"frame-pointer", "all non-leaf non-leaf-no-reserve none reserved"},
    {"denormal-fp-math", "dynamic ieee positive-zero preserve-sign"},
    {"denormal-fp-math-f32", "dynamic ieee positive-zero preserve-sign"},
    {"enable-machine-outliner", "always conservative-pgo never optimistic-pgo",
     true},
    {"amdgpu-lower-module-lds-strategy", "hybrid kernel module table"},
    {"aarch64-neon-syntax", "apple generic"},
};
constexpr Option Controls[] = {
    {"relocation-model", "pic ropi ropi-rwpi rwpi static"},
    {"code-model", "large medium small tiny"},
    {"fast-isel", "0 false"},
    {"tls-size", "12 24 32 48"},
    {"float-abi", "hard soft"},
    {"amdgpu-atomic-optimizer-strategy", "DPP None"},
    {"amdhsa-code-object-version", "4 6"},
    {"regbankselect-fast", "", true},
    {"regbankselect-greedy", "", true},
};
// These switches require a matching pass and are never replayed.
constexpr PassOption CheckOptions[] = {
    {{"late-remat-update-threshold", "0 1"}, "register-coalescer"},
    {{"enable-pipeliner", "", true}, "pipeliner"},
    {{"pipeliner-enable-copytophi", "0 1"}, "pipeliner"},
    {{"pipeliner-max-mii", "100 256"}, "pipeliner"},
    {{"amdgpu-lirp-reschedule", "false true"}, "machine-scheduler"},
    {{"misched-only-block", "1 2"}, "machine-scheduler"},
    {{"misched-cutoff", "1"}, "machine-scheduler"},
    {{"precompute-phys-liveness", "", true}, "two-address-instruction"},
    {{"verify-cfiinstrs", "", true}, "cfi-instr-inserter"},
    {{"opt-bisect-limit", "0"}, "postra-machine-sink"},
    {{"aarch64-enable-ptrue-coalescing", "false", true},
     "aarch64-ptrue-coalesce"},
    {{"aarch64-enable-subreg-liveness-tracking", "false true", true},
     "greedy init-undef register-coalescer"},
    {{"aarch64-load-store-renaming", "false true"}, "aarch64-ldst-opt"},
    {{"aarch64-search-limit", "2"}, "machine-combiner"},
    {{"aarch64-split-sve-objects", "", true}, "prolog-epilog"},
    {{"aarch64-stack-hazard-in-non-streaming", "", true}, "prolog-epilog"},
    {{"aarch64-stack-hazard-size", "0 1024"}, "greedy prolog-epilog"},
    {{"aarch64-streaming-hazard-size", "1024"}, "prolog-epilog"},
    {{"aarch64-sve-vector-bits-max", "128"}, "aarch64-ldst-opt"},
    {{"aarch64-sve-vector-bits-min", "128"}, "aarch64-ldst-opt"},
    {{"acc-max-width", "2"}, "machine-combiner"},
    {{"acc-min-depth", "100"}, "machine-combiner"},
    {{"amdgpu-anti-hints", "false"}, "amdgpu-pre-ra-optimizations"},
    {{"amdgpu-anti-hints-for-addr", "true"}, "amdgpu-pre-ra-optimizations"},
    {{"amdgpu-anti-hints-for-va-vdst", "true"}, "amdgpu-pre-ra-optimizations"},
    {{"amdgpu-anti-hints-rules",
      "mem-addr-war mfma-war mfma-waw none swmmac-war-index trans-war "
      "va-vdst-war wmma-war-ab wmma-war-ab,trans-war,mem-addr-war wmma-waw"},
     "amdgpu-pre-ra-optimizations"},
    {{"amdgpu-barrier-signal-wait-latency", "0 30"}, "machine-scheduler"},
    {{"amdgpu-block-carried-latency", "all fence"}, "machine-scheduler"},
    {{"amdgpu-disable-unclustered-high-rp-reschedule", "", true},
     "machine-scheduler"},
    {{"amdgpu-expert-scheduling-mode", "true", true}, "si-insert-waitcnts"},
    {{"amdgpu-igrouplp-exact-solver", "", true}, "machine-scheduler"},
    {{"amdgpu-prealloc-sgpr-spill-vgprs", "", true},
     "si-pre-allocate-wwm-regs"},
    {{"amdgpu-remove-redundant-endcf", "", true}, "si-lower-control-flow"},
    {{"amdgpu-rewrite-mfma-form-sched-stage", "true"}, "machine-scheduler"},
    {{"amdgpu-s-branch-bits", "5"}, "branch-relaxation"},
    {{"amdgpu-sched-strategy", "coexec max-ilp"},
     "machine-scheduler postmisched"},
    {{"amdgpu-spill-sgpr-to-vgpr", "0 true"},
     "prolog-epilog si-lower-sgpr-spills"},
    {{"amdgpu-spill-vgpr-to-agpr", "0 1 true"}, "prolog-epilog"},
    {{"amdgpu-stress-agpr", "8"}, "machine-scheduler"},
    {{"amdgpu-stress-vgpr", "18 3"}, "machine-scheduler"},
    {{"amdgpu-use-amdgpu-trackers", "", true}, "machine-scheduler"},
    {{"debug-entry-values", "", true}, "none"},
    {{"early-ifcvt-max-region-instrs", "12 3"}, "early-ifcvt"},
    {{"emit-call-site-info", "", true},
     "aarch64-expand-pseudo block-placement none reset-machine-function"},
    {{"enable-early-ifcvt-data-dependent", "", true}, "early-ifcvt"},
    {{"enable-spill-copy-elim", "", true}, "machine-cp"},
    {{"enable-subreg-liveness", "", true},
     "aarch64-post-coalescer aarch64-srlt-define-superregs "
     "arm-low-overhead-loops init-undef machine-scheduler register-coalescer"},
    {{"enable-tail-merge", "", true}, "branch-folder"},
    {{"fixup-allow-gcptr-in-csr", "false"}, "fixup-statepoint-caller-saved"},
    {{"force-loop-cold-block", "", true}, "block-placement"},
    {{"force-streaming", "", true}, "aarch64-post-coalescer machine-scheduler"},
    {{"hoist-const-stores", "", true}, "early-machinelicm"},
    {{"lsr-preferred-addressing-mode", "preindexed"}, "aarch64-ldst-opt"},
    {{"machine-combiner-verify-pattern-order", "true"}, "machine-combiner"},
    {{"machine-outliner-reruns", "0 1 3"}, "machine-outliner"},
    {{"machine-sink-load-instrs-threshold", "2"}, "machine-sink"},
    {{"mcp-use-is-copy-instr", "", true}, "machine-cp"},
    {{"mir-strip-debugify-only", "0"}, "mir-strip-debug"},
    {{"misched", "shuffle"}, "machine-scheduler"},
    {{"misched-postra-direction", "bottomup topdown"}, "postmisched"},
    {{"misched-prera-direction", "topdown"}, "machine-scheduler"},
    {{"no-phi-elim-live-out-early-exit", "", true}, "liveintervals"},
    {{"no-stack-coloring", "false"}, "stack-coloring"},
    {{"no-stack-slot-sharing", "", true}, "greedy"},
    {{"outliner-benefit-threshold", "10"}, "machine-outliner"},
    {{"outliner-leaf-descendants", "false"}, "machine-outliner"},
    {{"partial-reg-update-clearance", "1"}, "break-false-deps"},
    {{"pipeliner-force-ii", "12 8"}, "pipeliner"},
    {{"pipeliner-force-issue-width", "10"}, "pipeliner"},
    {{"pipeliner-mve-cg", "", true}, "pipeliner"},
    {{"profile-likely-prob", "80"}, "block-placement"},
    {{"regalloc-csr-cost-scale", "100"}, "greedy"},
    {{"regalloc-fast-tied", "", true}, "regallocfast"},
    {{"riscv-v-vector-bits-min", "128"}, "finalize-isel"},
    {{"schedmodel", "0 1"}, "machine-scheduler"},
    {{"sink-insts-to-avoid-spills", "1", true}, "machine-sink"},
    {{"stress-early-ifcvt", "", true}, "early-ifcvt"},
    {{"tail-dup-placement-threshold", "2 4"}, "block-placement"},
    {{"tail-dup-pred-size", "1 3 4"}, "early-tailduplication tailduplication"},
    {{"tail-dup-size", "4"}, "tailduplication"},
    {{"tail-dup-succ-size", "1 3 4"}, "early-tailduplication tailduplication"},
    {{"tail-predication", "enabled"}, "arm-low-overhead-loops"},
    {{"terminal-rule", "1"}, "register-coalescer"},
    {{"verify-coalescing", "", true}, "register-coalescer"},
    {{"verify-machine-dom-info", "", true},
     "arm-cp-islands early-ifcvt si-fix-sgpr-copies"},
    {{"verify-misched", "", true}, "machine-scheduler postmisched"},
    {{"verify-regalloc", "", true}, "greedy"},
    {{"x86-enable-apx-for-relocation", "true"},
     "x86-flags-copy-lowering x86-suppress-apx-for-relocation"},
    {{"x86-fixup-leas-search-distance-threshold", "5"}, "x86-fixup-leas"},
};
constexpr StringLiteral PreLegalizer[] = {
    "aarch64-O0-prelegalizer-combiner", "aarch64-prelegalizer-combiner",
    "amdgpu-prelegalizer-combiner",     "localizer",
    "mips-prelegalizer-combiner",       "riscv-O0-prelegalizer-combiner",
    "riscv-prelegalizer-combiner",      "x86-prelegalizer-combiner",
};
constexpr StringLiteral PostLegalizer[] = {
    "X86-postlegalizer-combiner",     "aarch64-postlegalizer-combiner",
    "aarch64-postlegalizer-lowering", "amdgpu-global-isel-divergence-lowering",
    "amdgpu-postlegalizer-combiner",  "mips-postlegalizer-combiner",
    "riscv-postlegalizer-combiner",
};
constexpr StringLiteral LateStops[] = {
    "-stop-after=aarch64-expand-pseudo", "-stop-after=finalize-isel",
    "-stop-after=instruction-select",    "-stop-after=reg-bank-select",
    "-stop-after=regbankselect",         "-stop-after=si-memory-legalizer",
    "-stop-before=instruction-select",
};

static bool containsWord(StringRef Words, StringRef Value) {
  return !Value.empty() && llvm::is_contained(llvm::split(Words, ' '), Value);
}

static bool validValue(const Option &Opt, StringRef Value) {
  return Value.empty() ? Opt.Bare : containsWord(Opt.Values, Value);
}

static bool validTarget(StringRef Value) {
  return !Value.empty() && Value != "help" &&
         (isAlnum(Value.front()) || Value.front() == '_') &&
         llvm::all_of(Value, [](char C) {
           return isAlnum(C) || StringRef("_.-").contains(C);
         });
}

static bool validFeatures(StringRef Value) {
  bool Found = false;
  for (StringRef Feature : llvm::split(Value, ',')) {
    if (Feature.empty())
      continue;
    Found = true;
    if (Feature.front() == '-' || Feature.front() == '+')
      Feature = Feature.drop_front();
    if (!validTarget(Feature))
      return false;
  }
  return Found;
}

static bool decimal(StringRef Value, unsigned Bits = 32) {
  uint64_t N;
  return Value.size() <= 19 && !Value.getAsInteger(10, N) &&
         N < (uint64_t(1) << Bits);
}

static bool isAMDGPUArch(StringRef Arch) {
  // Triple accepts arbitrary suffixes after "amdgpu".
  return Regex(R"(^amdg(cn|pu(9\.0a|[0-9]+(\.[0-9]+)?)?)$)").match(Arch);
}

StringRef checkBackend(StringRef Arch) {
  if (isAMDGPUArch(Arch))
    return "amd";
  if (Arch == "aarch64" || Arch == "arm64")
    return "arm";
  if (Regex("^(arm|thumb)(eb)?(v[4-9][a-z0-9.]*)?$").match(Arch))
    return "arm32";
  if (Regex("^(x86_64|i[3-6]86)$").match(Arch))
    return "x86";
  return {};
}

StringRef compilerBackend(StringRef Arch) {
  Triple TT(Arch);
  if (TT.isAMDGCN() && isAMDGPUArch(Arch))
    return "AMDGPU";
  if (TT.isAArch64() || Arch == "arm64eb")
    return "AArch64";
  if (TT.isX86())
    return "X86";
  if (TT.isRISCV() && (Arch == "riscv32" || Arch == "riscv64"))
    return "RISCV";
  if (TT.isMIPS())
    return "Mips";
  if (checkBackend(Arch) == "arm32")
    return "ARM";
  return {};
}

static bool isCombinerOrLowering(StringRef Pass) {
  return llvm::is_contained(PreLegalizer, Pass) ||
         llvm::is_contained(PostLegalizer, Pass);
}

static bool validStop(StringRef Key, StringRef Pass) {
  if (isCombinerOrLowering(Pass) ||
      containsWord("legalizer reg-bank-select regbankselect "
                   "amdgpu-reg-bank-select amdgpu-reg-bank-legalize",
                   Pass))
    return true;
  if (Key == "stop-after" && Pass == "ir-translator")
    return true;
  return llvm::is_contained(LateStops, ("-" + Key + "=" + Pass).str());
}

// File names suggest which generic boundaries to compare when the RUN line
// supplies no explicit stop. Keep the result independent of diff order.
static A passHints(ArrayRef<StringRef> Paths) {
  std::set<StringRef> Hints;
  for (StringRef Path : Paths) {
    if (Path == "llvm/include/llvm/Target/GlobalISel/Combine.td" ||
        Path == "llvm/utils/TableGen/GlobalISelCombinerEmitter.cpp") {
      Hints.insert({"legalizer", "post"});
      continue;
    }
    if (!Path.starts_with("llvm/lib/") &&
        !Path.starts_with("llvm/include/llvm/CodeGen/GlobalISel/"))
      continue;
    auto Lower = sys::path::filename(Path).lower();
    StringRef Name = Lower;
    StringRef Stem = sys::path::stem(Name);
    if (Name == "simemorylegalizer.cpp" || Name == "machinecombiner.cpp")
      continue;
    bool GISel = Path.contains("/GlobalISel/");
    bool AMD = Path.starts_with("llvm/lib/Target/AMDGPU/");
    if (GISel &&
        containsWord("utils cseinfo csemirbuilder machineirbuilder", Stem))
      Hints.insert({"ir-translator", "legalizer", "after-legalizer", "post"});
    else if (Stem.ends_with("calllowering") ||
             Stem.ends_with("inlineasmlowering"))
      Hints.insert({"ir-translator", "legalizer", "post"});
    else if (GISel && Stem == "localizer")
      Hints.insert("legalizer");
    else if ((GISel && Stem == "loadstoreopt") ||
             (Path.starts_with("llvm/lib/Target/") &&
              Name.ends_with("combine.td")))
      Hints.insert({"legalizer", "post"});
    else if (Name.contains("irtranslator"))
      Hints.insert("ir-translator");
    else if (AMD && Stem.contains("regbanklegaliz"))
      Hints.insert({"post", "after-amdgpu-reg-bank-select",
                    "after-amdgpu-reg-bank-legalize"});
    else if (AMD && Stem.starts_with("amdgpulegalizerinfo"))
      Hints.insert(
          {"legalizer", "after-legalizer", "after-amdgpu-reg-bank-legalize"});
    else if (Name.contains("prelegalizer"))
      Hints.insert("legalizer");
    else if (Name.contains("postlegalizer"))
      Hints.insert("post");
    else if (Name.contains("legalizer") ||
             containsWord("legalitypredicates.cpp legalizemutations.cpp "
                          "legalizationartifactcombiner.h",
                          Name))
      Hints.insert({"legalizer", "after-legalizer"});
    else if (Name.contains("combiner"))
      Hints.insert({"legalizer", "post"});
  }
  return A(Hints);
}

// A lit test can inspect selected instructions. Compare at the earlier generic
// boundary unless the caller explicitly requested a machine pass.
static O comparisonCuts(StringRef Arch, StringRef Stop,
                        ArrayRef<StringRef> Hints) {
  bool AMD = isAMDGPUArch(Arch);
  StringRef Bank = AMD ? "amdgpu-reg-bank-select" : "reg-bank-select";
  if (llvm::is_contained(LateStops, Stop)) {
    if ((Stop == "-stop-after=si-memory-legalizer" && !AMD) ||
        (Stop == "-stop-after=aarch64-expand-pseudo" &&
         compilerBackend(Arch) != "AArch64"))
      return O{{"error", "late pass boundary does not match target"}};
    return O{{"cuts", A{Bank}}};
  }
  if (!Stop.empty()) {
    auto [Key, Stage] = Stop.split('=');
    if (Key == "-run-pass")
      return O{{"cuts", A{Stop}}};
    if ((Key != "-stop-before" && Key != "-stop-after") ||
        !validStop(Key.drop_front(), Stage))
      return O{{"error", "unsupported pass boundary"}};
    if ((Stage.starts_with("amdgpu-reg-bank-") && !AMD) ||
        (isCombinerOrLowering(Stage) && Stage != "localizer" && !Arch.empty() &&
         !compilerBackend(Arch).equals_insensitive(Stage.split('-').first)))
      return O{{"error", "pass boundary does not match target"}};
    if (Key == "-stop-before" || Stage == "ir-translator")
      return O{{"cuts", A{Stage}}};
    return O{{"cuts", A{("after-" + Stage).str()}}};
  }
  if (Hints.empty())
    return O{{"cuts", A{"legalizer", Bank}}};
  A Cuts;
  for (StringRef Hint :
       {"ir-translator", "legalizer", "after-legalizer", "post"})
    if (llvm::is_contained(Hints, Hint))
      Cuts.push_back(Hint == "post" ? Bank : Hint);
  if (AMD)
    for (StringRef Hint :
         {"after-amdgpu-reg-bank-select", "after-amdgpu-reg-bank-legalize"})
      if (llvm::is_contained(Hints, Hint))
        Cuts.push_back(Hint);
  return O{{"cuts", std::move(Cuts)}};
}

static bool validPassList(StringRef Value) {
  for (StringRef Pass : llvm::split(Value, ','))
    if (Pass.empty() || !(isAlnum(Pass.front()) || Pass.front() == '_') ||
        !llvm::all_of(
            Pass, [](char C) { return isAlnum(C) || C == '_' || C == '-'; }))
      return false;
  return !Value.empty();
}

static bool verifyEach(StringRef Stage, StringRef Backend, bool Wrapped) {
  if (Wrapped && (Stage == "phi-node-elimination" ||
                  Stage == "phi-node-elimination,two-address-instruction"))
    return true;
  if (Stage == "two-address-instruction")
    return containsWord("amd arm x86", Backend);
  if (Stage == "early-ifcvt")
    return Backend == "arm";
  return Backend == "amd" &&
         containsWord("amdgpu-postlegalizer-combiner "
                      "amdgpu-global-isel-divergence-lowering "
                      "amdgpu-reg-bank-select,amdgpu-reg-bank-legalize",
                      Stage);
}

namespace {
// Delay target and pipeline checks until all options have been read. A
// selector or pass-specific flag can precede both the triple and the pass.
struct RunOptions {
  StringRef Mode;
  StringRef Arch;
  Strings Args;
  StringSet<> Seen;
  SmallVector<const PassOption *> Checks;
  const Pipeline *Wrapped = nullptr;
  Strings Passes;
  Strings Selectors;
  bool CanReplay = true;

  std::string parse(ArrayRef<StringRef> Tokens);
  std::string finishMIR();
  std::string common(StringRef Key, StringRef Value, ArrayRef<StringRef> &Rest);
};
} // namespace

static StringRef take(ArrayRef<StringRef> &Rest) {
  if (Rest.empty())
    return {};
  auto Value = Rest.front();
  Rest = Rest.drop_front();
  return Value;
}

std::string RunOptions::common(StringRef Key, StringRef Value,
                               ArrayRef<StringRef> &Rest) {
  bool Valid;
  auto Match = [&](const Option &Entry) { return Entry.Key == Key; };
  const auto *Control = llvm::find_if(Controls, Match);
  const auto *CodeGen = llvm::find_if(CodeGenOptions, Match);
  if (containsWord("mtriple mcpu mattr target-abi", Key)) {
    if (Value.empty())
      Value = take(Rest);
    Valid = Key == "mattr" ? validFeatures(Value) : validTarget(Value);
    if (Key == "mtriple") {
      if (!Seen.insert(Key).second)
        return "conflicting target triples";
      Arch = Value.split('-').first;
    }
  } else if (CodeGen != std::end(CodeGenOptions)) {
    if (!CodeGen->Bare && Value.empty())
      Value = take(Rest);
    Valid = validValue(*CodeGen, Value);
  } else if (Key == "aarch64-min-jump-table-entries") {
    if (Value.empty())
      Value = take(Rest);
    Valid = decimal(Value);
  } else if (Key == "global-isel") {
    Seen.insert(Key);
    if (!Value.empty() && Value != "true" && Value != "1")
      return "disabled GlobalISel";
    Valid = true;
  } else if (containsWord("O0 O1 O2 O3", Key)) {
    Valid = Value.empty();
  } else {
    if (llvm::is_contained(BooleanControls, Key))
      Valid = Value.empty() || containsWord("true false 0 1", Value);
    else if (Control != std::end(Controls))
      Valid = validValue(*Control, Value);
    else if (Key == "amdgpu-assume-dynamic-stack-object-size" ||
             Key == "stress-regalloc")
      Valid = decimal(Value);
    else
      return ("unsupported option " + Key).str();
    StringRef Group =
        Key.starts_with("regbankselect-") ? StringRef("regbankselect") : Key;
    if (!Valid || !Seen.insert(Group).second)
      return ("invalid or repeated " + Group).str();
  }
  if (!Valid)
    return ("invalid " + Key).str();
  Args.push_back(Value.empty() ? ("-" + Key).str()
                               : ("-" + Key + "=" + Value).str());
  return {};
}

std::string RunOptions::finishMIR() {
  StringRef Backend = checkBackend(Arch);
  if (Wrapped && !containsWord(Wrapped->Targets, Backend))
    return "unexpected pipeline target";
  if (Mode == "expectation" && Passes.size() > 1 &&
      llvm::all_of(Passes,
                   [](StringRef P) { return P.starts_with("-run-pass="); })) {
    Strings Stages;
    for (StringRef P : Passes)
      Stages.push_back(P.split('=').second.str());
    auto Sequence = llvm::join(Stages, ",");
    if (llvm::none_of(LegacySequences, [&](const auto &Entry) {
          return Entry.first == Sequence && containsWord(Entry.second, Backend);
        }))
      return "unexpected legacy pipeline target";
    llvm::erase_if(Args,
                   [](StringRef Arg) { return Arg.starts_with("-run-pass="); });
    Passes = {"-run-pass=" + Sequence};
    Args.push_back(Passes.front());
    CanReplay = false;
  }
  if (Passes.size() != 1)
    return "expected one pass list";
  StringRef Pass = Passes.front();
  auto [Manager, Stage] = Pass.split('=');
  for (auto *Check : Checks) {
    StringRef Key = Check->Flag.Key;
    if (llvm::none_of(llvm::split(Stage, ','), [&](StringRef P) {
          return containsWord(Check->Passes, P);
        }))
      return ("unexpected pass for " + Key).str();
    if (Key.starts_with("riscv-") && Arch != "riscv64" && Arch != "riscv32")
      return ("expected RISC-V for " + Key).str();
    if ((Key.starts_with("aarch64-") && Backend != "arm") ||
        (Key.starts_with("amdgpu-") && Backend != "amd") ||
        (Key.starts_with("x86-") && Backend != "x86"))
      return ("unexpected target for " + Key).str();
  }
  if (Seen.contains("allow-ginsert-as-artifact") &&
      (Stage != "legalizer" || Backend != "amd"))
    return "expected AMDGPU legalizer for allow-ginsert-as-artifact";
  if (Seen.contains("disable-gisel-legality-check") &&
      (Stage != "instruction-select" || Backend != "amd"))
    return "expected AMDGPU instruction selection";
  if (Seen.contains("verify-each") &&
      (Manager != "-passes" || !verifyEach(Stage, Backend, Wrapped)))
    return "unsupported verify-each pipeline";
  if (Selectors.size() > 1)
    return "expected one matching combiner rule";
  if (!Selectors.empty()) {
    auto Target =
        Seen.contains("mtriple") ? ("-mtriple=" + Arch).str() : Arch.str();
    if (auto Error = checkCombiner(Mode, Pass, Target, Selectors.front());
        !Error.empty())
      return Error.str();
    CanReplay &= checkCombiner("replay", Pass, Arch, Selectors.front()).empty();
  }
  CanReplay &=
      !Wrapped && Checks.empty() &&
      (Backend == "arm" || Arch == "arm64eb" || Arch == "aarch64_be") &&
      (Stage == "aarch64-prelegalizer-combiner" ||
       Stage == "aarch64-postlegalizer-combiner");
  return {};
}

std::string RunOptions::parse(ArrayRef<StringRef> Tokens) {
  bool Expect = Mode == "expectation";
  bool MIR = Expect || Mode == "replay";
  if (!MIR && Mode != "ir")
    return "invalid RUN mode";
  if (take(Tokens) != "llc" || llvm::count(Tokens, "%s") != 1)
    return "expected llc with one %s";
  bool Stdin = llvm::count(Tokens, "<") == 1;
  while (!Tokens.empty()) {
    StringRef Arg = take(Tokens);
    if (Arg == "%s")
      continue;
    if (Arg == "-" && Stdin) {
      Stdin = false;
      continue;
    }
    if (Arg == "<") {
      if (take(Tokens) != "%s")
        return "expected stdin from %s";
      continue;
    }
    // Recognize lit sinks without opening any path supplied by a test.
    if (!MIR && Arg == ">") {
      if (!Seen.insert("stdout").second || take(Tokens) != "/dev/null")
        return "unsupported stdout redirection";
      continue;
    }
    if (Arg.starts_with("2>")) {
      auto Sink = Arg.size() == 2 ? take(Tokens) : Arg.drop_front(2);
      if (!Seen.insert("stderr").second ||
          (Arg != "2>&1" && Sink != "%t" && Sink != "%t.err"))
        return "unsupported stderr destination";
      continue;
    }
    StringRef Flag = Arg;
    if (!Flag.consume_front("-"))
      return ("unsupported RUN argument " + Arg).str();
    Flag.consume_front("-");
    auto Parts = Flag.split('=');
    StringRef Key = Parts.first;
    StringRef Value = Parts.second;
    bool Joined = Flag.contains('=');
    if ((Joined && Value.empty()) || Key.empty() || Key.starts_with("-"))
      return ("unsupported RUN argument " + Arg).str();
    if ((Key == "o" || Key == "x") && (Expect || !MIR || Arg == "-o")) {
      if (!Joined)
        Value = take(Tokens);
      if (Key == "o") {
        if (!Seen.insert(Key).second ||
            !(Value == "-" || (!Expect && Value == "/dev/null") ||
              (!MIR && containsWord("%t.out %t.le %t.be", Value))))
          return Expect ? "expected one stdout destination"
                        : "unsupported output";
      } else if (!Seen.insert(Key).second || Value != (MIR ? "mir" : "ir"))
        return "unexpected input language";
      continue;
    }
    const auto *Check =
        llvm::find_if(CheckOptions, [&](const PassOption &Entry) {
          return Entry.Flag.Key == Key;
        });
    if (!MIR && Key == "filetype") {
      if (!Joined)
        Value = take(Tokens);
      if (!Seen.insert(Key).second || (Value != "asm" && Value != "obj"))
        return "invalid or repeated filetype";
      Args.push_back(("-filetype=" + Value).str());
    } else if (Expect && Check != std::end(CheckOptions)) {
      if (!Seen.insert(Key).second || !validValue(Check->Flag, Value))
        return ("invalid or repeated " + Key).str();
      Checks.push_back(Check);
      Args.push_back(("-" + Flag).str());
    } else if (Key == "simplify-mir") {
      if ((!Expect && MIR) || !Seen.insert(Key).second ||
          (Joined && (Expect || !containsWord("true false 0 1", Value))))
        return "invalid simplify-mir";
    } else if (Key == "stop-before" || Key == "stop-after") {
      if (MIR)
        return "unexpected cut on MIR input";
      if (!Joined)
        Value = take(Tokens);
      if (!validStop(Key, Value))
        return ("unsupported pass boundary " + Value).str();
      if (!Seen.insert("stop").second)
        return "multiple pass boundaries";
      Args.push_back(("-" + Key + "=" + Value).str());
    } else if (MIR && (Key == "run-pass" || (Expect && Key == "passes"))) {
      if (!Joined)
        Value = take(Tokens);
      if (Key == "passes") {
        for (const auto &Entry : CheckPipelines) {
          if (Entry.Spelling == Value) {
            Wrapped = &Entry;
            Value = Entry.Stage;
            break;
          }
        }
      }
      if (!validPassList(Value))
        return "invalid pass list";
      Passes.push_back(("-" + Key + "=" + Value).str());
      Args.push_back(Passes.back());
    } else if (Expect &&
               containsWord("allow-ginsert-as-artifact "
                            "disable-gisel-legality-check verify-each",
                            Key)) {
      if (!Seen.insert(Key).second ||
          (Key == "allow-ginsert-as-artifact" ? Value != "0" : Joined))
        return ("invalid or repeated " + Key).str();
      Args.push_back(("-" + Flag).str());
    } else if (MIR && (Key.ends_with("-only-enable-rule") ||
                       Key.ends_with("-disable-rule"))) {
      Selectors.push_back(Expect && !Joined ? (Arg + "=" + take(Tokens)).str()
                                            : Arg.str());
      Args.push_back(Selectors.back());
    } else if (Key == "pass-remarks-missed" &&
               containsWord("gisel* gisel gisel.*", Value)) {
      Args.push_back(Arg.str());
    } else if (!MIR && (Key == "amdgpu-memcpy-loop-unroll" ||
                        Key == "mem-intrinsic-expand-size")) {
      if (!decimal(Value, Key == "amdgpu-memcpy-loop-unroll" ? 32 : 63))
        return ("expected integer for " + Key).str();
      Args.push_back(Arg.str());
    } else if (!MIR && Key == "M") {
      if (!Joined)
        Value = take(Tokens);
      if (!Seen.insert(Key).second || Value != "no-aliases")
        return "invalid assembly alias option";
      Args.push_back("-M=no-aliases");
    } else if (auto Error = common(Key, Value, Tokens); !Error.empty())
      return Error;
  }
  if (MIR)
    return finishMIR();
  if (Seen.contains("M") &&
      (!Seen.contains("mtriple") || (Arch != "riscv32" && Arch != "riscv64")))
    return "expected RISC-V assembly aliases";
  if (!Seen.contains("global-isel"))
    return "missing GlobalISel";
  return {};
}

// Retain the exact spelling for FileCheck. The caller must still match the
// options against a complete diagnostic profile before running the compiler.
static O snapshotOptions(ArrayRef<StringRef> Tokens, StringRef Arch, bool MIR) {
  if (take(Tokens) != "llc" || llvm::count(Tokens, "%s") != 1)
    return O{{"error", "expected llc fixture"}};
  bool Merged = Tokens.back() == "2>&1";
  if (Merged)
    Tokens = Tokens.drop_back();
  bool Stdin = llvm::is_contained(Tokens, "<");
  bool Output = false;
  RunOptions Run{"snapshot", {}};
  O Options;
  A Flags;
  while (!Tokens.empty()) {
    StringRef Arg = take(Tokens);
    if (Arg == "<") {
      if (take(Tokens) != "%s")
        return O{{"error", "expected stdin fixture"}};
      continue;
    }
    if (Arg == "%s")
      continue;
    if (Arg == "-o") {
      if (Output || take(Tokens) != "-")
        return O{{"error", "expected stdout"}};
      Output = true;
      continue;
    }
    Flags.push_back(Arg);
    if (!Arg.consume_front("-"))
      return O{{"error", "unsupported snapshot argument"}};
    Arg.consume_front("-");
    auto [Key, Value] = Arg.split('=');
    if (Key.empty() ||
        !llvm::all_of(Key, [](char C) { return isAlnum(C) || C == '-'; }) ||
        (Arg.contains('=') && Value.empty()))
      return O{{"error", "unsupported snapshot argument"}};
    if (Options.get(Key) && Key != "mattr")
      return O{{"error", "duplicate snapshot argument"}};
    if (Value.empty() && containsWord("mtriple run-pass passes", Key)) {
      Value = take(Tokens);
      if (Value.empty())
        return O{{"error", "missing snapshot argument"}};
      Flags.push_back(Value);
    }
    if (containsWord(
            "mtriple mcpu mattr O0 O1 O2 O3 global-isel "
            "global-isel-abort verify-machineinstrs enable-cse-in-legalizer "
            "regbankselect-greedy regbankselect-fast "
            "amdgpu-global-isel-new-legality "
            "amdhsa-code-object-version float-abi code-model "
            "amdgpu-atomic-optimizer-strategy",
            Key)) {
      ArrayRef<StringRef> Empty;
      if (auto Error = Run.common(Key, Value, Empty); !Error.empty())
        return O{{"error", Error}};
    } else if (containsWord(
                   "disable-gisel-legality-check simplify-mir verify-each",
                   Key) &&
               !Value.empty()) {
      return O{{"error", ("expected bare " + Key).str()}};
    } else if (Key == "allow-ginsert-as-artifact" && Value != "0") {
      return O{{"error", "expected disabled G_INSERT artifact"}};
    } else if (Key == "pass-remarks-missed" &&
               !containsWord("gisel gisel* gisel.*", Value)) {
      return O{{"error", "unsupported pass remark filter"}};
    } else if (Key == "relocation-model" &&
               !containsWord("pic ropi static", Value)) {
      return O{{"error", "unsupported relocation model"}};
    }
    Options[Key] = Value.empty() ? V(nullptr) : V(Value);
  }
  if (!Options.get("mtriple") && Arch.empty())
    return O{{"needsTriple", true}};
  StringRef Target = compilerBackend(
      Options.getString("mtriple").value_or(Arch).split('-').first);
  if (Target.empty())
    return O{{"error", "expected diagnostic target"}};
  if (auto Error = checkSnapshot(Target, Options, MIR, Merged, Stdin, Output);
      !Error.empty())
    return O{{"error", Error}};
  return O{{"target", Target},
           {"flags", std::move(Flags)},
           {"merged", Merged},
           {"stdin", Stdin}};
}

// Expected-failure tests must reach the original output mode. Do not replace
// a failing code generation command with an earlier, successful capture.
static O negativeOptions(ArrayRef<StringRef> Tokens, bool MIR) {
  if (take(Tokens) != "not" || Tokens.empty() || Tokens.front() != "llc" ||
      Tokens.back() != "2>&1")
    return O{{"error", "expected not llc with merged diagnostic output"}};
  Regex Allowed(
      R"(^--?(global-isel(=1)?|global-isel-abort=[012]|mtriple=[A-Za-z0-9_.-]+|run-pass=[a-z0-9,-]+|O[0-3])$)");
  SmallVector<StringRef> Args{"llc"};
  bool Null = false;
  for (StringRef Arg : Tokens.drop_front().drop_back()) {
    if (Arg == "-filetype=null") {
      if (Null || MIR)
        return O{{"error", "invalid negative output mode"}};
      Null = true;
      continue;
    }
    if (!containsWord("%s < -o -", Arg) && !Allowed.match(Arg))
      return O{{"error", "unsupported negative test argument"}};
    Args.push_back(Arg);
  }
  RunOptions Run{MIR ? "replay" : "ir", {}};
  if (auto Error = Run.parse(Args); !Error.empty())
    return O{{"error", Error}};
  StringRef Target = compilerBackend(Run.Arch);
  if (Target.empty())
    return O{{"error", "expected a supported target"}};
  if (Null)
    Run.Args.push_back("-filetype=null");
  return O{{"target", Target}, {"flags", A(Run.Args)}, {"merged", true}};
}

static O diagnosticOptions(StringRef Reason, ArrayRef<StringRef> Tokens) {
  if (take(Tokens) != "llc" || llvm::count(Tokens, "%s") != 1)
    return O{{"error", "expected one llc input"}};
  bool Merged = Tokens.back() == "2>&1";
  if (Merged)
    Tokens = Tokens.drop_back();
  Strings Flags;
  bool Language = false, Output = false;
  while (!Tokens.empty()) {
    StringRef Arg = take(Tokens);
    if (Arg == "<") {
      if (take(Tokens) != "%s")
        return O{{"error", "expected stdin from fixture"}};
      continue;
    }
    if (Arg == "%s")
      continue;
    if (!Arg.consume_front("-") || Arg.starts_with("--"))
      return O{{"error", "unexpected argument"}};
    Arg.consume_front("-");
    std::string Flag = ("-" + Arg).str();
    if (containsWord("run-pass passes mtriple mcpu mattr o x", Arg))
      Flag += ("=" + take(Tokens)).str();
    if (Flag == "-global-isel" || Flag == "-global-isel=true")
      Flag = "-global-isel=1";
    if (Flag == "-x=mir" && !Language)
      Language = true;
    else if (Flag == "-o=-" && !Output)
      Output = true;
    else
      Flags.push_back(Flag);
  }
  if (!Output)
    return O{{"error", "expected diagnostic output on stdout"}};
  // Match complete argument multisets while preserving order for llc.
  auto Matches = [&](ArrayRef<StringRef> Expected) {
    return std::is_permutation(Flags.begin(), Flags.end(), Expected.begin(),
                               Expected.end());
  };
  if (Reason == "debug metadata only") {
    if (!Merged &&
        (Matches({"-global-isel=1", "-O0",
                  "-run-pass=aarch64-O0-prelegalizer-combiner"}) ||
         Matches({"-global-isel=1", "-O0",
                  "-passes=require<libcall-lowering-info>,function(machine-"
                  "function(aarch64-O0-prelegalizer-combiner))"})))
      return O{{"target", "AArch64"}, {"flags", A(Flags)}, {"merged", false}};
    return O{{"error", "unsupported debug pass"}};
  }
  if (Reason != "LegalizerInfo diagnostics only" || !Merged)
    return O{{"error", "unsupported diagnostic"}};
  for (StringRef Triple :
       {"-mtriple=aarch64--", "-mtriple=riscv32--", "-mtriple=riscv64--"}) {
    bool Arm = Triple == "-mtriple=aarch64--";
    StringRef CPU = Arm ? "-mcpu=cortex-a75" : "-mattr=+m,+zbb,+zfh,+v";
    if (Matches({Triple, "-run-pass=legalizer", CPU}) ||
        Matches({Triple, "-run-pass=legalizer", CPU,
                 "-debug-only=legalizer-info",
                 "-verbose-gisel-verify-legalizer-info"}))
      return O{{"target", Arm ? "AArch64-assert" : "RISCV-assert"},
               {"flags", A(Flags)},
               {"merged", true}};
  }
  return O{{"error", "unsupported legalizer flags"}};
}

static O passFlags(StringRef Arch, ArrayRef<StringRef> Tokens) {
  StringRef Stage = take(Tokens);
  if (!isCombinerOrLowering(Stage) &&
      !containsWord("legalizer amdgpu-reg-bank-select amdgpu-reg-bank-legalize "
                    "reg-bank-select instruction-select",
                    Stage))
    return O{
        {"error", "expected a supported GlobalISel machine pass for --pass"}};
  A Flags;
  for (StringRef Flag : Tokens) {
    if (!Flag.starts_with("-stop-"))
      Flags.push_back(Flag);
    else if (Flag.split('=').second != Stage)
      return O{{"error", "RUN boundary conflicts with --pass"}};
  }
  if (compilerBackend(Arch).empty())
    return O{{"error", "expected an explicit GlobalISel target"}};
  // Check the target without redirecting an explicit pass to an earlier cut.
  auto Cuts = comparisonCuts(Arch, ("-stop-before=" + Stage).str(), {});
  if (Cuts.get("error"))
    return Cuts;
  return O{{"flags", std::move(Flags)}};
}

// Only discovery can interpret extra FileCheck options. Native replay builds
// its own argv from the prefixes and must reject every other switch.
StringRef parseFileCheck(ArrayRef<StringRef> Tokens, Strings &Prefixes,
                         O *Discovery) {
  StringRef Invalid =
      Discovery ? "invalid check prefixes" : "unsupported FileCheck pipeline";
  if (take(Tokens) != "FileCheck" || llvm::count(Tokens, "%s") != 1)
    return Discovery ? "expected FileCheck" : "unsupported FileCheck pipeline";
  O Presets, Switches;
  while (!Tokens.empty()) {
    StringRef Flag = take(Tokens);
    if (Flag == "%s")
      continue;
    if (!Flag.consume_front("-"))
      return Invalid;
    if (Discovery && Flag.consume_front("D")) {
      auto [Name, Value] = Flag.split('=');
      auto Identifier = [](StringRef S) {
        return !S.empty() && (isAlpha(S.front()) || S.front() == '_') &&
               llvm::all_of(S, [](char C) { return isAlnum(C) || C == '_'; });
      };
      StringRef Base = Name;
      Base.consume_front("$");
      if (!Identifier(Base) || !Identifier(Value) || Presets.get(Name))
        return "invalid or duplicate FileCheck definition";
      Presets[Name] = Value;
      continue;
    }
    Flag.consume_front("-");
    auto [Key, Value] = Flag.split('=');
    bool Joined = Flag.contains('=');
    if (Key == "check-prefix" || Key == "check-prefixes") {
      if (!Joined)
        Value = take(Tokens);
      if (Discovery && !Joined && Value.starts_with("-"))
        return Invalid;
      SmallVector<StringRef> Names;
      Value.split(Names, ',');
      for (StringRef Name : Names) {
        if (Name.empty() || (!Discovery && Name.starts_with("-")) ||
            Name == "RUN" || Name == "COM" ||
            llvm::is_contained(Prefixes, Name) ||
            !llvm::all_of(Name, [](char C) {
              return isAlnum(C) || C == '-' || C == '_';
            }))
          return Discovery ? Invalid
                           : StringRef("invalid or duplicate FileCheck prefix");
        Prefixes.push_back(Name.str());
      }
      continue;
    }
    if (!Discovery || Switches.get(Key))
      return Invalid;
    if (!Joined && Key.starts_with("dump-input"))
      Value = take(Tokens);
    bool Valid;
    if (Key == "dump-input")
      Valid = containsWord("always fail never", Value);
    else if (Key == "dump-input-filter")
      Valid = containsWord("all annotation-full annotation error", Value);
    else if (Key == "dump-input-context")
      Valid = decimal(Value);
    else if (containsWord("ignore-case match-full-lines strict-whitespace",
                          Key))
      Valid = Value == "false";
    else
      Valid = containsWord("enable-var-scope allow-unused-prefixes allow-empty "
                           "v vv color allow-deprecated-dag-overlap",
                           Key) &&
              (!Joined || Value == "true" || Value == "false");
    if (!Valid)
      return Invalid;
    Switches[Key] = Value != "false";
  }
  if (Prefixes.empty())
    Prefixes.push_back("CHECK");
  if (Discovery) {
    (*Discovery)["switches"] = std::move(Switches);
    (*Discovery)["presets"] = std::move(Presets);
  }
  return {};
}

// Compare the fields as supplied. Normalizing triples here would turn an
// omitted component into an override and could discard an ABI conflict.
static StringRef checkTriples(StringRef Command, StringRef Embedded) {
  SmallVector<StringRef> Left, Right;
  Command.split(Left, '-');
  Embedded.split(Right, '-');
  auto AppleOS = [](StringRef OS) {
    return (OS.consume_front("darwin") || OS.consume_front("macosx")) &&
           OS.find_first_not_of("0123456789.") == StringRef::npos;
  };
  for (unsigned I = 0; I < std::min(Left.size(), Right.size()); ++I) {
    StringRef L = Left[I], R = Right[I];
    if (L.empty() || R.empty() || L == R)
      continue;
    if (I == 0) {
      if ((containsWord("arm64 aarch64", L) &&
           containsWord("arm64 aarch64", R)) ||
          (containsWord("arm64eb aarch64_be", L) &&
           containsWord("arm64eb aarch64_be", R)))
        continue;
      return "conflicting target architectures";
    }
    if (L == "unknown" || R == "unknown")
      continue;
    if (I == 2 && AppleOS(L) && AppleOS(R) &&
        (llvm::all_of(L, isAlpha) || llvm::all_of(R, isAlpha)))
      continue;
    return "conflicting target triples";
  }
  return {};
}

// DataLayout supplies defaults for omitted fields. Require an explicit
// byte order and retain the effective p0 spelling for restricted ABIs.
static bool hasExplicitOrder(StringRef Layout) {
  return llvm::count_if(llvm::split(Layout, '-'), [](StringRef Part) {
           return Part == "e" || Part == "E";
         }) == 1;
}

static StringRef pointerSpec(StringRef Layout) {
  StringRef P0;
  for (StringRef Spec : llvm::split(Layout, '-')) {
    if (!Spec.consume_front("p"))
      continue;
    StringRef Head = Spec.split(':').first.split('(').first;
    if (Head.find_first_not_of("euzo0") == StringRef::npos)
      P0 = Spec;
  }
  return P0;
}

static bool hasIntegralP0(const DataLayout &DL, StringRef P0) {
  return DL.getPointerSizeInBits() == 64 && DL.getIndexSizeInBits(0) == 64 &&
         !DL.isNonIntegralAddressSpace(0) &&
         (P0.empty() || !isAlpha(P0.front()));
}

O layoutFields(StringRef Layout) {
  O Fields{{"littleEndian", nullptr}, {"p0", nullptr}};
  auto DL = DataLayout::parse(Layout);
  if (!DL) {
    consumeError(DL.takeError());
    return Fields;
  }
  if (hasExplicitOrder(Layout))
    Fields["littleEndian"] = DL->isLittleEndian();
  if (!Layout.empty() && hasIntegralP0(*DL, pointerSpec(Layout)))
    Fields["p0"] = A{8 * DL->getPointerABIAlignment(0).value(),
                     8 * DL->getPointerPrefAlignment().value()};
  return Fields;
}

bool supportsReferenceLayout(const DataLayout &DL) {
  StringRef Layout = DL.getStringRepresentation();
  if (!Layout.starts_with("e-") || !hasExplicitOrder(Layout) ||
      !hasIntegralP0(DL, pointerSpec(Layout)) ||
      DL.getPointerABIAlignment(0) != Align(8) ||
      DL.getPointerPrefAlignment() != Align(8))
    return false;
  for (unsigned Width : {8, 16, 32, 64})
    if (DL.getABIIntegerTypeAlignment(Width) > Align(16))
      return false;
  // An empty unpacked struct exposes just the aggregate ABI alignment.
  LLVMContext Context;
  return DL.getABITypeAlign(StructType::get(Context)) == Align(1);
}

static StringRef checkLayout(StringRef Layout, StringRef Arch, bool X32) {
  auto DL = DataLayout::parse(Layout);
  if (!DL) {
    consumeError(DL.takeError());
    return "invalid target data layout";
  }
  StringRef P0 = pointerSpec(Layout);
  if (containsWord("arm64 aarch64 arm64eb aarch64_be riscv64", Arch) &&
      !hasIntegralP0(*DL, P0))
    return "unsupported p0 layout";
  if (X32 &&
      (!Regex("^0*:32:[0-9]+(:[0-9]+(:32)?)?$").match(P0) ||
       DL->getPointerSizeInBits() != 32 || DL->getIndexSizeInBits(0) != 32))
    return "expected x32 pointer layout";
  if (!checkBackend(Arch).empty() ||
      containsWord(
          "arm64eb aarch64_be riscv32 riscv64 mips mips64 mipsel mips64el",
          Arch)) {
    bool Big = containsWord("arm64eb aarch64_be mips mips64", Arch) ||
               Arch.starts_with("armeb") || Arch.starts_with("thumbeb");
    if (!hasExplicitOrder(Layout) || DL->isBigEndian() != Big)
      return "conflicting target byte order";
  }
  return {};
}

static O expectationPipeline(const RunOptions &Run, StringRef Embedded,
                             StringRef Layout) {
  StringRef Command, ABI;
  SmallVector<StringRef> CPU, Features;
  for (StringRef Arg : Run.Args) {
    auto [Key, Value] = Arg.split('=');
    if (Key == "-mtriple") {
      Command = Value;
    } else if (Key == "-target-abi") {
      if (!ABI.empty())
        return O{{"error", "multiple target ABIs"}};
      ABI = Value;
    } else if (Key == "-mcpu") {
      CPU.push_back(Value);
    } else if (Key == "-mattr") {
      Value.split(Features, ',');
    }
  }
  if (auto Error = checkTriples(Command, Embedded); !Error.empty())
    return O{{"error", Error}};
  StringRef Arch = Run.Arch;
  bool LittleArm = containsWord("arm64 aarch64", Arch);
  bool BigArm = containsWord("arm64eb aarch64_be", Arch);
  bool Mips = containsWord("mips mipsel", Arch);
  if ((LittleArm || BigArm) && (Command.contains_insensitive("ilp32") ||
                                Embedded.contains_insensitive("ilp32") ||
                                ABI.contains_insensitive("ilp32")))
    return O{{"error", "unsupported AArch64 ABI"}};
  if (containsWord("riscv32 riscv64", Arch) && !ABI.empty() &&
      !ABI.starts_with_insensitive(Arch == "riscv32" ? "ilp32" : "lp64"))
    return O{{"error", "conflicting RISC-V ABI"}};
  if (Mips && !ABI.empty() && !ABI.equals_insensitive("o32"))
    return O{{"error", "unsupported MIPS ABI"}};
  if (!Layout.empty()) {
    bool X32 = Arch == "x86_64" &&
               (Command.contains("gnux32") || Embedded.contains("gnux32"));
    if (auto Error = checkLayout(Layout, Arch, X32); !Error.empty())
      return O{{"error", Error}};
  } else if (LittleArm || Arch == "riscv64") {
    Layout = "e";
  } else if (BigArm) {
    Layout = "E";
  } else if (Arch == "riscv32") {
    Layout = "e-p:32:32";
  }

  StringRef Stages = StringRef(Run.Passes.front()).split('=').second;
  bool Banked =
      llvm::is_contained(llvm::split(Stages, ','), "instruction-select");
  bool MSA = false;
  if (Banked) {
    if (!containsWord("instruction-select instruction-select,machineverifier "
                      "reg-bank-select,instruction-select "
                      "regbankselect,instruction-select",
                      Stages))
      return O{{"error", "unsupported instruction selection sequence"}};
    if (Command.empty())
      return O{{"error", "expected one target triple"}};
    if (Mips) {
      bool R2 =
          (CPU.size() == 1 && CPU.front() == "mips32r2" && Features.empty()) ||
          (CPU.empty() && Features.size() == 1 &&
           Features.front() == "+mips32r2");
      std::set<StringRef> Enabled;
      for (StringRef Feature : Features) {
        Feature.consume_front("+");
        Enabled.insert(Feature);
      }
      MSA = CPU.size() == 1 && CPU.front() == "mips32r5" &&
            Enabled == std::set<StringRef>{"msa", "fp64", "nan2008"};
      if (!R2 && !MSA)
        return O{{"error", "expected MIPS32r2 or MIPS32r5 with MSA"}};
    } else if (!isAMDGPUArch(Arch)) {
      if (!LittleArm)
        return O{{"error", "unsupported instruction selection target"}};
      if (llvm::is_contained(Features, "-neon"))
        return O{{"error", "NEON disabled"}};
    }
  }
  return O{{"triple", (Command.empty() ? Embedded : Command).str()},
           {"layout", Layout.str()},
           {"banked", Banked},
           {"msa", MSA}};
}

// YAML documents carry canonical boolean spellings. Debug dumps have already
// decoded the property list. Reject other values, including integer flags.
static std::optional<bool> stageFlag(const O &Properties, StringRef Key) {
  if (auto Flag = Properties.getBoolean(Key))
    return Flag;
  auto Text = Properties.getString(Key);
  if (Text == "true" || Text == "false")
    return Text == "true";
  return std::nullopt;
}

O snapshotStages(const O &Request) {
  auto CutText = str(Request, "cut");
  StringRef Cut = CutText;
  bool Forward = flag(Request, "forward");
  bool Dump = Cut == "dump";
  bool BankCut =
      containsWord("amdgpu-reg-bank-legalize after-amdgpu-reg-bank-select "
                   "after-amdgpu-reg-bank-legalize",
                   Cut);
  bool SelectedCut = Cut == "after-instruction-select";
  bool NeedBank = BankCut || SelectedCut || Cut == "instruction-select" ||
                  flag(Request, "banked");
  StringRef Pass = Cut;
  Pass.consume_front("after-");
  bool Early = Cut == "ir-translator" || Cut == "legalizer" ||
               llvm::is_contained(PreLegalizer, Pass);
  auto Passes = llvm::split(Cut.split('=').second, ',');
  bool Legalize = llvm::is_contained(Passes, "legalizer");
  bool Select = llvm::is_contained(Passes, "instruction-select");
  bool Fixture =
      Dump || Cut.starts_with("-run-pass=") || Cut.starts_with("-passes=");

  // Forward proofs require a complete SSA stage on each side. Comparisons
  // against a fixed cut instead require the properties promised by that cut.
  auto Stage = [&](const O &Props) -> V {
    auto SSA = stageFlag(Props, "isSSA");
    auto Failed = stageFlag(Props, "failedISel");
    auto Legal = stageFlag(Props, "legalized");
    auto Bank = stageFlag(Props, "regBankSelected");
    auto Selected = stageFlag(Props, "selected");
    if (Forward) {
      if (SSA != true || Failed != false || !Legal || !Bank || !Selected ||
          (*Bank && !*Legal) || (*Selected && !*Bank) ||
          (BankCut && (*Selected || !*Bank)))
        return nullptr;
      if (*Selected)
        return 3;
      if (Select || (Legalize && !*Legal))
        return nullptr;
    } else {
      // Only a dump may omit the selection flags. A combiner fixture can
      // omit legalization unless the pipeline itself establishes it.
      if (Dump) {
        if (!Props.get("failedISel"))
          Failed = false;
        if (!Props.get("selected"))
          Selected = false;
        if (!Props.get("regBankSelected"))
          Bank = false;
      }
      if ((Props.get("isSSA") && SSA != true) || Failed != false ||
          Selected != SelectedCut || Bank != NeedBank)
        return nullptr;
      if ((NeedBank || !Fixture || Legalize) && Legal != (NeedBank || !Early))
        return nullptr;
    }
    if (*Selected)
      return 3;
    if (*Bank)
      return 2;
    return Legal.value_or(false) ? 1 : 0;
  };
  A Stages;
  for (const V &Properties : array(Request, "properties"))
    Stages.push_back(Stage(obj(Properties)));
  return O{{"stages", std::move(Stages)}};
}

O runOptions(StringRef Mode, StringRef Arch, ArrayRef<StringRef> Tokens) {
  if (Mode == "filecheck") {
    O Result;
    Strings Prefixes;
    if (auto Error = parseFileCheck(Tokens, Prefixes, &Result); !Error.empty())
      return O{{"error", Error}};
    Result["prefixes"] = A(Prefixes);
    return Result;
  }
  if (Mode == "target")
    return O{{"compiler", compilerBackend(Arch)},
             {"check", checkBackend(Arch)}};
  if (Mode == "stages")
    return O{{"early", A(PreLegalizer)}, {"late", A(LateStops)}};
  if (Mode == "hints")
    return O{{"hints", passHints(Tokens)}};
  if (Mode == "cuts") {
    StringRef Stop = take(Tokens);
    return comparisonCuts(Arch, Stop, Tokens);
  }
  if (Mode == "diagnostic")
    return diagnosticOptions(Arch, Tokens);
  if (Mode == "negative-mir" || Mode == "negative-ir")
    return negativeOptions(Tokens, Mode == "negative-mir");
  if (Mode == "snapshot-mir" || Mode == "snapshot-ir")
    return snapshotOptions(Tokens, Arch, Mode == "snapshot-mir");
  if (Mode == "pass")
    return passFlags(Arch, Tokens);
  if (Mode == "pipeline") {
    StringRef Layout = take(Tokens);
    RunOptions Run{"expectation", Arch.split('-').first};
    if (auto Error = Run.parse(Tokens); !Error.empty())
      return O{{"error", Error}};
    return expectationPipeline(Run, Arch, Layout);
  }
  RunOptions Run{Mode, Arch};
  if (auto Error = Run.parse(Tokens); !Error.empty())
    return O{{"error", Error}};
  O Result{{"flags", A(Run.Args)}};
  if (Mode == "expectation")
    Result["canReplay"] = Run.CanReplay;
  return Result;
}
} // namespace mir
