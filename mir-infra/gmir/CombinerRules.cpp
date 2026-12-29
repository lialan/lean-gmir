//===- CombinerRules.cpp - Resolve pinned GlobalISel rule names -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Driver.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/Regex.h"
#include "llvm/TargetParser/Triple.h"

namespace mir {
#include "CombinerRules.inc"

// A MIR pipeline names the exact pass. An IR pipeline may configure multiple
// combiners even when only one boundary is captured.
StringRef selectCombinerRules(StringRef Pipeline, StringRef Target,
                              StringRef Selector, std::string &Translated) {
  auto [Manager, Pass] = Pipeline.split('=');
  auto [Key, Names] = Selector.split('=');
  StringRef Prefix = Key;
  bool Disable = Prefix.consume_back("-disable-rule");
  if (!Disable && !Prefix.consume_back("-only-enable-rule"))
    return "unsupported combiner option";

  static constexpr struct {
    StringLiteral Legacy;
    StringLiteral Option;
    decltype(&aarch64PreRule) Lookup;
    StringRef NewPM = {};
  } Tables[] = {
      {"aarch64-prelegalizer-combiner", "-aarch64prelegalizercombiner",
       aarch64PreRule},
      {"aarch64-O0-prelegalizer-combiner", "-aarch64o0prelegalizercombiner",
       aarch64O0Rule},
      {"aarch64-postlegalizer-combiner", "-aarch64postlegalizercombiner",
       aarch64PostRule},
      {"aarch64-postlegalizer-lowering", "-aarch64postlegalizerlowering",
       aarch64LoweringRule},
      {"amdgpu-prelegalizer-combiner", "-amdgpuprelegalizercombiner",
       amdgpuPreRule},
      {"amdgpu-postlegalizer-combiner", "-amdgpupostlegalizercombiner",
       amdgpuPostRule},
      {"amdgpu-regbank-combiner", "-amdgpuregbankcombiner", amdgpuRegBankRule},
      {"riscv-prelegalizer-combiner", "-riscvprelegalizercombiner",
       riscvPreRule, "riscv-pre-legalizer-combiner"},
      {"riscv-O0-prelegalizer-combiner", "-riscvo0prelegalizercombiner",
       riscvO0Rule},
      {"riscv-postlegalizer-combiner", "-riscvpostlegalizercombiner",
       riscvPostRule, "riscv-post-legalizer-combiner"},
      {"x86-prelegalizer-combiner", "-x86prelegalizercombiner", x86PreRule,
       "x86-prelegalizer-combiner-pass"},
      {"X86-postlegalizer-combiner", "-x86postlegalizercombiner", x86PostRule,
       "x86-postlegalizer-combiner-pass"},
  };
  const auto *Table = llvm::find_if(
      Tables, [&](const auto &Entry) { return Prefix == Entry.Option; });
  if (Table == std::end(Tables))
    return "unsupported combiner rule or pass";
  // Match the option owner even for IR runs without an explicit MIR pass.
  if (!Target.empty()) {
    Triple TT(Target);
    StringRef Owner = Table->Legacy;
    if ((Owner.starts_with("aarch64-") && !TT.isAArch64()) ||
        (Owner.starts_with("amdgpu-") && !TT.isAMDGCN()) ||
        (Owner.starts_with("riscv-") && !TT.isRISCV()) ||
        (Owner.starts_with_insensitive("x86-") && !TT.isX86()))
      return "expected matching combiner target";
  }
  if (!Pipeline.empty()) {
    bool NewPM = Manager == "-passes";
    StringRef Expected =
        NewPM && !Table->NewPM.empty() ? Table->NewPM : Table->Legacy;
    if ((!NewPM && Manager != "-run-pass") || Pass != Expected)
      return "unsupported combiner rule or pass";
  }
  if (Names.starts_with("'") || Names.starts_with("\"")) {
    auto Quote = Names.take_front();
    Names = Names.drop_front();
    if (!Names.consume_back(Quote))
      return "unterminated combiner rule list";
  }
  if (Names.empty() || Names.size() > 512)
    return "invalid combiner rule list";
  SmallVector<StringRef> Rules;
  Names.split(Rules, ',');
  Strings Numbers;
  for (StringRef Rule : Rules) {
    bool Reenable = Disable && Rule.consume_front("!");
    if (Disable && Rule == "*") {
      Numbers.push_back(Reenable ? "!*" : "*");
      continue;
    }
    if (Rule.empty() || !isAlpha(Rule.front()) ||
        Rule.starts_with("anonymous_"))
      return "expected a combiner rule name";
    auto ID = Table->Lookup(Rule);
    if (!ID)
      return "unknown combiner rule";
    Numbers.push_back((Reenable ? "!" : "") + std::to_string(*ID));
  }
  Translated = (Key + "=" + llvm::join(Numbers, ",")).str();
  return {};
}

// The comparison driver accepts a narrower set of filters than pinned capture.
// Reading a FileCheck expectation never authorizes external compiler replay.
StringRef checkCombiner(StringRef Mode, StringRef Pipeline, StringRef Target,
                        StringRef Selector) {
  bool Explicit = Target.consume_front("-mtriple=");
  if (Selector.starts_with("--"))
    Selector = Selector.drop_front();
  if (!Selector.starts_with("-"))
    return "expected a combiner option";
  auto [Manager, Pass] = Pipeline.split('=');
  if (Manager != "-run-pass" && Manager != "-passes")
    return "expected a combiner pipeline";

  // This FileCheck filter is absent from the pinned table. The second name has
  // no ID in this build, so accept only the exact pair for endpoint import.
  auto IsAMDGPU = [&] {
    return Regex(R"(^amdg(cn|pu(9\.0a|[0-9]+(\.[0-9]+)?)?)$)").match(Target);
  };
  if ((Mode == "expectation" || Mode == "import") &&
      Pass == "amdgpu-postlegalizer-combiner" &&
      Selector == "-amdgpupostlegalizercombiner-only-enable-rule="
                  "simplify_demanded_bits,intrinsic_demanded_bits") {
    if (!Explicit || !IsAMDGPU())
      return "expected explicit AMDGPU triple for combined rule names";
    return {};
  }

  std::string Ignored;
  if (auto Error = selectCombinerRules(
          Pipeline, Explicit ? Target : StringRef(), Selector, Ignored);
      !Error.empty())
    return Error;

  auto [Key, Name] = Selector.split('=');
  bool Enable = Key.ends_with("-only-enable-rule");
  bool AMD = Pass.starts_with("amdgpu-");
  using Filter = std::pair<StringRef, StringRef>;
  if (Mode == "replay") {
    static constexpr Filter Allowed[] = {
        {"aarch64-prelegalizer-combiner", "load_and_mask"},
        {"aarch64-postlegalizer-combiner", "simplify_demanded_bits"},
        {"aarch64-postlegalizer-combiner", "bitfield_extract_from_and"},
        {"amdgpu-postlegalizer-combiner", "simplify_demanded_bits"},
    };
    if (!Enable || !llvm::is_contained(Allowed, Filter{Pass, Name}))
      return "unsupported combiner rule for replay";
    if (!Explicit && Name == "simplify_demanded_bits")
      return {};
  } else if (Mode == "expectation") {
    if (Name.find_first_of("*!\"'") != StringRef::npos)
      return "expected a named combiner rule";
    if (Name.contains(',')) {
      static constexpr Filter Lists[] = {
          {"aarch64-prelegalizer-combiner",
           "match_addos_saddo,match_addos_uaddo"},
          {"aarch64-prelegalizer-combiner", "mulo_by_0_umulo,mulo_by_0_smulo"},
          {"aarch64-prelegalizer-combiner", "mulo_by_2_umulo,mulo_by_2_smulo"},
          {"aarch64-postlegalizer-combiner",
           "mutate_anyext_to_zext_icmp,mutate_anyext_to_zext_fcmp"},
      };
      if (!Enable || !llvm::is_contained(Lists, Filter{Pass, Name}))
        return "unsupported combiner rule list";
    }
  } else if (Mode == "import") {
    return {};
  } else {
    return "invalid combiner mode";
  }

  if (AMD) {
    if (IsAMDGPU())
      return {};
  } else if (Pass.starts_with("riscv-")) {
    if (Target == "riscv32" || Target == "riscv64")
      return {};
  } else if (Pass.starts_with_insensitive("x86-")) {
    if (Regex("^(x86_64|i[3-6]86)$").match(Target))
      return {};
  } else if (Target == "aarch64" || Target == "arm64" ||
             ((Name == "load_or_combine" || Name == "load_and_mask") &&
              (Target == "arm64eb" || Target == "aarch64_be"))) {
    return {};
  }
  return "expected matching combiner target";
}
} // namespace mir
