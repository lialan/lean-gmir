//===- Import.h - Compatibility for newer MIR dumps ------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_IMPORT_H
#define LLVM_IMPORT_H

#include "llvm/CodeGen/MIRYamlMapping.h"
#include "llvm/CodeGenTypes/LowLevelType.h"
#include "llvm/TargetParser/Triple.h"
#include <cstdlib>

namespace mircapture {
using namespace llvm;

// Delegate to the pinned target mapping. Accept only inert defaults of fields
// added since the pin, and leave LLVM's unknown-key checks in force.
struct ImportInfo final : yaml::MachineFunctionInfo {
  yaml::MachineFunctionInfo &Target;
  const Triple &TT;

  ImportInfo(yaml::MachineFunctionInfo &Target, const Triple &TT)
      : Target(Target), TT(TT) {}

  void mappingImpl(yaml::IO &IO) override {
    Target.mappingImpl(IO);
    if (TT.isAArch64()) {
      bool Ranges = false;
      IO.mapOptional("hasExplicitWinCFIRanges", Ranges);
      if (Ranges)
        IO.setError("unsupported explicit WinCFI ranges");
    } else if (TT.isX86()) {
      std::string Model = "None";
      IO.mapOptional("aceProgModel", Model);
      bool SaveXMM = false;
      IO.mapOptional("hasVAStartSaveXMMRegs", SaveXMM);
      if (SaveXMM)
        IO.setError("unsupported variadic XMM saves");
      if (Model != "None")
        IO.setError("unsupported ACE programming model");
    }
  }
};

inline void readFunction(yaml::Input &In, yaml::MachineFunction &MF,
                         yaml::EmptyContext &Ctx, const Triple &TT) {
  const char *Passes = std::getenv("MIR_PASSES");
  bool Import = Passes && StringRef(Passes) == "@import";
  // New RISC-V dumps distinguish integer and floating LLTs from plain bits.
  if (Import && TT.isRISCV())
    LLT::setUseExtended(true);
  if (!Import || !MF.MachineFuncInfo || !(TT.isAArch64() || TT.isX86())) {
    yaml::yamlize(In, MF, false, Ctx);
    return;
  }
  auto Target = std::move(MF.MachineFuncInfo);
  MF.MachineFuncInfo = std::make_unique<ImportInfo>(*Target, TT);
  yaml::yamlize(In, MF, false, Ctx);
  MF.MachineFuncInfo = std::move(Target);
}
} // namespace mircapture

#endif
