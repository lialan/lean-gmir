//===- AMDGPUFacts.h - AMDGPU machine function context ---------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_AMDGPUFACTS_H
#define LLVM_AMDGPUFACTS_H

#include "SIMachineFunctionInfo.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/AMDGPUAddrSpace.h"
#include "llvm/Support/JSON.h"

namespace mircapture {
inline llvm::json::Value amdgpuFacts(const llvm::MachineFunction &MF) {
  using namespace llvm;
  const auto &Target = MF.getTarget().getTargetTriple();
  if (!Target.isAMDGCN())
    return nullptr;
  const auto &ST = MF.getSubtarget<GCNSubtarget>();
  const auto &F = MF.getFunction();
  const auto *Info = MF.getInfo<SIMachineFunctionInfo>();
  if (!Info)
    return nullptr;
  bool HasLocal = llvm::any_of(F.getParent()->globals(), [](const auto &G) {
    return G.getAddressSpace() == AMDGPUAS::LOCAL_ADDRESS;
  });
  return json::Object{
      {"waveSize", ST.getWavefrontSize()},
      {"ldsSize", Info->getLDSSize()},
      {"ldsLimit", ST.getAddressableLocalMemorySize()},
      {"dynamicAlign", std::to_string(Info->getDynLDSAlign().value())},
      {"localGlobals", HasLocal},
      {"ldsAttribute", F.hasFnAttribute("amdgpu-lds-size")},
      {"immediateSize",
       Target.getOS() == Triple::AMDHSA || Target.getOS() == Triple::AMDPAL}};
}
} // namespace mircapture
#endif
