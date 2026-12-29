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
#include "llvm/ADT/FloatingPointMode.h"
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
  const auto &X = Info->getArgInfo().WorkItemIDX;
  json::Value Preload(nullptr);
  if (X.isRegister() && !F.hasFnAttribute("amdgpu-no-workitem-id-x") &&
      !AMDGPU::isShader(F.getCallingConv()))
    Preload =
        json::Object{{"reg", ST.getRegisterInfo()->getName(X.getRegister())},
                     {"mask", X.getMask()},
                     {"max", ST.getMaxWorkitemID(F, 0)}};
  const auto Mode = Info->getMode();
  return json::Object{
      {"ieee", bool(Mode.IEEE)},
      {"dx10Clamp", bool(Mode.DX10Clamp)},
      {"fp32Input", denormalModeKindName(Mode.FP32Denormals.Input)},
      {"fp32Output", denormalModeKindName(Mode.FP32Denormals.Output)},
      {"fp64FP16Input", denormalModeKindName(Mode.FP64FP16Denormals.Input)},
      {"fp64FP16Output", denormalModeKindName(Mode.FP64FP16Denormals.Output)},
      {"workitemX", std::move(Preload)},
      {"waveSize", ST.getWavefrontSize()},
      {"wholeWave", Info->isWholeWaveFunction()},
      {"initWholeWave", Info->hasInitWholeWave()},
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
