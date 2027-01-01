//===- AMDGPUFacts.h - AMDGPU machine function context ---------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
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
  // The number of the workitem in each dimension: the input register, the field
  // in it, and the largest number that the launch gives.
  json::Array WorkitemIDs;
  const auto &Args = Info->getArgInfo();
  const ArgDescriptor *IDs[] = {&Args.WorkItemIDX, &Args.WorkItemIDY,
                                &Args.WorkItemIDZ};
  for (unsigned Dim = 0; Dim < 3; ++Dim) {
    if (!IDs[Dim]->isRegister() || AMDGPU::isShader(F.getCallingConv()) ||
        F.hasFnAttribute(
            ("amdgpu-no-workitem-id-" + Twine("xyz"[Dim])).str())) {
      WorkitemIDs.push_back(nullptr);
      continue;
    }
    json::Array Units;
    for (auto Unit : ST.getRegisterInfo()->regunits(IDs[Dim]->getRegister()))
      Units.push_back(unsigned(Unit));
    WorkitemIDs.push_back(json::Object{
        {"reg", ST.getRegisterInfo()->getName(IDs[Dim]->getRegister())},
        {"units", std::move(Units)},
        {"mask", IDs[Dim]->getMask()},
        {"max", ST.getMaxWorkitemID(F, Dim)}});
  }
  const auto Mode = Info->getMode();
  return json::Object{
      {"ieee", bool(Mode.IEEE)},
      {"dx10Clamp", bool(Mode.DX10Clamp)},
      {"fp32Input", denormalModeKindName(Mode.FP32Denormals.Input)},
      {"fp32Output", denormalModeKindName(Mode.FP32Denormals.Output)},
      {"fp64FP16Input", denormalModeKindName(Mode.FP64FP16Denormals.Input)},
      {"fp64FP16Output", denormalModeKindName(Mode.FP64FP16Denormals.Output)},
      {"workitemX", std::move(Preload)},
      {"workitemIDs", std::move(WorkitemIDs)},
      {"waveSize", ST.getWavefrontSize()},
      {"constant32High", Info->get32BitAddressHighBits()},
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
