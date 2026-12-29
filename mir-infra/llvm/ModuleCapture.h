//===- ModuleCapture.h - MIR module passes ---------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_MODULECAPTURE_H
#define LLVM_MODULECAPTURE_H

#include "Recorder.h"
#include "llvm/CodeGen/MachineFunctionAnalysis.h"
#include "llvm/CodeGen/MachineModuleInfo.h"
#include "llvm/IR/IRUnitRef.h"
#include "llvm/Pass.h"

namespace mircapture {
// Look up existing machine functions only. Capturing a boundary must not
// run an analysis to materialize missing functions.
template <typename ManagerT, typename LookupT>
json::Object snapshotModule(Module &M, ManagerT &Manager, LookupT Lookup) {
  std::string IR;
  raw_string_ostream IRStream(IR);
  printMIR(IRStream, M);
  json::Object Functions;
  json::Array Order;
  for (auto &F : M) {
    const auto *MF = Lookup(F);
    if (!MF)
      continue;
    std::string Text;
    raw_string_ostream Output(Text);
    printMIR(Output, Manager, *MF);
    require(!F.getName().empty() && !Functions.get(F.getName()),
            "invalid module function name");
    Order.push_back(F.getName());
    Functions[F.getName()] = json::Object{{"number", MF->getFunctionNumber()},
                                          {"mir", Text},
                                          {"facts", machineFacts(*MF)}};
  }
  return json::Object{{"format", "MachineModule/v1"},
                      {"ir", IR},
                      {"order", std::move(Order)},
                      {"functions", std::move(Functions)}};
}

inline void recordNewPMEvent(FunctionAnalysisManager &FAM, Module &M,
                             IRUnitRef Unit, StringRef ID, StringRef Canon,
                             StringRef Pipeline, StringRef Phase) {
  std::optional<json::Object> Snapshot;
  if (dyn_cast<Module>(Unit) == &M && !Pipeline.empty()) {
    // Both variants share one class and only one name in the callback
    // registry. Disambiguate from the actual pipeline, never the filter.
    if (ID == "NewPMDebugifyPass") {
      SmallVector<StringRef> Names;
      Pipeline.split(Names, ',');
      bool MIR = is_contained(Names, "mir-debugify");
      bool IR = is_contained(Names, "debugify");
      Canon = MIR == IR ? "" : MIR ? "mir-debugify" : "debugify";
    }
    if (Capture.selected(ID, Canon))
      Snapshot = snapshotModule(M, FAM, [&](Function &F) {
        auto *Result = FAM.getCachedResult<MachineFunctionAnalysis>(F);
        return Result ? &Result->getMF() : nullptr;
      });
  }
  Capture.event(FAM, dyn_cast<MachineFunction>(Unit), "new", ID, Canon, Phase,
                std::move(Snapshot));
}

// A legacy -run-pass module transformation can create or erase functions.
// Observe the two boundaries in the same pass manager without creating any
// MachineFunction that the pipeline itself did not create.
class ModuleCapture final : public ModulePass {
  inline static char ID = 0;
  std::string Selector;
  bool Before;

public:
  ModuleCapture(StringRef Selector, bool Before)
      : ModulePass(ID), Selector(Selector), Before(Before) {}

  StringRef getPassName() const override { return "Capture MIR module"; }

  void getAnalysisUsage(AnalysisUsage &Usage) const override {
    Usage.addRequired<MachineModuleInfoWrapperPass>();
    Usage.setPreservesAll();
  }

  bool runOnModule(Module &M) override {
    auto &MMI = getAnalysis<MachineModuleInfoWrapperPass>().getMMI();
    json::Object Frame{{"phase", Before ? "module-enter" : "module-exit"},
                       {"pm", "legacy"},
                       {"id", Selector}};
    if (Capture.selected(Selector, Selector)) {
      Frame["module"] = snapshotModule(
          M, MMI, [&](const Function &F) { return MMI.getMachineFunction(F); });
    }
    Capture.emit(std::move(Frame));
    return false;
  }
};
} // namespace mircapture

#endif
