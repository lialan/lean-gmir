//===- ModuleCapture.h - Legacy MIR module passes --------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_MODULECAPTURE_H
#define LLVM_MODULECAPTURE_H

#include "Recorder.h"
#include "llvm/CodeGen/MachineModuleInfo.h"
#include "llvm/Pass.h"

namespace mircapture {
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
      std::string IR;
      raw_string_ostream IRStream(IR);
      printMIR(IRStream, M);
      json::Object Functions;
      json::Array Order;
      for (const auto &F : M) {
        const auto *MF = MMI.getMachineFunction(F);
        if (!MF)
          continue;
        std::string Text;
        raw_string_ostream Output(Text);
        printMIR(Output, MMI, *MF);
        require(!F.getName().empty() && !Functions.get(F.getName()),
                "invalid module function name");
        Order.push_back(F.getName());
        Functions[F.getName()] =
            json::Object{{"number", MF->getFunctionNumber()},
                         {"mir", Text},
                         {"facts", machineFacts(*MF)}};
      }
      Frame["module"] = json::Object{{"format", "MachineModule/v1"},
                                     {"ir", IR},
                                     {"order", std::move(Order)},
                                     {"functions", std::move(Functions)}};
    }
    Capture.emit(std::move(Frame));
    return false;
  }
};
} // namespace mircapture

#endif
