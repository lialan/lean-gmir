//===- Evidence.h - Evidence files and worker replies -----------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_EVIDENCE_H
#define GMIR_EVIDENCE_H

#include "Driver.h"
#include <set>

namespace mir {
struct WorkerResult;

using Inventory = std::set<fs::path>;
Inventory inventory(const fs::path &Root);
V load(fs::path Path);
void checkInterfaceTarget(const O &Saved);

// Workers inherit the inventory and clear their copy before producing files.
struct Evidence {
  Inventory expected;
  [[noreturn]] void sendAnswer(const Options &Opt, O Row, O Locals = {},
                               A Proofs = {});
  O readAnswer(const Options &Opt, const WorkerResult &Worker);
  void artifact(const Options &o, const std::string &name, StringRef content);
};
} // namespace mir

#endif
