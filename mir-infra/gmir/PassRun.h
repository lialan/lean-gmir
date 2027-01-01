//===- PassRun.h - Verify one captured pass ---------------------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_PASSRUN_H
#define GMIR_PASSRUN_H

#include "Driver.h"

namespace mir {
class ModuleCache;
struct CommandChecks;
struct Evidence;

V runOne(CommandChecks &State, Options &Opt, Evidence &Files,
         ModuleCache &Modules, StringRef Manifest);
} // namespace mir

#endif
