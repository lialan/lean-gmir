//===- Tracking.h - Rewrite helpers for ValueTracking reports --*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_TRACKING_H
#define GMIR_TRACKING_H

#include "Binding.h"
#include "Driver.h"

namespace mir {
std::string printFields(const O &Reg, bool FP);
unsigned rewriteWidth(StringRef Type, unsigned MaxWidth = 256);
IntegerShape rewriteShape(StringRef Type, unsigned MaxWidth = 256);
unsigned parseClasses(StringRef Value);
void annotateRewrite(const Options &Opt, const O &Function, StringRef Text,
                     ArrayRef<std::string> TargetArgs);
} // namespace mir

#endif
