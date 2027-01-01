//===- LeanWorker.h - Exchange a framed Lean worker request -----*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_LEANWORKER_H
#define GMIR_LEANWORKER_H

#include "Infra.h"

namespace mir {
struct Options;
V askWorker(const Options &Opt, StringRef Method, A Items);
} // namespace mir

#endif
