//===- RewriteEvidence.h - Validate saved rewrite diagnostics ---*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_REWRITEEVIDENCE_H
#define GMIR_REWRITEEVIDENCE_H

#include "Driver.h"

namespace mir {
std::string pathFailure(int Code, StringRef Error);
bool isPathFailure(StringRef Reason);
void restoreDiagnostics(O &Row, const O &Saved, bool Explain);
void restoreFunctionReason(O &Error, const O &Saved);
void restoreTimeout(O &Row, const O &Saved);
void restoreReplay(O &Row, const O &Saved);
} // namespace mir

#endif
