//===- Diagnostic.h - Native MIR diagnostics --------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#ifndef MIR_INFRA_SRC_DIAGNOSTIC_H
#define MIR_INFRA_SRC_DIAGNOSTIC_H

#include "Infra.h"
#include <optional>

namespace mir {
/// Keep diagnostic metadata out of canonical evidence. A nested operation
/// temporarily owns fatal diagnostics from require().
class Diagnostic {
  static thread_local Diagnostic *Current;
  Diagnostic *Previous = Current;
  // Borrow the current operation until clearEdit(). Copy its path only if a
  // diagnostic is emitted, including for deltas with many thousands of edits.
  const V *ActiveEdit = nullptr;
  unsigned EditIndex = 0;
  void locateFileValue(const V &Layout, StringRef Side, const A &Path,
                       std::optional<StringRef> Value, size_t ValueOffset);

public:
  O Fields;
  void (*OnError)(StringRef Reason) = nullptr;
  // Borrow the original layout only during file delta application.
  const V *OldMIR = nullptr;
  Diagnostic(StringRef Stage, StringRef Code, StringRef File);
  Diagnostic(const Diagnostic &) = delete;
  Diagnostic &operator=(const Diagnostic &) = delete;
  ~Diagnostic() { Current = Previous; }

  void emit(StringRef Reason) const;
  void locateSource(StringRef Input, unsigned Line, bool IsMIR);
  void locateLLVM(StringRef Input, StringRef Name, StringRef Log);
  static void locateUse(const O &User, unsigned Operand, const O &Def,
                        unsigned DefOperand);
  size_t locateMismatch(StringRef Expected, StringRef Actual,
                        StringRef ActualKey);
  static void locateValue(const A &Path, const V *Expected, const V *Actual);
  static void checkDigest(StringRef Expected, const V &Endpoint, const A *Edits,
                          bool Rebuilt);
  static void locateJSON(StringRef Input, size_t Offset);
  static void checkPath(bool Valid, size_t PathIndex, const V &Parent,
                        StringRef Reason);
  static void rejectDelta(StringRef Reason, const A &Path,
                          const O *Expected = nullptr);
  static void locateEdit(unsigned Index, const V &Edit);
  static void clearEdit();
  static void reportError(StringRef Reason);
};
} // namespace mir

#endif
