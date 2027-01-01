//===- Diagnostic.h - Native MIR diagnostics --------------------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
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
  // Each fatal error of this process, with the code of the operation. A child
  // process uses it to tell its parent why it stops.
  static void (*OnFatal)(StringRef Code, StringRef Reason);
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

/// Name the directory that this process made for its temporary files. All
/// children of the process write below it.
void setScratchDirectory(StringRef Directory);

/// Replace each path into the scratch directory by its file name. Replay
/// compares the reason of a row, so a reason must not have the random name of
/// this directory. A path of the user stays, also if it looks the same.
std::string removeScratchPaths(StringRef Text);

/// The place in the user's file that each fatal reason names, until the
/// importer sets another one. Destruction clears it, so that a later proof
/// or replay step cannot inherit a stale line.
class DiagnosticPlace {
  static thread_local std::string Text, Opcode;

public:
  DiagnosticPlace() = default;
  DiagnosticPlace(const DiagnosticPlace &) = delete;
  DiagnosticPlace &operator=(const DiagnosticPlace &) = delete;
  ~DiagnosticPlace() { clear(); }

  /// \p Where follows the reason and starts with a space.
  static void set(StringRef Where, StringRef Code = {});
  static void clear();
  static std::string describe(StringRef Reason);
};
} // namespace mir

#endif
