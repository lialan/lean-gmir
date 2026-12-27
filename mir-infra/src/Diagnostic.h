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

namespace mir {
/// Keep diagnostic metadata out of canonical evidence. A nested operation
/// temporarily owns fatal diagnostics from require().
class Diagnostic {
  static thread_local Diagnostic *Current;
  Diagnostic *Previous = Current;

public:
  O Fields;
  Diagnostic(StringRef Stage, StringRef Code, StringRef File);
  Diagnostic(const Diagnostic &) = delete;
  Diagnostic &operator=(const Diagnostic &) = delete;
  ~Diagnostic() { Current = Previous; }

  void emit(StringRef Reason) const;
  void locateLLVM(StringRef Input, StringRef Name, StringRef Log);
  static void locateUse(const O &User, unsigned Operand, const O &Def,
                        unsigned DefOperand);
  static void reportError(StringRef Reason);
};
} // namespace mir

#endif
