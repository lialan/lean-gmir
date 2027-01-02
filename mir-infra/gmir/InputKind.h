//===- InputKind.h - MIR or LLVM IR, from the content only ------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
#ifndef GMIR_INPUTKIND_H
#define GMIR_INPUTKIND_H

#include "llvm/ADT/StringRef.h"
#include <string>

namespace mir {
struct InputKind {
  enum Kind {
    MIR,
    IR,
    // No MIR document and nothing in the IR module, for example only comments.
    Empty,
    // No LLVM parser accepts this text. Reason says why.
    Neither
  };
  Kind Value;
  // The parser that reads this text. It also has a value for Empty and for
  // Neither: LLVM then reports the error.
  bool ReadAsMIR;
  std::string Reason;
};

// The name of a file is not evidence: a person who changes saved evidence
// selects it. So the first run and the replay both take the kind from here.
InputKind readInputKind(llvm::StringRef Text);
} // namespace mir
#endif
