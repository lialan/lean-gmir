//===- LeanCheck.h - Check a claim through the Lean bridge ------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_LEANCHECK_H
#define GMIR_LEANCHECK_H

#include "llvm/ADT/StringRef.h"
#include <filesystem>
#include <string>
#include <vector>

namespace mir {
enum class KernelResult { Checked, Rejected, Timeout };
// The bridge gives this status if it cannot start `lake`.
inline constexpr int NotStarted = 125;
inline constexpr llvm::StringLiteral NoStart = "Lean did not start: ";
// Lean and `requireSolver` give this text if the solver did not start.
inline constexpr llvm::StringLiteral NoSolver =
    "solver cadical did not start: ";
inline constexpr llvm::StringLiteral LostLibrary =
    "Lean cannot load the library, or another process builds it: ";

// A signal N that stops Lean gives the status 128 + N.
inline constexpr llvm::StringLiteral StoppedLean =
    "Lean stopped with exit status ";

struct LeanCheck {
  KernelResult Result;
  std::string Unfinished;
};

std::string missingLean(const std::vector<std::string> &Bridge,
                        const std::filesystem::path &Tmp, int Status,
                        llvm::StringRef Response);
LeanCheck askLean(const std::vector<std::string> &Bridge,
                  const std::filesystem::path &Tmp, const std::string &Source,
                  std::string &Result, bool Total, unsigned Seconds);
} // namespace mir

#endif
