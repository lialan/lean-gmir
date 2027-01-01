//===- RewriteRun.h - Run rewrites and translation checks -------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_REWRITERUN_H
#define GMIR_REWRITERUN_H

#include "Driver.h"

namespace mir {
struct CommandChecks;
struct Evidence;

constexpr int DriverDefect = 4;
int runRewrite(CommandChecks &State, Options &Opt, Evidence &Files,
               ArrayRef<char *> Args);
int replayRewrites(CommandChecks &State, Options &Opt, Evidence &Files,
                   const O &Request);
int validateTranslation(CommandChecks &State, Options &Opt, Evidence &Files);
void checkTranslation(CommandChecks &State, Options &Opt, Evidence &Files,
                      StringRef IR, StringRef Dump, O &Report, O &Counts);
} // namespace mir

#endif
