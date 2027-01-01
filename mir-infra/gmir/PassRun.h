//===- PassRun.h - Verify one captured pass ---------------------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_PASSRUN_H
#define GMIR_PASSRUN_H

#include "ProofRun.h"

namespace mir {
class ModuleCache;

// A batch shares one model. Only earlier runs can supply a proof, independent
// of which function worker finishes first. Never read answers from evidence.
struct RunProofs {
  using Answers = std::map<ProofRun::ClaimKey, std::string>;
  Answers Completed, Pending;
  size_t Remaining = 16 * 1024 * 1024;

  void remember(ProofRun::ClaimKey Key, StringRef Response);
  A workerProofs() const;
  void collect(const A &Proofs);
};

V runOne(CommandChecks &State, Options &Opt, Evidence &Files,
         ModuleCache &Modules, StringRef Manifest, RunProofs *Proofs);
} // namespace mir

#endif
