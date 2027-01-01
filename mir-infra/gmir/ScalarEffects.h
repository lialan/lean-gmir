//===- ScalarEffects.h - Scalar profile selection -------------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_SCALAREFFECTS_H
#define GMIR_SCALAREFFECTS_H

#include "ScalarProjection.h"

namespace mir {
// Facts used by both the effect checks and the subsequent projection.
struct ScalarEffects {
  bool AMDGPU, AArch64, Wave32, BankSelection;
  unsigned XLen;
  unsigned OldLoads = 0, NewLoads = 0, OldEnd = 0, NewEnd = 0;
  bool AnyExt = false, Frexp = false, SourceFrexp = false;
  bool WaveExtensions = false, TerminalStores = false, ReadFP = false;
  // A division and a choice. Only the floating-point programs can have both.
  bool DividedChoice = false;

  // Return an unsupported reason or a complete store binding when projection
  // should stop here. Otherwise S describes the profile to project.
  std::optional<V> select(Scalar &S, const Graph &Old, const Graph &New,
                          const Pair &P);

private:
  std::optional<V> scan(Scalar &S, const Graph &Old, const Graph &New);
};
} // namespace mir

#endif
