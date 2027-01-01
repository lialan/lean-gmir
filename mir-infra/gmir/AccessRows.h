//===- AccessRows.h - Map memory accesses to source rows --------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_ACCESSROWS_H
#define GMIR_ACCESSROWS_H

#include "Binding.h"

namespace mir {
V recordAccesses(V Binding);
void restoreAccesses(V &Binding, const std::vector<unsigned> (&Origin)[2]);
} // namespace mir

#endif
