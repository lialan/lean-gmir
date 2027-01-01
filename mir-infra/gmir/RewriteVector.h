//===- RewriteVector.h - Lower vector rewrite operands ----------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_REWRITEVECTOR_H
#define GMIR_REWRITEVECTOR_H

#include "Binding.h"

namespace mir {
A lowerVector(const O &MI, IntegerShape Result, const A &Widths,
              const A &Groups, ArrayRef<StringRef> Types, A &Nodes,
              unsigned MaxWidth);
} // namespace mir

#endif
