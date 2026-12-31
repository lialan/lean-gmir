//===- LLVMPin.h - LLVM revision of the GMIR model -------------*- C++ -*-===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_LLVMPIN_H
#define GMIR_LLVMPIN_H

#include "llvm/Support/VCSRevision.h"
#include <string_view>

namespace mir {
inline constexpr char LLVMPin[] = MIR_LLVM_PIN;
#ifdef LLVM_REVISION
static_assert(std::string_view(LLVMPin) == LLVM_REVISION,
              "LLVM revision differs from the GMIR model");
#endif
} // namespace mir

#endif
