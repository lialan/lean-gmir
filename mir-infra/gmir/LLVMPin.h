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
// bootstrap.sh sets LLVM_FORCE_VC_REVISION from build.sh. An external LLVM
// build must not change which model the offline importer accepts.
inline constexpr char ModelPin[] = "37a1706d0eac1774701a0a44d9fb4fa542f56fde";
#ifdef LLVM_REVISION
inline constexpr char LLVMPin[] = LLVM_REVISION;
static_assert(std::string_view(LLVMPin) == ModelPin,
              "LLVM revision differs from the GMIR model");
#else
// External static builds from a source archive can lack VCS metadata.
inline constexpr auto &LLVMPin = ModelPin;
#endif
} // namespace mir

#endif
