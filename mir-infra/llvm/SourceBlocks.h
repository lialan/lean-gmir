//===- SourceBlocks.h - Original MIR block attributes -----------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_SOURCEBLOCKS_H
#define LLVM_SOURCEBLOCKS_H

#include "llvm/ADT/DenseMap.h"
#include "llvm/CodeGen/MIRParser/MIParser.h"
#include "llvm/CodeGen/MachineBasicBlock.h"

namespace mircapture {
// Keep the original attributes local to the two parser passes. LLVM may
// discard explicit block IDs and normalize weights before verification.
struct SourceBlocks {
  using Block = const llvm::MachineBasicBlock *;
  llvm::DenseMap<Block, llvm::UniqueBBID> IDs;
  llvm::DenseMap<Block, llvm::DenseMap<Block, unsigned>> Weights;

  bool parseDefinitions(llvm::PerFunctionMIParsingState &PFS,
                        llvm::StringRef Source, llvm::SMDiagnostic &Error);
  bool parseInstructions(llvm::PerFunctionMIParsingState &PFS,
                         llvm::StringRef Source, llvm::SMDiagnostic &Error);
};
} // namespace mircapture
#endif
