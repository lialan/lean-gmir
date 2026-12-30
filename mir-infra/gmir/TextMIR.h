//===- TextMIR.h - Shared syntax for partial MIR blocks ---------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#ifndef GMIR_TEXTMIR_H
#define GMIR_TEXTMIR_H

#include "Driver.h"

namespace mir {
// Text dumps and partial FileCheck blocks have no MachineFunction. Use the
// same register syntax for guarded paths and single-block projections.
inline constexpr StringLiteral VReg =
    R"((%[A-Za-z_][A-Za-z_0-9]*|%0|%[1-9][0-9]*))";
inline constexpr StringLiteral RegType =
    R"((bf16|p[0-9]+|s1024|[isf][1-9][0-9]{0,2}|<[^<>]+>))";

O parseMIRScalar(StringRef Text);
O parseMIRDocuments(ArrayRef<StringRef> Lines);
O embeddedModules(StringRef Text, bool Indicators);
O readMachineText(StringRef Text, bool Snapshot);
O printedMIR(const O &Request);
O compareMIRSections(const O &Request);
O unchangedPassFunctions(const O &Request);
bool isSafeCaptureName(StringRef Name);
O checkCaptureNames(StringRef Text);
A parseDumpFrames(StringRef Text);
O pairDumpFrames(const O &Request);
O projectSlices(const O &Request);
O projectVScale(const O &Request, bool BoundOnly);
O flattenMIR(ArrayRef<StringRef> Input);
} // namespace mir
#endif
