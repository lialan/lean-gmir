#pragma once
#include "Control.h"
namespace mir {
// The flags contract, reassoc, arcp and afn of an operation with a
// floating-point result.
unsigned rewriteFlags(const O &MI);
// afn gives G_FDIV, G_FREM and G_FSQRT a value that is not known.
bool isApproximate(const O &MI);
// A program of the claim has an instruction with a rewrite flag.
bool isLicensed(const O &Binding);
// Why a claim with rewrite flags has no form, or an empty string.
std::string licenceProblem(const O &Binding);
// The flags whose rewrites the proof uses. Empty for a plain proof.
A licenceFlags(const O &Binding);
// Why the flags prevent an answer, or an empty string.
std::string licenceReason(const O &Binding);
// The flags as constructors of FPPermit.
std::string licenceList(unsigned Flags);
// The number of instructions of the new side with all rewrites.
unsigned licensedRow(const O &Binding);
bool emitLicensed(raw_ostream &OS, const O &Binding, bool Negative,
                  const A *Inputs, const A *Choices);
// Canonicalize.cpp. With `Single` each register has one definition.
A expandSites(const O &P, const O *Env, bool Single = false);
std::map<unsigned, unsigned> emitBlock(raw_ostream &OS, StringRef Name,
                                       const O &P, const A &Code, const O *Env);
void emitAssignment(raw_ostream &OS, const A &Widths, const A &Inputs,
                    const A &Choices);
} // namespace mir
