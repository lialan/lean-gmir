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
// The proof for two functions without a rewrite flag that differ only in the
// order of the operands of commutative operations. False if this is not so.
bool emitExchanged(raw_ostream &OS, const O &Binding);
// Can a proof use the instructions of the program as they are? False for an
// instruction flag, because only expandSites puts the meaning of a flag into the
// checked program, and false for a memory read, which needs another conclusion.
bool isPlainProgram(const O &Program);
// DivisionProof.cpp. The proof for integer divisions that the new side computes
// with an approximate reciprocal. False if the old side has another operation or
// if no theorem gives the value of the lowering.
bool emitDivision(raw_ostream &OS, const O &Binding);
// True if the old side has a division of 25 to 32 bits and the reciprocal of the
// new side has no device model. emitDivision has no proof for it.
bool lacksDeviceModel(const O &Binding);
// ConversionProof.cpp. The proof for conversions of 64-bit integers that the new
// side computes with conversions of 32 bits. False if the old side has another
// operation or if the new side has such a conversion too.
bool emitConversion(raw_ostream &OS, const O &Binding);
bool emitLicensed(raw_ostream &OS, const O &Binding, bool Negative,
                  const A *Inputs, const A *Choices);
// The registers of the instructions that a rewrite adds to a program. The
// original function does not have them.
// expandSites uses the ones from FirstSplit for a free sign of a zero.
constexpr unsigned FirstSplit = 1u << 14;
constexpr unsigned FirstAdded = 1u << 15, EndAdded = 1u << 18;
inline bool isAdded(unsigned Reg) {
  return Reg >= FirstAdded && Reg < EndAdded;
}
// Program.cpp. The instructions with a result that has two or more uses,
// directly or through the instructions that read it. Each result of an
// instruction counts alone. `Known` has instructions for which this is true.
std::vector<bool> usedTwice(const Graph &G, std::vector<bool> Known = {});
// FreeOperands.cpp. For each instruction with a rewrite flag, the reason why
// the model does not have each permitted form. The text is empty if it has each
// form, and for an instruction without such a flag.
std::vector<StringRef> openForms(const Graph &G);
// The model has each form that these flags permit for free operands of the type
// f32 or f64.
bool isClosedOperation(StringRef Op, unsigned Licence);
// The reason for each other instruction.
constexpr StringLiteral UnlistedForms = "permits forms that have no model";
// Canonicalize.cpp. The denormal mode for the operands, or for the result, of a
// format.
StringRef flushMode(const O &Env, unsigned Width, bool Input);
// With `Single` each register has one definition.
A expandSites(const O &P, const O *Env, bool Single = false,
              const std::set<unsigned> *FreeSigns = nullptr);
// The zero sign of the result is free in each read, because the instruction has
// nsz or because it reads a register of Signs.
bool hasFreeSign(const A &MI, const std::set<unsigned> &Signs);
// A flip of the sign of a zero exists for these widths.
bool isFloatWidth(const llvm::json::Value &Width);
// The opcodes of the old side with nsz whose zero result can have each sign in
// a counterexample.
A freeResultSigns(const O &Binding);
// The option of the search for a counterexample of such a claim.
StringRef signSearch(const O &Binding);
// The list `Name`A of the instructions.
std::map<unsigned, unsigned> emitSites(raw_ostream &OS, StringRef Name,
                                       const A &Code, const O *Env);
std::map<unsigned, unsigned> emitBlock(raw_ostream &OS, StringRef Name,
                                       const O &P, const A &Code, const O *Env);
void emitAssignment(raw_ostream &OS, const A &Widths, const A &Inputs,
                    const A &Choices);
} // namespace mir
