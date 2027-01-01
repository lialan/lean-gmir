#pragma once
#include "Binding.h"
namespace mir {
unsigned commonVolatilePrefix(const Graph &Old, const Graph &New);
V bindStoreContext(const Graph &Old, const Graph &New);
void emitStoreContext(raw_ostream &S, const O &Binding);
V effectBinding(bool, A &, const A &, const A &, const A &, const A &,
                StringRef, bool);
std::optional<V> fpEnvironment(const O &Side, StringRef Name,
                               bool Selection = false);
inline bool isFPChoiceProgram(const O &Binding) {
  auto Profile = Binding.getString("profile");
  return Profile == "amdgpu-canonicalize/v1" ||
         Profile == "amdgpu-fp-choice/v1" ||
         Profile == "interface-fp-choice/v1" ||
         Profile == "aarch64-fp-choice/v1" || Profile == "riscv-fp-choice/v1";
}
// The decimal digits of a printed value, or nothing if it is not a number of
// this width. Lean prints a number of 2^64 or more as a string.
std::optional<std::string> printedBits(const V &Value, unsigned Width);
// Why printed values are no assignment for a claim with floating-point choices,
// or an empty string.
std::string floatingAssignmentProblem(const O &Binding, const A &Inputs,
                                      const A &Choices);
void emitCanonicalization(raw_ostream &S, const O &Binding, bool Negative,
                          const A *WitnessInputs, const A *WitnessChoices);
// The address spaces whose final bytes are no observation of a counterexample.
A hiddenSpaces(const O &Binding);
std::optional<O> joinEntryLanes(const O &Binding);
// Does the search for a counterexample of this memory claim also find undefined
// behavior of the new side? The new side can access a hidden space, or need a
// permission or an alignment that the old side does not give.
bool findsUndefinedEnd(const O &Binding);
// The claim permits the bytes between accesses of the old side.
bool joinsAccesses(const O &Binding);
// A split access with a G_ANYEXT, or with a load that is smaller than its
// result. This form has no counterexample then.
bool hasOpenParts(const O &Binding);
// A split access together with a G_IMPLICIT_DEF. This form has no
// counterexample.
bool hasPickedParts(const O &Binding);
// Does this side have a load with an alignment greater than its size? Only the
// block of such a load has more bytes than the load, see MemoryEffect.block.
bool hasAlignedLoad(const O &Binding, unsigned Side);
// The memory of a counterexample must let the new side read the aligned block
// of each load of the old side. The new loads can have each size and address.
bool readsBlocks(const O &Binding);
// The new side has a wider load, or its loads together have more bytes. This
// selects only the text of a reason.
bool readsMoreBytes(const O &Binding);
// The final bytes of a hidden space are no observation. A proof keeps them,
// because a flat pointer can name the same bytes (GMIR/FlatMemory.lean).
void emitContract(raw_ostream &S, const A &Hidden);
std::string effectSource(const O &, bool, const A *Inputs = nullptr,
                         const A *Choices = nullptr);
V controlBinding(const Graph &, const Graph &, const O &, bool FP);
void emitJump(raw_ostream &OS, const A &Edges, unsigned Condition,
              const A *Order, const A *Observations);
bool emitFPControl(raw_ostream &OS, const O &Binding, bool Negative);
std::string sequenceSource(const O &);
std::string controlSource(const O &);
void emitContext(raw_ostream &, StringRef, StringRef, const A &, unsigned,
                 unsigned);
void emitReturnJump(raw_ostream &, const O &);
void emitReturn(raw_ostream &, const O &);
void emitProgram(raw_ostream &, StringRef, const O &);
// The width and the number of each entry register, in the order of the numbers.
// A witness has its values in this order. The entry list has the same order.
struct ByRegister {
  using Reg = std::pair<unsigned, unsigned>;
  bool operator()(const Reg &L, const Reg &R) const {
    return std::tie(L.second, L.first) < std::tie(R.second, R.first);
  }
};
using EntryRegisters = std::set<std::pair<unsigned, unsigned>, ByRegister>;
EntryRegisters entryRegisters(const O &Binding);
// The facts of the IR result that a counterexample states for the old side
// (GMIR/ResultFacts.lean).
struct ResultFacts {
  // The value is in the low bits of one register. A range has no upper value.
  unsigned Bits = 0;
  std::vector<std::pair<uint64_t, uint64_t>> Ranges;
  uint64_t Align = 1;
  bool Defined = false, Returns = false;
  std::vector<std::string> Names;
};
// The counterexample of this binding is about one execution of each complete
// program, so it can state the facts of the result.
bool statesResultFacts(const O &Binding);
std::string programRefutation(const O &, bool Cycles, bool Total,
                              const ResultFacts *Facts = nullptr);
std::string totalClaim(const O &Binding, bool Negative, bool Cycles);
void emitInstruction(raw_ostream &, const A &);
unsigned emitExpansions(raw_ostream &, const O &, const A &);
void emitAxiomCheck(raw_ostream &, StringLiteral Theorem, unsigned Indent);
// Check the axioms of programVerified and of the expansion theorems.
void emitProgramAudit(raw_ostream &, unsigned Expansions);
void emitRewrite(raw_ostream &, const O &, bool GFX1100 = false);
bool emitWordProof(raw_ostream &, const O &, const A &Target = {},
                   bool DefinedEntry = false);
void emitSignBits(raw_ostream &);
void emitValid(raw_ostream &, const O &, unsigned CoinCount = 0,
               const A *FreezeInputs = nullptr, bool DefinedEntry = false);
} // namespace mir
