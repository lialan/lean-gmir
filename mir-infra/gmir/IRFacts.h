#pragma once
#include "Binding.h"
#include "Control.h"
#include "Driver.h"
#include <memory>
#include <optional>
namespace llvm {
class Module;
}
namespace mir {
class ModuleText;
// The modules of the captured functions. One module can have many functions.
class ModuleCache {
  struct Entry;
  std::map<std::string, std::unique_ptr<Entry>> Entries;

public:
  ModuleCache();
  ~ModuleCache();
  const llvm::Module *parse(const std::string &Text);
  // The printed text of a module of this cache.
  ModuleText &printed(const llvm::Module &M);
};
// The facts of the LLVM IR part that the claims do not use.
struct IRFacts {
  // The old side and the new side.
  Strings Open[2];
  // The open facts whose text is not their complete meaning, for example the
  // number of a metadata node. The other side can have the same text for a
  // different fact, or for the same fact at a different access.
  Strings Unlike[2];
  // Each fact of a side that can limit its defined executions or its
  // observations. They limit only a proof, and only if the source side does not
  // have the same fact.
  Strings Statements[2];
  // The loads that can have a value which the caller does not select. A proof
  // is for each content of the memory, so they limit only a counterexample.
  Strings Loads[2];
  // The facts that a counterexample can state for its old side.
  ResultFacts Result[2];
  // The accesses that are defined only if an argument is not null. A
  // counterexample can state for its inputs that no pointer in them is null,
  // and no pointer plus one of the offsets. The two sides have one list of
  // offsets, because a longer list only makes the premise stronger.
  Strings Pointers[2];
  std::set<uint64_t> Offsets;
  // The accesses of the LLVM IR that have no equal access in the machine code
  // of a side. They limit a counterexample whose old side is this one: only an
  // access that the old side executes excludes an address for the witness.
  Strings Accesses[2];
  // Each access that needs such an equal one, for a claim without addresses.
  Strings AllAccesses;
  // The machine instructions of each side whose accesses exclude an address. A
  // claim must have each of them ("accessRows"), or AllAccesses counts.
  std::set<uint64_t> AccessRows[2];
  // The width of a result that does not fill its register.
  std::optional<unsigned> ResultBits;
  // The facts that make two machines of the two sides.
  Strings Machine;
  // Both functions are a kernel or a shader, and one has a store to private
  // memory. This memory ends with them, so its final bytes are no observation.
  bool PrivateEnds = false;
  // State this in the claim. If it has no form for it, the fact is open.
  void hidePrivateMemory(O &Binding);
  // The name in GMIR.PointerUnits of the registers that can have a part of a
  // pointer. Each target and each width without a name has no premise.
  StringRef PointerUnits;
  // Let a counterexample state the premise about the pointers (inputPremise). A
  // claim without this premise is no counterexample.
  void statePointers(O &Binding) const;
  bool hasPointers() const {
    return !Pointers[0].empty() || !Pointers[1].empty();
  }
  std::string pointerNames() const;
  // Let the counterexample of a program with choices state the bits of the
  // result that the caller reads.
  void limitChoices(O &Binding) const;
  // The open facts and the stated facts of one side.
  A names(unsigned Side) const {
    A Names(Open[Side]);
    for (const auto &Name : Accesses[Side])
      Names.push_back(Name);
    for (const auto &Name : Pointers[Side])
      if (!llvm::is_contained(Open[Side], Name))
        Names.push_back(Name);
    for (const auto &Name : Result[Side].Names)
      Names.push_back(Name);
    return Names;
  }
  bool any() const { return !names(0).empty() || !names(1).empty(); }
  // The facts that can make a counterexample wrong.
  std::string refutationGap(const O &Binding, bool Total, bool Reverse) const;
  // The facts that the counterexample of this direction states.
  const ResultFacts *statedFacts(const O &Binding, bool Total,
                                 bool Reverse) const;
  // Why a proof can be wrong: a fact of the target side that the source side
  // does not have, or that the tool cannot compare. Then the two sides do not
  // have the same premises and observations.
  std::string proofGap(bool Reverse) const;
  // The two results differ in a bit that the caller reads.
  bool hasLowDifference(const A &Outputs) const;
};
// Why LLVM selects no code for the target features of a side, or nothing.
std::string refusedFeatures(const Pair &P);
// The first part in which the data layout of a file contradicts the one that
// LLVM gives for the triple, or nothing. Spaces has the address spaces in use.
std::string layoutConflict(StringRef File, StringRef Target, StringRef Triple,
                           const std::set<unsigned> &Spaces);
// The same for the two sides of a pair.
std::string refusedLayout(const Pair &P);
// The two calling conventions if they are different, or nothing.
std::string refusedConvention(const Pair &P, ModuleCache &Modules);
// Commands has the recorded compiler commands of an offline capture.
IRFacts readIRFacts(const Pair &P, bool Interface, ModuleCache &Modules,
                    ArrayRef<Strings> Commands);
} // namespace mir
