#pragma once
#include "Binding.h"
#include "Driver.h"
#include <memory>
#include <optional>
namespace llvm {
class Module;
}
namespace mir {
// The modules of the captured functions. One module can have many functions.
class ModuleCache {
  struct Entry;
  std::map<std::string, std::unique_ptr<Entry>> Entries;

public:
  ModuleCache();
  ~ModuleCache();
  const llvm::Module *parse(const std::string &Text);
};
// The facts of the LLVM IR part that the claims do not use.
struct IRFacts {
  // The old side and the new side.
  Strings Open[2];
  // The width of a result that does not fill its register.
  std::optional<unsigned> ResultBits;
  // The facts that make two machines of the two sides.
  Strings Machine;
  bool any() const { return !Open[0].empty() || !Open[1].empty(); }
  // The facts that can make a counterexample wrong.
  std::string refutationGap() const;
  // The facts of the target side only. They can make a proof wrong, because
  // the source side does not have the same premises and observations.
  std::string proofGap(bool Reverse) const;
  // The two results differ in a bit that the caller reads.
  bool hasLowDifference(const A &Outputs) const;
};
// Commands has the recorded compiler commands of an offline capture.
IRFacts readIRFacts(const Pair &P, bool Interface, ModuleCache &Modules,
                    ArrayRef<Strings> Commands);
} // namespace mir
