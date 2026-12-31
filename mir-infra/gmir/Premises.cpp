//===- Premises.cpp - Check that the facts of a claim can be true ---------===//
//
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//

#include "Control.h"
#include "Driver.h"
#include "llvm/ADT/StringExtras.h"

// A claim is true without content if no input satisfies its facts. The query
// asks for one input with defined values, or for facts that contradict each
// other. The claim after it has the answer and no query.

namespace mir {
A guardFacts(const V &Guard) {
  A Facts;
  const V *Rest = &Guard;
  while (arr(*Rest)[0] == "and") {
    Facts.push_back(arr(*Rest)[1]);
    Rest = &arr(*Rest)[2];
  }
  Facts.push_back(*Rest);
  return Facts;
}

// The facts are the guard of a rule. Its outputs have no meaning here.
static bool emitFacts(raw_ostream &S, const V &Guard, const A &Widths) {
  // These facts are part of one closed lowering, and no rule can have them.
  for (const auto &Fact : guardFacts(Guard))
    if (arr(Fact)[0] == "quietpayload" || arr(Fact)[0] == "uniform")
      return false;
  S << "import GMIR\nopen GMIR\nset_option maxRecDepth 4096\n"
       "set_option linter.unusedSimpArgs false\n";
  const V Zero = A{"lit", 1, "0"};
  emitRewrite(S, O{{"guard", Guard},
                   {"inputs", A(Widths)},
                   {"nodes", A{}},
                   {"outputs", A{V(A{Zero, Zero})}}});
  return true;
}

std::string premiseQuery(const V &Guard, const A &Widths) {
  std::string Source;
  raw_string_ostream S(Source);
  if (!emitFacts(S, Guard, Widths))
    return {};
  S << "#eval GMIR.Separate.premises rewrite\n";
  return Source;
}

std::string premiseClaim(const V &Guard, const A &Widths, bool Possible,
                         const A &Answer) {
  std::string Source, List;
  raw_string_ostream S(Source);
  require(emitFacts(S, Guard, Widths), "premises without a check");
  require(!Possible || Answer.size() == Widths.size(), "premise input count");
  for (const auto &Item : Answer) {
    auto Text = Item.getAsString() ? Item.getAsString()->str() : bytes(Item);
    require(Possible == Item.getAsString().has_value() && !Text.empty() &&
                Text.size() <= 78 && llvm::all_of(Text, isDigit),
            "invalid answer for the premises");
    List += (List.empty() ? "" : ",") + Text;
  }
  if (Possible)
    S << "theorem verified : rewrite.Possible :=\n"
         "  rewrite.possible_of_values ["
      << List << "] (by decide +kernel)\n";
  else
    S << "theorem verified : ¬rewrite.Possible := by\n"
         "  first\n    | exact rewrite.not_possible_of_clash ["
      << List
      << "] (by decide +kernel) (by decide +kernel)\n"
         "    | refine rewrite.not_possible_of_bounds ["
      << List << R"(] (by decide +kernel) fun n h => ?_
      simp [rewrite, Guard.pick, Guard.atoms, Guard.reads, allBounds,
        Guard.bounds, ValueFact.bounds, signedOf] at h
      try omega
)";
  S << R"(open Lean in
run_cmd do
  for ax in (← collectAxioms ``verified) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println "KERNEL_CHECKED"
)";
  return Source;
}
} // namespace mir
