#include "Binding.h"
namespace mir {
std::string leanSource(const O &binding, bool refute) {
  auto &dag = object(binding, "dag");
  auto &inputs = array(dag, "inputs");
  std::string source;
  raw_string_ostream s(source);
  s << R"(import GMIR
open GMIR
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
def rewrite : Rule := gmir% r#")"
    << V(O(dag)) << "\"#\n";
  if (!refute) {
    s << R"(theorem verified : rewrite.Valid := by
  intro e he hg o ho
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl
  simp only [rewrite, Guard.holds, Expr.eval, Pieces.eval, Op.eval] at hg ⊢
  )";
    for (unsigned i = 0; i < inputs.size(); ++i)
      s << "cases h" << i << " : e.read " << integer(inputs[i]) << " " << i
        << " <;> ";
    s << R"(simp [*, Refines, strict, add, sub, band, bor, bxor, resizeVal, shift, choose,
    extractBits, insertBits, requireBit, compareVal, BitVec.ofBool] at hg ⊢
  all_goals first | rfl | grind
)";
  } else {
    // Search a bounded, deterministic set of assignments in Lean. The final
    // proof checks the concrete witness against the original unmodified rule.
    s << R"(def sample (xs : List Nat) : Assignment := Id.run do
  let a := Assignment.empty
)";
    for (unsigned i = 0; i < inputs.size(); ++i) {
      auto w = integer(inputs[i]);
      s << "  let a := Assignment.bind a " << w << " " << i
        << " ⟨.val (BitVec.ofNat " << w << " (xs[" << i
        << "]?.getD 0)), ⟨0,0⟩, by simp [Facts.Contains]⟩\n";
    }
    s << "  return a\ndef samples : List (List Nat) := [";
    bool first = true;
    for (unsigned n : {1, 0, 2, 255, 256, 65535, 2147483647}) {
      for (unsigned i = 0; i <= inputs.size(); i++) {
        if (!first)
          s << ",";
        first = false;
        s << "[";
        for (unsigned j = 0; j < inputs.size(); j++) {
          if (j)
            s << ",";
          s << ((i == j || i == inputs.size()) ? n : 0);
        }
        s << "]";
      }
    }
    s << R"(]
def nativeWitnessInputs : List Nat := (samples.find? fun xs =>
  (rewrite.observations (sample xs)).any fun (x,y) => x.isSome && x != y).getD []
def witness := sample nativeWitnessInputs
theorem verified : ¬rewrite.Valid :=
  witness.refute rewrite 0 (by decide) (by decide) (by decide)
#eval IO.println ("WITNESS " ++ (Lean.toJson (nativeWitnessInputs, rewrite.observations witness)).compress)
)";
  }
  s << R"(open Lean
run_cmd do
  for ax in (← collectAxioms ``verified) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println "KERNEL_CHECKED"
)";
  return source;
}
} // namespace mir
