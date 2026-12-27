#include "Binding.h"
namespace mir {
// The first bad slot can be anywhere in the ordered return list. Evaluate
// both complete programs and contradict refinement of that observation.
void refuteTuple(raw_ostream &s, const O &p) {
  auto &obs = array(p, "observations");
  s << R"(def argsOf (z : Regs) : Env := Regs.env (fun w i => z w (1048576+i))
def violation {w : Nat} (a b : Value w) := a != .poison && a != b
theorem noViolation {w : Nat} {a b : Value w} (h : Refines a b) :
    violation a b = false := by
  cases a <;> cases b <;> simp_all [Refines, violation]
)";
  for (bool old : {true, false}) {
    auto name = old ? "lhs" : "rhs";
    for (unsigned i = 0; i < obs.size(); i++)
      s << "def " << name << i << " (z : Regs) : Value " << arr(obs[i])[0]
        << " := (rewrite.outputs[" << i << "]'(by decide))."
        << (old ? "src" : "dst") << ".eval (argsOf z)\n";
    s << "def " << name << "Obs (z : Regs) : Obs := ⟨\"" << str(p, "terminal")
      << "\",[";
    for (unsigned i = 0; i < obs.size(); i++) {
      if (i)
        s << ",";
      auto &v = arr(obs[i]);
      s << "⟨" << v[0] << "," << v[1] << "," << name << i << " z⟩";
    }
    auto program = old ? "beforeP" : "afterP";
    s << "]⟩\ntheorem " << name << "Returns (z : Regs) : " << program
      << ".machine.Returns (Program.init z) (" << name << "Obs z) :=\n"
      << "  Machine.Returns.of_step (M := " << program << ".machine) rfl\n";
  }
  s << R"(def zbad : Regs := fun w i => witness.env.read w (i - 1048576)
theorem programVerified : ¬beforeP.Refines afterP := by
  intro h
  obtain ⟨x,hx,rel⟩ := h.returns zbad trivial _ (lhsReturns zbad)
  cases Machine.Returns.unique hx (rhsReturns zbad)
  obtain ⟨_,rest0⟩ := rel
)";
  for (unsigned i = 0; i < obs.size(); i++) {
    s << "  obtain ⟨⟨_,⟨_,h" << i << "⟩⟩,rest" << i + 1 << "⟩ := rest" << i
      << "\n"
      << "  change Refines (lhs" << i << " zbad) (rhs" << i << " zbad) at h"
      << i << "\n";
  }
  s << "  have bad : (";
  for (unsigned i = 0; i < obs.size(); i++) {
    if (i)
      s << " || ";
    s << "violation (lhs" << i << " zbad) (rhs" << i << " zbad)";
  }
  s << ") = true := by decide\n  simp only [";
  for (unsigned i = 0; i < obs.size(); i++) {
    if (i)
      s << ",";
    s << "noViolation h" << i;
  }
  s << ", Bool.false_or, Bool.false_eq_true] at bad\n";
}
} // namespace mir
