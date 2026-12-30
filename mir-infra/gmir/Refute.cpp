#include "Binding.h"
namespace mir {
// The first bad slot can be anywhere in the ordered return list. Evaluate
// both complete programs and contradict refinement of that observation.
void refuteTuple(raw_ostream &s, const O &p, const O *Wave) {
  auto &obs = array(p, "observations");
  s << R"(def argsOf (z : Regs) : Env := Regs.env (fun w i => z w (1048576+i))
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
      << "  Machine.Returns.of_step (M := " << program << ".machine) (by kernel_rfl)\n";
  }
  emitBadReturn(s, Wave, "lhsReturns");
  s << R"(  cases Machine.Returns.unique hx (rhsReturns zbad)
  have bad : (lhsObs zbad).refinesB (rhsObs zbad) = false := by decide +kernel
  exact Bool.false_ne_true (bad.symm.trans (Obs.refinesB_of rel))
)";
}
} // namespace mir
