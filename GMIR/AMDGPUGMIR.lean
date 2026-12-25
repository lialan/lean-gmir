import GMIR.Region

namespace GMIR.AMDGPUGMIR

/-- Value of signed MIN3 on three already chosen operands. This does not bind a MIR instruction. -/
def smin3 {w : Nat} (a b c : Value w) : Value w :=
  Op.smin.eval (Op.smin.eval a b) c

theorem smin3_poison {w : Nat} (a b c : Value w) :
    smin3 a b c = .poison ↔ a = .poison ∨ b = .poison ∨ c = .poison := by
  cases a <;> cases b <;> cases c <;> simp [smin3, Op.eval, strict]

end GMIR.AMDGPUGMIR
