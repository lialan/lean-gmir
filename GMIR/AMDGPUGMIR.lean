import GMIR.PureExpansion
import GMIR.VectorLanes

namespace GMIR.AMDGPUGMIR

/-- Signed MIN3 on three values chosen by the original instruction. -/
def smin3 {w : Nat} (a b c : Value w) : Value w :=
  Op.smin.eval (Op.smin.eval a b) c

theorem smin3_poison {w : Nat} (a b c : Value w) :
    smin3 a b c = .poison ↔ a = .poison ∨ b = .poison ∨ c = .poison := by
  cases a <;> cases b <;> cases c <;> simp [smin3, Op.eval, strict]

/-- Independent specification in the signed integer order, including ties. -/
theorem smin3_signed {w : Nat} (a b c : BitVec w) :
    ∃ x, smin3 (.val a) (.val b) (.val c) = .val x ∧
      x.toInt = min (min a.toInt b.toInt) c.toInt := by
  refine ⟨_, rfl, ?_⟩
  simp only [smin_toInt]

/-- One choice for both occurrences gives the binary minimum for every pick. -/
theorem smin3_repeat {w : Nat} (u b : BitVec w) :
    smin3 (.val u) (.val b) (.val u) = Op.smin.eval (.val u) (.val b) := by
  refine congrArg Value.val (BitVec.eq_of_toInt_eq ?_)
  simp only [smin_toInt]
  omega

/-- With a larger bound, choosing that bound escapes every source choice. -/
theorem smin3_wrong_bound {w : Nat} (b c : BitVec w) (h : b.toInt < c.toInt) (u : BitVec w) :
    smin3 (.val c) (.val c) (.val c) ≠ Op.smin.eval (.val u) (.val b) := by
  rw [smin3_repeat]
  intro he
  have eq := congrArg BitVec.toInt (Value.val.inj he)
  simp only [smin_toInt] at eq
  omega

/-- The same register number can occur at any two or three original slots.
    The second instruction still reads the original value of c. -/
theorem smin3_steps (w a b c tmp dst : Nat)
    (_width : w = 16 ∨ w = 32) (fresh : tmp ≠ a ∧ tmp ≠ b ∧ tmp ≠ c ∧ tmp ≠ dst) :
    PureExpansion "G_AMDGPU_SMIN3" w dst [tmp] (fun s => smin3 (s w a) (s w b) (s w c))
      [⟨w, tmp, .bin .smin (.input a) (.input b)⟩,
       ⟨w, dst, .bin .smin (.input tmp) (.input c)⟩] := by
  constructor
  intro s
  let t := s.set w tmp (Op.smin.eval (s w a) (s w b))
  have hc : t w c = s w c := Regs.set_other _ _ _ _ _ _ (by simp [Ne.symm fresh.2.2.1])
  refine ⟨t.set w dst (smin3 (s w a) (s w b) (s w c)), ?_, Regs.set_same .., ?_⟩
  · simp only [execInsts, Inst.exec, Expr.traps, Expr.eval, Regs.env, Bool.false_eq_true,
      ↓reduceIte, Regs.set_same, smin3]
    simp only [t] at hc ⊢
    rw [hc]
  · intro v i hi
    simp only [List.mem_singleton] at hi
    rw [Regs.set_other _ _ _ _ _ _ (by grind)]
    exact Regs.set_other _ _ _ _ _ _ (by grind)

end GMIR.AMDGPUGMIR
