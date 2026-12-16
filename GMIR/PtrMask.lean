import GMIR.Region

namespace GMIR

/-- Filling the high bits arbitrarily is safe when OR overwrites all of them. -/
theorem paddedMask (m : Value 48) (fill : BitVec 64) :
    bor (anyext m fill) (.val 0xffff000000000000) =
    bor (resizeVal false m) (.val 0xffff000000000000) := by
  cases m <;> simp [bor, strict, anyext, resizeVal]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  grind

/-- The low 48 bits of a buffer descriptor are the address. The two halves
    in the legalizer must preserve all other bits, including bits 48 through 63. -/
theorem bufferMask (e : Env) (p : Expr 128) (m : Expr 64) :
    Refines
      (band (p.eval e) (bor (resizeVal false (resizeVal (w := 48) false (m.eval e)))
        (.val 0xffffffffffffffffffff000000000000)))
      ((Pieces.more (.bin .and (.part p 0) (.bin .or m (.lit 0xffff000000000000)))
        (.last (.part p 1))).eval (w := 128) e) := by
  simp only [Pieces.eval, Expr.eval, Op.eval]
  cases p.eval e <;> cases m.eval e <;>
    simp [Refines, band, bor, resizeVal, extractBits, strict]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  have wide : ∀ j : Fin 128, (0xffffffffffffffffffff000000000000#128)[j.val]'j.isLt =
      decide (48 ≤ j.val) := by decide +kernel
  have low : ∀ j : Fin 128, (0xffff000000000000#128)[j.val]'j.isLt =
      decide (48 ≤ j.val ∧ j.val < 64) := by decide +kernel
  rw [wide ⟨i,hi⟩, low ⟨i,hi⟩]
  by_cases h : i < 64
  · by_cases k : i < 48 <;> simp [h, k, ← Nat.not_lt]
  · simp [h, hi, show 48 ≤ i by omega, show i - 64 < 64 by omega,
          show 64 + (i - 64) = i by omega]


theorem bufferIndexMask (e : Env) (p : Expr 128) (m : Expr 48) :
    Refines
      (band (p.eval e) (bor (resizeVal false (m.eval e))
        (.val 0xffffffffffffffffffff000000000000)))
      ((Pieces.more (.bin .and (.part p 0 : Expr 64)
        (.bin .or (.resize false m) (.lit 0xffff000000000000)))
        (.last (.part p 1))).eval (w := 128) e) := by
  have h := bufferMask e p (.resize false m)
  have eq : resizeVal (w := 48) false (resizeVal (w := 64) false (m.eval e)) = m.eval e := by
    cases m.eval e <;> simp [resizeVal]
  simp only [Expr.eval, eq] at h
  exact h

end GMIR
