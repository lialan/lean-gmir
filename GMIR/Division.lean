import GMIR.Bounds
import GMIR.Transfer

namespace GMIR

/-- Division and remainder commute with narrowing when both operands fit
    and neither operation traps. Pairing changes only how the DAG is emitted. -/
theorem narrowDiv (e : Env) (w k i j : Nat) (s paired paired' rem : Bool)
    (hk : k ≤ w) (h : (Guard.divFits s w k i j).holds e) :
    Refines ((Expr.division s paired rem (.input i) (.input j) : Expr w).eval e)
      ((Expr.resize s (Expr.division s paired' rem
        (.resize false (.input i : Expr w)) (.resize false (.input j : Expr w)) : Expr k) :
        Expr w).eval e) := by
  simp only [Guard.holds, Expr.eval] at *
  cases a : e.read w i <;> cases b : e.read w j <;> simp only [Bool.false_eq_true, a, b, divFits] at h
  rename_i x y
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at h
  · obtain ⟨_, hx, hy⟩ := h
    cases rem <;> apply BitVec.eq_of_toNat_eq <;>
      simp only [divRem, Bool.false_eq_true, ite_true, ite_false, BitVec.toNat_setWidth_of_le hk, BitVec.toNat_udiv, BitVec.toNat_umod, hx, hy]
  · obtain ⟨_, ⟨⟨⟨hx, hy⟩, hw⟩, hn⟩⟩ := h
    have hw' : x ≠ BitVec.intMin w ∨ y ≠ -1 := by grind
    have hn' : x.setWidth k ≠ BitVec.intMin k ∨ y.setWidth k ≠ -1 := by grind
    cases rem <;> apply BitVec.eq_of_toInt_eq <;>
      simp only [divRem, Bool.false_eq_true, ite_true, ite_false, BitVec.toInt_signExtend_of_le hk, BitVec.toInt_srem,
        BitVec.toInt_sdiv_of_ne_or_ne _ _ hw', BitVec.toInt_sdiv_of_ne_or_ne _ _ hn', hx, hy]

private theorem signedTrunc (x : BitVec 64) (hx : -2^31 ≤ x.toInt) (hx' : x.toInt < 2^31) :
    (x.setWidth 32).toInt = x.toInt := by
  have h : x.setWidth 32 = BitVec.ofInt 32 x.toInt := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
    split <;> omega
  rw [h, BitVec.toInt_ofInt_eq_self (by decide) hx hx']

/-- The signed matcher requires at least 34 sign bits for the dividend
    and 33 for the divisor. The extra bit excludes INT_MIN at 32 bits. -/
theorem signedRange (x y : BitVec 64) (h₁ : -2^30 ≤ x.toInt) (h₂ : x.toInt < 2^30)
    (h₃ : -2^31 ≤ y.toInt) (h₄ : y.toInt < 2^31) (hy : y ≠ 0) :
    divFits true 32 (.val x) (.val y) := by
  have hx := signedTrunc x (by omega) (by omega)
  have h := signedTrunc y h₃ h₄
  have h' : y.toInt ≠ 0 := by simpa using mt BitVec.toInt_inj.mp hy
  have hn : y.setWidth 32 ≠ 0 := by intro he; simp [he] at h; omega
  have hm : x ≠ BitVec.intMin 64 := by intro he; simp [he, BitVec.toInt_intMin] at h₁
  have hm' : x.setWidth 32 ≠ BitVec.intMin 32 := by
    intro he
    simp [he, BitVec.toInt_intMin] at hx
    omega
  simp [divFits, hx, h, hm, hm']
  exact ⟨hy, hn⟩

theorem unsignedRange (x y : BitVec 64) (h₁ : x.toNat < 2^32) (h₂ : y.toNat < 2^32)
    (hy : y ≠ 0) : divFits false 32 (.val x) (.val y) := by
  have hn : y.setWidth 32 ≠ 0 := by
    intro he
    apply hy
    apply BitVec.eq_of_toNat_eq
    simpa [Nat.mod_eq_of_lt h₂] using congrArg BitVec.toNat he
  simp [divFits, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]
  exact ⟨hy, hn⟩

private theorem signRange (x : BitVec 64) (k : Nat) (hk : 0 < k) (hw : k ≤ 64)
    (h : Transfer.signBits (65-k) (.val x)) :
    -2^(k-1) ≤ x.toInt ∧ x.toInt < 2^(k-1) := by
  have eq : (x.setWidth k).signExtend 64 = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_setWidth,
      hi, hk, decide_true, Bool.true_and]
    by_cases lt : i < k
    · simp [lt]
    · simp [lt, h (k-1) (by omega) (by omega), h i hi (by omega)]
  have hi := congrArg BitVec.toInt eq
  rw [BitVec.toInt_signExtend_of_le hw] at hi
  rw [← hi]
  exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩

theorem signedMatcher (x y : BitVec 64) (a : Transfer.signBits 34 (.val x))
    (b : Transfer.signBits 33 (.val y)) (hy : y ≠ 0) :
    divFits true 32 (.val x) (.val y) := by
  have hx := signRange x 31 (by decide) (by decide) a
  have hb := signRange y 32 (by decide) (by decide) b
  exact signedRange x y hx.1 hx.2 hb.1 hb.2 hy

private theorem zeroHigh (x : BitVec 64) (a : Facts 64)
    (ax : a.Contains (.val x)) (ha : top a.zero 32) : x.toNat < 2^32 := by
  have eq : (x.setWidth 32).setWidth 64 = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases lt : i < 32
    · simp [lt, hi]
    · simp [lt, bitZero ax (topBit ha hi (by omega))]
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth_of_le (by decide)] at h
  exact h ▸ (x.setWidth 32).isLt

theorem unsignedMatcher (x y : BitVec 64) (a b : Facts 64)
    (ax : a.Contains (.val x)) (by' : b.Contains (.val y))
    (ha : top a.zero 32) (hb : top b.zero 32) (hy : y ≠ 0) :
    divFits false 32 (.val x) (.val y) :=
  unsignedRange x y (zeroHigh x a ax ha) (zeroHigh y b by' hb) hy

/-- The unsigned lowering takes the low half and merges each result with zero. -/
theorem unsignedHalves (e : Env) (i j : Nat) (paired paired' rem : Bool)
    (h : (Guard.divFits false 64 32 i j).holds e) :
    Refines ((Expr.division false paired rem (.input i) (.input j) : Expr 64).eval e)
      ((Pieces.more (Expr.division false paired' rem
        (.part (.input i : Expr 64) 0) (.part (.input j : Expr 64) 0) : Expr 32)
        (.last (.lit 0))).eval (w := 64) e) := by
  have high (q : Expr 32) :
      (Pieces.more q (.last (.lit 0))).eval (w := 64) e = (Expr.resize false q : Expr 64).eval e := by
    simp only [Expr.eval, Pieces.eval]
    cases q.eval e <;> simp [resizeVal]
  rw [high]
  have proof := narrowDiv e 64 32 i j false paired paired' rem (by decide) h
  simp only [Expr.eval] at proof ⊢
  simpa only [show ∀ v : Value 64, (extractBits 0 v : Value 32) = resizeVal false v by
    intro v; cases v <;> simp [extractBits, resizeVal]] using proof

end GMIR
