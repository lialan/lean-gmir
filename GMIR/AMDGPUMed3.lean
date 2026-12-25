import GMIR.AMDGPUGMIR

namespace GMIR.AMDGPUGMIR

variable {w : Nat}

def minOp (signed : Bool) : Op := if signed then .smin else .umin
def maxOp (signed : Bool) : Op := if signed then .smax else .umax

/-- Each argument is the value chosen at the original instruction. -/
def median (signed : Bool) (a b c : Value w) : Value w :=
  let low := (minOp signed).eval a b
  let high := (maxOp signed).eval a b
  (maxOp signed).eval low ((minOp signed).eval high c)

theorem median_poison (s : Bool) (a b c : Value w) :
    median s a b c = .poison ↔ a = .poison ∨ b = .poison ∨ c = .poison := by
  cases s <;> cases a <;> cases b <;> cases c <;>
    simp [median, minOp, maxOp, Op.eval, strict]

/-- Use a single order throughout each statement, including the premise. -/
def ordered (signed : Bool) (a b : BitVec w) : Prop :=
  if signed then a.toInt ≤ b.toInt else a.toNat ≤ b.toNat

local macro "median_order" : tactic =>
  `(tactic| first
    | (refine congrArg Value.val (BitVec.eq_of_toInt_eq ?_)
       simp only [smin_toInt, smax_toInt]
       omega)
    | (refine congrArg Value.val (BitVec.eq_of_toNat_eq ?_)
       simp only [umin_toNat, umax_toNat]
       omega))

/-- The median reaches a threshold exactly when at least two inputs do. -/
theorem median_threshold (s : Bool) (a b c : BitVec w) :
    ∃ m, median s (.val a) (.val b) (.val c) = .val m ∧
      ∀ p, ordered s p m ↔ (ordered s p a ∧ ordered s p b) ∨
        (ordered s p a ∧ ordered s p c) ∨ (ordered s p b ∧ ordered s p c) := by
  cases s <;> refine ⟨_, rfl, ?_⟩ <;> intro p
  · simp only [ordered, Bool.false_eq_true, ↓reduceIte, umin_toNat, umax_toNat]
    omega
  · simp only [ordered, ↓reduceIte, smin_toInt, smax_toInt]
    omega

/-- The two adjacent transpositions generate every permutation. -/
theorem median_swap (s : Bool) (a b c : Value w) :
    median s a b c = median s b a c ∧ median s a b c = median s a c b := by
  cases a <;> cases b <;> cases c <;> cases s <;> constructor <;> first | rfl | median_order

theorem median_reverse (s : Bool) (a b c : Value w) :
    median s a b c = median s c b a :=
  (median_swap s a b c).1.trans ((median_swap s b a c).2.trans (median_swap s b c a).1)

theorem median_middle (s : Bool) (a b c : BitVec w)
    (ab : ordered s a b) (bc : ordered s b c) :
    median s (.val a) (.val b) (.val c) = .val b := by
  cases s <;> simp [ordered] at ab bc <;> median_order

theorem median_repeat (s : Bool) (x y : BitVec w) :
    median s (.val x) (.val y) (.val x) = .val x ∧
    median s (.val y) (.val x) (.val x) = .val x := by
  cases s <;> constructor <;> median_order

theorem median_clamp (s : Bool) (x : Value w) (lo hi : BitVec w) (h : ordered s lo hi) :
    median s x (.val lo) (.val hi) =
      (minOp s).eval ((maxOp s).eval x (.val lo)) (.val hi) ∧
    median s x (.val lo) (.val hi) =
      (maxOp s).eval ((minOp s).eval x (.val hi)) (.val lo) := by
  cases x with
  | poison => cases s <;> constructor <;> rfl
  | val x => cases s <;> simp [ordered] at h <;> constructor <;> median_order

/-- Fold the exact generic expressions before trying any ordered clamp. -/
theorem smed_network (a b c : Value w) :
    Op.smax.eval (Op.smin.eval a b) (Op.smin.eval (Op.smax.eval a b) c) = median true a b c := rfl

theorem umed_network (a b c : Value w) :
    Op.umax.eval (Op.umin.eval a b) (Op.umin.eval (Op.umax.eval a b) c) = median false a b c := rfl

theorem smed_clamp (x : Value w) (lo hi : BitVec w) (h : lo.toInt ≤ hi.toInt) :
    Op.smin.eval (Op.smax.eval x (.val lo)) (.val hi) = median true x (.val lo) (.val hi) ∧
    Op.smax.eval (Op.smin.eval x (.val hi)) (.val lo) = median true x (.val lo) (.val hi) := by
  have eq := median_clamp true x lo hi h
  exact ⟨eq.1.symm, eq.2.symm⟩

theorem umed_clamp (x : Value w) (lo hi : BitVec w) (h : lo.toNat ≤ hi.toNat) :
    Op.umin.eval (Op.umax.eval x (.val lo)) (.val hi) = median false x (.val lo) (.val hi) ∧
    Op.umax.eval (Op.umin.eval x (.val hi)) (.val lo) = median false x (.val lo) (.val hi) := by
  have eq := median_clamp false x lo hi h
  exact ⟨eq.1.symm, eq.2.symm⟩

theorem median_extremes (x : BitVec w) (hw : w = 16 ∨ w = 32) :
    median true (.val x) (.val (BitVec.intMin w)) (.val (BitVec.intMax w)) = .val x ∧
    median false (.val x) (.val 0) (.val (BitVec.allOnes w)) = .val x := by
  constructor
  · rw [(median_swap ..).1]
    apply median_middle
    · simpa [ordered, BitVec.toInt_intMin_of_pos (show 0 < w by omega)] using BitVec.le_toInt x
    · simpa [ordered, BitVec.toInt_intMax] using BitVec.toInt_le (x := x)
  · rw [(median_swap ..).1]
    apply median_middle <;> simp [ordered, BitVec.toNat_allOnes] <;> omega

/-- The sign bit alone and zero have opposite orders. A signed clamp
    premise cannot justify an unsigned fold. -/
theorem median_sign_bit (hw : w = 16 ∨ w = 32) :
    let sign := BitVec.intMin w
    ordered true sign 0 ∧ ¬ ordered false sign 0 ∧
    median true (.val sign) (.val 0) (.val 1) = .val 0 ∧
    median false (.val sign) (.val 0) (.val 1) = .val 1 := by
  rcases hw with rfl | rfl <;> simp only [ordered, ↓reduceIte, Bool.false_eq_true] <;> decide +kernel

/-- Check the actual four instructions and preserve every other location.
    The three original register numbers need not be distinct. -/
theorem median_steps (s : Bool) (w a b c l h t dst : Nat)
    (_width : w = 16 ∨ w = 32)
    (fresh : [l, h, t, dst].Nodup ∧ l ∉ [a, b, c] ∧ h ∉ [a, b, c] ∧ t ∉ [a, b, c]) :
    PureExpansion (if s then "G_AMDGPU_SMED3" else "G_AMDGPU_UMED3") w dst [l, h, t]
      (fun r => median s (r w a) (r w b) (r w c))
      [⟨w, l, .bin (minOp s) (.input a) (.input b)⟩,
       ⟨w, h, .bin (maxOp s) (.input a) (.input b)⟩,
       ⟨w, t, .bin (minOp s) (.input h) (.input c)⟩,
       ⟨w, dst, .bin (maxOp s) (.input l) (.input t)⟩] := by
  constructor
  intro r
  simp at fresh
  let low := (minOp s).eval (r w a) (r w b)
  let high := (maxOp s).eval (r w a) (r w b)
  let u := ((r.set w l low).set w h high).set w t ((minOp s).eval high (r w c))
  refine ⟨u.set w dst (median s (r w a) (r w b) (r w c)), ?_, Regs.set_same .., ?_⟩
  · simp (disch := grind) only [execInsts, Inst.exec, Expr.traps, Expr.eval, Regs.env,
      Bool.false_eq_true, ↓reduceIte, Regs.set_same, Regs.set_other, u, low, high, median]
  · intro v i hi
    simp at hi
    simp (disch := grind) only [u, Regs.set_other]

end GMIR.AMDGPUGMIR
