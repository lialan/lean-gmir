import GMIR.Region

/-!
Bit-level composition (Phase 2.6, M02): `G_MERGE_VALUES`, `G_UNMERGE_VALUES`, `G_EXTRACT`, `G_INSERT`.

`GMIR/Region.lean` defines the values: `Pieces.eval` for a merge, `extractBits (k * w)` for part `k` of an unmerge
(`Expr.part`), `extractBits` for an extraction and `insertBits` for an insertion. Bit 0 is the least significant bit
and the first operand of a merge. Poison is a property of the whole value: one poison operand makes the result
poison, and each part of a poison value is poison. A scalar `G_BITCAST` is the copy of its operand
(`integration/region_program.py`) and has no expression.

This file gives the bit of each result (`getLsbD_insertWord`), the poison rules, and the round trips that hold for
each width. The proof tactic `fields` (`fields_theorem` in `integration/proof.py`) uses the rewrite lemmas.
-/

namespace GMIR

variable {w v u : Nat}

/-- The word of `G_INSERT`: the low `v` bits of `y` at bit `i` of `x`. -/
def insertWord (i : Nat) (x : BitVec w) (y : BitVec v) : BitVec w :=
  (x &&& ~~~((BitVec.allOnes v).setWidth w <<< i)) ||| (y.setWidth w <<< i)

theorem insertBits_val (i : Nat) (x : BitVec w) (y : BitVec v) :
    insertBits i (.val x) (.val y) = .val (insertWord i x y) := rfl

/-- `G_INSERT` is poison if the whole or the part is poison. -/
theorem insertBits_left (i : Nat) (y : Value v) : insertBits (w := w) i .poison y = .poison := by
  cases y <;> rfl

theorem insertBits_right (i : Nat) (x : Value w) : insertBits (v := v) i x .poison = .poison := by
  cases x <;> rfl

theorem extractBits_val (i : Nat) (x : BitVec w) :
    extractBits (v := v) i (.val x) = .val ((x >>> i).setWidth v) := rfl

theorem extractBits_poison (i : Nat) : extractBits (w := w) (v := v) i .poison = .poison := rfl

/-- Each bit of an insertion: from the part inside the field, from the whole outside it. -/
theorem getLsbD_insertWord (i : Nat) (x : BitVec w) (y : BitVec v) (k : Nat) :
    (insertWord i x y).getLsbD k =
      if i ≤ k ∧ k < i + v then decide (k < w) && y.getLsbD (k - i) else x.getLsbD k := by
  unfold insertWord
  by_cases hk : k < w
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hk]
    by_cases h : i ≤ k ∧ k < i + v
    · simp only [h, and_self, ite_true]
      have h1 : ¬ k < i := by omega
      have h2 : k - i < v := by omega
      have h3 : k - i < w := by omega
      simp [h1, h2, h3]
    · simp only [h, ite_false]
      by_cases h1 : k < i
      · simp [h1]
      · have h3 : v ≤ k - i := by omega
        simp [h1, h3]
  · rw [BitVec.getLsbD_of_ge _ k (by omega), BitVec.getLsbD_of_ge x k (by omega)]
    split <;> simp [hk]

/-- `getLsbD_insertWord` for the index notation, which `simp` prefers below the width. -/
theorem getElem_insertWord (i : Nat) (x : BitVec w) (y : BitVec v) (k : Nat) (hk : k < w) :
    (insertWord i x y)[k] = if i ≤ k ∧ k < i + v then y.getLsbD (k - i) else x[k] := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_insertWord, ← BitVec.getLsbD_eq_getElem]
  simp [hk]

/-! Rewrite lemmas without a `match`. The tactic `split` then finds the `if` of a poison condition (`choose`) also
inside an operand of a merge or a refinement, because no `match` stands above it. -/

/-- One step of a merge: the low part `a` of `v` bits under the rest. -/
def mergeStep (v : Nat) (a : Value v) (r : Value w) : Value w :=
  match a, r with
  | .val x, .val y => .val (x.setWidth w ||| (y <<< v))
  | _, _ => .poison

theorem Pieces.eval_more (e : Env) (a : Expr v) (rest : Pieces v) :
    (Pieces.more a rest).eval (w := w) e = mergeStep v (a.eval e) (rest.eval (w := w) e) := by
  simp only [Pieces.eval]
  cases a.eval e <;> cases rest.eval (w := w) e <;> rfl

theorem Pieces.eval_last (e : Env) (a : Expr v) :
    (Pieces.last a).eval (w := w) e = resizeVal false (a.eval e) := by
  simp only [Pieces.eval]

theorem mergeStep_val (x : BitVec v) (y : BitVec w) :
    mergeStep v (.val x) (.val y) = .val (x.setWidth w ||| (y <<< v)) := rfl

theorem mergeStep_left (r : Value w) : mergeStep v .poison r = .poison := rfl

theorem mergeStep_right (a : Value v) : mergeStep (w := w) v a .poison = .poison := by
  cases a <;> rfl

theorem resizeVal_val (s : Bool) (x : BitVec v) :
    resizeVal (w := w) s (.val x) = .val (if s then x.signExtend w else x.setWidth w) := rfl

theorem resizeVal_poison (s : Bool) : resizeVal (v := v) (w := w) s .poison = .poison := rfl

theorem refines_poison (y : Value w) : Refines .poison y = True := by
  cases y <;> rfl

theorem refines_val (a b : BitVec w) : Refines (.val a) (.val b) = (a = b) := rfl

theorem refines_val_poison (a : BitVec w) : Refines (.val a) .poison = False := rfl

/-! Round trips that hold at each width. A merge has one value; its parts share the poison of the whole. -/

/-- D14: an extraction of an inserted field gives the field. -/
theorem extract_insert (i : Nat) (x : Value w) (y : Value v) (h : i + v ≤ w) :
    Refines (extractBits (v := v) i (insertBits i x y)) y := by
  cases x <;> cases y <;> simp only [insertBits_left, insertBits_right, extractBits_poison,
    refines_poison, insertBits_val, extractBits_val, refines_val]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, getLsbD_insertWord]
  have h1 : i ≤ i + k ∧ i + k < i + v := by omega
  have h2 : i + k < w := by omega
  simp [hk, h1, h2]

/-- D15: an extraction of bits outside the inserted field reads the old value. -/
theorem extract_insert_outside (i j : Nat) (x : Value w) (y : Value v)
    (h : j + u ≤ i ∨ i + v ≤ j) :
    Refines (extractBits (v := u) j (insertBits i x y)) (extractBits (v := u) j x) := by
  cases x <;> cases y <;> simp only [insertBits_left, insertBits_right, extractBits_poison,
    refines_poison, insertBits_val, extractBits_val, refines_val]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, getLsbD_insertWord]
  have h1 : ¬ (i ≤ j + k ∧ j + k < i + v) := by omega
  simp [h1]

/-- Reassemble both halves of one value, preserving poison. -/
theorem joinParts {m n : Nat} (a : Value n) (h : n = m + m) :
    mergeStep m (extractBits (0 * m) a) (resizeVal false (extractBits (v := m) (1 * m) a)) = a := by
  cases a with
  | poison => rfl
  | val x =>
    simp only [extractBits_val, resizeVal, mergeStep_val, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, hi]
    grind

/-- `joinParts` with the literal widths of a value in two registers. -/
theorem joinWords (a : Value 64) : mergeStep 32 (extractBits 0 a) (resizeVal false (extractBits (v := 32) 32 a)) = a :=
  joinParts a rfl

/-- `joinParts` with the literal widths of two 16-bit values in one register. -/
theorem joinHalfwords (a : Value 32) :
    mergeStep 16 (extractBits 0 a) (resizeVal false (extractBits (v := 16) 16 a)) = a :=
  joinParts a rfl

/-- The low part of a merge is the first operand, or poison if one of the operands is poison. -/
theorem lowPart {m n : Nat} (a b : Value m) (h : n = m + m) :
    Refines (extractBits 0 (mergeStep (w := n) m a (resizeVal false b))) a := by
  cases a <;> cases b <;> try exact True.intro
  simp only [extractBits_val, resizeVal, mergeStep_val, Bool.false_eq_true, ↓reduceIte, Refines]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]
  grind

/-- The high part of a merge is the last operand, or poison if one of the operands is poison. -/
theorem highPart {m n : Nat} (a b : Value m) (h : n = m + m) :
    Refines (extractBits m (mergeStep (w := n) m a (resizeVal false b))) b := by
  cases a <;> cases b <;> try exact True.intro
  simp only [extractBits_val, resizeVal, mergeStep_val, Bool.false_eq_true, ↓reduceIte, Refines]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]
  grind

/-- D11: the parts of an unmerge, merged again, give the value. -/
theorem merge_parts (a : Expr (2 * w)) (e : Env) :
    (Expr.merge (.more (.part a 0 : Expr w) (.last (.part a 1))) : Expr (2 * w)).eval e = a.eval e := by
  simp only [Expr.eval, Pieces.eval_more, Pieces.eval_last]
  exact joinParts _ (Nat.two_mul w)

/-- Encoding a predicate as zero or one preserves poison. -/
theorem selectBit {w : Nat} (c : Value 1) :
    choose c (.val 1#w) (.val 0#w) = resizeVal false c := by
  cases c with
  | poison => rfl
  | val x =>
    have h : x = 0 ∨ x = 1 := by revert x; decide +kernel
    rcases h with rfl | rfl <;> simp [choose, resizeVal]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, BitVec.getLsbD_one]

/-- A nonzero test of the masked low bit implements truncation to i1. -/
theorem testLowBit {w : Nat} (a : Value w) (hw : 0 < w) :
    compareVal .ne (band a (.val 1#w)) (.val 0#w) = resizeVal false a := by
  cases a with
  | poison => rfl
  | val x =>
    simp only [compareVal, band, strict, resizeVal, Bool.false_eq_true, ↓reduceIte, Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    have hz : x &&& 1#w = 0#w ↔ x.getLsbD 0 = false := by
      constructor
      · intro h
        have hh := congrArg (fun y : BitVec w => y.getLsbD 0) h
        simpa [hw] using hh
      · intro h
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        by_cases j = 0 <;> simp_all
    simp
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq]
    rw [hz]
    simp

/-- A word carrying a zero-extended flag can be narrowed without inspecting it. -/
theorem narrowFlag {w : Nat} (a : Value 1) (hw : 0 < w) :
    resizeVal false (resizeVal (w := w) false a) = a := by
  cases a with
  | poison => rfl
  | val x =>
    simp only [resizeVal, Bool.false_eq_true, ↓reduceIte, Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < w by omega]

theorem narrowMaskedFlag (a : Value w) :
    resizeVal (w := 1) false (band a (.val 1#w)) = resizeVal false a := by
  cases a with
  | poison => rfl
  | val x =>
    simp only [resizeVal, band, strict, Bool.false_eq_true, ↓reduceIte, Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    by_cases h : 0 < w
    · simp [h]
    · have : w = 0 := by omega
      subst w
      simp

theorem narrowXorFlag (a b : Value w) :
    resizeVal (w := 1) false (bxor a b) = bxor (resizeVal false a) (resizeVal false b) := by
  cases a <;> cases b <;> simp [resizeVal, bxor, strict]

theorem narrowResizeFlag (a : Value v) (hw : 0 < w) :
    resizeVal (w := 1) false (resizeVal (w := w) false a) = resizeVal false a := by
  cases a with
  | poison => rfl
  | val x =>
    simp only [resizeVal, Bool.false_eq_true, ↓reduceIte, Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < w by omega]

theorem narrowSelectFlag (c : Value 1) (a b : Value w) :
    resizeVal (w := 1) false (choose c a b) =
      choose c (resizeVal false a) (resizeVal false b) := by
  cases c with
  | poison => rfl
  | val x => simp only [choose]; split <;> rfl

/-- The high bits of a defined choice cannot affect bit zero. -/
theorem narrowCoinFlag (a coin : Value w) (mask : BitVec w)
    (hc : (coin != .poison) = true) (hm : mask.getLsbD 0 = false) :
    resizeVal (w := 1) false (bor a (band coin (.val mask))) = resizeVal false a := by
  cases coin with
  | poison => contradiction
  | val x =>
    cases a with
    | poison => rfl
    | val y =>
      simp only [resizeVal, bor, band, strict, Bool.false_eq_true, ↓reduceIte, Value.val.injEq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simp [hm]

/-- Both halves must use the same condition and the same two source words. -/
theorem joinSelect {m n : Nat} (c : Value 1) (a b : Value n) (h : n = m + m) :
    mergeStep m (choose c (extractBits (0 * m) a) (extractBits (0 * m) b))
      (resizeVal false (choose c (extractBits (v := m) (1 * m) a) (extractBits (1 * m) b))) =
    choose c a b := by
  cases c with
  | poison => rfl
  | val x =>
    simp only [choose]
    split <;> exact joinParts _ h

/-- A sign bit in the upper half leaves the low half unchanged. -/
theorem joinSign {m n k : Nat} (a : Value n) (h : n = m + m) (hk : 0 < k) (hl : k ≤ m) :
    mergeStep m (extractBits (0 * m) a)
      (resizeVal (w := n) false (resizeVal (w := m) true
        (resizeVal (w := k) false (extractBits (v := m) (1 * m) a)))) =
    resizeVal true (resizeVal (w := m + k) false a) := by
  cases a with
  | poison => rfl
  | val x =>
    simp only [extractBits_val, resizeVal, mergeStep_val, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, hi]
    grind

/-- D12 and D18: a part of a merge gives the operand, or poison if another operand is poison. -/
theorem part_merge (a b : Expr w) (e : Env) (k : Nat) (hk : k < 2) :
    Refines ((Expr.part (.merge (.more a (.last b)) : Expr (2 * w)) k : Expr w).eval e)
      (if k = 0 then a.eval e else b.eval e) := by
  simp only [Expr.eval, Pieces.eval]
  cases ha : a.eval e with
  | poison => simp [extractBits_poison, Refines]
  | val x =>
    cases hb : b.eval e with
    | poison => simp [extractBits_poison, resizeVal, Refines]
    | val y =>
      simp only [resizeVal, extractBits_val]
      by_cases h0 : k = 0
      · subst h0
        simp only [ite_true, Refines]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have h2 : i < 2 * w := by omega
        simp [hi, h2]
      · have h1 : k = 1 := by omega
        subst h1
        simp only [Nat.one_ne_zero, ite_false, Refines]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have h2 : ¬ w + i < w := by omega
        have h3 : w + i < 2 * w := by omega
        have h4 : i < 2 * w := by omega
        simp [hi, h2, h3, h4]

end GMIR
