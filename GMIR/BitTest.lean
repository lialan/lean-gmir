import GMIR.Region

namespace GMIR

private theorem maskZeroIff {w : Nat} (x : BitVec w) (i : Nat) (h : i < w) :
    x &&& (1#w <<< i) = 0 ↔ x.getLsbD i = false := by
  constructor
  · intro hz
    have hi := congrArg (fun y : BitVec w => y.getLsbD i) hz
    simp [h] at hi
    exact hi
  · intro hz
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
    grind

/-- A zero or nonzero test of a single bit inside a zero-extended field
    observes the corresponding bit of the input. -/
theorem testField {w : Nat} (x : Value w) (off size bit : Nat) (inv : Bool)
    (range : off + size ≤ w) (inside : bit < size) :
    let pred := if inv then Pred.eq else Pred.ne
    Refines (compareVal pred (band (bitField false off size x) (.val (1#w <<< bit))) (.val 0))
      (compareVal pred (band x (.val (1#w <<< (off + bit)))) (.val 0)) := by
  cases x with
  | poison => cases inv <;> trivial
  | val x =>
    have h : (((x >>> off).setWidth size).setWidth w &&& (1#w <<< bit)) = 0 ↔
        x &&& (1#w <<< (off + bit)) = 0 := by
      rw [maskZeroIff _ _ (by omega), maskZeroIff _ _ (by omega)]
      simp [inside, show bit < w by omega]
    cases inv <;> simp [compareVal, band, bitField, strict, Refines] <;> grind

end GMIR
