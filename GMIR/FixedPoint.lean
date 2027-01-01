import GMIR.BitOps

/-!
Fixed-point multiplication and division (Phase 2.7, B3).

A register of `w` bits with the scale `s` represents its integer divided by `2^s`.
The exact result, in units of the last place, is one fraction `n / d`:

    multiplication  x * y / 2^s          division  x * 2^s / y

LangRef.md, "Fixed Point Arithmetic Intrinsics", gives the other rules. The pin has
no separate text for the generic opcodes, and IRTranslator.cpp translates each
intrinsic to the opcode with the same name and scale.

* An inexact result is rounded up or down and the direction is unspecified. The
  error is less than one unit. `within_unit` proves that floor and ceiling are
  all the integers with this property, so `up` covers the complete set.
* A saturating operation clamps the rounded result.
* For the other operations, a result that does not fit is undefined behavior.
  `FixOp.runs` is the condition that there is none, and `Expr.traps` uses it for
  the divisions. The multiplications are also speculatable (Intrinsics.td), and
  the two statements do not agree. There `FixOp.value` gives poison in one reading
  and `FixOp.runs` decides in the other one (GMIR/Reading.lean).
* A zero divisor is undefined behavior, also with saturation.

If floor fits and ceiling does not (or the reverse), the pin does not say if the
result fits. `edge` selects the reading: with `edge` the result is the neighbour
that fits.
-/

namespace GMIR

structure FixOp where
  signed : Bool
  div : Bool
  sat : Bool
  deriving DecidableEq, Repr

def FixOp.name (op : FixOp) : String :=
  (if op.signed then "G_S" else "G_U") ++ (if op.div then "DIVFIX" else "MULFIX") ++ (if op.sat then "SAT" else "")

def FixOp.all : List FixOp :=
  [⟨true,false,false⟩, ⟨false,false,false⟩, ⟨true,false,true⟩, ⟨false,false,true⟩,
   ⟨true,true,false⟩, ⟨false,true,false⟩, ⟨true,true,true⟩, ⟨false,true,true⟩]

/-- The largest legal scale (Verifier.cpp): less than the width if signed, at most the width if unsigned. -/
def FixOp.scaleOK (op : FixOp) (w scale : Nat) : Bool :=
  if op.signed then decide (scale < w) else decide (scale ≤ w)

/-- The integer that a register holds. -/
def readInt {w : Nat} (signed : Bool) (x : BitVec w) : Int := if signed then x.toInt else x.toNat

def lowest (w : Nat) (signed : Bool) : Int := if signed then -(2 ^ (w - 1)) else 0
def highest (w : Nat) (signed : Bool) : Int := if signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1

/-- Floor or ceiling of `n / d`, for each sign of `d`. -/
def roundInt (up : Bool) (n d : Int) : Int := if up then -((-n).fdiv d) else n.fdiv d

/-- The exact result as a fraction over the integers of the operands. -/
def FixOp.ratio (op : FixOp) (scale : Nat) (x y : Int) : Int × Int :=
  if op.div then (x * 2 ^ scale, y) else (x * y, 2 ^ scale)

def FixOp.rounded (op : FixOp) (scale : Nat) (up : Bool) (x y : Int) : Int :=
  roundInt up (op.ratio scale x y).1 (op.ratio scale x y).2

def fitsIn (w : Nat) (signed : Bool) (r : Int) : Bool :=
  decide (lowest w signed ≤ r) && decide (r ≤ highest w signed)

/-- The result fits. With `edge`, one of the two neighbours fits. -/
def FixOp.fits (op : FixOp) (w scale : Nat) (edge up : Bool) (x y : Int) : Bool :=
  if edge then decide (op.rounded scale false x y ≤ highest w op.signed) &&
      decide (lowest w op.signed ≤ op.rounded scale true x y)
  else fitsIn w op.signed (op.rounded scale up x y)

/-- The result for one rounding direction. A zero divisor and a result that does not fit have no value. -/
def FixOp.value {w : Nat} (op : FixOp) (scale : Nat) (edge : Bool) :
    Value w → Value w → Value 1 → Value w
  | .val a, .val b, .val r =>
    let x := readInt op.signed a
    let y := readInt op.signed b
    let up := r == 1#1
    if op.div && y == 0 then .poison
    else
      let z := op.rounded scale up x y
      if op.sat then .val (BitVec.ofInt w (max (lowest w op.signed) (min z (highest w op.signed))))
      else if fitsIn w op.signed z then .val (BitVec.ofInt w z)
      else if edge && op.fits w scale true up x y then .val (BitVec.ofInt w (op.rounded scale (!up) x y))
      else .poison
  | _, _, _ => .poison

/-- The condition that the operation has no undefined behavior: a defined 1. A poison operand can be
    each value. Then the condition is 1 only if no value of the operand is a problem; the exact result
    is monotonic in each operand, so the two limits decide (`fits_between`). -/
def FixOp.runs {w : Nat} (op : FixOp) (scale : Nat) (edge : Bool) :
    Value w → Value w → Value 1 → Value 1
  | a, b, .val r =>
    let up := r == 1#1
    let limits := [lowest w op.signed, highest w op.signed]
    let xs := match a with | .val a => [readInt op.signed a] | .poison => limits
    let ok := fun (ys : List Int) => xs.all fun x => ys.all fun y => op.fits w scale edge up x y
    match b with
    | .val b =>
      let y := readInt op.signed b
      let good := !(op.div && y == 0) && (op.sat || ok [y])
      match a with
      | .val _ => .val (BitVec.ofBool good)
      | .poison => if good then .val 1 else .poison
    | .poison => if !op.div && (op.sat || ok limits) then .val 1 else .poison
  | _, _, .poison => .poison

/-- A defined 1. -/
def Value.isOne : Value 1 → Bool
  | .val x => x == 1#1
  | .poison => false

theorem Value.isOne_iff {x : Value 1} : x.isOne = true ↔ x = .val 1 := by
  cases x <;> simp [Value.isOne]

theorem Value.isOne_mono {x y : Value 1} (r : Refines x y) (h : x.isOne = true) : y.isOne = true := by
  cases x <;> cases y <;> simp_all [Value.isOne, Refines]

/-! ## The permitted set -/

theorem round_floor {n d : Int} (hd : 0 < d) :
    roundInt false n d * d ≤ n ∧ n < roundInt false n d * d + d := by
  have h := Int.mul_fdiv_add_fmod n d
  have a := Int.fmod_nonneg_of_pos n hd
  have b := Int.fmod_lt_of_pos n hd
  simp only [roundInt, Bool.false_eq_true, ite_false]
  rw [Int.mul_comm]
  omega

theorem round_ceil {n d : Int} (hd : 0 < d) :
    n ≤ roundInt true n d * d ∧ roundInt true n d * d < n + d := by
  have h := round_floor (n := -n) hd
  simp only [roundInt, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  rw [Int.neg_mul]
  omega

theorem round_neg (up : Bool) (n d : Int) : roundInt up (-n) (-d) = roundInt up n d := by
  have h : ∀ m k : Int, (-m).fdiv (-k) = m.fdiv k := fun m k => Int.neg_fdiv_neg m k
  cases up <;> simp only [roundInt, Bool.false_eq_true, ite_false, ite_true, h]

/-- The set of LangRef: `r` differs from `n / d` by less than one unit exactly if it is the
    floor or the ceiling. -/
theorem within_unit {n d : Int} (hd : d ≠ 0) (r : Int) :
    (r * d - n).natAbs < d.natAbs ↔ r = roundInt false n d ∨ r = roundInt true n d := by
  have pos : ∀ {n d : Int}, 0 < d →
      ((r * d - n).natAbs < d.natAbs ↔ r = roundInt false n d ∨ r = roundInt true n d) := by
    intro n d hd
    have f := round_floor (n := n) hd
    have c := round_ceil (n := n) hd
    generalize roundInt false n d = p at f ⊢
    generalize roundInt true n d = q at c ⊢
    constructor
    · intro h
      by_cases l : r * d ≤ n
      · left
        have a : r ≤ p := by
          have : r * d < (p + 1) * d := by rw [Int.add_mul]; omega
          have := Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hd)
          omega
        have b : p ≤ r := by
          have : p * d < (r + 1) * d := by rw [Int.add_mul]; omega
          have := Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hd)
          omega
        omega
      · right
        have a : r ≤ q := by
          have : r * d < (q + 1) * d := by rw [Int.add_mul]; omega
          have := Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hd)
          omega
        have b : q ≤ r := by
          have : q * d < (r + 1) * d := by rw [Int.add_mul]; omega
          have := Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hd)
          omega
        omega
    · rintro (rfl | rfl) <;> omega
  rcases Int.lt_or_gt_of_ne hd with h | h
  · have := pos (n := -n) (d := -d) (by omega)
    rw [round_neg, round_neg] at this
    rw [← this, Int.mul_neg]
    omega
  · exact pos h

/-- An exact result has no choice. -/
theorem round_exact {k d : Int} (hd : d ≠ 0) (up : Bool) : roundInt up (k * d) d = k := by
  have h := (within_unit (n := k * d) hd k).1 (by omega)
  have g := fun r => (within_unit (n := k * d) hd r).2
  have one : ∀ r, (r = roundInt false (k * d) d ∨ r = roundInt true (k * d) d) → r = k := by
    intro r hr
    have := g r hr
    rw [← Int.sub_mul, Int.natAbs_mul] at this
    have p : 0 < d.natAbs := by omega
    have : (r - k).natAbs < 1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := d.natAbs)
      omega
    omega
  cases up
  · exact one _ (.inl rfl)
  · exact one _ (.inr rfl)

/-- A multiplication with the scale zero has no choice. -/
theorem FixOp.rounded_scale_zero (signed sat up : Bool) (x y : Int) :
    (⟨signed, false, sat⟩ : FixOp).rounded 0 up x y = x * y := by
  have := round_exact (k := x * y) (d := 1) (by decide) up
  simpa [FixOp.rounded, FixOp.ratio] using this

/-! ## A poison operand -/

theorem round_mono {n m d : Int} (hd : 0 < d) (h : n ≤ m) (up : Bool) :
    roundInt up n d ≤ roundInt up m d := by
  cases up
  · have a := round_floor (n := n) hd
    have b := round_floor (n := m) hd
    have : roundInt false n d * d < (roundInt false m d + 1) * d := by rw [Int.add_mul]; omega
    have := Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hd)
    omega
  · have a := round_ceil (n := n) hd
    have b := round_ceil (n := m) hd
    have : roundInt true n d * d < (roundInt true m d + 1) * d := by rw [Int.add_mul]; omega
    have := Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hd)
    omega

/-- `x * k / d` is between its values at the limits of `x`. -/
theorem round_between {lo hi x k d : Int} (hd : d ≠ 0) (h : lo ≤ x) (g : x ≤ hi) (up : Bool) :
    (roundInt up (lo * k) d ≤ roundInt up (x * k) d ∧ roundInt up (x * k) d ≤ roundInt up (hi * k) d) ∨
    (roundInt up (hi * k) d ≤ roundInt up (x * k) d ∧ roundInt up (x * k) d ≤ roundInt up (lo * k) d) := by
  have pos : ∀ {k d : Int}, 0 < d →
      (∀ up, roundInt up (lo * k) d ≤ roundInt up (x * k) d ∧ roundInt up (x * k) d ≤ roundInt up (hi * k) d) ∨
      (∀ up, roundInt up (hi * k) d ≤ roundInt up (x * k) d ∧ roundInt up (x * k) d ≤ roundInt up (lo * k) d) := by
    intro k d hd
    rcases Int.le_total 0 k with s | s
    · exact .inl fun up => ⟨round_mono hd (Int.mul_le_mul_of_nonneg_right h s) up,
        round_mono hd (Int.mul_le_mul_of_nonneg_right g s) up⟩
    · exact .inr fun up => ⟨round_mono hd (Int.mul_le_mul_of_nonpos_right g s) up,
        round_mono hd (Int.mul_le_mul_of_nonpos_right h s) up⟩
  rcases Int.lt_or_gt_of_ne hd with n | p
  · have := pos (k := -k) (d := -d) (by omega)
    simp only [Int.mul_neg, round_neg] at this
    exact this.imp (· up) (· up)
  · exact (pos (k := k) p).imp (· up) (· up)

/-- If the result fits at both limits of `x`, it fits between them. -/
theorem fits_between {lo hi x k d L H : Int} (hd : d ≠ 0) (h : lo ≤ x) (g : x ≤ hi) (edge up : Bool)
    (ok : ∀ z, z = lo ∨ z = hi →
      if edge then roundInt false (z * k) d ≤ H ∧ L ≤ roundInt true (z * k) d
      else L ≤ roundInt up (z * k) d ∧ roundInt up (z * k) d ≤ H) :
    if edge then roundInt false (x * k) d ≤ H ∧ L ≤ roundInt true (x * k) d
    else L ≤ roundInt up (x * k) d ∧ roundInt up (x * k) d ≤ H := by
  have a := ok lo (.inl rfl)
  have b := ok hi (.inr rfl)
  cases edge
  · simp only [Bool.false_eq_true, ite_false] at a b ⊢
    rcases round_between (k := k) hd h g up with r | r <;> omega
  · simp only [ite_true] at a b ⊢
    constructor
    · rcases round_between (k := k) hd h g false with r | r <;> omega
    · rcases round_between (k := k) hd h g true with r | r <;> omega

theorem readInt_bounds {w : Nat} (signed : Bool) (x : BitVec w) :
    lowest w signed ≤ readInt signed x ∧ readInt signed x ≤ highest w signed := by
  cases signed
  · have := x.isLt
    simp only [lowest, highest, readInt, Bool.false_eq_true, ite_false]
    have : ((x.toNat : Nat) : Int) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.2 this
    simp only [Int.natCast_pow, Int.cast_ofNat_Int] at this
    omega
  · have a := BitVec.le_toInt x
    have b := BitVec.toInt_lt (x := x)
    simp only [lowest, highest, readInt, ite_true]
    omega

/-! ## Poison operands and refinement -/

section
variable {w : Nat} (op : FixOp) (scale : Nat) (edge : Bool)

theorem FixOp.value_left (b : Value w) (r : Value 1) : op.value scale edge .poison b r = .poison := by
  cases b <;> cases r <;> rfl

theorem FixOp.value_right (a : Value w) (r : Value 1) : op.value scale edge a .poison r = .poison := by
  cases a <;> cases r <;> rfl

theorem FixOp.value_choice (a b : Value w) : op.value scale edge a b .poison = .poison := by
  cases a <;> cases b <;> rfl

theorem FixOp.fits_left {op : FixOp} {scale : Nat} {edge up : Bool} {x y : Int}
    (hy : ¬(op.div = true ∧ y = 0)) (lo : lowest w op.signed ≤ x) (hi : x ≤ highest w op.signed)
    (h1 : op.fits w scale edge up (lowest w op.signed) y = true)
    (h2 : op.fits w scale edge up (highest w op.signed) y = true) : op.fits w scale edge up x y = true := by
  have p : (2 : Int) ^ scale ≠ 0 := Int.pow_ne_zero (by decide)
  have key := @fits_between (lowest w op.signed) (highest w op.signed) x
    (if op.div then 2 ^ scale else y) (if op.div then y else 2 ^ scale) (lowest w op.signed)
    (highest w op.signed) (by cases h : op.div <;> simp_all) lo hi edge up
  cases h : op.div <;> cases edge <;>
    simp_all [FixOp.fits, FixOp.rounded, FixOp.ratio, fitsIn]

theorem FixOp.fits_comm {op : FixOp} (mul : op.div = false) (up : Bool) (x y : Int) :
    op.fits w scale edge up x y = op.fits w scale edge up y x := by
  simp [FixOp.fits, FixOp.rounded, FixOp.ratio, mul, Int.mul_comm]

/-- The integers that decide an operand: its value, or the two limits for poison. -/
def operandInts (signed : Bool) : Value w → List Int
  | .val a => [readInt signed a]
  | .poison => [lowest w signed, highest w signed]

theorem FixOp.runs_one {op : FixOp} {scale : Nat} {edge : Bool} {a b : Value w} {r : BitVec 1} :
    op.runs scale edge a b (.val r) = .val 1 ↔
      (op.div = true → ∃ y, b = .val y ∧ readInt op.signed y ≠ 0) ∧
      (op.sat = true ∨ ∀ x ∈ operandInts op.signed a, ∀ y ∈ operandInts op.signed b,
        op.fits w scale edge (r == 1#1) x y = true) := by
  have bit : ∀ b : Bool, BitVec.ofBool b = 1#1 ↔ b = true := by decide
  cases a <;> cases b <;> simp [FixOp.runs, operandInts, bit] <;> cases op.div <;> cases op.sat <;> simp [and_assoc]

theorem FixOp.runs_poison {op : FixOp} {scale : Nat} {edge : Bool} {a b : Value w} {r : Value 1}
    (h : a = .poison ∨ b = .poison) : op.runs scale edge a b r = .poison ∨ op.runs scale edge a b r = .val 1 := by
  cases a <;> cases b <;> cases r <;> simp at h <;> simp only [FixOp.runs] <;> first | (split <;> simp) | simp

/-- If no value of a poison operand is a problem, each defined value is without one. -/
theorem FixOp.runs_mono {a a' b b' : Value w} {r r' : Value 1} (ha : Refines a a') (hb : Refines b b')
    (hr : Refines r r') : Refines (op.runs scale edge a b r) (op.runs scale edge a' b' r') := by
  have same : ∀ {v : Nat} {x y : Value v}, Refines x y → x = .poison ∨ x = y := by
    intro v x y h
    cases x <;> cases y <;> simp_all [Refines]
  have refl : ∀ {v : Nat} (x : Value v), Refines x x := by intro v x; cases x <;> simp [Refines]
  rcases same hr with e | e
  · subst e
    have : op.runs scale edge a b .poison = .poison := by cases a <;> cases b <;> rfl
    rw [this]; trivial
  subst e
  cases r with
  | poison =>
    have : op.runs scale edge a b .poison = .poison := by cases a <;> cases b <;> rfl
    rw [this]; trivial
  | val r =>
    by_cases p : a = .poison ∨ b = .poison
    · rcases FixOp.runs_poison (op := op) (scale := scale) (edge := edge) (r := .val r) p with e | e
      · rw [e]; trivial
      · rw [e]
        obtain ⟨div, fit⟩ := FixOp.runs_one.1 e
        have one : op.runs scale edge a' b' (.val r) = .val 1 := by
          refine FixOp.runs_one.2 ⟨fun d => ?_, fit.imp id fun fit => ?_⟩
          · obtain ⟨y, e, ne⟩ := div d
            subst e
            rcases same hb with h | h
            · cases h
            · exact ⟨y, h.symm, ne⟩
          · -- First the left operand, then the right one.
            have step : ∀ x ∈ operandInts op.signed a', ∀ y ∈ operandInts op.signed b,
                op.fits w scale edge (r == 1#1) x y = true := by
              rcases same ha with h | h
              · subst h
                cases a' with
                | poison => exact fit
                | val a' =>
                  intro x hx y hy
                  simp only [operandInts, List.mem_singleton] at hx
                  subst hx
                  refine FixOp.fits_left ?_ (readInt_bounds _ a').1 (readInt_bounds _ a').2
                    (fit _ (by simp [operandInts]) y hy) (fit _ (by simp [operandInts]) y hy)
                  rintro ⟨d, z⟩
                  obtain ⟨v, e, ne⟩ := div d
                  subst e
                  simp only [operandInts, List.mem_singleton] at hy
                  exact ne (hy.symm.trans z)
              · subst h; exact fit
            rcases same hb with h | h
            · subst h
              have mul : op.div = false := by
                cases d : op.div with
                | false => rfl
                | true => obtain ⟨_, e, _⟩ := div d; cases e
              cases b' with
              | poison => exact step
              | val b' =>
                intro x hx y hy
                simp only [operandInts, List.mem_singleton] at hy
                subst hy
                rw [FixOp.fits_comm scale edge mul]
                refine FixOp.fits_left (by simp [mul]) (readInt_bounds _ b').1 (readInt_bounds _ b').2 ?_ ?_
                · rw [FixOp.fits_comm scale edge mul]; exact step x hx _ (by simp [operandInts])
                · rw [FixOp.fits_comm scale edge mul]; exact step x hx _ (by simp [operandInts])
            · subst h; exact step
        rw [one]
        exact refl _
    · have ea : a = a' := (same ha).resolve_left fun h => p (.inl h)
      have eb : b = b' := (same hb).resolve_left fun h => p (.inr h)
      subst ea eb
      exact refl _

/-- The order of the factors of a product does not count. -/
theorem FixOp.runs_comm {op : FixOp} (mul : op.div = false) (a b : Value w) (r : Value 1) :
    op.runs scale edge a b r = op.runs scale edge b a r := by
  have one : ∀ (r : BitVec 1) (a b : Value w), op.runs scale edge a b (.val r) = .val 1 →
      op.runs scale edge b a (.val r) = .val 1 := by
    intro r a b h
    obtain ⟨_, fit⟩ := FixOp.runs_one.1 h
    refine FixOp.runs_one.2 ⟨fun d => by simp [mul] at d, fit.imp id fun fit x hx y hy => ?_⟩
    rw [FixOp.fits_comm scale edge mul]
    exact fit y hy x hx
  cases r with
  | poison => cases a <;> cases b <;> rfl
  | val r =>
    by_cases p : a = .poison ∨ b = .poison
    · by_cases h : op.runs scale edge a b (.val r) = .val 1
      · rw [h, one r a b h]
      · have h' : op.runs scale edge b a (.val r) ≠ .val 1 := fun g => h (one r b a g)
        rw [(FixOp.runs_poison p).resolve_right h, (FixOp.runs_poison p.symm).resolve_right h']
    · cases a <;> cases b <;> simp at p
      simp only [FixOp.runs, mul, Bool.false_and, Bool.not_false, Bool.true_and, List.all_cons, List.all_nil,
        Bool.and_true]
      rw [FixOp.fits_comm scale edge mul]
end

/-! ## Forms without a choice -/

/-- With the scale zero, a product is exact, so neither the direction nor `edge` counts. -/
theorem FixOp.value_scale_zero {w : Nat} {op : FixOp} (mul : op.div = false) (edge edge' : Bool)
    (a b : Value w) (r r' : BitVec 1) :
    op.value 0 edge a b (.val r) = op.value 0 edge' a b (.val r') := by
  obtain ⟨signed, div, sat⟩ := op
  subst mul
  cases a <;> cases b <;> try rfl
  simp only [FixOp.value, FixOp.rounded_scale_zero, FixOp.fits, fitsIn, Bool.false_and]
  cases edge <;> cases edge' <;> cases sat <;> simp <;> grind

/-- The order of the factors of a product does not count, for each scale. -/
theorem FixOp.value_comm {w : Nat} {signed sat : Bool} (scale : Nat) (edge : Bool) (a b : Value w) (r : Value 1) :
    FixOp.value ⟨signed, false, sat⟩ scale edge a b r = FixOp.value ⟨signed, false, sat⟩ scale edge b a r := by
  cases a <;> cases b <;> cases r <;>
    simp [FixOp.value, FixOp.fits, FixOp.rounded, FixOp.ratio, Int.mul_comm]

end GMIR
