import GMIR.FPArith
import GMIR.FPCompare

/-!
The eight minimum and maximum operations (Phase 2.9, B3, 29B12).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde. "Number" is an operand that is not a NaN.

| Opcode | One quiet NaN | One signaling NaN | Two NaNs | -0 and +0 |
| --- | --- | --- | --- | --- |
| `G_FMINNUM` | the number | see below | a NaN | see below |
| `G_FMINNUM_IEEE` | the number | a quiet NaN | a quiet NaN | ordered |
| `G_FMINIMUM` | a NaN | a NaN | a NaN | ordered |
| `G_FMINIMUMNUM` | the number | the number | a NaN | ordered |

The sources for `G_FMINNUM` and `G_FMAXNUM` do not agree:

* GenericOpcodes.td, line 915: for a NaN, "either signaling or quiet", the result is the number. The
  result for the two zeros "could be either".
* LangRef.md, `llvm.minnum`: a signaling NaN gives a NaN or the number. The zeros are ordered.
* `APFloat::minnum`, which folds the opcode: a signaling NaN gives a quiet NaN. The zeros are ordered.

The model selects none of them. `FPEnv.zeros` and `FPEnv.signaling` are the two open points. A claim
must hold for each value of the two, as for the extra NaN payloads.
-/

namespace GMIR

inductive FPExtreme where
  | minnum | maxnum | minnum_ieee | maxnum_ieee | minimum | maximum | minimumnum | maximumnum
  deriving DecidableEq, Repr

/-- The treatment of a NaN. -/
inductive FPNaNRule where
  | num | ieee | propagate | number
  deriving DecidableEq, Repr

namespace FPExtreme

def all : List FPExtreme := [minnum, maxnum, minnum_ieee, maxnum_ieee, minimum, maximum, minimumnum, maximumnum]

def name : FPExtreme → String
  | minnum => "minnum" | maxnum => "maxnum" | minnum_ieee => "minnum_ieee" | maxnum_ieee => "maxnum_ieee"
  | minimum => "minimum" | maximum => "maximum" | minimumnum => "minimumnum" | maximumnum => "maximumnum"

def key : FPExtreme → String
  | minnum => "G_FMINNUM" | maxnum => "G_FMAXNUM" | minnum_ieee => "G_FMINNUM_IEEE" | maxnum_ieee => "G_FMAXNUM_IEEE"
  | minimum => "G_FMINIMUM" | maximum => "G_FMAXIMUM" | minimumnum => "G_FMINIMUMNUM" | maximumnum => "G_FMAXIMUMNUM"

def isMax : FPExtreme → Bool
  | maxnum | maxnum_ieee | maximum | maximumnum => true
  | _ => false

def rule : FPExtreme → FPNaNRule
  | minnum | maxnum => .num
  | minnum_ieee | maxnum_ieee => .ieee
  | minimum | maximum => .propagate
  | minimumnum | maximumnum => .number

/-- The operation that LangRef.md refines into this one: "`llvm.minnum` can be refined into
    `llvm.minimumnum`, as the latter exhibits a subset of behaviors of the former". -/
def wider : FPExtreme → FPExtreme
  | minimumnum => minnum
  | maximumnum => maxnum
  | op => op

/-- The extra payloads. Those of `minimumnum` are also payloads of `minnum`. -/
def extra (op : FPExtreme) (env : FPEnv) (f : FPFormat) (xs : List Nat) (p : Nat) : Bool :=
  env.payloads (op.key ++ ":" ++ f.name) xs p && env.payloads (op.wider.key ++ ":" ++ f.name) xs p

end FPExtreme

namespace FPFormat
variable (f : FPFormat)

/-- The position of a pattern in the order of the values. -0 is directly below +0. -/
def place (x : Nat) : Int :=
  if f.sign x = 1 then -((x % 2 ^ (f.width - 1) : Nat) : Int) - 1 else ((x % 2 ^ (f.width - 1) : Nat) : Int)

/-- The lesser or the greater one of two operands that are not NaNs. -/
def pick (max : Bool) (x y : Nat) : Nat :=
  if max then if f.place x ≤ f.place y then y else x
  else if f.place x ≤ f.place y then x else y

end FPFormat

/-- The choice bits: those of a NaN result, and one bit that selects the number. -/
def FPExtreme.coins (f : FPFormat) : Nat := f.coins + 1

/-- One of the eight operations. `n = 0` gives the number for `minnum` and `maxnum`, if it is permitted. -/
def extremeRun (env : FPEnv) (op : FPExtreme) (f : FPFormat) (x y n : Nat) : Nat :=
  let quieted := if op.rule = .ieee then (f.nans [x, y]).map fun i => (1, i.2) else f.nans [x, y]
  let nan := nanResult f (op.extra env f [x, y]) quieted (n % 2 ^ f.coins)
  let one (m v : Nat) := match op.rule with
    | .propagate => nan
    | .number => v
    | .ieee => if f.quietBit m = 1 then v else nan
    | .num => if f.quietBit m = 1 then v else if env.signaling && n / 2 ^ f.coins % 2 == 1 then nan else v
  if f.isNaN x then if f.isNaN y then nan else one x y
  else if f.isNaN y then one y x
  else if op.rule = .num then
    if env.zeros && (f.isZero x && f.isZero y) && n % 2 == 1 then f.pick (!op.isMax) x y else f.pick op.isMax x y
  else f.pick op.isMax x y

/-! ## The order -/

namespace FPFormat
variable {f : FPFormat}

theorem pick_mem (max : Bool) (x y : Nat) : f.pick max x y = x ∨ f.pick max x y = y := by
  unfold pick; cases max <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split <;> simp

/-- The place has the order of the exact values, for each two patterns that are not NaNs. The two zeros
    have one value and two places. -/
theorem place_units (h : f.frac ≤ f.width - 1) {x y : Nat} (le : f.place x ≤ f.place y) :
    f.signedUnits x ≤ f.signedUnits y := by
  have a := units_at h x
  have b := units_at h y
  have zero : unitsAt f.frac 0 = 0 := by simp [unitsAt]
  have up := unitsAt_le (F := f.frac) (m := x % 2 ^ (f.width - 1)) (n := y % 2 ^ (f.width - 1))
  have down := unitsAt_le (F := f.frac) (m := y % 2 ^ (f.width - 1)) (n := x % 2 ^ (f.width - 1))
  unfold place at le
  unfold signedUnits
  rw [a, b]
  generalize x % 2 ^ (f.width - 1) = m at *
  generalize y % 2 ^ (f.width - 1) = n at *
  generalize unitsAt f.frac m = u at *
  generalize unitsAt f.frac n = v at *
  split at le <;> split at le <;> simp only [*, ite_true, ite_false] <;> omega

/-- 29B12: the result has the least or the greatest value. -/
theorem pick_units (h : f.frac ≤ f.width - 1) (x y : Nat) :
    (f.signedUnits (f.pick false x y) ≤ f.signedUnits x ∧ f.signedUnits (f.pick false x y) ≤ f.signedUnits y) ∧
    (f.signedUnits x ≤ f.signedUnits (f.pick true x y) ∧ f.signedUnits y ≤ f.signedUnits (f.pick true x y)) := by
  have a := place_units (f := f) (x := x) (y := y) h
  have b := place_units (f := f) (x := y) (y := x) h
  simp only [pick, Bool.false_eq_true, ite_false, ite_true]
  by_cases c : f.place x ≤ f.place y
  · simp only [c, ite_true]
    exact ⟨⟨Int.le_refl _, a c⟩, ⟨a c, Int.le_refl _⟩⟩
  · have d := b (by omega)
    simp only [c, ite_false]
    exact ⟨⟨d, Int.le_refl _⟩, ⟨Int.le_refl _, d⟩⟩

/-- 29B12: -0 is less than +0, in the two positions. -/
theorem pick_zeros : ∀ f ∈ all, f.pick false 0 (f.zero 1) = f.zero 1 ∧ f.pick false (f.zero 1) 0 = f.zero 1 ∧
    f.pick true 0 (f.zero 1) = 0 ∧ f.pick true (f.zero 1) 0 = 0 := by decide +kernel

theorem pick_self (max : Bool) (x : Nat) : f.pick max x x = x := by
  rcases pick_mem (f := f) max x x with h | h <;> exact h

end FPFormat

/-! ## The results for each kind of operands -/

theorem FPFormat.nans_le (f : FPFormat) (x y : Nat) : (f.nans [x, y]).length ≤ 2 := by
  rw [FPFormat.nans, List.length_map]
  exact List.length_filter_le _ _

private theorem ins_le (op : FPExtreme) (f : FPFormat) (x y : Nat) :
    (if op.rule = .ieee then (f.nans [x, y]).map fun i => (1, i.2) else f.nans [x, y]).length ≤ 2 := by
  split
  · rw [List.length_map]; exact f.nans_le x y
  · exact f.nans_le x y

private theorem size {f : FPFormat} (h : f ∈ FPFormat.all) :
    2 ^ f.coins = 2 ^ (f.frac - 1) * 8 ∧ 2 ≤ 2 ^ (f.frac - 1) ∧ f.frac ≤ f.width - 1 := by
  simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem coins_iff {f : FPFormat} {g : Nat → Nat} {P : Nat → Prop}
    (H : ∀ y, (∃ n, n < 2 ^ f.coins ∧ g n = y) ↔ P y) (y : Nat) :
    (∃ n, n < 2 ^ FPExtreme.coins f ∧ g (n % 2 ^ f.coins) = y) ↔ P y := by
  rw [← H]
  have pos : 0 < 2 ^ f.coins := Nat.two_pow_pos _
  constructor
  · rintro ⟨n, _, e⟩; exact ⟨n % 2 ^ f.coins, Nat.mod_lt _ pos, e⟩
  · rintro ⟨n, lt, e⟩
    refine ⟨n, ?_, by rw [Nat.mod_eq_of_lt lt]; exact e⟩
    rw [FPExtreme.coins, Nat.pow_succ]; omega

/-- Two numbers. For `minnum` and `maxnum` the two zeros are excluded. -/
theorem extremeRun_numbers (env : FPEnv) (op : FPExtreme) (f : FPFormat) {x y : Nat} (nx : f.isNaN x = false)
    (ny : f.isNaN y = false) (z : op.rule = .num → (f.isZero x && f.isZero y) = false) (n : Nat) :
    extremeRun env op f x y n = f.pick op.isMax x y := by
  by_cases r : op.rule = .num
  · simp only [extremeRun, nx, ny, z r, r, Bool.false_eq_true, Bool.and_false, Bool.false_and, ite_false, ite_true]
  · simp only [extremeRun, nx, ny, r, Bool.false_eq_true, ite_false]

/-- Two NaNs give a NaN, for each operation. The IEEE operations give a quiet one. -/
theorem extremeRun_both_iff {env : FPEnv} {op : FPExtreme} {f : FPFormat} (h : f ∈ FPFormat.all) {x y r : Nat}
    (nx : f.isNaN x = true) (ny : f.isNaN y = true) :
    (∃ n, n < 2 ^ FPExtreme.coins f ∧ extremeRun env op f x y n = r) ↔ NaNAllowed f (op.extra env f [x, y])
      (if op.rule = .ieee then (f.nans [x, y]).map fun i => (1, i.2) else f.nans [x, y]) r := by
  simp only [extremeRun, nx, ny, ite_true]
  refine coins_iff (g := fun n => nanResult f _ _ n) (fun y' => ?_) r
  rw [(size h).1]
  refine (nanAllowed_iff ?_).symm
  exact Nat.le_trans (ins_le op f x y) (size h).2.1

/-- One NaN `m` and the number `v`, in the two positions. -/
theorem extremeRun_one {env : FPEnv} {op : FPExtreme} {f : FPFormat} {m v : Nat} (nm : f.isNaN m = true)
    (nv : f.isNaN v = false) (n : Nat) :
    (op.rule = .number → extremeRun env op f m v n = v ∧ extremeRun env op f v m n = v) ∧
    (op.rule = .ieee ∨ op.rule = .num → f.quietBit m = 1 → extremeRun env op f m v n = v ∧ extremeRun env op f v m n = v) ∧
    (op.rule = .num → env.signaling = false → extremeRun env op f m v n = v ∧ extremeRun env op f v m n = v) := by
  refine ⟨fun r => ?_, fun r q => ?_, fun r s => ?_⟩
  · simp only [extremeRun, nm, nv, r, Bool.false_eq_true, ite_true, ite_false, and_self]
  · rcases r with r | r <;> simp only [extremeRun, nm, nv, r, q, Bool.false_eq_true, ite_true, ite_false, and_self]
  · simp only [extremeRun, nm, nv, r, s, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, ite_self, and_self]

/-- The operands for which each result is a NaN. -/
def FPExtreme.toNaN (op : FPExtreme) (f : FPFormat) (x y : Nat) : Prop :=
  f.isNaN x = true ∧ f.isNaN y = true ∨
  f.isNaN x = true ∧ f.isNaN y = false ∧ (op.rule = .propagate ∨ op.rule = .ieee ∧ f.quietBit x ≠ 1) ∨
  f.isNaN x = false ∧ f.isNaN y = true ∧ (op.rule = .propagate ∨ op.rule = .ieee ∧ f.quietBit y ≠ 1)

instance (op : FPExtreme) (f : FPFormat) (x y : Nat) : Decidable (op.toNaN f x y) := by
  unfold FPExtreme.toNaN; infer_instance

/-- Two NaNs. Also one NaN for `minimum` and `maximum`, and one signaling NaN for the IEEE operations. -/
theorem extremeRun_nan_iff {env : FPEnv} {op : FPExtreme} {f : FPFormat} (h : f ∈ FPFormat.all) {x y r : Nat}
    (nan : op.toNaN f x y) :
    (∃ n, n < 2 ^ FPExtreme.coins f ∧ extremeRun env op f x y n = r) ↔ NaNAllowed f (op.extra env f [x, y])
      (if op.rule = .ieee then (f.nans [x, y]).map fun i => (1, i.2) else f.nans [x, y]) r := by
  rcases nan with ⟨nx, ny⟩ | one
  · exact extremeRun_both_iff h nx ny
  have e : ∀ n, extremeRun env op f x y n = nanResult f (op.extra env f [x, y])
      (if op.rule = .ieee then (f.nans [x, y]).map fun i => (1, i.2) else f.nans [x, y]) (n % 2 ^ f.coins) := by
    intro n
    rcases one with ⟨a, b, c | ⟨c, d⟩⟩ | ⟨a, b, c | ⟨c, d⟩⟩ <;>
      simp only [extremeRun, *, Bool.false_eq_true, ite_true, ite_false]
  simp only [e]
  refine coins_iff (g := fun n => nanResult f _ _ n) (fun y' => ?_) r
  rw [(size h).1]
  refine (nanAllowed_iff ?_).symm
  exact Nat.le_trans (ins_le op f x y) (size h).2.1

/-! ## A NaN result is a NaN -/

theorem FPFormat.nan_isNaN {f : FPFormat} (h : f ∈ all) {s q p : Nat} (hs : s < 2) (hq : q < 2) (hp : p < 2 ^ (f.frac - 1))
    (ne : q = 0 → p ≠ 0) : f.isNaN (f.nan s q p) = true ∧ f.nan s q p < 2 ^ f.width ∧ f.quietBit (f.nan s q p) = q := by
  simp only [all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [half, bfloat, single, double, nan, encode, isNaN, exponent, fraction, quietBit, top, Nat.reducePow, Nat.reduceSub,
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hp ⊢ <;>
    refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- The fields of the NaN operands. -/
theorem FPFormat.nans_bound (f : FPFormat) {xs : List Nat} {i : Nat × Nat} (pos : 0 < f.frac) (mem : i ∈ f.nans xs) :
    i.1 < 2 ∧ i.2 < 2 ^ (f.frac - 1) := by
  simp only [nans, List.mem_map] at mem
  obtain ⟨x, _, rfl⟩ := mem
  have p : 0 < 2 ^ (f.frac - 1) := Nat.two_pow_pos _
  refine ⟨Nat.div_lt_of_lt_mul ?_, Nat.mod_lt _ p⟩
  have : 2 ^ (f.frac - 1) * 2 = 2 ^ f.frac := by rw [← Nat.pow_succ]; congr 1; omega
  rw [this]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem NaNAllowed.isNaN {f : FPFormat} (h : f ∈ FPFormat.all) {extra : Nat → Bool} {ins : List (Nat × Nat)}
    (ok : ∀ i ∈ ins, i.1 < 2 ∧ i.2 < 2 ^ (f.frac - 1)) {y : Nat} (a : NaNAllowed f extra ins y) :
    f.isNaN y = true ∧ y < 2 ^ f.width := by
  have p := Nat.two_pow_pos (f.frac - 1)
  cases a with
  | preferred hs => have := FPFormat.nan_isNaN h hs (by decide : 1 < 2) p (by simp); exact ⟨this.1, this.2.1⟩
  | quieting hs mem => have := FPFormat.nan_isNaN h hs (by decide : 1 < 2) (ok _ mem).2 (by simp); exact ⟨this.1, this.2.1⟩
  | unchanged hs mem ne => have := FPFormat.nan_isNaN h hs (ok _ mem).1 (ok _ mem).2 ne; exact ⟨this.1, this.2.1⟩
  | extra hs lt _ => have := FPFormat.nan_isNaN h hs (by decide : 1 < 2) lt (by simp); exact ⟨this.1, this.2.1⟩

private theorem frac_pos {f : FPFormat} (h : f ∈ FPFormat.all) : 0 < f.frac := by revert f; decide

private theorem ins_bound (op : FPExtreme) (f : FPFormat) (pos : 0 < f.frac) (x y : Nat) :
    ∀ i ∈ (if op.rule = .ieee then (f.nans [x, y]).map fun i => (1, i.2) else f.nans [x, y]),
      i.1 < 2 ∧ i.2 < 2 ^ (f.frac - 1) := by
  intro i mem
  split at mem
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 mem
    exact ⟨(by decide : 1 < 2), (f.nans_bound pos hj).2⟩
  · exact f.nans_bound pos mem

/-- The high bits of the number have no effect. -/
theorem extremeRun_mod (env : FPEnv) (op : FPExtreme) (f : FPFormat) (x y n : Nat) :
    extremeRun env op f x y (n % 2 ^ FPExtreme.coins f) = extremeRun env op f x y n := by
  have a : n % 2 ^ FPExtreme.coins f % 2 ^ f.coins = n % 2 ^ f.coins := by
    rw [FPExtreme.coins, Nat.pow_succ, Nat.mod_mul_right_mod]
  have b : n % 2 ^ FPExtreme.coins f / 2 ^ f.coins % 2 = n / 2 ^ f.coins % 2 := by
    rw [FPExtreme.coins, Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have c : n % 2 ^ FPExtreme.coins f % 2 = n % 2 := by
    rw [FPExtreme.coins, Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod]
  simp only [extremeRun, a, b, c]

theorem extremeRun_isNaN {env : FPEnv} {op : FPExtreme} {f : FPFormat} (h : f ∈ FPFormat.all) {x y : Nat}
    (nan : op.toNaN f x y) (n : Nat) :
    f.isNaN (extremeRun env op f x y n) = true ∧ extremeRun env op f x y n < 2 ^ f.width := by
  have pos := frac_pos h
  rw [← extremeRun_mod]
  exact ((extremeRun_nan_iff h nan).1 ⟨_, Nat.mod_lt _ (Nat.two_pow_pos _), rfl⟩).isNaN h (ins_bound op f pos x y)

/-- The choice 0 gives the number for `minnum` and `maxnum`, for each reading of the pin. -/
theorem extremeRun_num_zero (env : FPEnv) {op : FPExtreme} (r : op.rule = .num) {f : FPFormat} {m v : Nat}
    (nm : f.isNaN m = true) (nv : f.isNaN v = false) : extremeRun env op f m v 0 = v ∧ extremeRun env op f v m 0 = v := by
  have zero : (0 % 2 == 1) = false := rfl
  simp only [extremeRun, nm, nv, r, Nat.zero_div, zero, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, ite_self,
    and_self]

/-- The choice 0 gives the ordered zero, and also each other number. -/
theorem extremeRun_zero (env : FPEnv) (op : FPExtreme) (f : FPFormat) {x y : Nat} (nx : f.isNaN x = false)
    (ny : f.isNaN y = false) : extremeRun env op f x y 0 = f.pick op.isMax x y := by
  have zero : (0 % 2 == 1) = false := rfl
  simp only [extremeRun, nx, ny, zero, Bool.and_false, Bool.false_eq_true, ite_false, ite_self]

/-- 29B12: a NaN result of an IEEE operation is quiet, also for a signaling operand. -/
theorem extremeRun_ieee_quiet {env : FPEnv} {op : FPExtreme} {f : FPFormat} (h : f ∈ FPFormat.all) {x y : Nat}
    (r : op.rule = .ieee) (nan : op.toNaN f x y) (n : Nat) : f.quietBit (extremeRun env op f x y n) = 1 := by
  have pos := frac_pos h
  have p := Nat.two_pow_pos (f.frac - 1)
  rw [← extremeRun_mod]
  have a := (extremeRun_nan_iff (env := env) h nan).1 ⟨n % 2 ^ FPExtreme.coins f, Nat.mod_lt _ (Nat.two_pow_pos _), rfl⟩
  rw [ite_eq_left r] at a
  have fields : ∀ i ∈ (f.nans [x, y]).map fun i => (1, i.2), i.1 = 1 ∧ i.2 < 2 ^ (f.frac - 1) := by
    intro i mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 mem
    exact ⟨rfl, (f.nans_bound pos hj).2⟩
  generalize extremeRun env op f x y _ = y' at a
  cases a with
  | preferred s => exact (FPFormat.nan_isNaN h s (by decide) p (by simp)).2.2
  | quieting s m => exact (FPFormat.nan_isNaN h s (by decide) (fields _ m).2 (by simp)).2.2
  | unchanged s m ne =>
    obtain ⟨one, lt⟩ := fields _ m
    dsimp only at one lt
    exact (FPFormat.nan_isNaN h s (by omega) lt ne).2.2.trans one
  | extra s l _ => exact (FPFormat.nan_isNaN h s (by decide) l (by simp)).2.2

/-- Each result of `nanResult` for operands of the format is a NaN. -/
theorem nanResult_isNaN {f : FPFormat} (h : f ∈ FPFormat.all) (extra : Nat → Bool) (xs : List Nat) (n : Nat) :
    f.isNaN (nanResult f extra (f.nans xs) n) = true ∧ nanResult f extra (f.nans xs) n < 2 ^ f.width := by
  have pos : 0 < f.frac := by revert f; decide
  exact (nanResult_allowed f extra (f.nans xs) n).isNaN h fun i mem => f.nans_bound pos mem

end GMIR
