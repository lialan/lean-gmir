import GMIR.FPExtreme
import GMIR.FPFused

/-!
The operations of B3 with a site: the eight minimum and maximum operations and G_FMA (Phase 2.9, 29B10 to 29B13).

`FPWide` is one type for them, so that a function has one set of rules (GMIR/FPWideRules.lean) and one symbolic result
(GMIR/FPRefute.lean). An operation with two operands has its second operand two times.

`FPWide.outcomes` lists the results of one choice for ALL readings of the open points of the pin (`FPEnv.zeros`,
`FPEnv.signaling`, `FPEnv.doubled`). An outcome is a value, or `none` for a NaN of the operands `ins`. `run_outcome` proves
that each environment has one of them. So a proof and a refutation that use the whole list hold for each reading.

G_FMAD is not here. It is the two operations of its text (`fmad_steps` in GMIR/FPWideRules.lean).
-/

namespace GMIR

inductive FPWide where
  | extreme (op : FPExtreme) (f : FPFormat)
  | fma (f : FPFormat)
  deriving DecidableEq

namespace FPWide

def format : FPWide → FPFormat
  | extreme _ f | fma f => f

def name : FPWide → String
  | extreme op _ => op.name | fma _ => "fma"

def key : FPWide → String
  | extreme op f => op.key ++ ":" ++ f.name | fma f => "G_FMA:" ++ f.name

def coins : FPWide → Nat
  | extreme _ f => FPExtreme.coins f | fma f => f.coins

def run (env : FPEnv) : FPWide → Nat → Nat → Nat → Nat → Nat
  | extreme op f, x, y, _, n => extremeRun env op f x y n
  | fma f, x, y, z, n => fmaRun env f x y z n

end FPWide

/-! ## Results for each reading -/

/-- A NaN with its quiet bit. Other patterns do not change. -/
def FPFormat.quieten (f : FPFormat) (x : Nat) : Nat := if f.isNaN x then f.nan (f.sign x) 1 (f.payload x) else x

/-- The operands whose NaNs the operation can return. An IEEE operation first makes them quiet. -/
def FPWide.ins : FPWide → Nat → Nat → Nat → List Nat
  | .extreme op f, x, y, _ => if op.rule = .ieee then [f.quieten x, f.quieten y] else [x, y]
  | .fma _, x, y, z => [x, y, z]

/-- One NaN `m` and the number `v`. -/
def FPExtreme.single (op : FPExtreme) (f : FPFormat) (high : Bool) (m v : Nat) : List (Option Nat) :=
  match op.rule with
  | .propagate => [none]
  | .number => [some v]
  | .ieee => if f.quietBit m = 1 then [some v] else [none]
  | .num => if f.quietBit m = 1 then [some v] else if high then [some v, none] else [some v]

/-- `low` and `high` are the two bits of the choice that select a number. -/
def FPWide.outcomes (low high : Bool) : FPWide → Nat → Nat → Nat → List (Option Nat)
  | .extreme op f, x, y, _ =>
    if f.isNaN x then if f.isNaN y then [none] else op.single f high x y
    else if f.isNaN y then op.single f high y x
    else if op.rule = .num ∧ (f.isZero x && f.isZero y) = true ∧ low = true then
      [some (f.pick op.isMax x y), some (f.pick (!op.isMax) x y)]
    else [some (f.pick op.isMax x y)]
  | .fma f, x, y, z =>
    if f.isNaN x || f.isNaN y || f.isNaN z then [none] else [fmaValue false f x y z, fmaValue true f x y z]

/-- The result for an outcome. `extra` are the extra payloads of the target. -/
def outcomeResult (f : FPFormat) (extra : Nat → Bool) (ins : List Nat) (n : Nat) (v : Option Nat) : Nat :=
  match v with
  | some r => r
  | none => nanResult f extra (f.nans ins) n

/-- The extra payloads of the operation. -/
def FPWide.extra (env : FPEnv) : FPWide → Nat → Nat → Nat → Nat → Bool
  | .extreme op f, x, y, _ => op.extra env f [x, y]
  | .fma f, x, y, z => env.extra ("G_FMA:" ++ f.name) [x, y, z]

theorem FPFormat.nan_payload {f : FPFormat} (h : f ∈ all) {s q p : Nat} (hp : p < 2 ^ (f.frac - 1)) :
    f.payload (f.nan s q p) = p := by
  simp only [all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [half, bfloat, single, double, nan, encode, payload, fraction, top, Nat.reducePow, Nat.reduceSub] at hp ⊢ <;>
    omega

theorem FPFormat.quieten_fields {f : FPFormat} (h : f ∈ all) {x : Nat} (n : f.isNaN x = true) :
    f.isNaN (f.quieten x) = true ∧ f.quietBit (f.quieten x) = 1 ∧ f.payload (f.quieten x) = f.payload x := by
  have hs : f.sign x < 2 := Nat.mod_lt _ (by decide)
  have hp : f.payload x < 2 ^ (f.frac - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have a := nan_isNaN h hs (by decide : 1 < 2) hp (by simp)
  rw [quieten, ite_eq_left n]
  exact ⟨a.1, a.2.2, nan_payload h hp⟩

theorem FPFormat.nans_quieten {f : FPFormat} (h : f ∈ all) : ∀ xs : List Nat,
    (f.nans xs).map (fun i => (1, i.2)) = f.nans (xs.map f.quieten)
  | [] => rfl
  | x :: xs => by
    have ih := nans_quieten h xs
    simp only [nans] at ih
    cases n : f.isNaN x with
    | true =>
      obtain ⟨a, b, c⟩ := quieten_fields h n
      simp only [nans, List.map_cons, List.filter_cons, n, a, ite_true, b, c, ih]
    | false =>
      have e : f.quieten x = x := by rw [quieten, n]; rfl
      simp only [nans, List.map_cons, List.filter_cons, n, e, Bool.false_eq_true, ite_false, ih]

private theorem extreme_ins {op : FPExtreme} {f : FPFormat} (h : f ∈ FPFormat.all) (x y z : Nat) :
    (if op.rule = .ieee then (f.nans [x, y]).map fun i => (1, i.2) else f.nans [x, y]) =
      f.nans ((FPWide.extreme op f).ins x y z) := by
  show _ = f.nans (if op.rule = .ieee then [f.quieten x, f.quieten y] else [x, y])
  split
  · exact FPFormat.nans_quieten h [x, y]
  · rfl

/-- The result of one NaN `m` and the number `v`, if `nan` is the NaN result. -/
private def oneResult (op : FPExtreme) (f : FPFormat) (signaling high : Bool) (nan m v : Nat) : Nat :=
  match op.rule with
  | .propagate => nan
  | .number => v
  | .ieee => if f.quietBit m = 1 then v else nan
  | .num => if f.quietBit m = 1 then v else if signaling && high then nan else v

private theorem extremeRun_eq (env : FPEnv) {op : FPExtreme} {f : FPFormat} (h : f ∈ FPFormat.all) (x y z n : Nat) :
    extremeRun env op f x y n =
      let nan := nanResult f (op.extra env f [x, y]) (f.nans ((FPWide.extreme op f).ins x y z)) (n % 2 ^ f.coins)
      if f.isNaN x then if f.isNaN y then nan else oneResult op f env.signaling (n / 2 ^ f.coins % 2 == 1) nan x y
      else if f.isNaN y then oneResult op f env.signaling (n / 2 ^ f.coins % 2 == 1) nan y x
      else if op.rule = .num then
        if env.zeros && (f.isZero x && f.isZero y) && n % 2 == 1 then f.pick (!op.isMax) x y else f.pick op.isMax x y
      else f.pick op.isMax x y := by
  rw [← extreme_ins h x y z]
  rfl

private theorem one_outcome (op : FPExtreme) (f : FPFormat) (signaling high : Bool) (extra : Nat → Bool) (xs : List Nat)
    (k m v : Nat) : ∃ w ∈ op.single f high m v,
      oneResult op f signaling high (nanResult f extra (f.nans xs) k) m v = outcomeResult f extra xs k w := by
  unfold FPExtreme.single oneResult
  cases op.rule with
  | propagate => exact ⟨none, List.mem_singleton.2 rfl, rfl⟩
  | number => exact ⟨some v, List.mem_singleton.2 rfl, rfl⟩
  | ieee =>
    dsimp only
    split
    · exact ⟨some v, List.mem_singleton.2 rfl, rfl⟩
    · exact ⟨none, List.mem_singleton.2 rfl, rfl⟩
  | num =>
    dsimp only
    split
    · exact ⟨some v, List.mem_singleton.2 rfl, rfl⟩
    · cases high <;> cases signaling
      · exact ⟨some v, List.mem_singleton.2 rfl, rfl⟩
      · exact ⟨some v, List.mem_singleton.2 rfl, rfl⟩
      · exact ⟨some v, List.mem_cons_self .., rfl⟩
      · exact ⟨none, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), rfl⟩

/-- Each result is an outcome of the list, for each environment. -/
theorem FPWide.run_outcome (env : FPEnv) {o : FPWide} (h : o.format ∈ FPFormat.all) (x y z n : Nat) :
    ∃ v ∈ o.outcomes (n % 2 == 1) (n / 2 ^ o.format.coins % 2 == 1) x y z,
      o.run env x y z (n % 2 ^ o.coins) =
        outcomeResult o.format (o.extra env x y z) (o.ins x y z) (n % 2 ^ o.format.coins) v := by
  cases o with
  | fma f =>
    simp only [run, fmaRun, outcomes, format, extra, ins, coins]
    cases nan : f.isNaN x || f.isNaN y || f.isNaN z with
    | true => exact ⟨none, by simp, by simp only [ite_true]; rfl⟩
    | false =>
      refine ⟨fmaValue env.doubled f x y z, ?_, ?_⟩
      · cases env.doubled <;> simp
      · simp only [Bool.false_eq_true, ite_false, outcomeResult]
        cases fmaValue env.doubled f x y z <;> rfl
  | extreme op f =>
    have h : f ∈ FPFormat.all := h
    have e : extremeRun env op f x y (n % 2 ^ FPExtreme.coins f) = _ :=
      (extremeRun_mod env op f x y n).trans (extremeRun_eq env h x y z n)
    show ∃ v ∈ (extreme op f).outcomes (n % 2 == 1) (n / 2 ^ f.coins % 2 == 1) x y z,
      extremeRun env op f x y (n % 2 ^ FPExtreme.coins f) =
        outcomeResult f (op.extra env f [x, y]) ((extreme op f).ins x y z) (n % 2 ^ f.coins) v
    rw [e]
    simp only [outcomes]
    cases nx : f.isNaN x <;> cases ny : f.isNaN y <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · by_cases r : op.rule = .num
      · simp only [r, true_and, ite_true]
        cases z : f.isZero x && f.isZero y <;> cases c : n % 2 == 1 <;> cases env.zeros <;>
          simp [outcomeResult]
      · simp only [r, false_and, ite_false]
        exact ⟨_, List.mem_singleton.2 rfl, rfl⟩
    · exact one_outcome ..
    · exact one_outcome ..
    · exact ⟨none, List.mem_singleton.2 rfl, rfl⟩

theorem FPExtreme.single_every (op : FPExtreme) (f : FPFormat) (high : Bool) (a b : Nat) {v : Option Nat}
    (m : v ∈ op.single f high a b) : v ∈ op.single f true a b := by
  unfold FPExtreme.single at m ⊢
  cases r : op.rule <;> simp only [r] at m ⊢ <;> try exact m
  split at m
  · next q => rw [ite_eq_left q]; exact m
  · next q =>
    rw [ite_eq_right q]
    cases high
    · exact List.mem_cons.2 (.inl (List.mem_singleton.1 m))
    · exact m

/-- The list for both bits has each outcome. -/
theorem FPWide.outcomes_every (o : FPWide) (low high : Bool) (x y z : Nat) {v : Option Nat}
    (m : v ∈ o.outcomes low high x y z) : v ∈ o.outcomes true true x y z := by
  cases o with
  | fma => exact m
  | extreme op f =>
    simp only [outcomes] at m ⊢
    cases nx : f.isNaN x <;> cases ny : f.isNaN y <;> simp only [nx, ny, Bool.false_eq_true, ite_true, ite_false] at m ⊢
    · split at m
      · next c => rw [ite_eq_left ⟨c.1, c.2.1, trivial⟩]; exact m
      · split
        · exact List.mem_cons.2 (.inl (List.mem_singleton.1 m))
        · exact m
    · exact op.single_every f high y x m
    · exact op.single_every f high x y m
    · exact m

end GMIR
