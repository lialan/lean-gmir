import GMIR.FPIntegral

/-!
The operations of B3 with a site: the eight minimum and maximum operations and G_FMA (Phase 2.9, 29B10 to 29B13). The arithmetic
operations in a denormal mode (GMIR/FPModed.lean) have the same rules, so they are here too.

`FPWide` is one type for them, so that a function has one set of rules (GMIR/FPWideRules.lean) and one symbolic result
(GMIR/FPRefute.lean). An operation with two operands has its second operand two times.

`FPWide.outcomes` lists the results of one choice for ALL readings of the open points of the pin (`FPEnv.zeros`,
`FPEnv.signaling`, `FPEnv.doubled`, `FPEnv.flushed`). An outcome is a value, or `none` for a NaN of the operands `ins`. `run_outcome` proves
that each environment has one of them. So a proof and a refutation that use the whole list hold for each reading.

G_FMAD is not here. It is the two operations of its text (`fmad_steps` in GMIR/FPWideRules.lean).
-/

namespace GMIR

inductive FPWide where
  | extreme (op : FPExtreme) (f : FPFormat)
  | fma (f : FPFormat)
  /-- A minimum or maximum operation with an input mode and an output mode. -/
  | extremeIn (i o : Flush) (op : FPExtreme) (f : FPFormat)
  /-- An arithmetic operation, or the operand of a comparison, with an input mode and an output mode. -/
  | moded (i o : Flush) (op : FPModed) (f : FPFormat)
  | integral (i o : Flush) (op : FPIntegral) (f : FPFormat)
  deriving DecidableEq

namespace FPWide

def format : FPWide → FPFormat
  | extreme _ f | fma f | extremeIn _ _ _ f | moded _ _ _ f | integral _ _ _ f => f

def name : FPWide → String
  | extreme op _ | extremeIn _ _ op _ => op.name | fma _ => "fma" | moded _ _ op _ => op.name
  | integral _ _ op _ => op.name

def key : FPWide → String
  | extreme op f => op.key ++ ":" ++ f.name | fma f => "G_FMA:" ++ f.name
  | extremeIn i o op f => op.key ++ ":" ++ f.name ++ ":" ++ i.name ++ ":" ++ o.name
  | moded i o op f => op.key f ++ ":" ++ i.name ++ ":" ++ o.name
  | integral i o op f => op.key f ++ ":" ++ i.name ++ ":" ++ o.name

def coins : FPWide → Nat
  | integral _ _ _ f => f.coins
  | extreme _ f => FPExtreme.coins f | fma f => f.coins | extremeIn _ _ _ f | moded _ _ _ f => FPExtreme.coinsIn f

/-- The instruction has a meaning in its mode. The path of a `bf16` operation in AMDGPULegalizerInfo.cpp depends on the operation and
    on the target: a packed `bf16` operation, a lowering, or G_FPEXT, the operation of `f32` and G_FPTRUNC. In the last path each step
    can flush its own result. `extremeIn` does not have each result of that path, so `bf16` has no meaning in a denormal mode. The
    arithmetic operations of `bf16` are the same three steps. -/
def direct : FPWide → Bool
  | extremeIn _ _ _ f | moded _ _ _ f => decide (f ≠ .bfloat)
  | integral i o (.med3 m) f => decide (m = .gfx1250 ∧ i ≠ .positiveZero ∧ o ≠ .positiveZero ∧
      (f = .half ∨ f = .single))
  | integral i o (.clamp m) f => decide (m = .gfx1250 ∧ i ≠ .positiveZero ∧ o ≠ .positiveZero ∧
      (f = .half ∨ f = .single ∨ f = .double))
  | integral i o _ f => decide (f ≠ .bfloat ∨ (i = .ieee ∧ o = .ieee))
  | _ => true

def run (env : FPEnv) : FPWide → Nat → Nat → Nat → Nat → Nat
  | extreme op f, x, y, _, n => extremeRun env op f x y n
  | fma f, x, y, z, n => fmaRun env f x y z n
  | extremeIn i o op f, x, y, _, n => GMIR.extremeIn env i o op f x y n
  | moded i o op f, x, y, z, n => op.run env i o f x y z n
  | integral i o op f, x, y, z, n => op.run env i o f x y z n

end FPWide

/-! ## Results for each reading -/

/-- A NaN with its quiet bit. Other patterns do not change. -/
def FPFormat.quieten (f : FPFormat) (x : Nat) : Nat := if f.isNaN x then f.nan (f.sign x) 1 (f.payload x) else x

/-- The operands whose NaNs the operation can return. An IEEE operation first makes them quiet. -/
def FPWide.ins : FPWide → Nat → Nat → Nat → List Nat
  | .extreme op f, x, y, _ | .extremeIn _ _ op f, x, y, _ => if op.rule = .ieee then [f.quieten x, f.quieten y] else [x, y]
  | .fma _, x, y, z => [x, y, z]
  | .moded _ _ op _, x, y, z => op.ins x y z
  | .integral _ _ op _, x, y, z => op.ins x y z

/-- One NaN `m` and the number `v`. -/
def FPExtreme.single (op : FPExtreme) (f : FPFormat) (high : Bool) (m v : Nat) : List (Option Nat) :=
  match op.rule with
  | .propagate => [none]
  | .number => [some v]
  | .ieee => if f.quietBit m = 1 then [some v] else [none]
  | .num => if f.quietBit m = 1 then [some v] else if high then [some v, none] else [some v]

/-- `low` and `high` are the two bits of the choice that select a number. -/
def FPExtreme.outcomes (op : FPExtreme) (f : FPFormat) (low high : Bool) (x y : Nat) : List (Option Nat) :=
  if f.isNaN x then if f.isNaN y then [none] else op.single f high x y
  else if f.isNaN y then op.single f high y x
  else if op.rule = .num ∧ (f.isZero x && f.isZero y) = true ∧ low = true then
    [some (f.pick op.isMax x y), some (f.pick (!op.isMax) x y)]
  else [some (f.pick op.isMax x y)]

/-- `last` is the bit that flushes a subnormal result. In a denormal mode the list has the results for the bits of the operands, then
    those for the operands after the input mode, and then the flushed ones. -/
def FPWide.outcomes (low high last : Bool) : FPWide → Nat → Nat → Nat → List (Option Nat)
  | .extreme op f, x, y, _ => op.outcomes f low high x y
  | .extremeIn i o op f, x, y, _ =>
    let read := op.outcomes f low high (i.input f x) (i.input f y)
    op.outcomes f low high x y ++ (read ++ if last then read.map (Option.map fun v => o.output f v 1) else [])
  | .fma f, x, y, z =>
    if f.isNaN x || f.isNaN y || f.isNaN z then [none] else [fmaValue false f x y z, fmaValue true f x y z]
  | .integral i o op f, x, y, z => [op.value false i o f x y z, op.value true i o f x y z]
  | .moded i o op f, x, y, z =>
    let read := [op.value f x y z, op.value f (i.input f x) (i.input f y) (i.input f z)]
    -- Moded operations ignore the high bit. Use it to retain both alternatives
    -- for universal coverage, but allow a fixed witness to select just a flush.
    (if last && !high then [] else read) ++ if last then read.map (Option.map fun v => o.output f v 1) else []

/-- The result for an outcome. `extra` are the extra payloads of the target. -/
def outcomeResult (f : FPFormat) (extra : Nat → Bool) (ins : List Nat) (n : Nat) (v : Option Nat) : Nat :=
  match v with
  | some r => r
  | none => nanResult f extra (f.nans ins) n

/-- The extra payloads of the operation. -/
def FPWide.extra (env : FPEnv) : FPWide → Nat → Nat → Nat → Nat → Bool
  | .extreme op f, x, y, _ => op.extra env f [x, y]
  | .fma f, x, y, z => env.payloads ("G_FMA:" ++ f.name) [x, y, z]
  | .extremeIn i _ op f, x, y, _ => if env.flushed then op.extra env f [i.input f x, i.input f y] else op.extra env f [x, y]
  | .moded _ _ op f, x, y, z => env.payloads (op.key f) (op.ins x y z)
  | .integral _ _ op f, x, y, z => env.extra (op.key f) (op.ins x y z)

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

/-- Each result of a minimum or maximum operation is an outcome of its list. -/
private theorem extreme_outcome (env : FPEnv) (op : FPExtreme) {f : FPFormat} (h : f ∈ FPFormat.all) (x y n : Nat) :
    ∃ v ∈ op.outcomes f (n % 2 == 1) (n / 2 ^ f.coins % 2 == 1) x y,
      extremeRun env op f x y n =
        outcomeResult f (op.extra env f [x, y]) ((FPWide.extreme op f).ins x y y) (n % 2 ^ f.coins) v := by
  rw [extremeRun_eq env h x y y n]
  simp only [FPExtreme.outcomes]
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

/-- Each result is an outcome of the list, for each environment. -/
theorem FPWide.run_outcome (env : FPEnv) {o : FPWide} (h : o.format ∈ FPFormat.all) (x y z n : Nat) :
    ∃ v ∈ o.outcomes (n % 2 == 1) (n / 2 ^ o.format.coins % 2 == 1) (n / 2 ^ FPExtreme.coins o.format % 2 == 1) x y z,
      o.run env x y z (n % 2 ^ o.coins) =
        outcomeResult o.format (o.extra env x y z) (o.ins x y z) (n % 2 ^ o.format.coins) v := by
  cases o with
  | integral i u op f =>
    refine ⟨op.value env.med3Number i u f x y z, ?_, ?_⟩
    · cases env.med3Number <;> simp [outcomes]
    · simp only [run, FPIntegral.run, coins, format, extra, ins, outcomeResult]
      cases op.value env.med3Number i u f x y z <;> rfl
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
    obtain ⟨v, m, e⟩ := extreme_outcome env op (f := f) h x y n
    exact ⟨v, m, (extremeRun_mod env op f x y n).trans e⟩
  | extremeIn i u op f =>
    have h : f ∈ FPFormat.all := h
    show ∃ v ∈ (extremeIn i u op f).outcomes (n % 2 == 1) (n / 2 ^ f.coins % 2 == 1) (n / 2 ^ FPExtreme.coins f % 2 == 1) x y z,
      GMIR.extremeIn env i u op f x y (n % 2 ^ FPExtreme.coinsIn f) =
        outcomeResult f ((extremeIn i u op f).extra env x y z) ((extreme op f).ins x y y) (n % 2 ^ f.coins) v
    rw [extremeIn_mod]
    simp only [GMIR.extremeIn, outcomes, extra]
    cases env.flushed with
    | false =>
      obtain ⟨v, m, e⟩ := extreme_outcome env op h x y n
      exact ⟨v, List.mem_append.2 (.inl m), e⟩
    | true =>
      obtain ⟨v, m, e⟩ := extreme_outcome env op h (i.input f x) (i.input f y) n
      -- The operation returns the NaNs of its operands, and the input mode does not change them.
      have same : f.nans ((extreme op f).ins (i.input f x) (i.input f y) (i.input f y)) = f.nans ((extreme op f).ins x y y) := by
        rw [← extreme_ins h, ← extreme_ins h]
        have k := FPFormat.nans_input i h [x, y]
        simp only [List.map_cons, List.map_nil] at k
        rw [k]
      have e : extremeRun env op f (i.input f x) (i.input f y) n = outcomeResult f (op.extra env f [i.input f x, i.input f y])
          ((extreme op f).ins x y y) (n % 2 ^ f.coins) v := by
        rw [e]
        cases v with
        | some r => rfl
        | none => simp only [outcomeResult, same]
      simp only [ite_true]
      rw [e, u.output_mod]
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ FPExtreme.coins f) with c | c
      · exact ⟨v, List.mem_append.2 (.inr (List.mem_append.2 (.inl m))), by rw [c, Flush.output_even _ _ _ rfl]⟩
      · refine ⟨v.map fun r => u.output f r 1, List.mem_append.2 (.inr (List.mem_append.2 (.inr ?_))), ?_⟩
        · rw [c]; exact List.mem_map_of_mem m
        · rw [c]
          cases v with
          | some r => rfl
          | none => exact Flush.output_other (FPFormat.subnormal_nan h (nanResult_isNaN h _ _ _).1) 1
  | moded i u op f =>
    show ∃ v ∈ (moded i u op f).outcomes (n % 2 == 1) (n / 2 ^ f.coins % 2 == 1) (n / 2 ^ FPExtreme.coins f % 2 == 1) x y z,
      op.run env i u f x y z (n % 2 ^ FPExtreme.coinsIn f) =
        outcomeResult f (env.payloads (op.key f) (op.ins x y z)) (op.ins x y z) (n % 2 ^ f.coins) v
    rw [FPModed.run_mod]
    -- The value of one reading of the operands, and then the choice of the output mode.
    have one : ∀ r ∈ [op.value f x y z, op.value f (i.input f x) (i.input f y) (i.input f z)],
        ∃ v ∈ (moded i u op f).outcomes (n % 2 == 1) (n / 2 ^ f.coins % 2 == 1) (n / 2 ^ FPExtreme.coins f % 2 == 1) x y z,
          (match r with
            | some v => u.output f v (n / 2 ^ FPExtreme.coins f)
            | none => nanResult f (env.payloads (op.key f) (op.ins x y z)) (f.nans (op.ins x y z)) (n % 2 ^ f.coins)) =
          outcomeResult f (env.payloads (op.key f) (op.ins x y z)) (op.ins x y z) (n % 2 ^ f.coins) v := by
      intro r m
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ FPExtreme.coins f) with c | c
      · refine ⟨r, List.mem_append.2 (.inl (by simpa [c] using m)), ?_⟩
        cases r with
        | none => rfl
        | some v => exact Flush.output_even _ _ _ c
      · refine ⟨r.map (fun v => u.output f v 1), List.mem_append.2 (.inr ?_), ?_⟩
        · rw [c]; exact List.mem_map_of_mem (f := Option.map fun v => u.output f v 1) m
        · cases r with
          | none => rfl
          | some v =>
            show u.output f v _ = _
            rw [u.output_mod, c]; rfl
    unfold FPModed.run
    cases env.flushed with
    | false => exact one _ (.head _)
    | true => exact one _ (.tail _ (.head _))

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

private theorem extreme_every (op : FPExtreme) (f : FPFormat) (low high : Bool) (x y : Nat) {v : Option Nat}
    (m : v ∈ op.outcomes f low high x y) : v ∈ op.outcomes f true true x y := by
  simp only [FPExtreme.outcomes] at m ⊢
  cases nx : f.isNaN x <;> cases ny : f.isNaN y <;> simp only [nx, ny, Bool.false_eq_true, ite_true, ite_false] at m ⊢
  · split at m
    · next c => rw [ite_eq_left ⟨c.1, c.2.1, trivial⟩]; exact m
    · split
      · exact List.mem_cons.2 (.inl (List.mem_singleton.1 m))
      · exact m
  · exact op.single_every f high y x m
  · exact op.single_every f high x y m
  · exact m

/-- The list for all bits has each outcome. -/
theorem FPWide.outcomes_every (o : FPWide) (low high last : Bool) (x y z : Nat) {v : Option Nat}
    (m : v ∈ o.outcomes low high last x y z) : v ∈ o.outcomes true true true x y z := by
  cases o with
  | fma | integral => exact m
  | extreme op f => exact extreme_every op f low high x y m
  | extremeIn i u op f =>
    simp only [outcomes, ite_true] at m ⊢
    rcases List.mem_append.1 m with m | m
    · exact List.mem_append.2 (.inl (extreme_every op f low high x y m))
    refine List.mem_append.2 (.inr (List.mem_append.2 ?_))
    rcases List.mem_append.1 m with m | m
    · exact .inl (extreme_every op f low high _ _ m)
    · cases last with
      | false => cases m
      | true =>
        obtain ⟨w, k, e⟩ := List.mem_map.1 m
        exact .inr (List.mem_map.2 ⟨w, extreme_every op f low high _ _ k, e⟩)
  | moded i u op f =>
    cases high <;> cases last <;> simp [outcomes] at m ⊢ <;> grind

end GMIR
