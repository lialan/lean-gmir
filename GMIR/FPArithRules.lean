import GMIR.FPProgram

/-!
Rules for an operation with two operands in a function (Phase 2.9, B2, 29B05 to 29B07).

They are steps of `FPSim`, as the rules for one operand in GMIR/FPProgram.lean. Each rule holds for each `FPEnv`.

| Rule | Use |
|---|---|
| `site₂` | the same operation on both sides with related operands |
| `old₂`, `new₂` | an operation whose result the other side does not have |
| `twin₂` | two equal operations of the old side become one |
| `constant₂` | an old operation on constants |
| `keep`, `keepLeft` | `x + -0`, `x - +0`, `x * 1`, `x / 1`, `-0 + x` and `1 * x` become `x` |

The section "Regions" has the same facts as `FPValid`, for a region of a function:

* `keep_valid`: the operation on `x` and a constant can return `x` for EACH `x`, also for a NaN.
* `fold_valid` and `fold_root_valid`: an operation on constants with a result that is not a NaN.

There is no rule that exchanges the operands of `G_FADD` or `G_FMUL`. The set of extra NaN payloads can depend on the
operands in their order, and the pin does not say that it is symmetric.
-/

namespace GMIR
open RegionCore

/-! ## Neutral operands -/

namespace FPFormat
variable {f : FPFormat}

theorem arith_zero_add (h : f ∈ all) {x : Nat} (lt : x < 2 ^ f.width) (n : f.isNaN x = false) :
    f.arith .add (f.zero 1) x = some x := by
  obtain ⟨u, s, i, _⟩ := constants f h
  simp only [arith, sum, s, i, u, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.not_lt_zero, Nat.sub_zero]
  cases j : f.isInf x with
  | true => rw [ite_eq_left rfl, inf_fields h lt j]
  | false =>
    have r := round_units h lt (finite_of n j) Nat.one_pos
    rw [Nat.mul_one] at r
    have t : f.sign x < 2 := Nat.mod_lt _ (by decide)
    rw [ite_eq_right (by decide)]
    split
    · rw [r]
    · next e =>
      split
      · next v =>
        have z : f.sign x = 0 := by omega
        rw [z, ← v] at r
        have small := round_small (f := f) 0 (m := 0) Nat.one_pos (Nat.two_pow_pos _) (top_pos h)
        rw [Nat.zero_mul] at small
        rw [← r, small, Nat.zero_mul]
      · rw [r]

theorem arith_one_mul (h : f ∈ all) {x : Nat} (lt : x < 2 ^ f.width) (n : f.isNaN x = false) :
    f.arith .mul f.oneBits x = some x := by
  have m := arith_mul_one h lt n
  obtain ⟨_, _, _, _, _, _, _, _, u, s, i, z, _⟩ := constants f h
  simp only [arith, s, i, z, u, Bool.and_false, Bool.false_and, Bool.or_self, Bool.or_false, Bool.false_or,
    Bool.false_eq_true, ite_false, Nat.add_zero, Nat.zero_add, Nat.mul_comm f.one] at m ⊢
  exact m

/-- With the operand `c` the operation can return its other operand. `left` is the side of `c`. -/
def neutral (f : FPFormat) (op : FPArithOp) (left : Bool) (c : Nat) : Bool :=
  match op with
  | .add => c == f.zero 1
  | .sub => !left && c == 0
  | .mul => c == f.oneBits
  | .div => !left && c == f.oneBits
  | .rem => false

/-- The result of an operation that is not a NaN. -/
def arithExact (f : FPFormat) (op : FPArithOp) (x y : Nat) : Option Nat :=
  if f.isNaN x || f.isNaN y then none else f.arith op x y

end FPFormat

theorem arithExact_run {f : FPFormat} {op : FPArithOp} {x y c : Nat} (h : f.arithExact op x y = some c) (env : FPEnv)
    (n : Nat) : arithRun env op f x y n = c := by
  unfold FPFormat.arithExact at h
  simp only [arithRun, h]

/-- A closed arithmetic site can use a fixed result in every floating-point environment. -/
theorem fixed_arith_site {f : FPFormat} {op : FPArithOp} {x y z : BitVec f.width} {n : Nat} {env : FPEnv}
    (h : nanFixed f (f.arithExact op x.toNat y.toNat) [x.toNat, y.toNat] n = some z.toNat) :
    siteValue₂ f.width (arithRun env op f) n (.val x) (.val y) = .val z := by
  rw [siteValue₂]
  have he : arithRun env op f x.toNat y.toNat n = z.toNat := nanFixed_run h _
  rw [he, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem fixed_root_site {f : FPFormat} {x z : BitVec f.width} {n : Nat} {env : FPEnv}
    (h : (FPOp.root f).fixed x.toNat n = some z.toNat) :
    siteValue f.width (rootRun env f) n (.val x) = .val z := by
  rw [siteValue]
  have he : rootRun env f x.toNat n = z.toNat := FPOp.fixed_run h env
  rw [he, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- An operation with a NaN operand has a choice that returns this operand: "unchanged NaN propagation". -/
theorem arithRun_nan (env : FPEnv) {op : FPArithOp} {f : FPFormat} (h : f ∈ FPFormat.all) {x y z : Nat}
    (lt : z < 2 ^ f.width) (n : f.isNaN z = true) (mem : z ∈ [x, y]) :
    ∃ k, k < 2 ^ f.coins ∧ arithRun env op f x y k = z := by
  have any : (f.isNaN x || f.isNaN y) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [n]
  refine (arithRun_nan_iff h (by rw [any]; rfl)).2 ?_
  have e := FPFormat.nan_fields h lt n
  have mem' : (f.quietBit z, f.payload z) ∈ f.nans [x, y] :=
    List.mem_map.2 ⟨z, List.mem_filter.2 ⟨mem, n⟩, rfl⟩
  have s : f.sign z < 2 := Nat.mod_lt _ (by decide)
  have a := NaNAllowed.unchanged (f := f) (extra := env.extra (arithKey op f) [x, y]) s mem' fun q p => by
    have d := Nat.div_add_mod (f.fraction z) (2 ^ (f.frac - 1))
    have w : f.fraction z = 0 := by
      rw [← d]
      show 2 ^ (f.frac - 1) * f.quietBit z + f.payload z = 0
      rw [q, p, Nat.mul_zero]
    simp [FPFormat.isNaN, w] at n
  rwa [e] at a

/-- 29B05 to 29B07: with a neutral operand `c`, some choice returns the other operand, for each value of it. -/
theorem neutral_keeps (env : FPEnv) {op : FPArithOp} {f : FPFormat} (h : f ∈ FPFormat.all) {left : Bool} {c x : Nat}
    (value : f.neutral op left c = true) (lt : x < 2 ^ f.width) :
    ∃ n, n < 2 ^ f.coins ∧ (if left then arithRun env op f c x n else arithRun env op f x c n) = x := by
  have con := FPFormat.constants f h
  have nz : f.isNaN (f.zero 1) = false := con.2.2.2.1
  have n0 : f.isNaN 0 = false := con.2.2.2.2.2.2.2.1
  have n1 : f.isNaN f.oneBits = false := con.2.2.2.2.2.2.2.2.2.2.2.2
  cases n : f.isNaN x with
  | true =>
    cases left with
    | false => exact arithRun_nan env h lt n (by simp)
    | true => exact arithRun_nan env h lt n (by simp)
  | false =>
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    cases op <;> cases left <;>
      simp only [FPFormat.neutral, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, beq_iff_eq,
        Bool.false_eq_true] at value <;> subst value <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, arithRun, n, nz, n0, n1, Bool.or_self,
        FPFormat.arith_add_zero h lt n, FPFormat.arith_zero_add h lt n, FPFormat.arith_sub_zero h lt n,
        FPFormat.arith_mul_one h lt n, FPFormat.arith_one_mul h lt n, FPFormat.arith_div_one h lt n]

theorem neutral_mod {op : FPArithOp} {f : FPFormat} (h : f ∈ FPFormat.all) {left : Bool} {c : Nat}
    (value : f.neutral op left c = true) : c % 2 ^ f.width = c := by
  have small : ∀ f ∈ FPFormat.all, f.zero 1 < 2 ^ f.width ∧ f.oneBits < 2 ^ f.width := by decide +kernel
  have s := small f h
  have z := Nat.two_pow_pos f.width
  apply Nat.mod_eq_of_lt
  cases op <;> cases left <;>
    simp only [FPFormat.neutral, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, beq_iff_eq,
      Bool.false_eq_true] at value <;> subst value <;> omega

/-- Choose a neutral operation's result from the actual prefix state, before any later uses. -/
theorem neutral_site (env : FPEnv) {op : FPArithOp} {f : FPFormat} (h : f ∈ FPFormat.all)
    {left : Bool} {c : Nat} (value : f.neutral op left c = true) (x : Value f.width) :
    ∃ n, let k := Value.val (BitVec.ofNat f.width c)
         siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins)
           (if left then k else x) (if left then x else k) = x := by
  cases x with
  | poison => exact ⟨0, by cases left <;> rfl⟩
  | val b =>
    obtain ⟨n, lt, keep⟩ := neutral_keeps env h value b.isLt
    refine ⟨n, ?_⟩
    cases left <;> simp [siteValue₂, Nat.mod_eq_of_lt lt, neutral_mod h value] at keep ⊢ <;>
      rw [keep, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Steps -/

/-- The value that the operation writes with the choice number `n`. -/
def arithValue (env : FPEnv) (op : FPArithOp) (f : FPFormat) (a b : Nat) (s : Regs) (n : Nat) : Value f.width :=
  siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins) (s f.width a) (s f.width b)

theorem arith_writes (env : FPEnv) (op : FPArithOp) (f : FPFormat) (d a b : Nat) :
    ((FPInst.arith op f d a b).compile env).Writes f.width d (arithValue env op f a b) := fun _ _ => rfl

theorem arith_step (env : FPEnv) (op : FPArithOp) (f : FPFormat) (d a b n : Nat) (s : Regs) :
    Runs (compileAll env [.arith op f d a b]) s (some (s.set f.width d (arithValue env op f a b s n))) :=
  Runs.one (arith_writes env op f d a b s n)

/-- A selected result can serve several related registers and known constants. -/
theorem FPSim.selectValue {D D' : Rel} {F : List OldFact} {A : List FPInst} {w d : Nat} {ys cs : List Nat}
    (ok : frameOK D [(w, d)] [] (ys.map fun y => (w, d, y)) (cs.map fun c => (w, d, c)) [] D' = true)
    (H : ∀ env so sn, D.Holds so sn → FactsHold env F so → ∃ v : Value w,
      Runs (compileAll env A) so (some (so.set w d v)) ∧
      (∀ y ∈ ys, GMIR.Refines v (sn w y)) ∧ ∀ c ∈ cs, v = constVal w c) :
    FPSim D F A [] D' (keepFacts A F) := by
  intro env so sn hd hf rn run
  cases run
  obtain ⟨_, r, rel, con⟩ := H env so sn hd hf
  refine .inr ⟨_, sn, r, rfl, ?_, hf.keep r⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (fun _ _ _ => rfl) ?_ ?_ (by simp)
  · intro w p q m
    simp only [List.mem_map, Prod.mk.injEq] at m
    obtain ⟨y, m, rfl, rfl, rfl⟩ := m
    rw [Regs.set_same]; exact rel y m
  · intro w p q m
    simp only [List.mem_map, Prod.mk.injEq] at m
    obtain ⟨c, m, rfl, rfl, rfl⟩ := m
    rw [Regs.set_same]; exact con c m

/-- An old operation without a partner. The proof selects the choice `n`. Then the result is related to each register
    of `ys`, and it is each constant of `cs`. -/
theorem FPSim.select₂ {D D' : Rel} {F : List OldFact} {op : FPArithOp} {f : FPFormat} {d a b : Nat} {ys cs : List Nat}
    (H : ∀ env so sn, D.Holds so sn → FactsHold env F so → ∃ n,
      (∀ y ∈ ys, GMIR.Refines (arithValue env op f a b so n) (sn f.width y)) ∧
      ∀ c ∈ cs, arithValue env op f a b so n = constVal f.width c)
    (ok : frameOK D [(f.width, d)] [] (ys.map fun y => (f.width, d, y)) (cs.map fun c => (f.width, d, c)) [] D' = true) :
    FPSim D F [.arith op f d a b] [] D' (keepFacts [.arith op f d a b] F) := by
  apply FPSim.selectValue ok
  intro env so sn hd hf
  obtain ⟨n, rel, con⟩ := H env so sn hd hf
  exact ⟨_, arith_step env op f d a b n so, rel, con⟩

/-- One operation of the old side only. -/
theorem FPSim.old₂ {D D' : Rel} {F : List OldFact} (op : FPArithOp) (f : FPFormat) {d a b : Nat}
    (ok : frameOK D [(f.width, d)] [] [] [] [] D' = true) :
    FPSim D F [.arith op f d a b] [] D' (keepFacts [.arith op f d a b] F) :=
  .select₂ (ys := []) (cs := []) (fun _ _ _ _ _ => ⟨0, by simp, by simp⟩) ok

/-- One operation of the new side only. -/
theorem FPSim.new₂ {D D' : Rel} {F : List OldFact} (op : FPArithOp) (f : FPFormat) {d a b : Nat}
    (ok : frameOK D [] [(f.width, d)] [] [] [] D' = true) : FPSim D F [] [.arith op f d a b] D' F := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  exact .inr ⟨so, _, .nil so, e.symm.trans (arith_writes env op f d a b sn n),
    hd.frame ok (fun _ _ _ => rfl) (Regs.keep_one sn _ d _) (by simp) (by simp) (by simp), hf⟩

/-- The facts after an operation that writes `d`. No operand can be `d`. -/
def siteFacts₂ (op : FPArithOp) (f : FPFormat) (d a b : Nat) (F : List OldFact) : List OldFact :=
  if a = d ∨ b = d then keepFacts [.arith op f d a b] F
  else .result₂ op f a b d :: keepFacts [.arith op f d a b] F

theorem siteFacts₂_hold {env : FPEnv} {F : List OldFact} {op : FPArithOp} {f : FPFormat} {d a b n : Nat} {s : Regs}
    (h : FactsHold env F s) :
    FactsHold env (siteFacts₂ op f d a b F) (s.set f.width d (arithValue env op f a b s n)) := by
  have r := arith_step env op f d a b n s
  unfold siteFacts₂
  split
  · exact h.keep r
  · next ne =>
    rw [not_or] at ne
    intro g m
    rcases List.mem_cons.1 m with rfl | m
    · refine ⟨n, ?_⟩
      rw [Regs.set_same, Regs.set_other _ _ _ _ _ _ fun e => ne.1 e.2, Regs.set_other _ _ _ _ _ _ fun e => ne.2 e.2]
      rfl
    · exact h.keep r g m

/-- One operation on both sides with related operands. The old choice is the new one. -/
theorem FPSim.site₂ {D D' : Rel} {F : List OldFact} (op : FPArithOp) (f : FPFormat) {d d' a a' b b' : Nat}
    (ra : D.related f.width a a' = true) (rb : D.related f.width b b' = true)
    (ok : frameOK D [(f.width, d)] [(f.width, d')] [(f.width, d, d')] [] [] D' = true) :
    FPSim D F [.arith op f d a b] [.arith op f d' a' b'] D' (siteFacts₂ op f d a b F) := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  refine .inr ⟨_, _, arith_step env op f d a b n so, e.symm.trans (arith_writes env op f d' a' b' sn n), ?_,
    siteFacts₂_hold hf⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (Regs.keep_one sn _ d' _) ?_ (by simp) (by simp)
  intro w p q mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  simp only [Regs.set_same]
  exact siteValue₂_refines _ (hd.related ra) (hd.related rb)

/-- A second old operation on the operands of an earlier one repeats its choice. -/
theorem FPSim.twin₂ {D D' : Rel} {F : List OldFact} (op : FPArithOp) (f : FPFormat) {d a b e y : Nat}
    (mem : decide (OldFact.result₂ op f a b e ∈ F) = true) (rel : D.related f.width e y = true)
    (ok : frameOK D [(f.width, d)] [] [(f.width, d, y)] [] [] D' = true) :
    FPSim D F [.arith op f d a b] [] D' (keepFacts [.arith op f d a b] F) := by
  refine .select₂ (ys := [y]) (cs := []) (fun env so sn hd hf => ?_) ok
  obtain ⟨n, h⟩ := hf _ (of_decide_eq_true mem)
  refine ⟨n, fun z m => ?_, by simp⟩
  cases List.mem_singleton.1 m
  have h : so f.width e = arithValue env op f a b so n := h
  rw [← h]
  exact hd.related rel

/-- An old operation on the constants `x` and `y` gives the constant `c` with the choice `k`. The new side has `c` in
    each register of `ys`. If `c` is a NaN, each target permits it. -/
theorem FPSim.constant₂ {D D' : Rel} {F : List OldFact} (op : FPArithOp) (f : FPFormat) {d a b x y k c : Nat}
    {ys : List Nat}
    (value : (nanFixed f (f.arithExact op (x % 2 ^ f.width) (y % 2 ^ f.width)) [x % 2 ^ f.width, y % 2 ^ f.width]
      (k % 2 ^ f.coins) == some c) = true)
    (ka : decide ((f.width, a, x) ∈ D.oldConst) = true) (kb : decide ((f.width, b, y) ∈ D.oldConst) = true)
    (same : (ys.all fun z => decide ((f.width, z, c) ∈ D.newConst)) = true)
    (ok : frameOK D [(f.width, d)] [] (ys.map fun z => (f.width, d, z)) [(f.width, d, c)] [] D' = true) :
    FPSim D F [.arith op f d a b] [] D' (keepFacts [.arith op f d a b] F) := by
  refine .select₂ (ys := ys) (cs := [c]) (fun env so sn hd _ => ⟨k, ?_⟩) ok
  have v : arithValue env op f a b so k = constVal f.width c := by
    unfold arithValue
    rw [hd.oldConst _ _ _ (of_decide_eq_true ka), hd.oldConst _ _ _ (of_decide_eq_true kb)]
    simp only [siteValue₂, constVal, BitVec.toNat_ofNat]
    exact congrArg (fun z => Value.val (BitVec.ofNat f.width z)) (nanFixed_run (eq_of_beq value) _)
  refine ⟨fun z m => ?_, fun z m => by cases List.mem_singleton.1 m; exact v⟩
  rw [v, hd.newConst _ _ _ (of_decide_eq_true (List.all_eq_true.1 same z m))]
  exact .refl _

/-- The result `x` as a value of the register. -/
private theorem kept_value {w : Nat} {b : BitVec w} {m : Nat} (e : m = b.toNat) :
    Value.val (BitVec.ofNat w m) = Value.val b := by
  rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A neutral operand may occur on either side, subject to `neutral` for that order. -/
private theorem FPSim.keepNeutral {D D' : Rel} {F : List OldFact} (op : FPArithOp) {f : FPFormat}
    {d x k y c : Nat} (left : Bool)
    (format : decide (f ∈ FPFormat.all) = true) (value : f.neutral op left c = true)
    (known : decide ((f.width, k, c) ∈ D.oldConst) = true) (rel : D.related f.width x y = true)
    (ok : frameOK D [(f.width, d)] [] [(f.width, d, y)] [] [] D' = true) :
    let i := FPInst.arith op f d (if left then k else x) (if left then x else k)
    FPSim D F [i] [] D' (keepFacts [i] F) := by
  have h := of_decide_eq_true format
  refine .select₂ (ys := [y]) (cs := []) (fun env so sn hd _ => ?_) ok
  have r := hd.related rel
  cases e : so f.width x with
  | poison =>
    refine ⟨0, fun _ _ => ?_, by simp⟩
    cases left <;> simp [arithValue, e, hd.oldConst _ _ _ (of_decide_eq_true known), siteValue₂, constVal, Refines]
  | val b =>
    obtain ⟨n, lt, keep⟩ := neutral_keeps env h value b.isLt
    refine ⟨n, fun z m => ?_, by simp⟩
    cases List.mem_singleton.1 m
    rw [e] at r
    cases left <;>
      simp [arithValue, e, hd.oldConst _ _ _ (of_decide_eq_true known), siteValue₂,
        constVal, Nat.mod_eq_of_lt lt, neutral_mod h value] at keep ⊢ <;>
      rw [kept_value keep] <;> exact r

/-- `x op c` with a neutral constant `c` in register `k`: the new side uses `x`. This holds for EACH `x`, also for a
    NaN. `x + +0` has no such rule. -/
theorem FPSim.keep {D D' : Rel} {F : List OldFact} (op : FPArithOp) {f : FPFormat} {d x k y c : Nat}
    (format : decide (f ∈ FPFormat.all) = true) (value : f.neutral op false c = true)
    (known : decide ((f.width, k, c) ∈ D.oldConst) = true) (rel : D.related f.width x y = true)
    (ok : frameOK D [(f.width, d)] [] [(f.width, d, y)] [] [] D' = true) :
    FPSim D F [.arith op f d x k] [] D' (keepFacts [.arith op f d x k] F) := by
  exact FPSim.keepNeutral op false format value known rel ok

/-- The same for `c op x`: `-0 + x` and `1 * x`. -/
theorem FPSim.keepLeft {D D' : Rel} {F : List OldFact} (op : FPArithOp) {f : FPFormat} {d x k y c : Nat}
    (format : decide (f ∈ FPFormat.all) = true) (value : f.neutral op true c = true)
    (known : decide ((f.width, k, c) ∈ D.oldConst) = true) (rel : D.related f.width x y = true)
    (ok : frameOK D [(f.width, d)] [] [(f.width, d, y)] [] [] D' = true) :
    FPSim D F [.arith op f d k x] [] D' (keepFacts [.arith op f d k x] F) := by
  exact FPSim.keepNeutral op true format value known rel ok

/-! ## Regions -/

/-- The constant `c` in register `k`. -/
def litInst (w k c : Nat) : FPInst := .base (.det ⟨w, k, .lit (BitVec.ofNat w c)⟩)

theorem keep_valid {op : FPArithOp} {f : FPFormat} (h : f ∈ FPFormat.all) {c : Nat} (lc : c < 2 ^ f.width)
    (nc : f.isNaN c = false)
    (keep : ∀ x, x < 2 ^ f.width → f.isNaN x = false → f.arith op x c = some x) (a a' d k : Nat) (ne : a ≠ k) :
    FPValid [litInst f.width k c, .arith op f d a k] [] [(f.width, a, a')] [(f.width, d, a')] := by
  refine FPValid.of_coins fun env so sn hin ns => ?_
  have r : GMIR.Refines (so f.width a) (sn f.width a') := hin (f.width, a, a') (List.mem_singleton.2 rfl)
  have at_a : (so.set f.width k (.val (BitVec.ofNat f.width c))) f.width a = so f.width a :=
    Regs.set_other _ _ _ _ _ _ fun e => ne e.2
  have at_k : (so.set f.width k (.val (BitVec.ofNat f.width c))) f.width k = .val (BitVec.ofNat f.width c) :=
    Regs.set_same _ _ _ _
  have result : ∃ n, GMIR.Refines (siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins) (so f.width a)
      (.val (BitVec.ofNat f.width c))) (sn f.width a') := by
    cases v : so f.width a with
    | poison => exact ⟨0, True.intro⟩
    | val x =>
      obtain ⟨n, lt, e⟩ := arithRun_keep env (op := op) h nc x.isLt (keep x.toNat x.isLt)
      refine ⟨n, ?_⟩
      rw [v] at r
      have s : siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins) (.val x) (.val (BitVec.ofNat f.width c)) =
          .val x := by
        simp only [siteValue₂, Nat.mod_eq_of_lt lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lc, e, BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
      rw [s]; exact r
  obtain ⟨n, res⟩ := result
  refine ⟨[0, n], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨sn, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (siteRegs₂ f.width f.width (arithRun env op f) d a k
    (so.set f.width k (.val (BitVec.ofNat f.width c))) (n % 2 ^ f.coins) f.width d) (sn f.width a')
  rw [siteRegs₂, Regs.set_same, at_a, at_k]
  exact res

/-- 29B05 to 29B07, for each format. -/
theorem add_zero_valid {f : FPFormat} (h : f ∈ FPFormat.all) (a a' d k : Nat) (ne : a ≠ k) :
    FPValid [litInst f.width k (f.zero 1), .arith .add f d a k] [] [(f.width, a, a')] [(f.width, d, a')] :=
  keep_valid h (by revert f; decide +kernel) (FPFormat.constants f h).2.2.2.1
    (fun _ lt n => FPFormat.arith_add_zero h lt n) a a' d k ne
theorem sub_zero_valid {f : FPFormat} (h : f ∈ FPFormat.all) (a a' d k : Nat) (ne : a ≠ k) :
    FPValid [litInst f.width k 0, .arith .sub f d a k] [] [(f.width, a, a')] [(f.width, d, a')] :=
  keep_valid h (Nat.two_pow_pos _) (FPFormat.constants f h).2.2.2.2.2.2.2.1
    (fun _ lt n => FPFormat.arith_sub_zero h lt n) a a' d k ne
theorem mul_one_valid {f : FPFormat} (h : f ∈ FPFormat.all) (a a' d k : Nat) (ne : a ≠ k) :
    FPValid [litInst f.width k f.oneBits, .arith .mul f d a k] [] [(f.width, a, a')] [(f.width, d, a')] :=
  keep_valid h (by revert f; decide +kernel) (FPFormat.constants f h).2.2.2.2.2.2.2.2.2.2.2.2
    (fun _ lt n => FPFormat.arith_mul_one h lt n) a a' d k ne
theorem div_one_valid {f : FPFormat} (h : f ∈ FPFormat.all) (a a' d k : Nat) (ne : a ≠ k) :
    FPValid [litInst f.width k f.oneBits, .arith .div f d a k] [] [(f.width, a, a')] [(f.width, d, a')] :=
  keep_valid h (by revert f; decide +kernel) (FPFormat.constants f h).2.2.2.2.2.2.2.2.2.2.2.2
    (fun _ lt n => FPFormat.arith_div_one h lt n) a a' d k ne

theorem fold_valid {op : FPArithOp} {f : FPFormat} {x y z : Nat} (lx : x < 2 ^ f.width)
    (ly : y < 2 ^ f.width) (nx : f.isNaN x = false) (ny : f.isNaN y = false) (value : f.arith op x y = some z)
    (a b d e : Nat) (ne : a ≠ b) :
    FPValid [litInst f.width a x, litInst f.width b y, .arith op f d a b] [litInst f.width e z] []
      [(f.width, d, e)] := by
  refine FPValid.of_coins fun env so sn _ ns => ⟨[], ?_⟩
  let s := (so.set f.width a (.val (BitVec.ofNat f.width x))).set f.width b (.val (BitVec.ofNat f.width y))
  have at_a : s f.width a = .val (BitVec.ofNat f.width x) :=
    (Regs.set_other _ _ _ _ _ _ fun e => ne e.2).trans (Regs.set_same _ _ _ _)
  have at_b : s f.width b = .val (BitVec.ofNat f.width y) := Regs.set_same _ _ _ _
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (siteRegs₂ f.width f.width (arithRun env op f) d a b s (0 % 2 ^ f.coins) f.width d)
    ((sn.set f.width e (.val (BitVec.ofNat f.width z))) f.width e)
  rw [siteRegs₂, Regs.set_same, Regs.set_same, at_a, at_b]
  simp only [siteValue₂, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly, arithRun, nx, ny, Bool.or_self,
    Bool.false_eq_true, ite_false, value]
  exact .refl _

theorem fold_root_valid {f : FPFormat} {x z : Nat} (lx : x < 2 ^ f.width)
    (nx : f.isNaN x = false) (value : f.root x = some z) (a d e : Nat) :
    FPValid [litInst f.width a x, .root f d a] [litInst f.width e z] [] [(f.width, d, e)] := by
  refine FPValid.of_coins fun env so sn _ ns => ⟨[], ?_⟩
  let s := so.set f.width a (.val (BitVec.ofNat f.width x))
  have at_a : s f.width a = .val (BitVec.ofNat f.width x) := Regs.set_same _ _ _ _
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (siteRegs f.width f.width (rootRun env f) d a s (0 % 2 ^ f.coins) f.width d)
    ((sn.set f.width e (.val (BitVec.ofNat f.width z))) f.width e)
  rw [siteRegs, Regs.set_same, Regs.set_same, at_a]
  simp only [siteValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx, rootRun, nx, Bool.false_eq_true, ite_false, value]
  exact .refl _

/-! ## Invalid operations -/

/-- An invalid operation on operands that are not NaNs gives a quiet NaN, for each target. -/
theorem invalid_arith (env : FPEnv) {op : FPArithOp} {f : FPFormat} {x y : Nat} (nx : f.isNaN x = false)
    (ny : f.isNaN y = false) (bad : f.arith op x y = none) (n : Nat) :
    ∃ s < 2, ∃ p < 2 ^ (f.frac - 1), arithRun env op f x y n = f.nan s 1 p := by
  have e : f.nans [x, y] = [] := by simp [FPFormat.nans, nx, ny]
  simp only [arithRun, nx, ny, Bool.or_self, Bool.false_eq_true, ite_false, bad, e]
  exact nanResult_invalid _ _ _

theorem invalid_root (env : FPEnv) {f : FPFormat} {x : Nat} (nx : f.isNaN x = false) (bad : f.root x = none) (n : Nat) :
    ∃ s < 2, ∃ p < 2 ^ (f.frac - 1), rootRun env f x n = f.nan s 1 p := by
  have e : f.nans [x] = [] := by simp [FPFormat.nans, nx]
  simp only [rootRun, nx, Bool.false_eq_true, ite_false, bad, e]
  exact nanResult_invalid _ _ _

end GMIR
