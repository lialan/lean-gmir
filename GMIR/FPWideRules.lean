import GMIR.FPArithRules
import GMIR.FPCompareCast
import GMIR.Quote
import GMIR.FPRoundTrip

/-!
Rules for G_FMA and the minimum and maximum operations in a function (Phase 2.9, B3, 29B10 to 29B13).

They are steps of `FPSim`, as the rules in GMIR/FPArithRules.lean. Each rule holds for each `FPEnv`, so for each reading of
the open points of the pin.

| Rule | Use |
|---|---|
| `site₃` | the same operation on both sides with related operands |
| `relax₃` | `G_FMINNUM` becomes `G_FMINIMUMNUM`, and the same for the maximum |
| `relaxIn₃` | the same if both operations have one denormal mode |
| `old₃`, `new₃` | an operation whose result the other side does not have |
| `twin₃` | two equal operations of the old side become one |
| `constant₃` | an old operation on constants |
| `newConstant₂`, `newConstant₃` | a new operation on constants that has one number as its result |
| `same₃` | the minimum or the maximum of `x` and `x` becomes `x`. This is wrong for the IEEE operations |
| `keep₃` | `fma x, 1, -0` and `fma 1, x, -0` become `x` |

`fmad_steps` proves that G_FMUL and then G_FADD have exactly the results of `fmadRun`. The importer writes G_FMAD in this
form, so each rule for two operands applies to it.

There is no rule from `fma x, 1, z` to `x + z`. The pin gives no set of extra NaN payloads, and two opcodes can have
different ones.
-/

namespace GMIR
open RegionCore

/-! ## G_FMAD -/

/-- 29B11: the two sites of the importer. The register `t` is new, and `d` has a result `r` exactly if `fmadRun` has it. -/
theorem fmad_steps (env : FPEnv) (f : FPFormat) {d a b c t : Nat} (ne : c ≠ t) (s : Regs) (r : Value f.width) :
    (∃ u, Runs (compileAll env [.arith .mul f t a b, .arith .add f d t c]) s (some u) ∧ u f.width d = r) ↔
      ∃ k, siteValue₃ f.width (fmadRun env f) (k % 2 ^ FPFused.fmad.coins f) (s f.width a) (s f.width b) (s f.width c) = r := by
  have two : 2 ^ FPFused.fmad.coins f = 2 ^ f.coins * 2 ^ f.coins := by
    rw [← Nat.pow_add, FPFused.coins, Nat.two_mul]
  have pos : 0 < 2 ^ f.coins := Nat.two_pow_pos _
  -- The value of the two sites for the choices `i` and `j`.
  have value : ∀ i j, (((s.set f.width t (arithValue env .mul f a b s i)).set f.width d
      (arithValue env .add f t c (s.set f.width t (arithValue env .mul f a b s i)) j)) f.width d) =
      siteValue₃ f.width (fmadRun env f) (2 ^ f.coins * (j % 2 ^ f.coins) + i % 2 ^ f.coins) (s f.width a) (s f.width b)
        (s f.width c) := by
    intro i j
    have hi := Nat.mod_lt i pos
    rw [Regs.set_same]
    simp only [arithValue, Regs.set_same, Regs.set_other _ _ _ _ _ _ fun e => ne e.2]
    cases s f.width a <;> cases s f.width b <;> cases s f.width c <;>
      simp only [siteValue₂, siteValue₃, fmadRun, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div pos,
        Nat.div_eq_of_lt hi, Nat.add_zero, BitVec.toNat_ofNat]
  constructor
  · rintro ⟨u, run, rfl⟩
    cases run with
    | cons e rest =>
      rename_i m i
      obtain ⟨j, g⟩ := rest.single
      have e : some (s.set f.width t (arithValue env .mul f a b s i)) = some m := e
      cases e
      have g : some ((s.set f.width t (arithValue env .mul f a b s i)).set f.width d
        (arithValue env .add f t c (s.set f.width t (arithValue env .mul f a b s i)) j)) = some u := g
      cases g
      refine ⟨2 ^ f.coins * (j % 2 ^ f.coins) + i % 2 ^ f.coins, ?_⟩
      have lt : 2 ^ f.coins * (j % 2 ^ f.coins) + i % 2 ^ f.coins < 2 ^ FPFused.fmad.coins f := by
        have hi := Nat.mod_lt i pos
        have hj := Nat.mod_lt j pos
        calc 2 ^ f.coins * (j % 2 ^ f.coins) + i % 2 ^ f.coins < 2 ^ f.coins * (j % 2 ^ f.coins) + 2 ^ f.coins := by omega
          _ = 2 ^ f.coins * (j % 2 ^ f.coins + 1) := (Nat.mul_succ _ _).symm
          _ ≤ 2 ^ f.coins * 2 ^ f.coins := Nat.mul_le_mul_left _ hj
          _ = 2 ^ FPFused.fmad.coins f := two.symm
      rw [Nat.mod_eq_of_lt lt]
      exact (value i j).symm
  · rintro ⟨k, rfl⟩
    have lt := Nat.mod_lt k (Nat.two_pow_pos (FPFused.fmad.coins f))
    generalize k % 2 ^ FPFused.fmad.coins f = m at lt
    have hi := Nat.mod_lt m pos
    have hj : m / 2 ^ f.coins < 2 ^ f.coins := Nat.div_lt_of_lt_mul (two ▸ lt)
    refine ⟨_, .cons (n := m % 2 ^ f.coins) rfl (arith_step env .add f d t c (m / 2 ^ f.coins) _), ?_⟩
    have v := value (m % 2 ^ f.coins) (m / 2 ^ f.coins)
    rw [Nat.mod_mod, Nat.mod_eq_of_lt hj, Nat.div_add_mod] at v
    exact v

/-! ## Values -/

/-- The value that the operation writes with the choice number `n`. -/
def wideValue (env : FPEnv) (o : FPWide) (a b c : Nat) (s : Regs) (n : Nat) : Value o.format.width :=
  siteValue₃ o.format.width (o.run env) (n % 2 ^ o.coins) (s o.format.width a) (s o.format.width b) (s o.format.width c)

theorem wide_writes (env : FPEnv) (o : FPWide) (d a b c : Nat) :
    ((FPInst.wide o d a b c).compile env).Writes o.format.width d (wideValue env o a b c) := fun _ _ => rfl

theorem wide_step (env : FPEnv) (o : FPWide) (d a b c n : Nat) (s : Regs) :
    Runs (compileAll env [.wide o d a b c]) s (some (s.set o.format.width d (wideValue env o a b c s n))) :=
  Runs.one (wide_writes env o d a b c s n)

theorem siteValue₃_refines {v w : Nat} {run : Nat → Nat → Nat → Nat → Nat} (n : Nat) {x x' y y' z z' : Value v}
    (r : GMIR.Refines x x') (s : GMIR.Refines y y') (t : GMIR.Refines z z') :
    GMIR.Refines (siteValue₃ w run n x y z) (siteValue₃ w run n x' y' z') := by
  rcases refines_iff.1 r with p | p
  · rw [p]; exact True.intro
  · rcases refines_iff.1 s with q | q
    · rw [q]; cases x <;> exact True.intro
    · rcases refines_iff.1 t with u | u
      · rw [u]; cases x <;> cases y <;> exact True.intro
      · rw [p, q, u]; exact Refines.refl _

/-- The result for the choice `k` that each environment has: all outcomes are one, and the NaN is no extra one. -/
def FPWide.fixed (o : FPWide) (x y z k : Nat) : Option Nat :=
  if o.format ∈ FPFormat.all then
    match o.outcomes (k % 2 == 1) (k / 2 ^ o.format.coins % 2 == 1) (k / 2 ^ FPExtreme.coins o.format % 2 == 1) x y z with
    | [] => none
    | v :: vs => if vs.all (· == v) then nanFixed o.format v (o.ins x y z) (k % 2 ^ o.format.coins) else none
  else none

theorem FPWide.fixed_run {o : FPWide} {x y z k c : Nat} (h : o.fixed x y z k = some c) (env : FPEnv) :
    o.run env x y z (k % 2 ^ o.coins) = c := by
  unfold FPWide.fixed at h
  split at h
  · next mem =>
    obtain ⟨v, m, e⟩ := o.run_outcome env mem x y z k
    rw [e]
    split at h
    · cases h
    · next w ws list =>
      split at h
      · next all =>
        rw [list] at m
        have same : v = w := by
          rcases List.mem_cons.1 m with rfl | m
          · rfl
          · exact eq_of_beq (List.all_eq_true.1 all v m)
        subst same
        exact nanFixed_run h _
      · cases h
  · cases h

/-! ## Steps -/

/-- An old operation without a partner. The proof selects the choice `n`. -/
theorem FPSim.select₃ {D D' : Rel} {F : List OldFact} {o : FPWide} {d a b c : Nat} {ys cs : List Nat}
    (H : ∀ env so sn, D.Holds so sn → FactsHold env F so → ∃ n,
      (∀ y ∈ ys, GMIR.Refines (wideValue env o a b c so n) (sn o.format.width y)) ∧
      ∀ k ∈ cs, wideValue env o a b c so n = constVal o.format.width k)
    (ok : frameOK D [(o.format.width, d)] [] (ys.map fun y => (o.format.width, d, y))
      (cs.map fun k => (o.format.width, d, k)) [] D' = true) :
    FPSim D F [.wide o d a b c] [] D' (keepFacts [.wide o d a b c] F) := by
  apply FPSim.selectValue ok
  intro env so sn hd hf
  obtain ⟨n, rel, con⟩ := H env so sn hd hf
  exact ⟨_, wide_step env o d a b c n so, rel, con⟩

/-- One operation of the old side only. -/
theorem FPSim.old₃ {D D' : Rel} {F : List OldFact} (o : FPWide) {d a b c : Nat}
    (ok : frameOK D [(o.format.width, d)] [] [] [] [] D' = true) :
    FPSim D F [.wide o d a b c] [] D' (keepFacts [.wide o d a b c] F) :=
  .select₃ (ys := []) (cs := []) (fun _ _ _ _ _ => ⟨0, by simp, by simp⟩) ok

/-- One operation of the new side only. -/
theorem FPSim.new₃ {D D' : Rel} {F : List OldFact} (o : FPWide) {d a b c : Nat}
    (ok : frameOK D [] [(o.format.width, d)] [] [] [] D' = true) : FPSim D F [] [.wide o d a b c] D' F := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  exact .inr ⟨so, _, .nil so, e.symm.trans (wide_writes env o d a b c sn n),
    hd.frame ok (fun _ _ _ => rfl) (Regs.keep_one sn _ d _) (by simp) (by simp) (by simp), hf⟩

/-- The facts after an operation that writes `d`. No operand can be `d`. -/
def siteFacts₃ (o : FPWide) (d a b c : Nat) (F : List OldFact) : List OldFact :=
  if a = d ∨ b = d ∨ c = d then keepFacts [.wide o d a b c] F
  else .wide o a b c d :: keepFacts [.wide o d a b c] F

theorem siteFacts₃_hold {env : FPEnv} {F : List OldFact} {o : FPWide} {d a b c n : Nat} {s : Regs}
    (h : FactsHold env F s) :
    FactsHold env (siteFacts₃ o d a b c F) (s.set o.format.width d (wideValue env o a b c s n)) := by
  have r := wide_step env o d a b c n s
  unfold siteFacts₃
  split
  · exact h.keep r
  · next ne =>
    rw [not_or, not_or] at ne
    intro g m
    rcases List.mem_cons.1 m with rfl | m
    · refine ⟨n, ?_⟩
      rw [Regs.set_same, Regs.set_other _ _ _ _ _ _ fun e => ne.1 e.2, Regs.set_other _ _ _ _ _ _ fun e => ne.2.1 e.2,
        Regs.set_other _ _ _ _ _ _ fun e => ne.2.2 e.2]
      rfl
    · exact h.keep r g m

/-- One operation on both sides with related operands. The old choice is the new one. -/
theorem FPSim.site₃ {D D' : Rel} {F : List OldFact} (o : FPWide) {d d' a a' b b' c c' : Nat}
    (ra : D.related o.format.width a a' = true) (rb : D.related o.format.width b b' = true)
    (rc : D.related o.format.width c c' = true)
    (ok : frameOK D [(o.format.width, d)] [(o.format.width, d')] [(o.format.width, d, d')] [] [] D' = true) :
    FPSim D F [.wide o d a b c] [.wide o d' a' b' c'] D' (siteFacts₃ o d a b c F) := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  refine .inr ⟨_, _, wide_step env o d a b c n so, e.symm.trans (wide_writes env o d' a' b' c' sn n), ?_, siteFacts₃_hold hf⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (Regs.keep_one sn _ d' _) ?_ (by simp) (by simp)
  intro w p q mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  simp only [Regs.set_same]
  exact siteValue₃_refines _ (hd.related ra) (hd.related rb) (hd.related rc)

/-- A second old operation on the operands of an earlier one repeats its choice. -/
theorem FPSim.twin₃ {D D' : Rel} {F : List OldFact} (o : FPWide) {d a b c e y : Nat}
    (mem : decide (OldFact.wide o a b c e ∈ F) = true) (rel : D.related o.format.width e y = true)
    (ok : frameOK D [(o.format.width, d)] [] [(o.format.width, d, y)] [] [] D' = true) :
    FPSim D F [.wide o d a b c] [] D' (keepFacts [.wide o d a b c] F) := by
  refine .select₃ (ys := [y]) (cs := []) (fun env so sn hd hf => ?_) ok
  obtain ⟨n, h⟩ := hf _ (of_decide_eq_true mem)
  refine ⟨n, fun z m => ?_, by simp⟩
  cases List.mem_singleton.1 m
  have h : so o.format.width e = wideValue env o a b c so n := h
  rw [← h]
  exact hd.related rel

/-- An old operation on the constants `x`, `y` and `z` gives the constant `r` with the choice `k`, in each environment. The
    new side has `r` in each register of `ys`. -/
theorem FPSim.constant₃ {D D' : Rel} {F : List OldFact} (o : FPWide) {d a b c x y z k r : Nat} {ys : List Nat}
    (value : (o.fixed (x % 2 ^ o.format.width) (y % 2 ^ o.format.width) (z % 2 ^ o.format.width) k == some r) = true)
    (ka : decide ((o.format.width, a, x) ∈ D.oldConst) = true) (kb : decide ((o.format.width, b, y) ∈ D.oldConst) = true)
    (kc : decide ((o.format.width, c, z) ∈ D.oldConst) = true)
    (same : (ys.all fun t => decide ((o.format.width, t, r) ∈ D.newConst)) = true)
    (ok : frameOK D [(o.format.width, d)] [] (ys.map fun t => (o.format.width, d, t)) [(o.format.width, d, r)] [] D' = true) :
    FPSim D F [.wide o d a b c] [] D' (keepFacts [.wide o d a b c] F) := by
  refine .select₃ (ys := ys) (cs := [r]) (fun env so sn hd _ => ⟨k, ?_⟩) ok
  have v : wideValue env o a b c so k = constVal o.format.width r := by
    unfold wideValue
    rw [hd.oldConst _ _ _ (of_decide_eq_true ka), hd.oldConst _ _ _ (of_decide_eq_true kb),
      hd.oldConst _ _ _ (of_decide_eq_true kc)]
    simp only [siteValue₃, constVal, BitVec.toNat_ofNat, FPWide.fixed_run (eq_of_beq value) env]
  refine ⟨fun t m => ?_, fun t m => by cases List.mem_singleton.1 m; exact v⟩
  rw [v, hd.newConst _ _ _ (of_decide_eq_true (List.all_eq_true.1 same t m))]
  exact .refl _

/-- The one number that the operation gives for each choice and for each reading. -/
def FPWide.exact (o : FPWide) (x y z : Nat) : Option Nat :=
  match o.outcomes true true true x y z with
  | some v :: vs => if vs.all (· == some v) then some v else none
  | _ => none

theorem FPWide.exact_run {o : FPWide} (mem : o.format ∈ FPFormat.all) {x y z c : Nat} (h : o.exact x y z = some c)
    (env : FPEnv) (n : Nat) : o.run env x y z (n % 2 ^ o.coins) = c := by
  obtain ⟨v, m, e⟩ := o.run_outcome env mem x y z n
  have m := o.outcomes_every _ _ _ _ _ _ m
  rw [e]
  unfold FPWide.exact at h
  split at h
  · next w ws list =>
    split at h
    · next all =>
      cases h
      rw [list] at m
      rcases List.mem_cons.1 m with rfl | m
      · rfl
      · cases eq_of_beq (List.all_eq_true.1 all v m); rfl
    · cases h
  · cases h

/-- Evaluate a numeric intermediate without fixing the choice used at the site. -/
theorem exact_arith_site {f : FPFormat} {op : FPArithOp} {x y : BitVec f.width} {n : Nat} {env : FPEnv}
    (h : (f.arithExact op x.toNat y.toNat).isSome = true) :
    siteValue₂ f.width (arithRun env op f) n (.val x) (.val y) =
      .val (BitVec.ofNat f.width ((f.arithExact op x.toNat y.toNat).getD 0)) := by
  cases e : f.arithExact op x.toNat y.toNat with
  | none => simp [e] at h
  | some v => rw [siteValue₂, arithExact_run e]; rfl

/-- A constant wide operation has this numeric value for all choices and environments. -/
theorem exact_wide_site {o : FPWide} {x y z : BitVec o.format.width} {n : Nat} {env : FPEnv}
    (mem : o.format ∈ FPFormat.all) (h : (o.exact x.toNat y.toNat z.toNat).isSome = true) :
    siteValue₃ o.format.width (o.run env) (n % 2 ^ o.coins) (.val x) (.val y) (.val z) =
      .val (BitVec.ofNat o.format.width ((o.exact x.toNat y.toNat z.toNat).getD 0)) := by
  cases e : o.exact x.toNat y.toNat z.toNat with
  | none => simp [e] at h
  | some v => rw [siteValue₃, FPWide.exact_run mem e]; rfl

/-- An intermediate value fixed by one particular choice in every environment. -/
theorem chosen_wide_site {o : FPWide} {x y z : BitVec o.format.width} {n : Nat} {env : FPEnv}
    (h : (o.fixed x.toNat y.toNat z.toNat n).isSome = true) :
    siteValue₃ o.format.width (o.run env) (n % 2 ^ o.coins) (.val x) (.val y) (.val z) =
      .val (BitVec.ofNat o.format.width ((o.fixed x.toNat y.toNat z.toNat n).getD 0)) := by
  cases e : o.fixed x.toNat y.toNat z.toNat n with
  | none => simp [e] at h
  | some v => rw [siteValue₃, FPWide.fixed_run e]; rfl

/-- Search both independent flush decisions for a separately rounded multiply and add.
    The site lemmas check the chosen pair against the original program. -/
def FPWide.madChoices (i o : Flush) (f : FPFormat) (x y z result : Nat) : Nat × Nat :=
  let mul := FPWide.moded i o (.arith .mul) f
  let add := FPWide.moded i o (.arith .add) f
  let flush := 2 ^ FPExtreme.coins f
  ([(0, 0), (flush, 0), (0, flush), (flush, flush)].find? fun (m, a) =>
    match mul.fixed x y x m with
    | some p => add.fixed p z p a == some result
    | none => false).getD (0, 0)

/-- Dropping a source promise can only define previously poisoned values. -/
theorem drop_requirement {w : Nat} {c : Value 1} {x y : Value w} (h : Refines x y) :
    Refines (requireBit c x) y := by
  cases c with
  | poison => exact True.intro
  | val b => simp only [requireBit, choose]; split <;> first | exact h | exact True.intro

/-- Select one permitted constant, including its exact NaN payload. -/
theorem fixed_wide_site {o : FPWide} {x y z r : BitVec o.format.width} {n : Nat} {env : FPEnv}
    (h : o.fixed x.toNat y.toNat z.toNat n = some r.toNat) :
    siteValue₃ o.format.width (o.run env) (n % 2 ^ o.coins) (.val x) (.val y) (.val z) = .val r := by
  rw [siteValue₃, FPWide.fixed_run h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A new operation on constants with one number as its result. -/
theorem FPSim.newConstant₃ {D D' : Rel} {F : List OldFact} (o : FPWide) {d a b c x y z r : Nat}
    (format : decide (o.format ∈ FPFormat.all) = true)
    (value : (o.exact (x % 2 ^ o.format.width) (y % 2 ^ o.format.width) (z % 2 ^ o.format.width) == some r) = true)
    (ka : decide ((o.format.width, a, x) ∈ D.newConst) = true) (kb : decide ((o.format.width, b, y) ∈ D.newConst) = true)
    (kc : decide ((o.format.width, c, z) ∈ D.newConst) = true)
    (ok : frameOK D [] [(o.format.width, d)] [] [] [(o.format.width, d, r)] D' = true) :
    FPSim D F [] [.wide o d a b c] D' F := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  have v : wideValue env o a b c sn n = constVal o.format.width r := by
    unfold wideValue
    rw [hd.newConst _ _ _ (of_decide_eq_true ka), hd.newConst _ _ _ (of_decide_eq_true kb),
      hd.newConst _ _ _ (of_decide_eq_true kc)]
    simp only [siteValue₃, constVal, BitVec.toNat_ofNat, FPWide.exact_run (of_decide_eq_true format) (eq_of_beq value) env]
  refine .inr ⟨so, _, .nil so, e.symm.trans (wide_writes env o d a b c sn n), ?_, hf⟩
  refine hd.frame ok (fun _ _ _ => rfl) (Regs.keep_one sn _ d _) (by simp) (by simp) ?_
  intro w p q m
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl, rfl⟩ := m
  rw [Regs.set_same, v]

/-- The same for G_FADD, G_FSUB, G_FMUL, G_FDIV and G_FREM. -/
theorem FPSim.newConstant₂ {D D' : Rel} {F : List OldFact} (op : FPArithOp) (f : FPFormat) {d a b x y r : Nat}
    (value : (f.arithExact op (x % 2 ^ f.width) (y % 2 ^ f.width) == some r) = true)
    (ka : decide ((f.width, a, x) ∈ D.newConst) = true) (kb : decide ((f.width, b, y) ∈ D.newConst) = true)
    (ok : frameOK D [] [(f.width, d)] [] [] [(f.width, d, r)] D' = true) : FPSim D F [] [.arith op f d a b] D' F := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  have v : arithValue env op f a b sn n = constVal f.width r := by
    unfold arithValue
    rw [hd.newConst _ _ _ (of_decide_eq_true ka), hd.newConst _ _ _ (of_decide_eq_true kb)]
    simp only [siteValue₂, constVal, BitVec.toNat_ofNat, arithExact_run (eq_of_beq value) env]
  refine .inr ⟨so, _, .nil so, e.symm.trans (arith_writes env op f d a b sn n), ?_, hf⟩
  refine hd.frame ok (fun _ _ _ => rfl) (Regs.keep_one sn _ d _) (by simp) (by simp) ?_
  intro w p q m
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl, rfl⟩ := m
  rw [Regs.set_same, v]

/-! ## 29B12: replacements and equal operands -/

private theorem NaNAllowed.wider {f : FPFormat} {e e' : Nat → Bool} {ins : List (Nat × Nat)} {y : Nat}
    (le : ∀ p, e p = true → e' p = true) (a : NaNAllowed f e ins y) : NaNAllowed f e' ins y := by
  cases a with
  | preferred s => exact .preferred s
  | quieting s m => exact .quieting s m
  | unchanged s m n => exact .unchanged s m n
  | extra s l t => exact .extra s l (le _ t)

/-- LangRef.md, `llvm.minnum`: it "can be refined into `llvm.minimumnum`, as the latter exhibits a subset of behaviors of the
    former". This holds for each reading of `minnum`, and the same is true for the maximum. -/
def FPExtreme.relaxes (op op' : FPExtreme) : Bool := op == .minnum && op' == .minimumnum || op == .maxnum && op' == .maximumnum

theorem relax_results {op op' : FPExtreme} (pair : op.relaxes op' = true) {f : FPFormat} (h : f ∈ FPFormat.all) (env : FPEnv)
    (x y n : Nat) : ∃ k, k < 2 ^ FPExtreme.coins f ∧ extremeRun env op f x y k = extremeRun env op' f x y n := by
  have pair : op = .minnum ∧ op' = .minimumnum ∨ op = .maxnum ∧ op' = .maximumnum := by
    simpa [FPExtreme.relaxes] using pair
  have rules : op.rule = .num ∧ op'.rule = .number ∧ op.isMax = op'.isMax := by
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have pos : 0 < 2 ^ FPExtreme.coins f := Nat.two_pow_pos _
  have zero : (0 % 2 == 1) = false := rfl
  cases nx : f.isNaN x <;> cases ny : f.isNaN y
  · refine ⟨0, pos, ?_⟩
    simp only [extremeRun, nx, ny, rules, zero, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq]
  · refine ⟨0, pos, ?_⟩
    simp only [extremeRun, nx, ny, rules, zero, Nat.zero_div, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, ite_self]
  · refine ⟨0, pos, ?_⟩
    simp only [extremeRun, nx, ny, rules, zero, Nat.zero_div, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, ite_self]
  · refine (extremeRun_both_iff h nx ny).2 ?_
    have e : extremeRun env op' f x y n = nanResult f (op'.extra env f [x, y]) (f.nans [x, y]) (n % 2 ^ f.coins) := by
      simp only [extremeRun, nx, ny, rules, ite_true, ite_false, reduceCtorEq]
    rw [e, ite_eq_right (by rw [rules.1]; decide)]
    refine (nanResult_allowed _ _ _ _).wider fun p t => ?_
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [FPExtreme.extra, FPExtreme.wider, Bool.and_self, Bool.and_eq_true] at t ⊢ <;> exact t.2

private theorem set_refines {w p q : Nat} {s t : Regs} {x y : Value w} (r : GMIR.Refines x y) :
    GMIR.Refines ((s.set w p x) w p) ((t.set w q y) w q) := by
  rw [Regs.set_same, Regs.set_same]; exact r

/-- The same in a denormal mode. The two operations have one reading of `flush-minmax`. -/
theorem relaxIn_results {op op' : FPExtreme} (pair : op.relaxes op' = true) {f : FPFormat} (h : f ∈ FPFormat.all) (env : FPEnv)
    (i o : Flush) (x y n : Nat) :
    ∃ k, k < 2 ^ FPExtreme.coinsIn f ∧ extremeIn env i o op f x y k = extremeIn env i o op' f x y n := by
  have pos : 0 < 2 ^ FPExtreme.coins f := Nat.two_pow_pos _
  have size : 2 ^ FPExtreme.coinsIn f = 2 ^ FPExtreme.coins f * 2 := by rw [FPExtreme.coinsIn, Nat.pow_succ]
  cases e : env.flushed with
  | false =>
    obtain ⟨k, lt, r⟩ := relax_results pair h env x y n
    exact ⟨k, by omega, by simp only [extremeIn, e, Bool.false_eq_true, ite_false, r]⟩
  | true =>
    obtain ⟨k, lt, r⟩ := relax_results pair h env (i.input f x) (i.input f y) n
    -- The low bits select the result, and the high bit is the flush of the new side.
    have b := Nat.mod_lt (n / 2 ^ FPExtreme.coins f) (by decide : 0 < 2)
    generalize c : n / 2 ^ FPExtreme.coins f % 2 = bit at b
    have low : (2 ^ FPExtreme.coins f * bit + k) % 2 ^ FPExtreme.coins f = k := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
    have high : (2 ^ FPExtreme.coins f * bit + k) / 2 ^ FPExtreme.coins f = bit := by
      rw [Nat.mul_add_div pos, Nat.div_eq_of_lt lt, Nat.add_zero]
    refine ⟨2 ^ FPExtreme.coins f * bit + k, ?_, ?_⟩
    · rcases (by omega : bit = 0 ∨ bit = 1) with rfl | rfl <;> omega
    · simp only [extremeIn, e, ite_true, high]
      rw [← extremeRun_mod, low, r, o.output_mod f _ (n / _), c]

/-- An operation with two operands on each side, whose old results contain the new ones. -/
private theorem relaxed_sim {D D' : Rel} {F : List OldFact} {f : FPFormat} {p q : FPWide} {d d' a a' b b' m : Nat}
    (hp : p.format = f) (hq : q.format = f) (cp : p.coins = m)
    (results : ∀ env x y n, ∃ k, k < 2 ^ m ∧ p.run env x y y k = q.run env x y y n)
    (ra : D.related f.width a a' = true) (rb : D.related f.width b b' = true)
    (ok : frameOK D [(f.width, d)] [(f.width, d')] [(f.width, d, d')] [] [] D' = true) :
    FPSim D F [.wide p d a b b] [.wide q d' a' b' b'] D' (keepFacts [.wide p d a b b] F) := by
  subst hp
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  have value : ∃ k, ∀ s : Value p.format.width, s = siteValue₃ p.format.width (q.run env) (n % 2 ^ q.coins) (sn p.format.width a')
      (sn p.format.width b') (sn p.format.width b') → GMIR.Refines (wideValue env p a b b so k) s := by
    have ha := hd.related ra
    have hb := hd.related rb
    unfold wideValue
    cases va : so p.format.width a with
    | poison => exact ⟨0, fun _ _ => True.intro⟩
    | val x =>
      cases vb : so p.format.width b with
      | poison => exact ⟨0, fun _ _ => True.intro⟩
      | val y =>
        rw [va] at ha; rw [vb] at hb
        rw [← (refines_iff.1 ha).resolve_left (by simp), ← (refines_iff.1 hb).resolve_left (by simp)]
        obtain ⟨k, lt, r⟩ := results env x.toNat y.toNat (n % 2 ^ q.coins)
        refine ⟨k, fun s h => ?_⟩
        rw [h]
        simp only [siteValue₃, cp, Nat.mod_eq_of_lt lt, r]
        exact .refl _
  obtain ⟨k, rel⟩ := value
  have r := wide_step env p d a b b k so
  -- The two operations have one width.
  have write : rn = some (sn.set p.format.width d' (siteValue₃ p.format.width (q.run env) (n % 2 ^ q.coins) (sn p.format.width a')
      (sn p.format.width b') (sn p.format.width b'))) := by
    rw [← hq]
    exact e.symm.trans (wide_writes env q d' a' b' b' sn n)
  refine .inr ⟨_, _, r, write, ?_, hf.keep r⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (Regs.keep_one sn _ d' _) ?_ (by simp) (by simp)
  intro w x y mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  exact set_refines (rel _ rfl)

/-- `G_FMINNUM` on the old side, `G_FMINIMUMNUM` on the new side. -/
theorem FPSim.relax₃ {D D' : Rel} {F : List OldFact} (op op' : FPExtreme) {f : FPFormat} {d d' a a' b b' : Nat}
    (format : decide (f ∈ FPFormat.all) = true) (pair : op.relaxes op' = true)
    (ra : D.related f.width a a' = true) (rb : D.related f.width b b' = true)
    (ok : frameOK D [(f.width, d)] [(f.width, d')] [(f.width, d, d')] [] [] D' = true) :
    FPSim D F [.wide (.extreme op f) d a b b] [.wide (.extreme op' f) d' a' b' b'] D'
      (keepFacts [.wide (.extreme op f) d a b b] F) :=
  relaxed_sim rfl rfl rfl (fun env x y n => relax_results pair (of_decide_eq_true format) env x y n) ra rb ok

/-- `relax₃` for two operations in one denormal mode. -/
theorem FPSim.relaxIn₃ {D D' : Rel} {F : List OldFact} (i o : Flush) (op op' : FPExtreme) {f : FPFormat} {d d' a a' b b' : Nat}
    (format : decide (f ∈ FPFormat.all) = true) (pair : op.relaxes op' = true)
    (ra : D.related f.width a a' = true) (rb : D.related f.width b b' = true)
    (ok : frameOK D [(f.width, d)] [(f.width, d')] [(f.width, d, d')] [] [] D' = true) :
    FPSim D F [.wide (.extremeIn i o op f) d a b b] [.wide (.extremeIn i o op' f) d' a' b' b'] D'
      (keepFacts [.wide (.extremeIn i o op f) d a b b] F) :=
  relaxed_sim rfl rfl rfl (fun env x y n => relaxIn_results pair (of_decide_eq_true format) env i o x y n) ra rb ok

/-- "Unchanged NaN propagation" for the operand `x`. -/
theorem unchanged_nan {f : FPFormat} (h : f ∈ FPFormat.all) {extra : Nat → Bool} {xs : List Nat} {x : Nat}
    (lt : x < 2 ^ f.width) (n : f.isNaN x = true) (mem : x ∈ xs) : NaNAllowed f extra (f.nans xs) x := by
  have e := FPFormat.nan_fields h lt n
  have mem' : (f.quietBit x, f.payload x) ∈ f.nans xs := List.mem_map.2 ⟨x, List.mem_filter.2 ⟨mem, n⟩, rfl⟩
  have s : f.sign x < 2 := Nat.mod_lt _ (by decide)
  have a := NaNAllowed.unchanged (f := f) (extra := extra) s mem' fun q p => by
    have d := Nat.div_add_mod (f.fraction x) (2 ^ (f.frac - 1))
    have w : f.fraction x = 0 := by
      rw [← d]
      show 2 ^ (f.frac - 1) * f.quietBit x + f.payload x = 0
      rw [q, p, Nat.mul_zero]
    simp [FPFormat.isNaN, w] at n
  rwa [e] at a

/-- The minimum and the maximum of `x` and `x`. An IEEE operation must return a quiet NaN for a signaling one. -/
theorem extremeRun_self (env : FPEnv) {op : FPExtreme} (r : op.rule ≠ .ieee) {f : FPFormat} (h : f ∈ FPFormat.all) {x : Nat}
    (lt : x < 2 ^ f.width) : ∃ n, n < 2 ^ FPExtreme.coins f ∧ extremeRun env op f x x n = x := by
  cases n : f.isNaN x with
  | false =>
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    simp only [extremeRun, n, FPFormat.pick_self, Bool.false_eq_true, ite_false, ite_self]
  | true =>
    refine (extremeRun_both_iff h n n).2 ?_
    rw [ite_eq_right r]
    exact unchanged_nan h lt n (by simp)

/-- The ordered path uses the IEEE operation. On unordered inputs the
    canonical quiet NaN is one permitted choice of the propagating operation. -/
theorem ordered_extreme_site {f : FPFormat}
    (classes : ∀ x : BitVec f.width, FPBits.classBit x = f.classBit x.toNat)
    {op ieee : FPExtreme} (prop : op.rule = .propagate) (rule : ieee.rule = .ieee)
    (dir : ieee.isMax = op.isMax) (env : FPEnv) (n : Nat) (x y : Value f.width) :
    choose (FPBits.compare 7 x y)
      (siteValue₃ f.width ((FPWide.extreme ieee f).run env) n x y x)
      (.val (BitVec.ofNat f.width (f.nan 0 1 0))) =
    siteValue₃ f.width ((FPWide.extreme op f).run env) 0 x y x := by
  cases x with
  | poison => rfl
  | val a =>
    cases y with
    | poison => rfl
    | val b =>
      have ord : (FPBits.orderBit a b &&& 7 != 0) = !(f.isNaN a.toNat || f.isNaN b.toNat) := by
        rw [isNaN_class, isNaN_class, ← classes, ← classes]
        rcases FPBits.order_cases a b with ⟨e, _, ha, hb⟩ | ⟨e, _, ha, hb⟩ | ⟨e, _, ha, hb⟩ | ⟨e, _, h⟩
        all_goals simp [e] <;> omega
      simp only [FPBits.compare, ord, choose, siteValue₃, FPWide.run]
      cases ha : f.isNaN a.toNat <;> cases hb : f.isNaN b.toNat
      · rw [extremeRun_numbers env ieee f ha hb (by simp [rule]),
            extremeRun_numbers env op f ha hb (by simp [prop]), dir]
        rfl
      all_goals simp only [extremeRun, prop, ha, hb, Nat.zero_mod, Bool.false_eq_true, ite_false, ite_true] <;> rfl

/-- A defined value here must be a number. Poison is propagated separately. -/
def fpNumber (f : FPFormat) : Value f.width → Bool
  | .poison => true
  | .val v => !f.isNaN v.toNat

/-- When one operand is numeric, canonicalizing the other makes the IEEE
    operation select exactly the zero-coin result. The result is itself
    numeric when defined, so it can be used as a bound in the next step. -/
theorem number_extreme_site {f : FPFormat} (hf : f ∈ FPFormat.all)
    {op ieee : FPExtreme} (num : op.rule = .num) (rule : ieee.rule = .ieee)
    (dir : ieee.isMax = op.isMax) (env : FPEnv) (x y : Value f.width)
    (hy : fpNumber f y = true) :
    let a := siteValue₃ f.width ((FPWide.extreme op f).run env) 0 x y x
    let b := siteValue₃ f.width ((FPWide.extreme op f).run env) 0 y x y
    fpNumber f a = true ∧ fpNumber f b = true ∧ ∀ m n,
      let c := siteValue f.width (canonRun env f) m x
      siteValue₃ f.width ((FPWide.extreme ieee f).run env) n c y c = a ∧
      siteValue₃ f.width ((FPWide.extreme ieee f).run env) n y c y = b := by
  cases y with
  | poison => cases x <;> exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | val v =>
    simp only [fpNumber, Bool.not_eq_true'] at hy
    cases x with
    | poison => exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    | val u =>
      simp only [siteValue₃, siteValue, FPWide.run, BitVec.toNat_ofNat]
      cases hu : f.isNaN u.toNat
      · simp only [extremeRun_zero env op f hu hy, extremeRun_zero env op f hy hu,
          canonRun, hu, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt u.isLt,
          extremeRun_numbers env ieee f hu hy (by simp [rule]),
          extremeRun_numbers env ieee f hy hu (by simp [rule]), dir]
        constructor
        · rcases FPFormat.pick_mem op.isMax u.toNat v.toNat (f:=f) with e | e <;>
            simp [e, fpNumber, hu, hy]
        · rcases FPFormat.pick_mem op.isMax v.toNat u.toNat (f:=f) with e | e <;>
            simp [e, fpNumber, hu, hy]
      · obtain ⟨a, b⟩ := extremeRun_num_zero env num hu hy
        simp only [a, b, fpNumber, BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt, hy, Bool.not_false, true_and]
        intro m n
        have quiet : ∃ s < 2, ∃ p < 2 ^ (f.frac - 1), canonRun env f u.toNat m = f.nan s 1 p := by
          cases e : env.canonical f with
          | none => exact ⟨_, Nat.mod_lt m (by decide), f.payload u.toNat, Nat.mod_lt _ (Nat.two_pow_pos _),
              by simp [canonRun, hu, e]⟩
          | some sp => exact ⟨_, Nat.mod_lt sp.1 (by decide), _, Nat.mod_lt sp.2 (Nat.two_pow_pos _),
              by simp [canonRun, hu, e]⟩
        obtain ⟨s, hs, p, hp, e⟩ := quiet
        obtain ⟨nan, lt, q⟩ := FPFormat.nan_isNaN hf hs (by decide : 1 < 2) hp (by simp)
        obtain ⟨l, r⟩ := (extremeRun_one (env:=env) nan hy n).2.1 (.inl rule) q
        simp only [e, Nat.mod_eq_of_lt lt, l, r, and_self]

/-- When both arguments are numbers, zero source coins select the IEEE
    ordering even if the source may choose either sign of zero. A target
    can keep or drop the guards on the arguments and result. -/
theorem nnan_extreme_site {f : FPFormat}
    (nan : ∀ a : BitVec f.width, FloatingFold.nan a = f.isNaN a.toNat)
    {op ieee : FPExtreme} (rule : ieee.rule = .ieee) (dir : ieee.isMax = op.isMax)
    (env : FPEnv) (n : Nat) (x y : Value f.width) :
    let guard := fun z => requireBit (FPBits.classify 1020 x) (requireBit (FPBits.classify 1020 y)
      (requireBit (FPBits.classify 1020 z) z))
    let a := siteValue₃ f.width ((FPWide.extreme op f).run env) 0 x y x
    let b := siteValue₃ f.width ((FPWide.extreme ieee f).run env) n x y x
    Refines (guard a) (guard b) ∧ Refines (guard a) b := by
  intro guard a b
  have e : guard a = guard b := by
    unfold guard a b
    cases x with
    | poison => rfl
    | val u =>
      cases y with
      | poison => rfl
      | val v =>
        rw [FPConvert.number_mask, FPConvert.number_mask v, nan, nan]
        cases hu : f.isNaN u.toNat
        · cases hv : f.isNaN v.toNat
          · simp only [siteValue₃, FPWide.run, extremeRun_numbers env ieee f hu hv (by simp [rule]), dir]
            simp [extremeRun, hu, hv]
          · rfl
        · rfl
  rw [e]
  exact ⟨Refines.refl _, dropCheck _ (dropCheck _ (dropCheck _ (Refines.refl _)))⟩

/-- Match the target choice at a more deterministic minimum or maximum, including poison. -/
theorem relaxed_extreme_site (env : FPEnv) {op op' : FPExtreme} (pair : op.relaxes op' = true)
    {f : FPFormat} (h : f ∈ FPFormat.all) (n : Nat) (x y : Value f.width) :
    ∃ k, siteValue₃ f.width ((FPWide.extreme op f).run env) (k % 2 ^ (FPWide.extreme op f).coins) x y x =
      siteValue₃ f.width ((FPWide.extreme op' f).run env) (n % 2 ^ (FPWide.extreme op' f).coins) x y x := by
  cases x with
  | poison => exact ⟨0, rfl⟩
  | val a =>
    cases y with
    | poison => exact ⟨0, rfl⟩
    | val b =>
      obtain ⟨k, lt, e⟩ := relax_results pair h env a.toNat b.toNat (n % 2 ^ FPExtreme.coins f)
      exact ⟨k, by simp only [siteValue₃, FPWide.run, FPWide.coins, Nat.mod_eq_of_lt lt, e]⟩

/-- Use the same reading of the denormal environment for both operations. -/
theorem relaxed_extreme_in_site (env : FPEnv) (i o : Flush) {op op' : FPExtreme} (pair : op.relaxes op' = true)
    {f : FPFormat} (h : f ∈ FPFormat.all) (n : Nat) (x y : Value f.width) :
    ∃ k, siteValue₃ f.width ((FPWide.extremeIn i o op f).run env) (k % 2 ^ (FPWide.extremeIn i o op f).coins) x y x =
      siteValue₃ f.width ((FPWide.extremeIn i o op' f).run env) (n % 2 ^ (FPWide.extremeIn i o op' f).coins) x y x := by
  cases x with
  | poison => exact ⟨0, rfl⟩
  | val a =>
    cases y with
    | poison => exact ⟨0, rfl⟩
    | val b =>
      obtain ⟨k, lt, e⟩ := relaxIn_results pair h env i o a.toNat b.toNat (n % 2 ^ FPExtreme.coinsIn f)
      exact ⟨k, by simp only [siteValue₃, FPWide.run, FPWide.coins, Nat.mod_eq_of_lt lt, e]⟩

/-- A propagating extreme can return its NaN operand. A number extreme can
    return the other operand, even when both operands are signaling NaNs. -/
theorem nan_extreme_site (env : FPEnv) {op : FPExtreme} (rule : op.rule = .propagate ∨ op.rule = .num)
    {f : FPFormat} (h : f ∈ FPFormat.all) (left : Bool) (c : BitVec f.width) (nan : f.isNaN c.toNat = true)
    (x : Value f.width) :
    ∃ k, let a := if left then .val c else x
         let b := if left then x else .val c
         Refines (siteValue₃ f.width ((FPWide.extreme op f).run env)
           (k % 2 ^ (FPWide.extreme op f).coins) a b a) (if op.rule = .propagate then .val c else x) := by
  cases x with
  | poison => exact ⟨0, by cases left <;> exact True.intro⟩
  | val v =>
    let a := if left then c else v
    let b := if left then v else c
    let result := if op.rule = .propagate then c else v
    have pick : ∃ k, k < 2 ^ FPExtreme.coins f ∧ extremeRun env op f a.toNat b.toNat k = result.toNat := by
      by_cases both : op.toNaN f a.toNat b.toNat
      · refine (extremeRun_nan_iff h both).2 ?_
        have ne : op.rule ≠ .ieee := by rcases rule with r | r <;> simp [r]
        rw [ite_eq_right ne]
        refine unchanged_nan h result.isLt ?_ ?_
        · rcases rule with r | r
          · simpa [result, r] using nan
          · simp [FPExtreme.toNaN, r] at both
            cases left <;> simp_all [result, a, b]
        · cases left <;> simp [a, b, result] <;> split <;> simp
      · have facts : op.rule = .num ∧ f.isNaN v.toNat = false := by
          cases left <;> rcases rule with r | r <;> cases nv : f.isNaN v.toNat <;>
            simp_all [FPExtreme.toNaN, a, b]
        obtain ⟨l, r⟩ := extremeRun_num_zero env facts.1 nan facts.2
        exact ⟨0, Nat.two_pow_pos _, by cases left <;> simp [a, b, result, facts.1, l, r]⟩
    obtain ⟨k, lt, keep⟩ := pick
    refine ⟨k, refines_iff.mpr (.inr ?_)⟩
    cases left <;> simp only [a, b, Bool.false_eq_true, ite_true, ite_false] at keep ⊢ <;>
      simp only [siteValue₃, FPWide.coins, FPWide.run, Nat.mod_eq_of_lt lt, keep,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, result] <;> split <;> rfl

/-- With equal operands a non-IEEE extreme may choose the original bits, even for a signaling NaN. -/
theorem same_extreme_site (env : FPEnv) {op : FPExtreme} (r : op.rule ≠ .ieee)
    {f : FPFormat} (h : f ∈ FPFormat.all) (x : Value f.width) :
    ∃ k, siteValue₃ f.width ((FPWide.extreme op f).run env) (k % 2 ^ (FPWide.extreme op f).coins) x x x = x := by
  cases x with
  | poison => exact ⟨0, rfl⟩
  | val b =>
    obtain ⟨k, lt, e⟩ := extremeRun_self env r h b.isLt
    refine ⟨k, ?_⟩
    simp only [siteValue₃, FPWide.run, FPWide.coins, Nat.mod_eq_of_lt lt, e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- An operation that returns its operand `x`, if the other operands are the constants `cs` or `x` too. -/
private theorem kept_wide {D : Rel} {so sn : Regs} {env : FPEnv} {o : FPWide} {a b c x y : Nat} (hd : D.Holds so sn)
    (rel : D.related o.format.width x y = true) (poison : so o.format.width x = .poison → wideValue env o a b c so 0 = .poison)
    (value : ∀ v : BitVec o.format.width, so o.format.width x = .val v → ∃ n, wideValue env o a b c so n = .val v) :
    ∃ n, (∀ t ∈ [y], GMIR.Refines (wideValue env o a b c so n) (sn o.format.width t)) ∧
      ∀ k ∈ ([] : List Nat), wideValue env o a b c so n = constVal o.format.width k := by
  have r := hd.related rel
  cases e : so o.format.width x with
  | poison => exact ⟨0, fun t m => by rw [poison e]; exact True.intro, by simp⟩
  | val v =>
    obtain ⟨n, h⟩ := value v e
    refine ⟨n, fun t m => ?_, by simp⟩
    cases List.mem_singleton.1 m
    rw [h, ← e]; exact r

theorem FPSim.same₃ {D D' : Rel} {F : List OldFact} (op : FPExtreme) {f : FPFormat} {d x y : Nat}
    (format : decide (f ∈ FPFormat.all) = true) (rule : decide (op.rule ≠ .ieee) = true) (rel : D.related f.width x y = true)
    (ok : frameOK D [(f.width, d)] [] [(f.width, d, y)] [] [] D' = true) :
    FPSim D F [.wide (.extreme op f) d x x x] [] D' (keepFacts [.wide (.extreme op f) d x x x] F) := by
  refine .select₃ (o := .extreme op f) (ys := [y]) (cs := []) (fun env so sn hd _ => kept_wide hd rel ?_ ?_) ok
  · intro p
    have p : so f.width x = .poison := p
    show siteValue₃ f.width _ _ (so f.width x) _ _ = _
    rw [p]; rfl
  · intro (v : BitVec f.width) e
    have e : so f.width x = .val v := e
    obtain ⟨n, lt, h⟩ := extremeRun_self env (of_decide_eq_true rule) (of_decide_eq_true format) v.isLt
    refine ⟨n, ?_⟩
    show siteValue₃ f.width _ (n % 2 ^ FPExtreme.coins f) (so f.width x) (so f.width x) (so f.width x) = _
    rw [e]
    simp only [siteValue₃, Nat.mod_eq_of_lt lt, FPWide.run, h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl

/-! ## G_FMA with 1 and -0 -/

/-- `x * 1 + -0` and `1 * x + -0`, for both readings of `bf16`. -/
theorem fmaValue_one {f : FPFormat} (h : f ∈ FPFormat.all) (twice : Bool) {x : Nat} (lt : x < 2 ^ f.width)
    (n : f.isNaN x = false) :
    fmaValue twice f x f.oneBits (f.zero 1) = some x ∧ fmaValue twice f f.oneBits x (f.zero 1) = some x := by
  unfold fmaValue
  split
  · next c =>
    obtain ⟨_, rfl⟩ := c
    have lx : x * 65536 < 2 ^ FPFormat.single.width := by
      have : x < 65536 := lt
      show _ < 4294967296; omega
    have nx : FPFormat.single.isNaN (x * 65536) = false := by
      have l : x < 65536 := lt
      simp only [FPFormat.isNaN, FPFormat.exponent, FPFormat.fraction, FPFormat.bfloat, FPFormat.single, FPFormat.top, Nat.reducePow,
        Nat.reduceSub, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at n ⊢
      omega
    have one : FPFormat.bfloat.oneBits * 65536 = FPFormat.single.oneBits := by decide +kernel
    have zero : FPFormat.bfloat.zero 1 * 65536 = FPFormat.single.zero 1 := by decide +kernel
    have mem : FPFormat.single ∈ FPFormat.all := by decide
    rw [one, zero, FPFormat.fused_mul mem, FPFormat.fused_mul mem, FPFormat.arith_mul_one mem lx nx,
      FPFormat.arith_one_mul mem lx nx]
    simp only [Option.map_some, bfloat_round (show x < 65536 from lt), and_self]
  · rw [FPFormat.fused_mul h, FPFormat.fused_mul h]
    exact ⟨FPFormat.arith_mul_one h lt n, FPFormat.arith_one_mul h lt n⟩

theorem fmaRun_one (env : FPEnv) {f : FPFormat} (h : f ∈ FPFormat.all) (left : Bool) {x : Nat} (lt : x < 2 ^ f.width) :
    ∃ n, n < 2 ^ f.coins ∧
      (if left then fmaRun env f f.oneBits x (f.zero 1) n else fmaRun env f x f.oneBits (f.zero 1) n) = x := by
  have con := FPFormat.constants f h
  have nz : f.isNaN (f.zero 1) = false := con.2.2.2.1
  have n1 : f.isNaN f.oneBits = false := con.2.2.2.2.2.2.2.2.2.2.2.2
  cases n : f.isNaN x with
  | false =>
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    obtain ⟨p, q⟩ := fmaValue_one h env.doubled lt n
    cases left <;> simp only [fmaRun, n, nz, n1, p, q, Bool.or_self, Bool.false_eq_true, ite_true, ite_false]
  | true =>
    cases left with
    | true =>
      simp only [ite_true]
      exact (fmaRun_nan_iff h (by simp only [n, Bool.or_true, Bool.true_or, ite_true])).2 (unchanged_nan h lt n (by simp))
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact (fmaRun_nan_iff h (by simp only [n, Bool.true_or, ite_true])).2 (unchanged_nan h lt n (by simp))

/-- Choose the value of the variable operand at a neutral fused site, including poison and NaNs. -/
theorem neutral_fma_site (env : FPEnv) {f : FPFormat} (h : f ∈ FPFormat.all) (left : Bool)
    {one negZero : Nat} (k : one = f.oneBits) (z : negZero = f.zero 1) (x : Value f.width) :
    ∃ n, let c := Value.val (BitVec.ofNat f.width one)
         siteValue₃ f.width ((FPWide.fma f).run env) (n % 2 ^ (FPWide.fma f).coins)
           (if left then c else x) (if left then x else c) (.val (BitVec.ofNat f.width negZero)) = x := by
  subst one negZero
  cases x with
  | poison => exact ⟨0, by cases left <;> rfl⟩
  | val b =>
    have small : ∀ f ∈ FPFormat.all, f.zero 1 < 2 ^ f.width ∧ f.oneBits < 2 ^ f.width := by decide +kernel
    obtain ⟨p, q⟩ := small f h
    obtain ⟨n, lt, keep⟩ := fmaRun_one env h left b.isLt
    refine ⟨n, ?_⟩
    cases left <;> simp only [Bool.false_eq_true, ite_true, ite_false] at keep ⊢ <;>
      simp only [siteValue₃, FPWide.coins, FPWide.run, BitVec.toNat_ofNat, Nat.mod_eq_of_lt p, Nat.mod_eq_of_lt q,
        Nat.mod_eq_of_lt lt, keep, BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> rfl

/-- `fma x, 1, -0` or, with `left`, `fma 1, x, -0`: the new side uses `x`. This holds for each `x`, also for a NaN. -/
theorem FPSim.keep₃ {D D' : Rel} {F : List OldFact} (left : Bool) {f : FPFormat} {d x k z y : Nat}
    (format : decide (f ∈ FPFormat.all) = true) (one : decide ((f.width, k, f.oneBits) ∈ D.oldConst) = true)
    (zero : decide ((f.width, z, f.zero 1) ∈ D.oldConst) = true) (rel : D.related f.width x y = true)
    (ok : frameOK D [(f.width, d)] [] [(f.width, d, y)] [] [] D' = true) :
    FPSim D F [.wide (.fma f) d (if left then k else x) (if left then x else k) z] [] D'
      (keepFacts [.wide (.fma f) d (if left then k else x) (if left then x else k) z] F) := by
  have h := of_decide_eq_true format
  have small : ∀ f ∈ FPFormat.all, f.zero 1 < 2 ^ f.width ∧ f.oneBits < 2 ^ f.width := by decide +kernel
  have s := small f h
  refine .select₃ (o := .fma f) (ys := [y]) (cs := []) (fun env so sn hd _ => kept_wide hd rel ?_ ?_) ok
  · intro p
    have p : so f.width x = .poison := p
    have k1 := hd.oldConst _ _ _ (of_decide_eq_true one)
    show siteValue₃ f.width _ _ (so f.width _) (so f.width _) (so f.width z) = _
    cases left <;> simp only [Bool.false_eq_true, ite_true, ite_false, p, k1] <;> rfl
  · intro (v : BitVec f.width) e
    have e : so f.width x = .val v := e
    have k1 := hd.oldConst _ _ _ (of_decide_eq_true one)
    have k0 := hd.oldConst _ _ _ (of_decide_eq_true zero)
    obtain ⟨n, lt, r⟩ := fmaRun_one env h left v.isLt
    refine ⟨n, ?_⟩
    show siteValue₃ f.width _ (n % 2 ^ f.coins) (so f.width _) (so f.width _) (so f.width z) = _
    cases left <;> simp only [Bool.false_eq_true, ite_true, ite_false] at r ⊢ <;>
      rw [e, k1, k0] <;>
      simp only [siteValue₃, constVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.1, Nat.mod_eq_of_lt s.2, Nat.mod_eq_of_lt lt,
        FPWide.run, r, BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> rfl

/-! ## The choice for a known result -/

/-- The choice numbers of a result without a payload that only a target can add:
    both signs for the preferred NaN, then for each of `count` operands the
    quieted and the unchanged NaN. -/
def nanChoices (count : Nat) : List Nat :=
  0 :: 1 :: (List.range count).flatMap fun i => [8 * i + 2, 8 * i + 3, 8 * i + 4, 8 * i + 5]

/-- A result that no environment can change has a choice number in `nanChoices`. Its sign bit is the one of `n`. -/
theorem nanFixed_choices {f : FPFormat} {v : Option Nat} {xs : List Nat} {n r : Nat}
    (h : nanFixed f v xs n = some r) : ∃ k ∈ nanChoices xs.length, k % 2 = n % 2 ∧ nanFixed f v xs k = some r := by
  cases v with
  | some v => exact ⟨n % 2, by simp [nanChoices]; omega, by omega, h⟩
  | none =>
    have plain : r = f.nan (n % 2) 1 0 → ∃ k ∈ nanChoices xs.length, k % 2 = n % 2 ∧ nanFixed f none xs k = some r := by
      intro e
      refine ⟨n % 2, by simp [nanChoices]; omega, by omega, ?_⟩
      simp [nanFixed, nanResult, e]
    have size : (f.nans xs).length ≤ xs.length := by
      simpa [FPFormat.nans] using List.length_filter_le _ xs
    have operand : ∀ j < 2, n / 2 % 4 = j + 1 → n / 8 < (f.nans xs).length →
        ∃ k ∈ nanChoices xs.length, k % 2 = n % 2 ∧ nanFixed f none xs k = some r := by
      intro j hj c lt
      refine ⟨n, ?_, rfl, h⟩
      simp only [nanChoices, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false]
      exact .inr (.inr ⟨n / 8, by omega, by omega⟩)
    simp only [nanFixed] at h
    split at h
    · cases h
    · next c =>
      have e := (Option.some.inj h).symm
      have cases4 : n / 2 % 4 = 0 ∨ n / 2 % 4 = 1 ∨ n / 2 % 4 = 2 := by omega
      by_cases inside : n / 8 < (f.nans xs).length
      · rcases cases4 with m | m | m
        · exact plain (by simpa [nanResult, m] using e)
        · exact operand 0 (by omega) m inside
        · exact operand 1 (by omega) m inside
      · have none : (f.nans xs)[n / 8]? = none := List.getElem?_eq_none (by omega)
        refine plain ?_
        rcases cases4 with m | m | m <;> simpa [nanResult, m, none] using e

/-- `nanChoices 1` is complete for a unary operation. It also has the four numbers that select a flush. -/
theorem FPOp.fixed_choices {o : FPOp} {x n r : Nat} (h : o.fixed x n = some r) :
    ∃ k ∈ nanChoices 1, o.fixed x k = some r := by
  have low : n % 4 ∈ nanChoices 1 := by simp [nanChoices]; omega
  have nan : ∀ {b : FPFormat} {p : Nat × Nat}, (if n / 2 % 4 = 3 then none else some (nanResult b (fun _ => false) [p] n)) = some r →
      ∃ k ∈ nanChoices 1, (if k / 2 % 4 = 3 then none else some (nanResult b (fun _ => false) [p] k)) = some r := by
    intro b p h
    split at h
    · cases h
    · next c =>
      by_cases inside : n / 8 < 1
      · exact ⟨n, by simp [nanChoices]; omega, by rw [ite_eq_right c, h]⟩
      · have none : [p][n / 8]? = none := List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
        refine ⟨n % 2, by simp [nanChoices]; omega, ?_⟩
        have a : n % 2 / 2 % 4 = 0 := by omega
        have cases4 : n / 2 % 4 = 0 ∨ n / 2 % 4 = 1 ∨ n / 2 % 4 = 2 := by omega
        rcases cases4 with m | m | m <;> simpa [nanResult, a, m, none] using h
  cases o with
  | canon | int => exact ⟨0, by simp [nanChoices], h⟩
  | root f =>
    obtain ⟨k, m, _, e⟩ := nanFixed_choices (show nanFixed f (f.rootExact x) [x] n = some r from h)
    exact ⟨k, m, e⟩
  | cast a b =>
    simp only [FPOp.fixed] at h ⊢
    split at h
    · next q => simpa only [q, ite_true] using nan h
    · next q => exact ⟨0, by simp [nanChoices], by rw [ite_eq_right q, h]⟩
  | castIn i w u o a b =>
    simp only [FPOp.fixed] at h ⊢
    split at h
    · next q => simpa only [q, ite_true] using nan h
    · next q => exact ⟨n % 4, low, by rw [ite_eq_right q, ← FPOp.values_mod, h]⟩
  | canonIn i o f =>
    simp only [FPOp.fixed] at h ⊢
    split at h
    · cases h
    · next q => exact ⟨n % 4, low, by rw [ite_eq_right q, ← FPOp.values_mod, h]⟩

/-- `nanChoices` for each value of the two choice bits above the NaN choice. -/
def wideChoices (f : FPFormat) : List Nat :=
  [0, 2 ^ f.coins, 2 ^ FPExtreme.coins f, 2 ^ f.coins + 2 ^ FPExtreme.coins f].flatMap fun high =>
    (nanChoices 3).map (high + ·)

theorem FPWide.ins_length (o : FPWide) (x y z : Nat) : (o.ins x y z).length ≤ 3 := by
  cases o with
  | extreme op | extremeIn _ _ op => simp only [FPWide.ins]; split <;> simp
  | fma => simp [FPWide.ins]
  | moded _ _ op => cases op <;> simp [FPWide.ins, FPModed.ins]
  | integral _ _ op => cases op <;> simp [FPWide.ins, FPIntegral.ins]

/-- `wideChoices` is complete for an operation with at most three operands. -/
theorem FPWide.fixed_choices {o : FPWide} {x y z n r : Nat} (h : o.fixed x y z n = some r) :
    ∃ k ∈ wideChoices o.format, o.fixed x y z k = some r := by
  unfold FPWide.fixed at h ⊢
  split at h
  case isFalse => cases h
  case isTrue all =>
    -- Each number below 32 can be put under each value of the two high bits.
    have place : ∀ m ∈ nanChoices 3, m % 2 = n % 2 → ∃ k ∈ wideChoices o.format,
        k % 2 = n % 2 ∧ k / 2 ^ o.format.coins % 2 = n / 2 ^ o.format.coins % 2 ∧
        k / 2 ^ FPExtreme.coins o.format % 2 = n / 2 ^ FPExtreme.coins o.format % 2 ∧ k % 2 ^ o.format.coins = m := by
      intro m mem parity
      have small : m < 32 := by simp [nanChoices, List.range_succ] at mem; omega
      have width : ∃ c, 2 ^ o.format.coins = 32 * c ∧ 0 < c := by
        have : ∀ f ∈ FPFormat.all, 2 ^ f.coins = 32 * (2 ^ f.coins / 32) ∧ 0 < 2 ^ f.coins / 32 := by decide +kernel
        exact ⟨_, this _ all⟩
      obtain ⟨c, e, pos⟩ := width
      have twice : 2 ^ FPExtreme.coins o.format = 2 ^ o.format.coins * 2 := Nat.pow_succ ..
      have four : n / 2 ^ o.format.coins % 4 < 4 := Nat.mod_lt _ (by decide)
      refine ⟨n / 2 ^ o.format.coins % 4 * 2 ^ o.format.coins + m, ?_⟩
      simp only [wideChoices, twice, ← Nat.div_div_eq_div_mul, List.mem_flatMap, List.mem_map]
      generalize n / 2 ^ o.format.coins = q at *
      generalize 2 ^ o.format.coins = P at *
      have div : (q % 4 * P + m) / P = q % 4 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have rest : (q % 4 * P + m) % P = m := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨q % 4 * P, ?_, m, mem, rfl⟩, ?_, by rw [div]; omega, by rw [div]; omega, rest⟩
      · have : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
        rcases this with j | j | j | j <;> simp [j] <;> omega
      · have : q % 4 * P = 2 * (q % 4 * (16 * c)) := by rw [e, show 32 * c = 2 * (16 * c) by omega, Nat.mul_left_comm]
        omega
    have found : ∀ v, nanFixed o.format v (o.ins x y z) (n % 2 ^ o.format.coins) = some r →
        ∃ m ∈ nanChoices 3, m % 2 = n % 2 ∧ nanFixed o.format v (o.ins x y z) m = some r := by
      intro v h
      obtain ⟨m, mem, parity, e⟩ := nanFixed_choices h
      have even : n % 2 ^ o.format.coins % 2 = n % 2 := Nat.mod_mod_of_dvd n (Nat.dvd_mul_left 2 (2 ^ (o.format.frac + 1)))
      refine ⟨m, ?_, parity.trans even, e⟩
      have size := o.ins_length x y z
      simp only [nanChoices, List.mem_cons, List.mem_flatMap, List.mem_range] at mem ⊢
      exact mem.imp_right (.imp_right fun ⟨i, lt, a⟩ => ⟨i, by omega, a⟩)
    split at h
    · cases h
    · next v vs list =>
      split at h
      · next same =>
        obtain ⟨m, mem, parity, e⟩ := found v h
        obtain ⟨k, inside, low, high, last, rest⟩ := place m mem parity
        exact ⟨k, inside, by simp only [low, high, last, rest, list, same, all, ite_true, e]⟩
      · cases h

end GMIR
