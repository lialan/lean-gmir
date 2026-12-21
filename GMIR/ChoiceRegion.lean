import GMIR.ChoiceMove

/-!
Changed regions with choice sites, from an ordinary local certificate (Phase 2.6, C01).

`Rule.Valid` has no choices. This file reduces the claim of a region with choice
sites to one `Rule` without them, so the ordinary proof search and certificates
apply.

**New side.** Each choice is arbitrary, so it becomes an input of the rule. The
input is a fresh register, a coin. It holds a defined value, and the guard says
so. `coined` replaces each site by an instruction that reads its coin:

| Site | Instruction |
|---|---|
| `pick` | the coin |
| `freeze` | the coin, which is the frozen value |
| `anyext` | the zero extension with the high bits of the coin |
| `use` | the coin or the register, as the flag says |

**Old side.** The proof plans the result of each site: an expression over the
inputs and the coins. So an old choice can depend on all new choices, never the
other way, and one plan serves all outputs. The rule has one more output for each
condition of a plan (`Planned.owed`): the result is defined, or it agrees with
the operand of the site.

**Followed coins.** The rule forgets that a frozen value refines its operand. An
output with a mask uses this fact: it replaces the coin of each marked `freeze`
by the operand (`followSym`). The operand is refined by the coin and expressions
are monotone, so such an output is enough.
-/

namespace GMIR
open RegionCore

/-! ## The old side -/

/-- One old instruction. A site has the planned result `e`, over the registers
    before the instruction and the coins. `m` marks the followed coins of its condition. -/
inductive Planned where
  | det (i : Inst)
  | pick (w dst : Nat) (e : Expr w)
  | freeze (w dst src : Nat) (e : Expr w) (m : Nat)
  | anyext (v w dst src : Nat) (e : Expr w) (m : Nat)
  | use (w dst src flag : Nat) (e : Expr w) (m : Nat)

/-- The instruction of the program. -/
def Planned.site : Planned → ChoiceInst
  | .det i => .det i
  | .pick w d _ => .pick w d
  | .freeze w d s _ _ => .freeze w d s
  | .anyext v w d s _ _ => .anyext v w d s
  | .use w d s f _ _ => .use w d s f

/-- The same instruction without a choice. -/
def Planned.inst : Planned → Inst
  | .det i => i
  | .pick w d e => ⟨w, d, e⟩
  | .freeze w d _ e _ => ⟨w, d, e⟩
  | .anyext _ w d _ e _ => ⟨w, d, e⟩
  | .use w d _ _ e _ => ⟨w, d, e⟩

/-- This output holds only if `e` is defined. -/
def definedOut {w : Nat} (e : Expr w) : Output := ⟨w, .lit 0, .bin .and e (.lit 0)⟩

/-- The conditions of the plan of one site in the state `σ`, each with its mask. -/
def Planned.owed (σ : Sym) : Planned → List (Nat × Output)
  | .det _ => []
  | .pick _ _ e => [(0, definedOut (e.subst σ))]
  | .freeze w _ s e m => [(0, definedOut (e.subst σ)), (m, ⟨w, σ w s, e.subst σ⟩)]
  | .anyext v _ _ s e m => [(m, ⟨v, σ v s, .resize false (e.subst σ)⟩)]
  | .use w _ s f e m =>
    [(m, ⟨w, .select (σ 1 f) (.lit 0) (σ w s),
             .select (σ 1 f) (.bin .and (e.subst σ) (.lit 0)) (e.subst σ)⟩)]

def Sym.step (σ : Sym) (i : Inst) : Sym := σ.set i.w i.dst (i.e.subst σ)

def owedAll : List Planned → Sym → List (Nat × Output)
  | [], _ => []
  | p :: ps, σ => p.owed σ ++ owedAll ps (σ.step p.inst)

/-- The register is not a coin, and its expression reads the rule inputs `Q` only. -/
def visible (Q : Nat → Nat → Bool) (C : List (Nat × Nat)) (σ : Sym) : Nat → Nat → Bool :=
  fun w a => !decide ((w, a) ∈ C) && (σ w a).monoOn Q

def Planned.ok (Q : Nat → Nat → Bool) (C : List (Nat × Nat)) (σ : Sym) : Planned → Bool
  | .det i => i.e.monoOn (visible Q C σ)
  | .pick _ _ _ => true
  | .freeze w _ s _ _ => visible Q C σ w s
  | .anyext v w _ s _ _ => visible Q C σ v s && decide (v ≤ w)
  | .use w _ s f _ _ => visible Q C σ w s && visible Q C σ 1 f

def planOK (Q : Nat → Nat → Bool) (C : List (Nat × Nat)) : List Planned → Sym → Bool
  | [], _ => true
  | p :: ps, σ => p.ok Q C σ && planOK Q C ps (σ.step p.inst)

/-- Each visible register of the state is refined by its expression in `e`. -/
def Below (Q : Nat → Nat → Bool) (C : List (Nat × Nat)) (σ : Sym) (s : Regs) (e : Env) : Prop :=
  ∀ w a, visible Q C σ w a = true → Refines (s w a) ((σ w a).eval e)

theorem Sym.set_same (σ : Sym) (w d : Nat) (x : Expr w) : σ.set w d x w d = x := by
  simp [Sym.set]

theorem Sym.set_other (σ : Sym) (w d : Nat) (x : Expr w) (w' i : Nat) (h : ¬ (w' = w ∧ i = d)) :
    σ.set w d x w' i = σ w' i := by
  unfold Sym.set
  by_cases hw : w' = w
  · subst hw
    have : i ≠ d := fun e => h ⟨rfl, e⟩
    simp [this]
  · simp [hw]

theorem Below.set {Q : Nat → Nat → Bool} {C : List (Nat × Nat)} {σ : Sym} {s : Regs} {e : Env}
    (h : Below Q C σ s e) {w d : Nat} {x : Expr w} {v : Value w} (r : Refines v (x.eval e)) :
    Below Q C (σ.set w d x) (s.set w d v) e := by
  intro w' a p
  by_cases c : w' = w ∧ a = d
  · obtain ⟨rfl, rfl⟩ := c
    rw [Sym.set_same, Regs.set_same]
    exact r
  · rw [Regs.set_other _ _ _ _ _ _ c, Sym.set_other _ _ _ _ _ _ c]
    refine h w' a ?_
    simpa only [visible, Sym.set_other _ _ _ _ _ _ c] using p

theorem defined_of_owed {w : Nat} {x : Expr w} {e : Env}
    (h : Refines ((definedOut x).src.eval e) ((definedOut x).dst.eval e)) : ∃ b, x.eval e = .val b := by
  have h : Refines (.val 0) (band (x.eval e) (.val 0)) := h
  cases v : x.eval e with
  | val b => exact ⟨b, rfl⟩
  | poison => rw [v] at h; exact h.elim

/-- The choice that gives an extension the value `x`, if the low bits agree. -/
theorem anyext_of_low {v w : Nat} (_ : v ≤ w) (x : BitVec w) :
    GMIR.anyext (.val (x.setWidth v)) x = .val x := by
  simp only [GMIR.anyext, Value.val.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < v <;> simp [h, hi]

/-- One old instruction has a run that the plan describes, or a run that is undefined. -/
theorem Planned.sound {Q : Nat → Nat → Bool} {C : List (Nat × Nat)} {σ : Sym} {s : Regs} {e : Env}
    (h : Below Q C σ s e) (p : Planned) (ok : p.ok Q C σ = true)
    (owed : ∀ o ∈ p.owed σ, Refines (o.2.src.eval e) (o.2.dst.eval e)) :
    ∃ n, p.site.run s n = none ∨ ∃ t, p.site.run s n = some t ∧ Below Q C (σ.step p.inst) t e := by
  cases p with
  | det i =>
    refine ⟨0, ?_⟩
    simp only [Planned.site, ChoiceInst.run, Inst.exec]
    by_cases tr : i.e.traps s.env = true
    · exact .inl (by simp [tr])
    · refine .inr ⟨s.set i.w i.dst (i.e.eval s.env), by simp [tr], ?_⟩
      refine h.set ?_
      rw [Expr.eval_subst]
      exact Expr.eval_mono (ok := visible Q C σ) (fun w a v => h w a v) i.e ok
  | pick w d x =>
    obtain ⟨b, eb⟩ := defined_of_owed (owed (0, definedOut (x.subst σ)) (by simp [Planned.owed]))
    refine ⟨b.toNat, .inr ⟨_, rfl, h.set ?_⟩⟩
    show Refines _ ((x.subst σ).eval e)
    rw [eb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact .refl _
  | freeze w d a x m =>
    obtain ⟨b, eb⟩ := defined_of_owed (owed (0, definedOut (x.subst σ)) (by simp [Planned.owed]))
    have r : Refines (s w a) ((x.subst σ).eval e) :=
      (h w a ok).trans (owed (m, ⟨w, σ w a, x.subst σ⟩) (by simp [Planned.owed]))
    refine ⟨b.toNat, .inr ⟨_, rfl, h.set ?_⟩⟩
    show Refines (GMIR.freeze (s w a) (BitVec.ofNat w b.toNat)) ((x.subst σ).eval e)
    rw [eb] at r ⊢
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    cases v : s w a with
    | poison => exact .refl _
    | val c => rw [v] at r; exact r
  | anyext v w d a x m =>
    simp only [Planned.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have r : Refines (s v a) (resizeVal false ((x.subst σ).eval e)) :=
      (h v a ok.1).trans (owed (m, ⟨v, σ v a, .resize false (x.subst σ)⟩) (by simp [Planned.owed]))
    cases c : s v a with
    | poison =>
      refine ⟨0, .inr ⟨_, rfl, h.set ?_⟩⟩
      show Refines (GMIR.anyext (s v a) (BitVec.ofNat w 0)) ((x.subst σ).eval e)
      rw [c]
      exact True.intro
    | val y =>
      rw [c] at r
      cases z : (x.subst σ).eval e with
      | poison => rw [z] at r; exact r.elim
      | val b =>
        rw [z] at r
        have low : y = b.setWidth v := by simpa [resizeVal, Refines] using r
        refine ⟨b.toNat, .inr ⟨_, rfl, h.set ?_⟩⟩
        show Refines (GMIR.anyext (s v a) (BitVec.ofNat w b.toNat)) ((x.subst σ).eval e)
        rw [c, z, low, BitVec.ofNat_toNat, BitVec.setWidth_eq, anyext_of_low ok.2]
        exact .refl _
  | use w d a f x m =>
    simp only [Planned.ok, Bool.and_eq_true] at ok
    have o := owed (m, ⟨w, .select (σ 1 f) (.lit 0) (σ w a),
      .select (σ 1 f) (.bin .and (x.subst σ) (.lit 0)) (x.subst σ)⟩) (by simp [Planned.owed])
    have o : Refines (choose ((σ 1 f).eval e) (.val 0) ((σ w a).eval e))
      (choose ((σ 1 f).eval e) (band ((x.subst σ).eval e) (.val 0)) ((x.subst σ).eval e)) := o
    have ra := h w a ok.1
    have rf := h 1 f ok.2
    suffices g : ∃ n, Refines (useValue (s 1 f) (s w a) (BitVec.ofNat w n)) ((x.subst σ).eval e) by
      obtain ⟨n, g⟩ := g
      exact ⟨n, .inr ⟨_, rfl, h.set g⟩⟩
    cases c : s 1 f with
    | poison => exact ⟨0, True.intro⟩
    | val b =>
      rw [c] at rf
      rw [rf.eq_of_val] at o
      by_cases one : b = 1#1
      · subst one
        cases z : (x.subst σ).eval e with
        | poison => rw [z] at o; exact absurd o (by simp [choose, band, strict, Refines])
        | val y =>
          refine ⟨y.toNat, ?_⟩
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          simp [useValue, Refines]
      · have zero : b = 0#1 := by
          rcases BitVec.eq_zero_or_eq_one b with q | q
          · exact q
          · exact absurd q one
        subst zero
        refine ⟨0, ?_⟩
        have o : Refines ((σ w a).eval e) ((x.subst σ).eval e) := by simpa [choose] using o
        simpa [useValue] using ra.trans o

theorem plan_sound {Q : Nat → Nat → Bool} {C : List (Nat × Nat)} {e : Env} : ∀ {ps : List Planned}
    {σ : Sym} {s : Regs}, Below Q C σ s e → planOK Q C ps σ = true →
      (∀ o ∈ owedAll ps σ, Refines (o.2.src.eval e) (o.2.dst.eval e)) →
      Runs (ps.map Planned.site) s none ∨ ∃ t, Runs (ps.map Planned.site) s (some t) ∧
        Below Q C (symExec (ps.map Planned.inst) σ) t e
  | [], _, s, h, _, _ => .inr ⟨s, .nil s, h⟩
  | p :: ps, σ, s, h, ok, owed => by
    simp only [planOK, Bool.and_eq_true] at ok
    simp only [owedAll, List.mem_append] at owed
    obtain ⟨n, u | ⟨t, run, below⟩⟩ := p.sound h ok.1 fun o m => owed o (.inl m)
    · exact .inl (.trap u)
    · rcases plan_sound below ok.2 fun o m => owed o (.inr m) with u | ⟨t', run', b'⟩
      · exact .inl (.cons run u)
      · exact .inr ⟨t', .cons run run', b'⟩

/-! ## The new side -/

/-- The instruction without a choice. `k` is the coin of a site. -/
def coined : ChoiceInst × Nat → Inst
  | (.det i, _) => i
  | (.pick w d, k) => ⟨w, d, .input k⟩
  | (.freeze w d _, k) => ⟨w, d, .input k⟩
  | (.anyext v w d s, k) => ⟨w, d, .bin .or (.resize false (.input s : Expr v))
      (.bin .and (.input k) (.lit (~~~((BitVec.allOnes v).setWidth w))))⟩
  | (.use w d s f, k) => ⟨w, d, .select (.input f) (.input k) (.input s)⟩

def coinOf : ChoiceInst × Nat → List (Nat × Nat)
  | (.det _, _) => []
  | (.pick w _, k) => [(w, k)]
  | (.freeze w _ _, k) => [(w, k)]
  | (.anyext _ w _ _, k) => [(w, k)]
  | (.use w _ _ _, k) => [(w, k)]

/-- The registers with the coins in their places. -/
def over (C : List (Nat × Nat)) (c : (w : Nat) → Nat → BitVec w) (s : Regs) : Regs := fun w r =>
  if (w, r) ∈ C then .val (c w r) else s w r

theorem over_free {C : List (Nat × Nat)} {c : (w : Nat) → Nat → BitVec w} {s : Regs} {w r : Nat}
    (h : (w, r) ∉ C) : over C c s w r = s w r := if_neg h

theorem over_coin {C : List (Nat × Nat)} {c : (w : Nat) → Nat → BitVec w} {s : Regs} {w r : Nat}
    (h : (w, r) ∈ C) : over C c s w r = .val (c w r) := if_pos h

def notCoin (C : List (Nat × Nat)) : Nat → Nat → Bool := fun w r => !decide ((w, r) ∈ C)

theorem notCoin_iff {C : List (Nat × Nat)} {w r : Nat} : notCoin C w r = true ↔ (w, r) ∉ C := by
  simp [notCoin]

/-- The instruction neither reads nor writes a coin. -/
def freshFor (C : List (Nat × Nat)) (i : ChoiceInst) : Bool :=
  notCoin C i.def.1 i.def.2 && match i with
    | .det i => i.e.monoOn (notCoin C)
    | .pick _ _ => true
    | .freeze w _ s => notCoin C w s
    | .anyext v _ _ s => notCoin C v s
    | .use w _ s f => notCoin C w s && notCoin C 1 f

theorem over_set {C : List (Nat × Nat)} {c : (w : Nat) → Nat → BitVec w} {s : Regs} {w d : Nat}
    {x : Value w} (h : (w, d) ∉ C) : over C c (s.set w d x) = (over C c s).set w d x := by
  funext w' r
  by_cases e : w' = w ∧ r = d
  · obtain ⟨rfl, rfl⟩ := e
    rw [over_free h, Regs.set_same, Regs.set_same]
  · rw [Regs.set_other _ _ _ _ _ _ e]
    unfold over
    rw [Regs.set_other _ _ _ _ _ _ e]

theorem over_env {C : List (Nat × Nat)} {c : (w : Nat) → Nat → BitVec w} {s : Regs} :
    EnvRefines (notCoin C) s.env (over C c s).env ∧ EnvRefines (notCoin C) (over C c s).env s.env := by
  constructor <;> intro w r h
  · show Refines (s w r) (over C c s w r)
    rw [over_free (notCoin_iff.1 h)]; exact .refl _
  · show Refines (over C c s w r) (s w r)
    rw [over_free (notCoin_iff.1 h)]; exact .refl _

/-- One run of a new instruction, with its choice in the coin. -/
theorem coined_run {C : List (Nat × Nat)} {i : ChoiceInst} {k n : Nat} {s : Regs} {r : Option Regs}
    (fresh : freshFor C i = true) (sub : ∀ x ∈ coinOf (i, k), x ∈ C) (run : i.run s n = r)
    (c0 : (w : Nat) → Nat → BitVec w) : ∃ c : (w : Nat) → Nat → BitVec w,
      (∀ w x, (w, x) ∉ coinOf (i, k) → c w x = c0 w x) ∧
      ∀ c' : (w : Nat) → Nat → BitVec w, (∀ w x, (w, x) ∈ coinOf (i, k) → c' w x = c w x) →
        (coined (i, k)).exec (over C c' s) = r.map (over C c') ∧
        ∀ w d a, i = .freeze w d a → Refines (over C c' s w a) (.val (c' w k)) := by
  simp only [freshFor, Bool.and_eq_true] at fresh
  obtain ⟨def_free, reads⟩ := fresh
  have def_free := notCoin_iff.1 def_free
  -- The assignment that gives the coin `(w, k)` the value `v`.
  let put := fun (w : Nat) (v : BitVec w) (w' x : Nat) =>
    if h : w' = w then (if x = k then h ▸ v else c0 w' x) else c0 w' x
  have put_same : ∀ w v, put w v w k = v := by intro w v; simp [put]
  have put_other : ∀ w v w' x, (w', x) ∉ [(w, k)] → put w v w' x = c0 w' x := by
    intro w v w' x h
    simp only [List.mem_singleton, Prod.mk.injEq, not_and] at h
    by_cases e : w' = w
    · subst e
      simp [put, h rfl]
    · simp [put, e]
  subst run
  cases i with
  | det i =>
    have def_free : (i.w, i.dst) ∉ C := def_free
    refine ⟨c0, fun _ _ _ => rfl, fun c' _ => ⟨?_, fun _ _ _ h => by cases h⟩⟩
    have a := over_env (C := C) (c := c') (s := s)
    have tr : i.e.traps (over C c' s).env = i.e.traps s.env := by
      have one := Expr.traps_mono a.1 i.e reads
      have two := Expr.traps_mono a.2 i.e reads
      cases x : i.e.traps s.env <;> cases y : i.e.traps (over C c' s).env <;> simp_all
    have ev : i.e.eval (over C c' s).env = i.e.eval s.env :=
      (Expr.eval_mono a.2 i.e reads).antisymm (Expr.eval_mono a.1 i.e reads)
    simp only [coined, ChoiceInst.run, Inst.exec, tr, ev]
    by_cases t : i.e.traps s.env = true
    · simp [t]
    · simp only [t, Bool.false_eq_true, ite_false, Option.map_some, over_set def_free]
  | pick w d =>
    have def_free : (w, d) ∉ C := def_free
    refine ⟨put w (BitVec.ofNat w n), put_other w _, fun c' same => ⟨?_, fun _ _ _ h => by cases h⟩⟩
    have e : c' w k = BitVec.ofNat w n := (same w k (by simp [coinOf])).trans (put_same w _)
    have m : (w, k) ∈ C := sub _ (by simp [coinOf])
    show some ((over C c' s).set w d (over C c' s w k)) = some (over C c' _)
    rw [over_coin m, e, over_set def_free]
  | freeze w d a =>
    have def_free : (w, d) ∉ C := def_free
    have ra := notCoin_iff.1 reads
    obtain ⟨b, eb⟩ : ∃ b, GMIR.freeze (s w a) (BitVec.ofNat w n) = .val b := by
      cases s w a <;> exact ⟨_, rfl⟩
    refine ⟨put w b, put_other w _, fun c' same => ?_⟩
    have e : c' w k = b := (same w k (by simp [coinOf])).trans (put_same w _)
    have m : (w, k) ∈ C := sub _ (by simp [coinOf])
    constructor
    · show some ((over C c' s).set w d (over C c' s w k)) = some (over C c' _)
      rw [over_coin m, e, over_set def_free, eb]
    · intro w' d' a' h
      cases h
      rw [over_free ra, e, ← eb]
      cases s w a <;> simp [GMIR.freeze, Refines]
  | anyext v w d a =>
    have def_free : (w, d) ∉ C := def_free
    have ra := notCoin_iff.1 reads
    refine ⟨put w (BitVec.ofNat w n), put_other w _, fun c' same => ⟨?_, fun _ _ _ h => by cases h⟩⟩
    have e : c' w k = BitVec.ofNat w n := (same w k (by simp [coinOf])).trans (put_same w _)
    have m : (w, k) ∈ C := sub _ (by simp [coinOf])
    show some ((over C c' s).set w d (bor (resizeVal false (over C c' s v a))
      (band (over C c' s w k) (.val _)))) = some (over C c' _)
    rw [over_coin m, over_free ra, e, over_set def_free]
    refine congrArg (fun z => some ((over C c' s).set w d z)) ?_
    cases s v a <;> simp [bor, band, strict, resizeVal, GMIR.anyext]
  | use w d a f =>
    have def_free : (w, d) ∉ C := def_free
    simp only [Bool.and_eq_true] at reads
    have ra := notCoin_iff.1 reads.1
    have rf := notCoin_iff.1 reads.2
    refine ⟨put w (BitVec.ofNat w n), put_other w _, fun c' same => ⟨?_, fun _ _ _ h => by cases h⟩⟩
    have e : c' w k = BitVec.ofNat w n := (same w k (by simp [coinOf])).trans (put_same w _)
    have m : (w, k) ∈ C := sub _ (by simp [coinOf])
    show some ((over C c' s).set w d (choose (over C c' s 1 f) (over C c' s w k) (over C c' s w a)))
      = some (over C c' _)
    rw [over_coin m, over_free ra, over_free rf, e, over_set def_free]
    refine congrArg (fun z => some ((over C c' s).set w d z)) ?_
    cases s 1 f with
    | poison => rfl
    | val b =>
      rcases BitVec.eq_zero_or_eq_one b with q | q <;> subst q <;> simp [choose, useValue]

/-- Each coin of a `freeze` is refined from the operand, along the run from `s`. -/
def Tracked (c : (w : Nat) → Nat → BitVec w) : List (ChoiceInst × Nat) → Regs → Prop
  | [], _ => True
  | b :: bs, s => (∀ w d a, b.1 = .freeze w d a → Refines (s w a) (.val (c w b.2))) ∧
      ∀ t, (coined b).exec s = some t → Tracked c bs t

/-- Each run of the new side is the run of the instructions without choices, for some coins. -/
theorem coined_runs {C : List (Nat × Nat)} : ∀ {bs : List (ChoiceInst × Nat)} {s : Regs}
    {r : Option Regs}, bs.all (fun b => freshFor C b.1) = true → (∀ x ∈ bs.flatMap coinOf, x ∈ C) →
      (bs.flatMap coinOf).Nodup → Runs (bs.map (·.1)) s r →
      ∀ c0 : (w : Nat) → Nat → BitVec w, ∃ c : (w : Nat) → Nat → BitVec w,
        (∀ w x, (w, x) ∉ bs.flatMap coinOf → c w x = c0 w x) ∧
        execInsts (bs.map coined) (over C c s) = r.map (over C c) ∧ Tracked c bs (over C c s)
  | [], s, r, _, _, _, run, c0 => by
    cases run
    exact ⟨c0, fun _ _ _ => rfl, rfl, trivial⟩
  | (i, k) :: bs, s, r, fresh, sub, nodup, run, c0 => by
    simp only [List.all_cons, Bool.and_eq_true] at fresh
    simp only [List.flatMap_cons, List.mem_append] at sub
    simp only [List.flatMap_cons, List.nodup_append] at nodup
    obtain ⟨_, nodup, apart⟩ := nodup
    have run : Runs (i :: bs.map (·.1)) s r := run
    cases run with
    | @trap _ _ _ n e =>
      obtain ⟨c, keep, all⟩ := coined_run fresh.1 (fun x m => sub x (.inl m)) e c0
      obtain ⟨ex, tr⟩ := all c fun _ _ _ => rfl
      have ex : (coined (i, k)).exec (over C c s) = none := ex
      refine ⟨c, fun w x h => keep w x fun m => h (by simp [m]), ?_, tr, fun t e' => ?_⟩
      · simp only [List.map_cons, execInsts, ex, Option.map_none]
      · rw [ex] at e'; cases e'
    | @cons _ _ _ t n _ e rest =>
      obtain ⟨c1, keep1, all⟩ := coined_run fresh.1 (fun x m => sub x (.inl m)) e c0
      obtain ⟨c, keep, ex', tr'⟩ := coined_runs fresh.2 (fun x m => sub x (.inr m)) nodup rest c1
      obtain ⟨ex, tr⟩ := all c fun w x m => keep w x fun m' => apart _ m _ m' rfl
      have ex : (coined (i, k)).exec (over C c s) = some (over C c t) := ex
      refine ⟨c, fun w x h => ?_, ?_, tr, fun t' e' => ?_⟩
      · simp only [List.flatMap_cons, List.mem_append, not_or] at h
        rw [keep w x h.2, keep1 w x h.1]
      · simp only [List.map_cons, execInsts, ex]
        exact ex'
      · rw [ex] at e'; cases e'; exact tr'

/-! ## Followed coins -/

/-- The operand of one `freeze` of the new side, and its coin. -/
structure Track where
  w : Nat
  coin : Nat
  e : Expr w

def tracks : List (ChoiceInst × Nat) → Sym → List Track
  | [], _ => []
  | b :: bs, σ => (match b.1 with
      | .freeze w _ a => [⟨w, b.2, σ w a⟩]
      | _ => []) ++ tracks bs (σ.step (coined b))

theorem tracks_sound {read : (w i : Nat) → Value w} {c : (w : Nat) → Nat → BitVec w} :
    ∀ {bs : List (ChoiceInst × Nat)} {σ : Sym} {s : Regs}, σ.Describes read s →
      instsSafe (bs.map coined) σ = true → Tracked c bs s →
      ∀ t ∈ tracks bs σ, Refines (t.e.eval (plainEnv read)) (.val (c t.w t.coin))
  | [], _, _, _, _, _, _, m => by cases m
  | b :: bs, σ, s, h, safe, tr, t, m => by
    simp only [List.map_cons, instsSafe, Bool.and_eq_true] at safe
    simp only [tracks, List.mem_append] at m
    rcases m with m | m
    · obtain ⟨i, k⟩ := b
      cases i <;> simp only [List.mem_singleton, List.not_mem_nil] at m
      subst m
      show Refines ((σ _ _).eval (plainEnv read)) _
      rw [h]
      exact tr.1 _ _ _ rfl
    · have ex : (coined b).exec s = some (s.set (coined b).w (coined b).dst ((coined b).e.eval s.env)) := by
        simp [Inst.exec, Expr.safeAt_spec h _ safe.1]
      exact tracks_sound (h.set (coined b)) safe.2 (tr.2 _ ex) t m

/-- The coin of a track is a coin of the list. -/
theorem mem_tracks : ∀ {bs : List (ChoiceInst × Nat)} {σ : Sym} {t : Track}, t ∈ tracks bs σ →
    (t.w, t.coin) ∈ bs.flatMap coinOf
  | [], _, _, m => by cases m
  | b :: bs, σ, t, m => by
    simp only [tracks, List.mem_append] at m
    simp only [List.flatMap_cons, List.mem_append]
    rcases m with m | m
    · obtain ⟨i, k⟩ := b
      cases i <;> simp only [List.mem_singleton, List.not_mem_nil] at m
      subst m
      exact .inl (by simp [coinOf])
    · exact .inr (mem_tracks m)

/-- The tracks that the bits of `m` select. -/
def chosen : Nat → List Track → List Track
  | _, [] => []
  | m, t :: ts => if m % 2 = 1 then t :: chosen (m / 2) ts else chosen (m / 2) ts

theorem mem_chosen : ∀ {ts : List Track} {m : Nat} {t : Track}, t ∈ chosen m ts → t ∈ ts
  | [], _, _, h => by cases h
  | u :: ts, m, t, h => by
    unfold chosen at h
    split at h
    · rcases List.mem_cons.1 h with e | h
      · exact List.mem_cons.2 (.inl e)
      · exact List.mem_cons_of_mem _ (mem_chosen h)
    · exact List.mem_cons_of_mem _ (mem_chosen h)

/-- Replace the rule input of each listed coin by the operand of its `freeze`. -/
def followSym (regs : List (Nat × Nat)) : List Track → Sym
  | [] => fun _ i => .input i
  | t :: ts => fun w i => if h : t.w = w then
      (if regs[i]? = some (t.w, t.coin) then h ▸ t.e else followSym regs ts w i) else followSym regs ts w i

theorem followSym_refines {regs : List (Nat × Nat)} {s : Regs} {c : (w : Nat) → Nat → BitVec w} :
    ∀ {ts : List Track}, (∀ t ∈ ts, Refines (t.e.eval (plainEnv (initRead regs s))) (.val (c t.w t.coin)) ∧
      s t.w t.coin = .val (c t.w t.coin)) → ∀ w i,
      Refines ((followSym regs ts w i).eval (plainEnv (initRead regs s))) (initRead regs s w i)
  | [], _, w, i => .refl _
  | t :: ts, h, w, i => by
    have rest := followSym_refines (regs := regs) (fun t m => h t (List.mem_cons_of_mem _ m)) w i
    unfold followSym
    by_cases e : t.w = w
    · subst e
      by_cases g : regs[i]? = some (t.w, t.coin)
      · obtain ⟨a, b⟩ := h t (List.mem_cons_self ..)
        simp only [dite_true, g, ite_true]
        have : initRead regs s t.w i = s t.w t.coin := by simp [initRead, g]
        rw [this, b]
        exact a
      · simpa only [dite_true, g, ite_false] using rest
    · simpa only [e, dite_false] using rest

/-! ## The rule -/

/-- An output with its mask. -/
def followOut (regs : List (Nat × Nat)) (ts : List Track) (o : Nat × Output) : Output :=
  ⟨o.2.width, o.2.src, o.2.dst.subst (followSym regs (chosen o.1 ts))⟩

/-- `(width, position)` of each rule input that is a coin. -/
def coinSlots (C : List (Nat × Nat)) : List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | x :: xs, k => if (x.1, x.2.2) ∈ C then (x.1, k) :: coinSlots C xs (k+1) else coinSlots C xs (k+1)

theorem mem_coinSlots {C : List (Nat × Nat)} : ∀ {xs : List (Nat × Nat × Nat)} {k w j : Nat},
    (w, j) ∈ coinSlots C xs k → ∃ a b, k ≤ j ∧ xs[j-k]? = some (w, a, b) ∧ (w, b) ∈ C
  | [], _, _, _, h => by cases h
  | x :: xs, k, w, j, h => by
    have later : (w, j) ∈ coinSlots C xs (k+1) →
        ∃ a b, k ≤ j ∧ (x :: xs)[j-k]? = some (w, a, b) ∧ (w, b) ∈ C := by
      intro h
      obtain ⟨a, b, le, g, m⟩ := mem_coinSlots h
      refine ⟨a, b, by omega, ?_, m⟩
      have : j - k = (j - (k+1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]
      exact g
    unfold coinSlots at h
    split at h
    · rename_i m
      rcases List.mem_cons.1 h with e | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨x.2.1, x.2.2, Nat.le_refl _, by simp, m⟩
      · exact later h
    · exact later h

/-- Each listed input is defined. This is the form that the statement reader gives. -/
def definedAll : List (Nat × Nat) → Guard
  | [] => .always
  | [x] => .defined x.1 x.2
  | x :: xs => .conj (.defined x.1 x.2) (definedAll xs)

theorem definedAll_holds {e : Env} : ∀ {xs : List (Nat × Nat)},
    (∀ x ∈ xs, ∃ b, e.read x.1 x.2 = .val b) → (definedAll xs).holds e = true
  | [], _ => rfl
  | [x], h => by
    obtain ⟨b, eb⟩ := h x (by simp)
    simp [definedAll, Guard.holds, eb]
  | x :: y :: xs, h => by
    obtain ⟨b, eb⟩ := h x (by simp)
    have rest := definedAll_holds (e := e) (xs := y :: xs) fun z m => h z (List.mem_cons_of_mem _ m)
    simp [definedAll, Guard.holds, eb] at rest ⊢
    exact rest

def oldRegs (ins : List (Nat × Nat × Nat)) : List (Nat × Nat) := ins.map fun x => (x.1, x.2.1)
def newRegs (ins : List (Nat × Nat × Nat)) : List (Nat × Nat) := ins.map fun x => (x.1, x.2.2)

/-- The outputs of the statement with their masks: first the conditions of the plan, then the
    claims. An output is `(mask, complement, width, old register, new register)`. -/
def planClaims (ps : List Planned) (bs : List (ChoiceInst × Nat)) (ins ca cb : List (Nat × Nat × Nat))
    (outs : List (Nat × Bool × Nat × Nat × Nat)) : List (Nat × Output) :=
  owedAll ps (initSym (oldRegs ins) ca) ++ outs.map fun o =>
    (o.1, flipOutput (symExec (ps.map Planned.inst) (initSym (oldRegs ins) ca))
      (symExec (bs.map coined) (initSym (newRegs ins) cb)) o.2)

/-- The local statement of a region with choices. It has no choice. -/
def planRule (ps : List Planned) (bs : List (ChoiceInst × Nat)) (ins ca cb : List (Nat × Nat × Nat))
    (outs : List (Nat × Bool × Nat × Nat × Nat)) : Rule where
  inputs := ins.map (·.1)
  guard := definedAll (coinSlots (bs.flatMap coinOf) ins 0)
  outputs := (planClaims ps bs ins ca cb outs).map
    (followOut (newRegs ins) (tracks bs (initSym (newRegs ins) cb)))

/-- The literal facts that a list establishes. -/
def ChoiceInst.lit : ChoiceInst → List (Nat × Nat × Nat)
  | .det i => i.lit
  | _ => []

def choiceLits : List ChoiceInst → List (Nat × Nat × Nat)
  | [] => []
  | i :: rest => (if decide (i.def ∈ rest.map ChoiceInst.def) then [] else i.lit) ++ choiceLits rest

theorem Runs.lits {A : List ChoiceInst} {s t : Regs} (h : Runs A s (some t)) :
    ∀ w r n, (w, r, n) ∈ choiceLits A → t w r = constVal w n := by
  induction A generalizing s with
  | nil => intro w r n m; cases m
  | cons i A ih =>
    intro w r n m
    cases h with
    | cons e rest =>
      simp only [choiceLits, List.mem_append] at m
      rcases m with m | m
      · by_cases c : i.def ∈ A.map ChoiceInst.def
        · simp [c] at m
        · simp only [c, decide_false, Bool.false_eq_true, ite_false] at m
          cases i with
          | det j =>
            have m : (w, r, n) ∈ j.lit := m
            have d := j.lit_def m
            have no : (w, r) ∉ A.map ChoiceInst.def := fun q => c (by rw [d] at q; exact q)
            rw [rest.keep no]
            simp only [ChoiceInst.run, Inst.exec] at e
            split at e
            · cases e
            · cases e
              exact j.lit_spec s s.env w r n m
          | _ => cases m
      · exact ih rest w r n m

/-- The kernel test of the step. Everything about the registers is here, and the values are in the rule. -/
def plannedOK (D : Rel) (ps : List Planned) (bs : List (ChoiceInst × Nat))
    (ins ca cb : List (Nat × Nat × Nat)) (outs : List (Nat × Bool × Nat × Nat × Nat)) (D' : Rel) : Bool :=
  let C := bs.flatMap coinOf
  decide C.Nodup && bs.all (fun b => freshFor C b.1) &&
  ins.all (fun x => if (x.1, x.2.2) ∈ C then x.2.1 == x.2.2 else
    D.related x.1 x.2.1 x.2.2) &&
  subsetOf ca D.oldConst && subsetOf cb D.newConst && cb.all (fun x => notCoin C x.1 x.2.1) &&
  instsSafe (bs.map coined) (initSym (newRegs ins) cb) &&
  planOK (inputOK ins) C ps (initSym (oldRegs ins) ca) &&
  outs.all (fun o => visible (inputOK ins) C (symExec (ps.map Planned.inst) (initSym (oldRegs ins) ca))
      (if o.2.1 then 1 else o.2.2.1) o.2.2.2.1 && notCoin C (if o.2.1 then 1 else o.2.2.1) o.2.2.2.2) &&
  (planClaims ps bs ins ca cb outs).all (fun o => o.1 == 0 || o.2.dst.monoOn fun _ _ => true) &&
  frameOK D (ps.map fun p => p.site.def) (bs.map fun b => b.1.def) (plainOuts (outs.map (·.2)))
    (choiceLits (ps.map Planned.site)) (choiceLits (bs.map (·.1))) D' (flipOuts (outs.map (·.2)))

theorem subst_input {w : Nat} (x : Expr w) (e : Env) : (x.subst fun _ i => .input i).eval e = x.eval e := by
  rw [Expr.eval_subst]; rfl

/-- **The step rule.** A certificate of `planRule` proves the region with its choices. For each new
    choice the plan gives one old choice, and it serves all outputs together. -/
theorem ChoicesSim.planned {D D' : Rel} {ps : List Planned} {bs : List (ChoiceInst × Nat)}
    {ins ca cb : List (Nat × Nat × Nat)} {outs : List (Nat × Bool × Nat × Nat × Nat)}
    (valid : (planRule ps bs ins ca cb outs).Valid) (ok : plannedOK D ps bs ins ca cb outs D' = true) :
    ChoicesSim D (ps.map Planned.site) (bs.map (·.1)) D' := by
  simp only [plannedOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nodup, fresh⟩, hin⟩, hca⟩, hcb⟩, hcf⟩, safe⟩, plan⟩, hout⟩, mono⟩, frame⟩ := ok
  simp only [subsetOf, List.all_eq_true, decide_eq_true_eq] at hca hcb
  simp only [List.all_eq_true] at hin hcf hout mono
  intro so sn hd rn run
  obtain ⟨c, _, ex, tracked⟩ := coined_runs fresh (fun _ m => m) nodup run fun _ _ => 0
  generalize hC : bs.flatMap coinOf = C at *
  -- The environment of the rule: the inputs of the new side, and the coins.
  let s := over C c sn
  let e := plainEnv (initRead (newRegs ins) s)
  have describes : (initSym (newRegs ins) cb).Describes (initRead (newRegs ins) s) s :=
    initSym_eval (newRegs ins) cb s fun w i n m => by
      show over C c sn w i = _
      rw [over_free (notCoin_iff.1 (hcf _ m))]
      exact hd.newConst w i n (hcb _ m)
  have slot : ∀ (k : Nat) (x : Nat × Nat × Nat), ins[k]? = some x →
      initRead (newRegs ins) s x.1 k = s x.1 x.2.2 := by
    intro k x h
    simp [initRead, newRegs, h]
  have sound : e.Sound := by
    intro w i
    refine ⟨by simp [e, plainEnv], ?_⟩
    cases e.read w i <;> simp [e, plainEnv]
  have guard : (planRule ps bs ins ca cb outs).guard.holds e = true := by
    show (definedAll (coinSlots (bs.flatMap coinOf) ins 0)).holds e = true
    rw [hC]
    refine definedAll_holds fun x m => ?_
    obtain ⟨a, b, _, g, mem⟩ := mem_coinSlots (w := x.1) (j := x.2) m
    refine ⟨c x.1 b, ?_⟩
    have r := slot x.2 (x.1, a, b) (by simpa using g)
    show initRead (newRegs ins) s x.1 x.2 = _
    rw [r]
    exact over_coin mem
  have pure := execInsts_of_safe describes safe
  obtain ⟨tn, er⟩ : ∃ tn, rn = some tn := by
    cases rn with
    | none => rw [ex] at pure; cases pure
    | some tn => exact ⟨tn, rfl⟩
  subst er
  have final : over C c tn = pureExec (bs.map coined) s := by
    rw [ex] at pure
    exact Option.some.inj pure
  have high : ∀ w b, (symExec (bs.map coined) (initSym (newRegs ins) cb) w b).eval e = over C c tn w b := by
    intro w b
    rw [final]
    exact symExec_eval (bs.map coined) _ s _ describes w b
  have follows := tracks_sound describes safe tracked
  -- Each statement of the rule holds without its mask.
  have claims : ∀ o ∈ planClaims ps bs ins ca cb outs, Refines (o.2.src.eval e) (o.2.dst.eval e) := by
    intro o m
    have v := valid e sound guard _ (List.mem_map.2 ⟨o, m, rfl⟩)
    have v : Refines (o.2.src.eval e) ((o.2.dst.subst (followSym (newRegs ins)
      (chosen o.1 (tracks bs (initSym (newRegs ins) cb))))).eval e) := v
    refine v.trans ?_
    have mo := mono o m
    simp only [Bool.or_eq_true, beq_iff_eq] at mo
    rcases mo with z | mo
    · have none : ∀ ts, chosen 0 ts = [] := by
        intro ts
        induction ts with
        | nil => rfl
        | cons t ts ih => simpa [chosen] using ih
      rw [z, none]
      exact (subst_input o.2.dst e) ▸ .refl _
    · rw [Expr.eval_subst]
      refine Expr.eval_mono (ok := fun _ _ => true) (fun w i _ => ?_) _ mo
      refine followSym_refines (c := c) (fun t mt => ?_) w i
      have mt := mem_chosen mt
      refine ⟨follows t mt, over_coin ?_⟩
      rw [← hC]
      exact mem_tracks mt
  have start : Below (inputOK ins) C (initSym (oldRegs ins) ca) so e := by
    intro w a p
    simp only [visible, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at p
    obtain ⟨free, p⟩ := p
    unfold initSym at p ⊢
    cases f : findConst w a ca with
    | some n =>
      have eq := hd.oldConst w a n (hca _ (findConst_mem f))
      rw [eq]
      exact .refl _
    | none =>
      simp only [f] at p ⊢
      cases g : findSlot (w, a) (oldRegs ins) 0 with
      | none =>
        simp only [g, Expr.monoOn, inputOK] at p
        have : ins[(oldRegs ins).length + a]? = none := by simp [oldRegs]
        rw [this] at p
        cases p
      | some k =>
        simp only [g]
        have at' := (findSlot_get g).2
        simp only [Nat.sub_zero, oldRegs, List.getElem?_map, Option.map_eq_some_iff] at at'
        obtain ⟨x, gx, ex⟩ := at'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ex
        show Refines _ (initRead (newRegs ins) s x.1 k)
        rw [slot k x gx]
        have h := hin x (List.mem_of_getElem? gx)
        by_cases coin : (x.1, x.2.2) ∈ C
        · simp only [coin, ite_true, beq_iff_eq] at h
          rw [h] at free
          exact absurd coin free
        · simp only [coin, ite_false] at h
          show Refines _ (over C c sn x.1 x.2.2)
          rw [over_free coin]
          exact hd.related h
  rcases plan_sound start plan fun o m => claims o (List.mem_append.2 (.inl m)) with u | ⟨to, ro, below⟩
  · exact .inl u
  · refine .inr ⟨to, tn, ro, rfl, ?_⟩
    have vals : ∀ o ∈ outs.map (·.2), Refines
        ((flipOutput (symExec (ps.map Planned.inst) (initSym (oldRegs ins) ca))
          (symExec (bs.map coined) (initSym (newRegs ins) cb)) o).src.eval e)
        ((flipOutput (symExec (ps.map Planned.inst) (initSym (oldRegs ins) ca))
          (symExec (bs.map coined) (initSym (newRegs ins) cb)) o).dst.eval e) := by
      intro o m
      obtain ⟨o', m', rfl⟩ := List.mem_map.1 m
      exact claims _ (List.mem_append.2 (.inr (List.mem_map.2 ⟨o', m', rfl⟩)))
    refine hd.frame frame (fun _ _ no => ro.keep ?_) (fun _ _ no => run.keep ?_) ?_ (ro.lits) (run.lits) ?_
    · simpa [Function.comp_def] using no
    · simpa [Function.comp_def] using no
    · intro w a b m
      simp only [plainOuts, List.mem_filterMap] at m
      obtain ⟨⟨f, x⟩, m, h⟩ := m
      cases f with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        have v := vals _ m
        obtain ⟨o', m', eo⟩ := List.mem_map.1 m
        have q := hout o' m'
        rw [eo] at q
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at q
        have v : Refines ((symExec (ps.map Planned.inst) (initSym (oldRegs ins) ca) w a).eval e)
          ((symExec (bs.map coined) (initSym (newRegs ins) cb) w b).eval e) := v
        rw [high, over_free (notCoin_iff.1 q.2)] at v
        exact (below w a q.1).trans v
    · intro a b m
      simp only [flipOuts, List.mem_filterMap] at m
      obtain ⟨⟨f, x⟩, m, h⟩ := m
      cases f with
      | false => simp at h
      | true =>
        simp only [ite_true, Option.some.injEq] at h
        have v := vals _ m
        obtain ⟨o', m', eo⟩ := List.mem_map.1 m
        have q := hout o' m'
        rw [eo] at q
        simp only [ite_true, Bool.and_eq_true] at q
        obtain ⟨y, x⟩ := x
        have h : x = (a, b) := h
        subst h
        have v : Refines (flip ((symExec (ps.map Planned.inst) (initSym (oldRegs ins) ca) 1 a).eval e))
          ((symExec (bs.map coined) (initSym (newRegs ins) cb) 1 b).eval e) := v
        rw [high, over_free (notCoin_iff.1 q.2)] at v
        exact (flip_mono (below 1 a q.1)).trans v

end GMIR
