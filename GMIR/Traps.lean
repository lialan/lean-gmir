import GMIR.Simulation

/-!
Division and remainder in a complete program (I04).

`Expr.traps` in GMIR/Program.lean decides when a division is immediate undefined
behavior. This file does not repeat that decision. It writes it as a condition
that a statement can hold (`Expr.runs`), proves that both agree (`runs_iff`), and
uses the condition for the composition of regions.

* `udiv_traps_iff`, `sdiv_traps_iff`  the exact conditions, in integers. The
  remainder has the conditions of the division with the same sign.
* `guardRule`  a local statement with divisions that can trap. The source values
  count only where no source division traps. One more output says that then no
  target division traps.
* `InstsSim.traps`  a changed region whose new side can trap. Each trap of the
  new side has a trap of the old side as its reason.
* `InstsSim.flipTraps`  the same for a region that also gives the complement of a
  branch condition.
-/

namespace GMIR
open RegionCore

/-! ## The conditions in integers -/

theorem zero_iff {w : Nat} (y : BitVec w) : y = 0#w ↔ y.toNat = 0 :=
  ⟨fun h => by simp [h], fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩

theorem ofBool_iff (b : Bool) : BitVec.ofBool b = 1#1 ↔ b = true := by cases b <;> decide

section
variable {w : Nat} (e : Env) {a b : Expr w}

/-- An unsigned division or remainder traps exactly if the divisor is zero or poison. -/
theorem udiv_traps_iff (paired rem : Bool) :
    (Expr.division false paired rem a b).traps e = true ↔
      b.eval e = .poison ∨ ∃ y, b.eval e = .val y ∧ y.toNat = 0 := by
  simp only [Expr.traps]
  cases b.eval e with
  | poison => simp
  | val y => simp [zero_iff]

/-- A signed division or remainder also traps if the quotient does not fit: the
    signed minimum by minus one. A poison dividend can be the signed minimum. -/
theorem sdiv_traps_iff (paired rem : Bool) :
    (Expr.division true paired rem a b).traps e = true ↔
      b.eval e = .poison ∨ ∃ y, b.eval e = .val y ∧
        (y.toNat = 0 ∨ y = BitVec.allOnes w ∧
          (a.eval e = .poison ∨ a.eval e = .val (BitVec.intMin w))) := by
  simp only [Expr.traps]
  cases b.eval e with
  | poison => simp
  | val y => cases a.eval e <;> simp [zero_iff]

/-- Division and remainder have the same exceptional inputs. -/
theorem rem_traps (signed paired paired' rem rem' : Bool) :
    (Expr.division signed paired rem a b).traps e =
      (Expr.division signed paired' rem' a b).traps e := by
  simp only [Expr.traps]

end

/-! ## The condition as an expression -/

/-- The operands of a field are defined and in the range: a defined 1. The field of zero is zero there,
    and it is poison for each other pair of operands. -/
def inField (w : Nat) {v : Nat} (o k : Expr v) : Expr 1 :=
  .cmp .eq (.field false false (.lit (0 : BitVec w)) o k) (.lit 0)

theorem inField_iff (e : Env) (w : Nat) {v : Nat} (o k : Expr v) :
    (inField w o k).eval e = .val 1 ↔ fieldRuns w (o.eval e) (k.eval e) = true := by
  simp only [inField, Expr.eval]
  cases o.eval e with
  | poison => cases k.eval e <;> simp [dynamicField, fieldRuns, compareVal]
  | val a =>
    cases k.eval e with
    | poison => simp [dynamicField, fieldRuns, compareVal]
    | val b =>
      simp only [dynamicField, fieldRuns]
      cases fieldRange w a.toNat b.toNat <;> simp [compareVal, bitField]

/-- The condition that an instruction does not trap: a defined 1. A zero or a
    poison bit means that it traps. `none` is an instruction that never traps. -/
def Expr.runs : {w : Nat} → Expr w → Option (Expr 1)
  | w, .division signed _ _ a b =>
    let nonzero : Expr 1 := .cmp .ne b (.lit 0)
    some (if signed then
      .select (.cmp .eq b (.lit (BitVec.allOnes w))) (.cmp .ne a (.lit (BitVec.intMin w))) nonzero
    else nonzero)
  | _, .fix op scale edge ub a b up => if op.div || ub then some (.fixRuns op scale edge a b up) else none
  | w, .field _ ub _ o k => if ub then some (inField w o k) else none
  | _, .requireBit _ a => a.runs
  | _, _ => none

theorem Expr.runs_iff (e : Env) : {w : Nat} → (x : Expr w) →
    (x.traps e = false ↔ ∀ c, x.runs = some c → c.eval e = .val 1)
  | w, .division signed _ _ a b => by
    simp only [Expr.runs, Expr.traps, Option.some.injEq, forall_eq']
    cases signed
    · simp only [Bool.false_eq_true, ite_false, Expr.eval, compareVal]
      cases b.eval e with
      | poison => simp
      | val y =>
        by_cases z : y = 0
        · subst z; simp
        · have z' : ¬y = 0#w := z
          simp [z', ofBool_iff]
    · simp only [ite_true, Expr.eval, compareVal]
      cases b.eval e with
      | poison => simp [choose]
      | val y =>
        by_cases m : y = BitVec.allOnes w
        · subst m
          cases a.eval e with
          | poison => simp [choose]
          | val x =>
            by_cases z : BitVec.allOnes w = 0
            · have zero : w = 0 := by
                by_cases n : w = 0
                · exact n
                · have t := congrArg (BitVec.getLsbD · 0) z
                  simp at t
                  omega
              subst zero
              have : x = BitVec.intMin 0 := BitVec.eq_of_toNat_eq (by omega)
              subst this
              simp [choose]
            · by_cases i : x = BitVec.intMin w
              · subst i; simp [choose]
              · have z' : ¬BitVec.allOnes w = 0#w := z
                simp only [BitVec.ofNat_eq_ofNat] at z
                simp [choose, i, z, ofBool_iff]
        · have m' : ¬BitVec.ofBool (y == BitVec.allOnes w) = 1#1 := by simp [ofBool_iff, m]
          by_cases z : y = 0
          · subst z
            have m0 : ¬BitVec.ofBool (0#w == BitVec.allOnes w) = 1#1 := m'
            simp [choose, m0]
          · have z' : ¬y = 0#w := z
            simp only [choose]
            simp [z', ofBool_iff, m]
  | _, .fix op scale edge ub a b up => by
    simp only [Expr.runs, Expr.traps]
    cases op.div || ub with
    | false => simp
    | true =>
      simp only [ite_true, Option.some.injEq, forall_eq', Bool.true_and, Expr.eval, Bool.not_eq_false',
        Value.isOne_iff]
  | w, .field _ ub _ o k => by
    simp only [Expr.runs, Expr.traps]
    cases ub with
    | false => simp
    | true =>
      simp only [ite_true, Option.some.injEq, forall_eq', Bool.true_and, Bool.not_eq_false', inField_iff]
  | _, .requireBit _ a => by
    simp only [Expr.runs, Expr.traps]
    exact Expr.runs_iff e a
  | _, .input _ | _, .lit _ | _, .within .. | _, .bin .. | _, .mulLow .. | _, .maskedField ..
  | _, .frexpMant .. | _, .frexpExp .. | _, .ldexp ..
  | _, .classMask .. | _, .fraction .. | _, .exponent .. | _, .scaledNibble .. | _, .orc ..
  | _, .rotateBy .. | _, .shlSat .. | _, .cmp3 .. | _, .shl .. | _, .lshr .. | _, .ashr ..
  | _, .fpSign .. | _, .copySign .. | _, .fpClass .. | _, .truth .. | _, .fcmp .. | _, .fpResize ..
  | _, .fromFPSat .. | _, .fromFP .. | _, .toFP .. | _, .sextInReg .. | _, .resize .. | _, .cmp ..
  | _, .abs .. | _, .select .. | _, .truncSat .. | _, .extract .. | _, .insert .. | _, .bfx .. | _, .fixRuns ..
  | _, .merge .. | _, .part .. | _, .count .. | _, .reverse .. | _, .funnelShift ..
  | _, .carryLow .. | _, .carryOut .. | _, .wrapped .. | _, .overflow .. => by
    simp [Expr.runs, Expr.traps]

/-- The conditions of a list of instructions, over the inputs of the symbolic
    state. A division by a known safe literal has none. -/
def trapConds : List Inst → Sym → List (Expr 1)
  | [], _ => []
  | i :: rest, σ =>
    (if i.e.safeAt σ then [] else (i.e.runs.map (Expr.subst σ)).toList) ++
      trapConds rest (σ.set i.w i.dst (i.e.subst σ))

/-- Each condition of the list holds. -/
def Holds (e : Env) (cs : List (Expr 1)) : Prop := ∀ c ∈ cs, c.eval e = .val 1

theorem Holds.append {e : Env} {cs ds : List (Expr 1)} (h : Holds e cs) (g : Holds e ds) :
    Holds e (cs ++ ds) := fun c m => (List.mem_append.1 m).elim (h c) (g c)

/-- The instructions finish exactly if each condition holds. -/
theorem execInsts_conds {A : List Inst} {σ : Sym} {read : (w i : Nat) → Value w} {s : Regs}
    (h : σ.Describes read s) :
    execInsts A s = some (pureExec A s) ↔ Holds (plainEnv read) (trapConds A σ) := by
  induction A generalizing σ s with
  | nil => simp [execInsts, pureExec, trapConds, Holds]
  | cons i A ih =>
    have next := ih (h.set i)
    have here : i.e.traps s.env = false ↔ Holds (plainEnv read)
        (if i.e.safeAt σ then [] else (i.e.runs.map (Expr.subst σ)).toList) := by
      by_cases safe : i.e.safeAt σ = true
      · simp [safe, Holds, Expr.safeAt_spec h i.e safe]
      · rw [Expr.runs_iff]
        simp only [safe, Bool.false_eq_true, ite_false, Holds]
        cases i.e.runs with
        | none => simp
        | some c => simp [Expr.eval_subst, h.env]
    simp only [execInsts, Inst.exec, pureExec, trapConds]
    constructor
    · intro run
      by_cases t : i.e.traps s.env = true
      · simp [t] at run
      · simp only [t] at run
        exact (here.1 (by simpa using t)).append (next.1 run)
    · intro all
      have t := here.2 fun c m => all c (List.mem_append.2 (.inl m))
      simp only [t, Bool.false_eq_true, ite_false]
      exact next.2 fun c m => all c (List.mem_append.2 (.inr m))

/-! ## Local statements -/

/-- The value, or poison if one of the conditions does not hold. -/
def Expr.under (cs : List (Expr 1)) {w : Nat} (x : Expr w) : Expr w :=
  cs.foldr (fun c y => .requireBit c y) x

theorem Expr.under_holds {e : Env} {cs : List (Expr 1)} (h : Holds e cs) {w : Nat} (x : Expr w) :
    (x.under cs).eval e = x.eval e := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have rest := ih fun d m => h d (.tail _ m)
    simp only [Expr.under] at rest
    simp only [Expr.under, List.foldr_cons, Expr.eval, h c (.head _), rest]
    simp [GMIR.requireBit, choose]

theorem Expr.under_fails {e : Env} {cs : List (Expr 1)} (h : ¬Holds e cs) {w : Nat} (x : Expr w) :
    (x.under cs).eval e = .poison := by
  induction cs with
  | nil => exact absurd (fun c m => by cases m) h
  | cons c cs ih =>
    simp only [Expr.under, List.foldr_cons, Expr.eval]
    cases v : c.eval e with
    | poison => rfl
    | val k =>
      by_cases one : k = 1
      · subst one
        have rest : ¬Holds e cs := fun g => h fun d m => by
          rcases List.mem_cons.1 m with rfl | m
          · exact v
          · exact g d m
        have rest := ih rest
        simp only [Expr.under] at rest
        simp [rest, GMIR.requireBit, choose]
      · have one' : ¬k = 1#1 := one
        simp [GMIR.requireBit, choose, one']

/-- `r` holds on the inputs where the source runs, and the target runs there too. -/
def TrapValid (cs ct : List (Expr 1)) (r : Rule) : Prop :=
  ∀ e : Env, e.Sound → r.guard.holds e = true → Holds e cs →
    Holds e ct ∧ ∀ o ∈ r.outputs, Refines (o.src.eval e) (o.dst.eval e)

/-- The statement that the local prover gets for divisions that can trap.
    `integration/traps.py` writes this form. -/
def guardRule (cs ct : List (Expr 1)) (r : Rule) : Rule where
  inputs := r.inputs
  guard := r.guard
  outputs := r.outputs.map (fun o => ⟨o.width, o.src.under cs, o.dst⟩) ++
    [⟨1, (Expr.lit 1).under cs, (Expr.lit 1).under ct⟩]

/-- The statement means `TrapValid`. Nothing is lost: both directions hold. -/
theorem guardRule_valid {cs ct : List (Expr 1)} {r : Rule} :
    (guardRule cs ct r).Valid ↔ TrapValid cs ct r := by
  constructor
  · intro v e sound guard hs
    constructor
    · have t := v e sound guard ⟨1, (Expr.lit 1).under cs, (Expr.lit 1).under ct⟩ (by simp [guardRule])
      simp only [Expr.under_holds hs] at t
      by_cases ht : Holds e ct
      · exact ht
      · rw [Expr.under_fails ht] at t
        exact t.elim
    · intro o m
      have t := v e sound guard ⟨o.width, o.src.under cs, o.dst⟩
        (List.mem_append.2 (.inl (List.mem_map.2 ⟨o, m, rfl⟩)))
      simpa only [Expr.under_holds hs] using t
  · intro v e sound guard o m
    by_cases hs : Holds e cs
    · obtain ⟨ht, vals⟩ := v e sound guard hs
      rcases List.mem_append.1 m with m | m
      · obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
        simpa only [Expr.under_holds hs] using vals p mp
      · simp only [List.mem_singleton] at m
        subst m
        simp only [Expr.under_holds hs, Expr.under_holds ht]
        exact .refl _
    · have p : o.src.eval e = .poison := by
        rcases List.mem_append.1 m with m | m
        · obtain ⟨p, _, rfl⟩ := List.mem_map.1 m
          exact Expr.under_fails hs _
        · simp only [List.mem_singleton] at m
          subst m
          exact Expr.under_fails hs _
      rw [p]
      trivial

/-- A statement without a condition holds under each condition. -/
theorem TrapValid.plain {cs : List (Expr 1)} {r : Rule} (v : r.Valid) : TrapValid cs [] r :=
  fun e sound guard _ => ⟨(fun _ m => by cases m), v e sound guard⟩

/-- One more output that both sides compute by the same expression (`flipRule_keep`). -/
theorem TrapValid.flipKeep {cs ct : List (Expr 1)} {A B : List Inst} {ins ca cb : List (Nat × Nat × Nat)}
    {o : Nat × Nat × Nat} {os : List (Bool × Nat × Nat × Nat)}
    (h : symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) o.1 o.2.1 =
         symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) o.1 o.2.2)
    (v : TrapValid cs ct (flipRule A B ins ca cb os)) :
    TrapValid cs ct (flipRule A B ins ca cb ((false, o) :: os)) := by
  intro e sound guard hs
  obtain ⟨ht, vals⟩ := v e sound guard hs
  refine ⟨ht, fun x hx => ?_⟩
  simp only [flipRule, List.map_cons, List.mem_cons] at hx
  rcases hx with hx | hx
  · subst hx
    show Refines ((symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) o.1 o.2.1).eval e)
      ((symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) o.1 o.2.2).eval e)
    rw [h]
    exact .refl _
  · exact vals x hx

/-- `flipKeep` for a region without a complement (`regionRule_keep`). -/
theorem TrapValid.keep {cs ct : List (Expr 1)} {A B : List Inst} {ins ca cb : List (Nat × Nat × Nat)}
    {o : Nat × Nat × Nat} {os : List (Nat × Nat × Nat)}
    (h : symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) o.1 o.2.1 =
         symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) o.1 o.2.2)
    (v : TrapValid cs ct (regionRule A B ins ca cb os)) :
    TrapValid cs ct (regionRule A B ins ca cb (o :: os)) := by
  rw [← flipRule_plain] at v ⊢
  exact v.flipKeep h

/-- `Rule.Valid.at` under conditions. -/
theorem TrapValid.at {cs ct : List (Expr 1)} {r r' : Rule} (ks : List Nat) (v : TrapValid cs ct r)
    (guard : r'.guard = r.guard) (outs : r'.outputs = ks.filterMap (r.outputs[·]?)) : TrapValid cs ct r' := by
  intro e sound g hs
  obtain ⟨ht, vals⟩ := v e sound (guard ▸ g) hs
  refine ⟨ht, fun o m => ?_⟩
  rw [outs] at m
  obtain ⟨k, _, h⟩ := List.mem_filterMap.1 m
  exact vals o (List.mem_of_getElem? h)

/-! ## Composition -/

/-- The entries of a list at the given positions. -/
def pick (cs : List (Expr 1)) (ks : List Nat) : List (Expr 1) := ks.filterMap fun k => cs[k]?

theorem pick_holds {e : Env} {cs : List (Expr 1)} (h : Holds e cs) (ks : List Nat) :
    Holds e (pick cs ks) := by
  intro c m
  obtain ⟨k, _, g⟩ := List.mem_filterMap.1 m
  exact h c (List.mem_of_getElem? g)

/-- The conditions of the old side and of the new side of a region. -/
def oldConds (A : List Inst) (ins ca : List (Nat × Nat × Nat)) : List (Expr 1) :=
  trapConds A (initSym (ins.map fun x => (x.1, x.2.1)) ca)
def newConds (B : List Inst) (ins cb : List (Nat × Nat × Nat)) : List (Expr 1) :=
  trapConds B (initSym (ins.map fun x => (x.1, x.2.2)) cb)

/-- `flipRegionOK` without the demand that the new side is safe. The old conditions
    that the proof uses must keep their value on the new side. -/
def flipTrapRegionOK (D : Rel) (A B : List Inst) (ins ca cb : List (Nat × Nat × Nat))
    (outs : List (Bool × Nat × Nat × Nat)) (is us : List Nat) (D' : Rel) : Bool :=
  ins.all (fun x => D.related x.1 x.2.1 x.2.2) &&
  subsetOf ca D.oldConst && subsetOf cb D.newConst &&
  (pick (oldConds A ins ca) is ++ pick (oldConds A ins ca) us).all (Expr.monoOn (inputOK ins)) &&
  outs.all (fun o => (symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca)
    (if o.1 then 1 else o.2.1) o.2.2.1).monoOn (inputOK ins)) &&
  frameOK D (A.map Inst.def) (B.map Inst.def) (plainOuts outs) (litsOf A) (litsOf B) D' (flipOuts outs)

/-- A changed region whose new side can trap. `is` names the old conditions that
    the local statement assumes. Each condition of the new side is a conclusion of
    that statement (`ct`) or an old condition itself (`us`): a division that both
    sides run with related operands needs no local proof. -/
theorem InstsSim.flipTraps {D D' : Rel} {A B : List Inst} {ins ca cb : List (Nat × Nat × Nat)}
    {outs : List (Bool × Nat × Nat × Nat)} {is us ks : List Nat} {ct : List (Expr 1)}
    (valid : TrapValid (pick (oldConds A ins ca) is) ct (flipRule A B ins ca cb outs))
    (new : newConds B ins cb = pick (ct ++ pick (oldConds A ins ca) us) ks)
    (ok : flipTrapRegionOK D A B ins ca cb outs is us D' = true) : InstsSim D A B D' := by
  simp only [flipTrapRegionOK, Bool.and_eq_true, List.all_eq_true, subsetOf, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hin, hca⟩, hcb⟩, hconds⟩, hmono⟩, hframe⟩ := ok
  intro so sn hd to run
  have eo := execInsts_pure run
  subst eo
  have so_init := initSym_eval (ins.map fun x => (x.1, x.2.1)) ca so fun w i n c => hd.oldConst w i n (hca _ c)
  have sn_init := initSym_eval (ins.map fun x => (x.1, x.2.2)) cb sn fun w i n c => hd.newConst w i n (hcb _ c)
  -- The old side ran, so its conditions hold. A defined bit has the same value on the new side.
  have old : Holds (oldEnv ins so) (oldConds A ins ca) := (execInsts_conds so_init).1 run
  have carry : ∀ qs, (∀ c ∈ pick (oldConds A ins ca) qs, c.monoOn (inputOK ins) = true) →
      Holds (newEnv ins sn) (pick (oldConds A ins ca) qs) := by
    intro qs mono c m
    have r := Expr.eval_mono (region_envs hd hin) c (mono c m)
    rw [pick_holds old qs c m] at r
    exact r.eq_of_val
  have hs := carry is fun c m => hconds c (List.mem_append.2 (.inl m))
  have hu := carry us fun c m => hconds c (List.mem_append.2 (.inr m))
  obtain ⟨ht, vals⟩ := valid _ (newEnv_sound ins sn) rfl hs
  have runs : execInsts B sn = some (pureExec B sn) := by
    refine (execInsts_conds sn_init).2 ?_
    have all := pick_holds (ht.append hu) ks
    rw [← new] at all
    exact all
  obtain ⟨low, high⟩ := region_values (A := A) (B := B) hd hin hca hcb
  obtain ⟨plain, flipped⟩ := flip_outputs (fun o m => low _ _ (hmono o m)) high vals
  exact ⟨pureExec B sn, runs, hd.frame hframe (pureExec_keep A so) (pureExec_keep B sn) plain
    (pureExec_lits A so) (pureExec_lits B sn) flipped⟩

/-- `flipTraps` for a region without a complement. -/
def trapRegionOK (D : Rel) (A B : List Inst) (ins ca cb outs : List (Nat × Nat × Nat))
    (is us : List Nat) (D' : Rel) : Bool :=
  flipTrapRegionOK D A B ins ca cb (outs.map fun o => (false, o)) is us D'

theorem InstsSim.traps {D D' : Rel} {A B : List Inst} {ins ca cb outs : List (Nat × Nat × Nat)}
    {is us ks : List Nat} {ct : List (Expr 1)}
    (valid : TrapValid (pick (oldConds A ins ca) is) ct (regionRule A B ins ca cb outs))
    (new : newConds B ins cb = pick (ct ++ pick (oldConds A ins ca) us) ks)
    (ok : trapRegionOK D A B ins ca cb outs is us D' = true) : InstsSim D A B D' :=
  .flipTraps (by rw [flipRule_plain]; exact valid) new ok

/-- An instruction of the new side only, whose divisor is a known safe literal. -/
def safeOnlyOK (D : Rel) (i : Inst) (D' : Rel) : Bool :=
  i.e.safeAt (initSym [] D.newConst) && frameOK D [] [i.def] [] [] i.lit D'

theorem InstsSim.safeOnly {D D' : Rel} {i : Inst} (ok : safeOnlyOK D i D' = true) :
    InstsSim D [] [i] D' := by
  simp only [safeOnlyOK, Bool.and_eq_true] at ok
  intro so sn hd to run
  cases run
  have safe := Expr.safeAt_spec (initSym_eval [] D.newConst sn hd.newConst) i.e ok.1
  simp only [execInsts, Inst.exec, safe, Bool.false_eq_true, ite_false]
  exact ⟨_, rfl, hd.frame ok.2 (fun _ _ _ => rfl) (Inst.keep i sn _) (by simp) (by simp)
    (Inst.lit_spec i sn _)⟩

end GMIR
