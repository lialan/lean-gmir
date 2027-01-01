import GMIR.MemoryBulk
import GMIR.MemoryPicks
import GMIR.MemoryReads
import GMIR.MemorySites
import GMIR.MemoryFlow

/-!
One access and its parts (a split load or store, or the merge of adjacent accesses).

The legalizer divides an access of `n` bytes into smaller accesses at the same base plus constants. The two sides have no common
order of accesses, so no rule for one pair of accesses applies. `dividedOK` runs the complete old side first (`MemRel.sourceSide`),
and then the complete new side (`MemorySim.weave`). It computes

* from the old accesses: the permission and the alignment of each byte, and that no range goes around the end of the address space;
* for each byte that the new side reads or writes: a permission of the old side;
* for each bit of a stored or returned value: the bit of the old side.

The last instructions of both sides copy the results into the observed registers. They can write the register of the base
pointer, so they run after all accesses.

`mir-infra/gmir/Expand.cpp` selects this form. It is only a selection: this file checks each condition.
-/

namespace GMIR
open RegionCore

/-! ## The old side alone -/

/-- An old access ran, so its address is not poison. Then a `nuw` sum in the address register has the value without the flag. -/
def MemRel.reveal (J : MemRel) (e : MemoryEffect) : MemRel :=
  { J with facts := (J.defs.filterMap fun i =>
      if i.w = e.aw ∧ i.dst = e.addr then
        match i.e.nuwSum with
        | none => none
        | some (p, q) => match resolve J.facts i.w q with
          | (none, k) => some ⟨i.w, i.dst, (resolve J.facts i.w p).1, (resolve J.facts i.w p).2 + k⟩
          | _ => none
      else none) ++ J.facts }

theorem MemRel.Holds.reveal {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn) {e : MemoryEffect}
    {x : BitVec e.aw} (hx : so e.aw e.addr = .val x) : (J.reveal e).Holds so mo mn := by
  refine ⟨h.access, fun f m => ?_, h.held, h.bytes, h.done, h.defs, h.bits, h.parts, h.aparts⟩
  rcases List.mem_append.1 m with m | m
  · obtain ⟨i, mi, ei⟩ := List.mem_filterMap.1 m
    split at ei
    · rename_i same
      split at ei
      · cases ei
      rename_i p q sum
      split at ei
      · rename_i k ek
        cases ei
        have st := h.defs i mi
        have vp := resolve_spec h.facts i.w p
        have vq := resolve_spec h.facts i.w q
        rw [ek] at vq
        obtain ⟨w, dst, c⟩ := i
        obtain ⟨aw, ad⟩ := same
        dsimp only at aw ad sum vp vq st ⊢
        subst aw ad
        unfold Inst.Stands at st
        dsimp only at st
        show so _ _ = rootValue so _ _
        rw [← rootValue_plus so _ (resolve J.facts _ p) k, ← vp]
        cases c1 : so e.aw p with
        | poison =>
          rw [Expr.nuwSum_eq sum] at st
          rw [hx] at st
          simp [Flags.addNUW, Flags.fits, Expr.eval, Regs.env, c1, Op.eval, add, strict, requireBit, choose] at st
          split at st <;> try cases st
          split at st <;> cases st
        | val a =>
          have key := Expr.nuwSum_eval sum c1 (y := BitVec.ofNat _ k) vq
          by_cases f : a.toNat + (BitVec.ofNat e.aw k).toNat < 2 ^ e.aw
          · rw [st, key.1 f]; rfl
          · rw [key.2 f, hx] at st; cases st
      · cases ei
    · cases ei
  · exact h.facts f m

theorem MemorySim.reveal {D D' : Rel} {J J' : MemRel} {e : MemoryEffect} {B : List MemoryInst}
    (h : MemorySim D (J.reveal e) [.access e] B D' J') : MemorySim D J [.access e] B D' J' := by
  intro so sn mo mn hd hj r run
  cases c : e.cell so with
  | none => exact .inl (.trap (n := 0) (by simp [MemoryInst.run, MemoryEffect.run, c]))
  | some a =>
    obtain ⟨x, hx, _⟩ := e.cell_some c
    exact h so sn mo mn hd (hj.reveal hx) r run

/-- Forget the last loaded register if older registers hold each of its bytes. A vector access also loads its complete range, and
the lanes give the names of the bits. -/
def MemRel.oldest (J : MemRel) : MemRel :=
  match J.held with
  | h :: hs => if (List.range h.span.size).all fun j => ({ J with held := hs }.heldAt h.span j).isSome then { J with held := hs } else J
  | [] => J

theorem MemRel.implies_oldest (J : MemRel) : J.implies J.oldest = true := by
  unfold MemRel.oldest
  split
  · rename_i h hs eq
    split
    · have base := J.implies_refl
      simp only [MemRel.implies, retained_eq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at base ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨f, _⟩, d⟩, t⟩, e⟩, i⟩, b⟩, p⟩, a⟩ := base
      exact ⟨⟨⟨⟨⟨⟨⟨⟨f, fun x m => by rw [eq]; exact List.mem_cons_of_mem _ m⟩, d⟩, t⟩, e⟩, i⟩, b⟩, p⟩, a⟩
    · exact J.implies_refl
  · exact J.implies_refl

/-- The relation after the old instructions, if the new side waits. `D` stays, so no instruction writes one of its registers. -/
def MemRel.sourceSide (D : Rel) : List MemoryInst → MemRel → Option MemRel
  | [], J => some J
  | .pure i :: A, J => if frameOK D [i.def] [] [] [] [] D && J.free i.def then MemRel.sourceSide D A (J.after i) else none
  | .access e :: A, J => match e.kind with
    | .load => if frameOK D [(e.w, e.reg)] [] [] [] [] D && (J.reveal e).free (e.w, e.reg) then
        MemRel.sourceSide D A ((J.reveal e).loaded e).oldest else none
    | .store => if e.supported then MemRel.sourceSide D A ((J.reveal e).behind e) else none
    | _ => none

theorem ChoicesSim.oldAlone {D : Rel} {i : ChoiceInst} (ok : frameOK D [i.def] [] [] [] [] D = true) :
    ChoicesSim D [i] [] D := by
  cases h : i.chooses with
  | true => exact .oldSite (by rw [h, ok]; rfl)
  | false =>
    cases i with
    | det i => exact .det (A := [i]) (B := []) (InstsSim.oldBody (A := [i]) ok)
    | _ => cases h

theorem MemRel.sourceSide_sound {D : Rel} : ∀ {A : List MemoryInst} {J J' : MemRel}, MemRel.sourceSide D A J = some J' →
    MemorySim D J A [] D J'
  | [], J, J', e => by cases e; exact .nil D J
  | .pure i :: A, J, J', e => by
    rw [MemRel.sourceSide] at e
    split at e
    · rename_i ok
      simp only [Bool.and_eq_true] at ok
      have still : (J.freeAll [i] && (MemRel.afterAll [i] J).implies (J.after i)) = true := by
        simp only [MemRel.freeAll, MemRel.afterAll, List.all_cons, List.all_nil, ok.2, Bool.and_true, Bool.true_and]
        exact MemRel.implies_refl _
      have one : MemorySim D J ([i].map .pure) (([] : List ChoiceInst).map .pure) D (J.after i) :=
        .pure (.oldAlone ok.1) still
      exact one.append (MemRel.sourceSide_sound e)
    · cases e
  | .access a :: A, J, J', e => by
    rw [MemRel.sourceSide] at e
    split at e
    · rename_i kind
      split at e
      · rename_i ok
        simp only [Bool.and_eq_true] at ok
        have one : MemorySim D (J.reveal a) [.access a] [] D ((J.reveal a).loaded a).oldest := .oldLoad [] (by
          simp only [kind, beq_self_eq_true, ok.2, List.all_nil, List.map_nil, ok.1, Bool.true_and]
          exact MemRel.implies_oldest _)
        exact (MemorySim.reveal one).append (MemRel.sourceSide_sound e)
      · cases e
    · rename_i kind
      split at e
      · rename_i sup
        exact (MemorySim.reveal (.behind kind sup)).append (MemRel.sourceSide_sound e)
      · cases e
    · cases e

/-! ## The old side with given choices -/

def MemoryInst.sets (p : Nat × Nat) : MemoryInst → Bool
  | .pure i => i.def == p
  | .access e => e.kind != .store && (e.w, e.reg) == p

theorem MemoryInst.run_unset {i : MemoryInst} {x y : World} {n : Nat} (e : i.run x n = some y) {p : Nat × Nat}
    (h : i.sets p = false) : y.regs p.1 p.2 = x.regs p.1 p.2 := by
  cases i with
  | pure i =>
    obtain ⟨s, es, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ChoiceInst.run_keep es fun c => by simp [MemoryInst.sets, ← c] at h
  | access a =>
    simp only [MemoryInst.run, MemoryEffect.run] at e
    split at e
    · cases e
    · split at e
      · split at e
        · rename_i kind
          cases e
          refine Regs.set_other _ _ _ _ _ _ fun ⟨b, c⟩ => ?_
          simp [MemoryInst.sets, kind, ← b, ← c] at h
        · cases e; rfl
        · cases e
      · cases e

theorem MemoryRuns.unset_all {A : List MemoryInst} {p : Nat × Nat} (h : (A.all fun i => !i.sets p) = true) {x y : World}
    (run : MemoryRuns A x (some y)) : y.regs p.1 p.2 = x.regs p.1 p.2 := by
  induction A generalizing x with
  | nil => cases run; rfl
  | cons i A ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases run with
    | cons e rest => rw [ih h.2 rest, MemoryInst.run_unset e h.1]

/-- The registers with an arbitrary value that no later instruction writes. -/
def pickedRegs : List MemoryInst → List (Nat × Nat)
  | [] => []
  | .pure (.pick w d) :: A => if A.all fun i => !i.sets (w, d) then (w, d) :: pickedRegs A else pickedRegs A
  | _ :: A => pickedRegs A

theorem MemRel.sourceSide_cons {D : Rel} {i : MemoryInst} {A : List MemoryInst} {J J' : MemRel}
    (e : MemRel.sourceSide D (i :: A) J = some J') :
    ∃ J₁, MemRel.sourceSide D [i] J = some J₁ ∧ MemRel.sourceSide D A J₁ = some J' := by
  cases i with
  | pure i =>
    simp only [MemRel.sourceSide] at e ⊢
    split at e
    · rename_i ok; exact ⟨_, ite_eq_left ok, e⟩
    · cases e
  | access a =>
    simp only [MemRel.sourceSide] at e ⊢
    split at e
    · split at e
      · rename_i kind ok; exact ⟨_, ite_eq_left ok, e⟩
      · cases e
    · split at e
      · rename_i kind ok; exact ⟨_, ite_eq_left ok, e⟩
      · cases e
    · cases e

/-- **The old side alone, with each given value of its choices.** It is undefined, or it ends in the relation, and each register of
`pickedRegs` has its given value. -/
theorem MemRel.sourceSide_chosen {D : Rel} (c : Nat → Nat → Nat) {sn : Regs} {mn : MemoryState} : ∀ {A : List MemoryInst}
    {J J' : MemRel} {x : World}, MemRel.sourceSide D A J = some J' → D.Holds x.regs sn → J.Holds x.regs x.mem mn →
      MemoryRuns A x none ∨ ∃ y, MemoryRuns A x (some y) ∧ D.Holds y.regs sn ∧ J'.Holds y.regs y.mem mn ∧
        ∀ p ∈ pickedRegs A, y.regs p.1 p.2 = .val (BitVec.ofNat p.1 (c p.1 p.2))
  | [], J, J', x, e, hd, hj => by
    cases e
    exact .inr ⟨x, .nil x, hd, hj, fun p m => (nomatch m)⟩
  | i :: A, J, J', x, e, hd, hj => by
    obtain ⟨J₁, e₁, e₂⟩ := MemRel.sourceSide_cons e
    -- One step, with the given value if it is a choice.
    have step : MemoryRuns (i :: A) x none ∨ ∃ n y, i.run x n = some y ∧ D.Holds y.regs sn ∧ J₁.Holds y.regs y.mem mn ∧
        ∀ w d, i = .pure (.pick w d) → y.regs w d = .val (BitVec.ofNat w (c w d)) := by
      by_cases pick : ∃ w d, i = .pure (.pick w d)
      · obtain ⟨w, d, rfl⟩ := pick
        simp only [MemRel.sourceSide] at e₁
        split at e₁
        · rename_i ok
          simp only [Bool.and_eq_true] at ok
          cases e₁
          have run : (ChoiceInst.pick w d).run x.regs (c w d) = some (x.regs.set w d (.val (BitVec.ofNat w (c w d)))) := rfl
          refine .inr ⟨c w d, ⟨_, x.mem⟩, by simp only [MemoryInst.run, run]; rfl,
            hd.frame ok.1 (Regs.keep_one x.regs w d _) (fun _ _ _ => rfl) (by simp) (by simp) (by simp),
            hj.after run ok.2, fun w' d' eq => ?_⟩
          cases eq
          exact Regs.set_same _ _ _ _
        · cases e₁
      · rcases MemRel.sourceSide_sound e₁ x.regs sn x.mem mn hd hj _ (.nil _) with u | ⟨y, z, run, eq, hd', hj'⟩
        · refine .inl ?_
          cases u with
          | trap t => exact .trap t
          | cons _ rest => cases rest
        · cases eq
          cases run with
          | cons t rest =>
            cases rest
            exact .inr ⟨_, y, t, hd', hj', fun w d eq => absurd ⟨w, d, eq⟩ pick⟩
    rcases step with u | ⟨n, y, run, hd', hj', own⟩
    · exact .inl u
    rcases MemRel.sourceSide_chosen c e₂ hd' hj' with u | ⟨z, rest, hdz, hjz, vals⟩
    · exact .inl (.cons run u)
    refine .inr ⟨z, .cons run rest, hdz, hjz, fun p m => ?_⟩
    unfold pickedRegs at m
    split at m
    · cases m
    · rename_i w d A' eq
      cases eq
      split at m
      · rename_i still
        rcases List.mem_cons.1 m with rfl | m
        · rw [MemoryRuns.unset_all (p := (w, d)) still rest]
          exact own w d rfl
        · exact vals p m
      · exact vals p m
    · rename_i eq
      cases eq
      exact vals p m

/-- Both sides have arbitrary values. The old side runs first, with the values that `findTies` gives its choices. -/
def tiedOK (D D' : Rel) (outs : List (Nat × Nat × Nat)) (A B : List MemoryInst) (J : MemRel) : Bool :=
  let n := A.length + 1
  let P := pickedRegs A
  let T := findTies D n P J outs B
  match tiedAll D n P T 0 B [] (J.tie P T) with
  | none => false
  | some (E, J₁) => weaveFrameOK D D' (J.tie P T) n E outs && J₁.implies {}

theorem tiedOK_sound {D D' : Rel} {outs : List (Nat × Nat × Nat)} {A B : List MemoryInst} {J : MemRel}
    (ej : MemRel.sourceSide D A {} = some J) (ok : tiedOK D D' outs A B J = true) : MemorySim D {} A B D' {} := by
  unfold tiedOK at ok
  dsimp only at ok
  generalize findTies D (A.length + 1) (pickedRegs A) J outs B = T at ok
  split at ok
  · cases ok
  rename_i E J₁ e
  simp only [Bool.and_eq_true] at ok
  intro so sn mo mn hd hj r run
  -- The choices of the new side fix the choices of the old side.
  obtain ⟨ns, rfl⟩ := run.numbers
  rcases MemRel.sourceSide_chosen (x := ⟨so, mo⟩) (tied T ns) ej hd hj with u | ⟨x, runs, hd', hj', vals⟩
  · exact .inl u
  obtain ⟨y, ey, hk, hy⟩ := tiedAll_sound (ns := ns) vals hd' (hj'.tie vals) (.start x.regs sn) e
  rw [List.drop_zero] at ey
  exact .inr ⟨x, y, runs, ey, weaveFrame_sound hd' (hj'.tie vals) hk ok.1, hy.weaken ok.2⟩

/-! ## The copies at the end -/

/-- The pairs of the registers that the last copies read. -/
def copied : List MemoryInst → List MemoryInst → Option (List (Nat × Nat × Nat))
  | [], [] => some []
  | .pure (.det ⟨w, _, .input p⟩) :: A, .pure (.det ⟨v, _, .input q⟩) :: B =>
    if w = v then (copied A B).map ((w, p, q) :: ·) else none
  | _, _ => none

/-- The relation after the copies, which both sides run together. -/
def copies (D : Rel) : List MemoryInst → List MemoryInst → Option Rel
  | [], [] => some D
  | .pure (.det a) :: A, .pure (.det b) :: B => match a.e, b.e with
    | .input p, .input q =>
      let D' : Rel := { kill := D.kill, pairs := (a.w, a.dst, b.dst) :: D.pairs.filter fun x =>
        x.1 != a.w || (x.2.1 != a.dst && x.2.2 != b.dst) }
      let t : Inst := ⟨a.w, 0, .input 0⟩
      if (decide (a = t.fill [p] a.dst) && decide (b = t.fill [q] b.dst) &&
          t.e.monoOn (fun w i => D.related w ([p].getD i 0) ([q].getD i 0)) &&
          frameOK D [a.def] [b.def] [(t.w, a.dst, b.dst)] [] [] D') &&
          (({} : MemRel).freeAll [.det a] && (MemRel.afterAll [.det a] {}).implies {})
        then copies D' A B else none
    | _, _ => none
  | _, _ => none

theorem copies_sound : ∀ {A B : List MemoryInst} {D D' : Rel}, copies D A B = some D' → MemorySim D {} A B D' {}
  | [], [], D, D', e => by cases e; exact .nil D {}
  | .pure (.det a) :: A, .pure (.det b) :: B, D, D', e => by
    rw [copies] at e
    split at e
    · rename_i p q _ _
      dsimp only at e
      split at e
      · rename_i ok
        rw [Bool.and_eq_true] at ok
        exact (MemorySim.pure (A := [.det a]) (B := [.det b]) (J := {}) (J' := {})
          (.det (A := [a]) (B := [b]) (InstsSim.congr _ [p] [q] ok.1)) ok.2).append (copies_sound e)
      · cases e
    · cases e
  | [], _ :: _, _, _, e => by simp [copies] at e
  | .access _ :: _, _, _, _, e => by simp [copies] at e
  | .pure (.det _) :: _, [], _, _, e => by simp [copies] at e
  | .pure (.det _) :: _, .access _ :: _, _, _, e => by simp [copies] at e
  | .pure (.det _) :: _, .pure (.pick ..) :: _, _, _, e => by simp [copies] at e
  | .pure (.det _) :: _, .pure (.freeze ..) :: _, _, _, e => by simp [copies] at e
  | .pure (.det _) :: _, .pure (.anyext ..) :: _, _, _, e => by simp [copies] at e
  | .pure (.det _) :: _, .pure (.use ..) :: _, _, _, e => by simp [copies] at e
  | .pure (.det _) :: _, .pure (.call ..) :: _, _, _, e => by simp [copies] at e
  | .pure (.det _) :: _, .pure (.call₂ ..) :: _, _, _, e => by simp [copies] at e
  | .pure (.det _) :: _, .pure (.call₃ ..) :: _, _, _, e => by simp [copies] at e
  | .pure (.pick ..) :: _, _, _, _, e => by simp [copies] at e
  | .pure (.freeze ..) :: _, _, _, _, e => by simp [copies] at e
  | .pure (.anyext ..) :: _, _, _, _, e => by simp [copies] at e
  | .pure (.use ..) :: _, _, _, _, e => by simp [copies] at e
  | .pure (.call ..) :: _, _, _, _, e => by simp [copies] at e
  | .pure (.call₂ ..) :: _, _, _, _, e => by simp [copies] at e
  | .pure (.call₃ ..) :: _, _, _, _, e => by simp [copies] at e

/-! ## The complete block -/

/-- The new side after the old side. One old extension can be the last instruction: it takes the high bits of the new result. If
the old side has arbitrary values, `tiedOK` selects them. -/
def wovenOK (D D' : Rel) (outs : List (Nat × Nat × Nat)) (A B : List MemoryInst) : Bool :=
  let n := A.length + 1
  match A.getLast? with
  | some (.pure (.anyext v w d a)) => match MemRel.sourceSide D A.dropLast {}, outs with
    | some J, [(u, x, b)] => u == w && x == d && match fuse D n B [] J with
      | none => false
      | some (E, J₁) => match bitsAt D J n E w b with
        | none => false
        | some f => (J.weave n v a).same f v && decide (v ≤ w) &&
            frameOK D [(w, d)] (E.map fun k => (k.w, k.q)) [(w, d, b)] [] [] D' &&
            J₁.free (w, d) && (J₁.forget (w, d)).implies {}
    | _, _ => false
  | _ => match MemRel.sourceSide D A {} with
    | none => false
    | some J => if (pickedRegs A).isEmpty then match fuse D n B [] J with
        | none => false
        | some (E, J₁) => weaveFrameOK D D' J n E outs && J₁.implies {}
      else tiedOK D D' outs A B J

theorem wovenOK_sound {D D' : Rel} {outs : List (Nat × Nat × Nat)} {A B : List MemoryInst}
    (ok : wovenOK D D' outs A B = true) : MemorySim D {} A B D' {} := by
  unfold wovenOK at ok
  dsimp only at ok
  split at ok
  · rename_i v w d a last
    split at ok
    · rename_i J u x b ej
      simp only [Bool.and_eq_true] at ok
      obtain ⟨A', whole⟩ := List.getLast?_eq_some_iff.1 last
      rw [whole, List.dropLast_concat] at ej
      rw [whole] at ok ⊢
      exact (MemRel.sourceSide_sound ej).append (.weaveChoose _ b ok.2)
    · cases ok
  · split at ok
    · cases ok
    · rename_i J ej
      split at ok
      · have := (MemRel.sourceSide_sound ej).append (MemorySim.weave (B := B) _ outs ok)
        rwa [List.append_nil] at this
      · exact tiedOK_sound ej ok

/-- `entry` has the registers of the entry that a side can read. `k` is the number of the copies at the end. -/
def dividedOK (entry obs : List (Nat × Nat)) (A B : List MemoryInst) : Bool :=
  let a := A.length - obs.length
  let b := B.length - obs.length
  let top := ((A ++ B).map fun
    | .pure i => i.def.2
    | .access e => e.reg).foldl max ((entry ++ obs).foldl (fun m r => max m r.2) 0)
  let D : Rel := { kill := 2 ^ (top + 1) - 1, pairs := entry.map fun r => (r.1, r.2, r.2) }
  match copied (A.drop a) (B.drop b) with
  | none => false
  | some outs =>
    let D₁ : Rel := { kill := D.kill, pairs := outs }
    match copies D₁ (A.drop a) (B.drop b) with
    | none => false
    | some D₂ => ({} : Rel).implies D && wovenOK D D₁ outs (A.take a) (B.take b) && seenOK D₂ obs obs

/-- **One access and its parts.** Both sides have one block and observe the same registers and the complete memory. -/
theorem MemoryProgram.refines_of_divided {C : MemoryContract} {A B : List MemoryInst} {tag : String}
    {obs : List (Nat × Nat)}
    {ha : closedTerms ([(⟨A, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {hb : closedTerms ([(⟨B, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {ka : memoryBlocksOK [(⟨A, .ret tag obs⟩ : MemoryBlock)] = true}
    {kb : memoryBlocksOK [(⟨B, .ret tag obs⟩ : MemoryBlock)] = true}
    (entry : List (Nat × Nat)) (ok : dividedOK entry obs A B = true) :
    (⟨[⟨A, .ret tag obs⟩], ha, ka⟩ : MemoryProgram).Refines C ⟨[⟨B, .ret tag obs⟩], hb, kb⟩ := by
  unfold dividedOK at ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i D₂ ec
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨start, woven⟩, seen⟩ := ok
  have sim := (wovenOK_sound woven).append (copies_sound ec)
  rw [List.take_append_drop, List.take_append_drop] at sim
  have sim : MemorySim {} {} A B D₂ {} := fun so sn mo mn hd hj => sim so sn mo mn (hd.weaken start) hj
  refine MemoryProgram.refines_of_blocks (fun _ => {}) (fun _ => {}) (by decide) (.cons (.mk sim ?_) (.nil 1))
  simp only [memoryTermOK, beq_self_eq_true, seen, Bool.true_and]
  rfl

end GMIR
