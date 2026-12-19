import RegionCore.Simulation
import RegionCore.Relation

/-!
Unit tests of plan 3.4 and 3.8 for the relation language, on abstract machines.

* `Counter`: a down counter `k` against an up counter `i` (plan 3.4, first test).
* `Slot`: a cached slot read with a fallback re-read (plan 3.4, second test).
* `Lanes`: a per-lane conditional mapping for arbitrary masks (plan 3.8).

Each test has a universal proof and a concrete counterexample for a wrong variant.
-/

namespace RegionRelationTest
open RegionCore RegionCore.Machine

/-! ## Decrement against increment -/

namespace Counter

/-- Old loop header state: `(k, acc)`. -/
abbrev oldM : Machine where
  State := BitVec 32 × BitVec 32
  Obs := BitVec 32
  step s := if s.1 = 0 then .done s.2 else .next (s.1 - 1, s.2 + (s.1 &&& 15))

/-- New loop header state: `(n, i, acc)`. `wrong` accumulates `i &&& 15`. -/
abbrev newM (wrong : Bool := false) : Machine where
  State := BitVec 32 × BitVec 32 × BitVec 32
  Obs := BitVec 32
  step s := if s.2.1 = s.1 then .done s.2.2
    else .next (s.1, s.2.1 + 1, s.2.2 + ((if wrong then s.2.1 else s.1 - s.2.1) &&& 15))

def oldInit (n : BitVec 32) : oldM.State := (n, 0)
def newInit (n : BitVec 32) : (newM w).State := (n, 0, 0)

/-- Readers: old slot 0 is `k`, slot 1 is `acc`; new slot 0 is `n`, 1 is `i`, 2 is `acc`. -/
def oldRd (s : oldM.State) : Reader := fun w slot =>
  match slot with
  | 0 => s.1.setWidth w
  | 1 => s.2.setWidth w
  | _ => 0

def newRd (s : (newM w).State) : Reader := fun w' slot =>
  match slot with
  | 0 => s.1.setWidth w'
  | 1 => s.2.1.setWidth w'
  | 2 => s.2.2.setWidth w'
  | _ => 0

/-- The header relation in `bv(32)`: `k + i = n ∧ acc_old = acc_new`. -/
def bvRel : Relation :=
  [Atom.sumEq 32 0 1 0, .eq 32 (.oldRead 1) (.newRead 2)]

/-- The strengthened Nat form: `toNat k + toNat i = toNat n ∧ acc_old = acc_new`. -/
def natRel : Relation :=
  [Atom.natSumEq 32 0 1 0, .eq 32 (.oldRead 1) (.newRead 2)]

theorem bvRel_iff (so : oldM.State) (sn : (newM).State) :
    bvRel.holds (oldRd so) (newRd sn) ↔ so.1 + sn.2.1 = sn.1 ∧ so.2 = sn.2.2 := by
  simp [bvRel, Atom.sumEq, Atom.holds, Term.eval, oldRd, newRd]

theorem natRel_iff (so : oldM.State) (sn : (newM).State) :
    natRel.holds (oldRd so) (newRd sn) ↔
      so.1.toNat + sn.2.1.toNat = sn.1.toNat ∧ so.2 = sn.2.2 := by
  simp [natRel, Atom.natSumEq, Atom.holds, Term.eval, oldRd, newRd]

/-- One lock step under a relation that implies the bv form and is kept by the step. -/
theorem lockstep {R : oldM.State → (newM).State → Prop}
    (toBv : ∀ so sn, R so sn → so.1 + sn.2.1 = sn.1 ∧ so.2 = sn.2.2)
    (keep : ∀ so sn, R so sn → so.1 ≠ 0 →
      R (so.1 - 1, so.2 + (so.1 &&& 15)) (sn.1, sn.2.1 + 1, sn.2.2 + ((sn.1 - sn.2.1) &&& 15))) :
    ∀ so sn, R so sn → ∀ o, oldM.Returns so o → ∃ o', (newM).Returns sn o' ∧ o = o' := by
  apply returns_of_lockstep
  intro so sn r
  obtain ⟨hsum, hacc⟩ := toBv so sn r
  have hexit := bv_sum_exit hsum
  by_cases hk : so.1 = 0
  · have hi : sn.2.1 = sn.1 := hexit.mp hk
    simp only [oldM, hk, ite_true]
    exact ⟨sn.2.2, Returns.of_step (by simp [newM, hi]), hacc⟩
  · have hi : sn.2.1 ≠ sn.1 := fun e => hk (hexit.mpr e)
    simp only [hk, ite_false]
    exact ⟨_, Reaches.step (by simp [newM, hi]), keep so sn r hk⟩

/-- Default conclusion with the `bv(32)` invariant, for every `n`. No measure. -/
theorem counter_refines :
    FunctionRefines oldM (newM) oldInit newInit (fun _ => True) (· = ·) := by
  intro n _ o ho
  refine lockstep (R := fun so sn => bvRel.holds (oldRd so) (newRd sn)) ?_ ?_ _ _ ?_ o ho
  · intro so sn r; exact (bvRel_iff so sn).mp r
  · intro so sn r _
    obtain ⟨hsum, hacc⟩ := (bvRel_iff so sn).mp r
    rw [bvRel_iff]
    refine ⟨bv_sum_step hsum, ?_⟩
    have hk : so.1 = sn.1 - sn.2.1 := BitVec.eq_sub_iff_add_eq.mpr hsum
    simp only [hacc, hk]
  · rw [bvRel_iff]; simp [oldInit, newInit]

/-- The same proof with the Nat form of the invariant. -/
theorem counter_refines_nat :
    FunctionRefines oldM (newM) oldInit newInit (fun _ => True) (· = ·) := by
  intro n _ o ho
  refine lockstep (R := fun so sn => natRel.holds (oldRd so) (newRd sn)) ?_ ?_ _ _ ?_ o ho
  · intro so sn r
    obtain ⟨h, hacc⟩ := (natRel_iff so sn).mp r
    exact ⟨bv_sum_of_nat_sum h, hacc⟩
  · intro so sn r hk
    obtain ⟨h, hacc⟩ := (natRel_iff so sn).mp r
    rw [natRel_iff]
    refine ⟨nat_sum_step_of_ne_zero h hk, ?_⟩
    have hk' : so.1 = sn.1 - sn.2.1 := BitVec.eq_sub_iff_add_eq.mpr (bv_sum_of_nat_sum h)
    simp only [hacc, hk']
  · rw [natRel_iff]; simp [oldInit, newInit]

/-- The old side returns: measure `toNat k` on the old side only. -/
theorem old_total : OldTotal oldM oldInit (fun _ => True) := by
  refine ⟨⟨0, trivial⟩, fun n _ => ?_⟩
  apply returns_of_measure (M := oldM) (fun _ => True) (fun s => s.1.toNat) _ _ trivial
  intro s _
  by_cases hk : s.1 = 0
  · exact .inl ⟨s.2, Returns.of_step (by simp [oldM, hk])⟩
  · refine .inr ⟨1, (s.1 - 1, s.2 + (s.1 &&& 15)), Nat.one_pos, ?_, trivial, ?_⟩
    · rw [run_one]; simp only [oldM, hk, ite_false]
    · show (s.1 - 1).toNat < s.1.toNat
      have : s.1.toNat ≠ 0 := fun e => hk (BitVec.eq_of_toNat_eq (by simpa using e))
      bv_omega

/-- `total_on_admissible_inputs` for every `n`. -/
theorem counter_total :
    FunctionTotal oldM (newM) oldInit newInit (fun _ => True) (· = ·) :=
  ⟨old_total, counter_refines_nat⟩

/-- Negative: with `i &&& 15` and `n = 1` the old result is 1 and the new is 0. -/
theorem wrong_n1_old : oldM.run 2 (oldInit 1) = .done 1 := rfl
theorem wrong_n1_new : (newM true).run 2 (newInit 1) = .done 0 := rfl

theorem wrong_rejected :
    ¬ FunctionRefines oldM (newM true) oldInit newInit (fun _ => True) (· = ·) := by
  intro h
  obtain ⟨o', ho', e⟩ := h 1 trivial 1 ⟨2, wrong_n1_old⟩
  have := Returns.unique ho' ⟨2, wrong_n1_new⟩
  subst e
  exact absurd this (by decide)

end Counter

/-! ## A cached slot with a fallback re-read -/

namespace Slot

/-- The input: memory, write address `a`, written value `v`, read slot `q`. -/
structure Input where
  mem : Nat → BitVec 32
  a : Nat
  v : BitVec 32
  q : Nat

def write (mem : Nat → BitVec 32) (a : Nat) (v : BitVec 32) : Nat → BitVec 32 :=
  fun x => if x = a then v else mem x

/-- The observation: the used value, the final memory and the number of writes. -/
abbrev Obs := BitVec 32 × (Nat → BitVec 32) × Nat

/-- The old side: write, then re-read `q`. -/
inductive OldS where
  | start (z : Input)
  | written (mem : Nat → BitVec 32) (q : Nat) (writes : Nat)

abbrev oldM : Machine where
  State := OldS
  Obs := Obs
  step
    | .start z => .next (.written (write z.mem z.a z.v) z.q 1)
    | .written mem q n => .done (mem q, mem, n)

/-- The new side: cache `p`, write, then use `p` if the slot still holds it,
    else fall back to the re-read. `fallback = false` removes the fallback. -/
inductive NewS where
  | start (z : Input)
  | cached (z : Input) (p : BitVec 32)
  | written (mem : Nat → BitVec 32) (q : Nat) (p : BitVec 32) (writes : Nat)
  | reread (mem : Nat → BitVec 32) (q : Nat) (writes : Nat)

abbrev newM (fallback : Bool := true) : Machine where
  State := NewS
  Obs := Obs
  step
    | .start z => .next (.cached z (z.mem z.q))
    | .cached z p => .next (.written (write z.mem z.a z.v) z.q p 1)
    | .written mem q p n =>
      if mem q = p || !fallback then .done (p, mem, n) else .next (.reread mem q n)
    | .reread mem q n => .done (mem q, mem, n)

/-- The cut point is after the write on both sides. Readers: old slot 0 is the
    current content of `q`; new slot 0 is the content of `q`, slot 1 the cache. -/
def oldRd : OldS → Reader
  | .written mem q _ => fun w slot => if slot = 0 then (mem q).setWidth w else 0
  | _ => fun _ _ => 0

def newRd : NewS → Reader
  | .written mem q p _ => fun w slot =>
    if slot = 0 then (mem q).setWidth w else if slot = 1 then p.setWidth w else 0
  | _ => fun _ _ => 0

/-- The cut relation: the slot contents agree, and on the cache edge (the slot
    still equals the cache) the old re-read equals the cache. -/
def cutRel : Relation :=
  [.eq 32 (.oldRead 0) (.newRead 0),
   .guarded (.eq 32 (.newRead 0) (.newRead 1)) (.eq 32 (.oldRead 0) (.newRead 1))]

def oldInit (z : Input) : oldM.State := .start z
def newInit (z : Input) : (newM f).State := .start z

theorem cutRel_iff (mem : Nat → BitVec 32) (q : Nat) (p : BitVec 32) (n : Nat) :
    cutRel.holds (oldRd (.written mem q n)) (newRd (.written mem q p n)) ↔
      (mem q = mem q ∧ (mem q = p → mem q = p)) := by
  simp [cutRel, Atom.holds, Term.eval, oldRd, newRd]

/-- The cut relation holds after the write, for every input. -/
theorem cut_holds (z : Input) :
    cutRel.holds (oldRd (.written (write z.mem z.a z.v) z.q 1))
      (newRd (.written (write z.mem z.a z.v) z.q (z.mem z.q) 1)) :=
  (cutRel_iff _ _ _ _).mpr ⟨rfl, id⟩

/-- From the cut relation, both edges of the new side return the old observation:
    the cache edge uses the guarded atom, the fallback edge re-reads. -/
theorem suffix (mem : Nat → BitVec 32) (q : Nat) (p : BitVec 32) (n : Nat)
    (r : cutRel.holds (oldRd (.written mem q n)) (newRd (.written mem q p n))) :
    (newM).Returns (.written mem q p n) (mem q, mem, n) := by
  have hg := (cutRel_iff mem q p n).mp r
  by_cases e : mem q = p
  · -- cache edge
    rw [hg.2 e]
    exact Returns.of_step (by simp [newM, e])
  · -- fallback edge
    refine Returns.of_reaches (Reaches.step (by simp [newM, e]; rfl)) ?_
    exact Returns.of_step rfl

/-- Both edges give the same used value, the same final memory and one write. -/
theorem slot_refines :
    FunctionRefines oldM (newM) oldInit newInit (fun _ => True) (· = ·) := by
  intro z _ o ho
  have hold : oldM.run 2 (oldInit z) = .done (write z.mem z.a z.v z.q, write z.mem z.a z.v, 1) :=
    rfl
  have := Returns.unique ho ⟨2, hold⟩
  subst this
  refine ⟨_, ?_, rfl⟩
  refine Returns.of_reaches (Reaches.step (t := NewS.cached z (z.mem z.q)) rfl) ?_
  refine Returns.of_reaches (Reaches.step rfl) ?_
  exact suffix _ _ _ _ (cut_holds z)

/-- The write count is one on both sides. -/
theorem slot_one_write (z : Input) (o : Obs) (h : oldM.Returns (oldInit z) o) : o.2.2 = 1 := by
  have := Returns.unique h ⟨2, rfl⟩
  subst this; rfl

/-- Negative: no fallback, the slot holds 10, the write changes it to 20. -/
def bad : Input := ⟨fun _ => 10, 7, 20, 7⟩

theorem no_fallback_old : oldM.run 2 (oldInit bad) = .done (20, write bad.mem 7 20, 1) := rfl
theorem no_fallback_new :
    (newM false).run 3 (newInit bad) = .done (10, write bad.mem 7 20, 1) := rfl

theorem no_fallback_rejected :
    ¬ FunctionRefines oldM (newM false) oldInit newInit (fun _ => True) (· = ·) := by
  intro h
  obtain ⟨o', ho', e⟩ := h bad trivial _ ⟨2, no_fallback_old⟩
  have := Returns.unique ho' ⟨3, no_fallback_new⟩
  subst e
  have := congrArg Prod.fst this
  exact absurd this (by decide)

end Slot

/-! ## Conditional per-lane mapping (plan 3.8) -/

namespace Lanes

variable {L : Nat}

/-- The input: per-lane `x`, entry values of `t`, `u`, `w`, `out`, and the masks. -/
structure Input (L : Nat) where
  x : Fin L → BitVec 32
  t0 : Fin L → BitVec 32
  u0 : Fin L → BitVec 32
  w0 : Fin L → BitVec 32
  out0 : Fin L → BitVec 32
  E : Fin L → Bool
  M : Fin L → Bool

/-- A conditional per-lane write. -/
def cw (g : Fin L → Bool) (dst src : Fin L → BitVec 32) : Fin L → BitVec 32 :=
  fun l => if g l then src l else dst l

structure OldS (L : Nat) where
  pc : Nat
  x : Fin L → BitVec 32
  t : Fin L → BitVec 32
  out : Fin L → BitVec 32
  E : Fin L → Bool

/-- Old: `t := x + 1` under E, then `out := t + 2` under E. -/
abbrev oldM (L : Nat) : Machine where
  State := OldS L
  Obs := Fin L → BitVec 32
  step s := match s.pc with
    | 0 => .next { s with pc := 1, t := cw s.E s.t (fun l => s.x l + 1) }
    | 1 => .next { s with pc := 2, out := cw s.E s.out (fun l => s.t l + 2) }
    | _ => .done s.out

structure NewS (L : Nat) where
  pc : Nat
  x : Fin L → BitVec 32
  u : Fin L → BitVec 32
  w : Fin L → BitVec 32
  out : Fin L → BitVec 32
  E : Fin L → Bool
  M : Fin L → Bool

def pm (s : NewS L) : Fin L → Bool := fun l => s.E l && s.M l
def qm (s : NewS L) : Fin L → Bool := fun l => s.E l && !s.M l

/-- New: `u` under E∧M, `w` under E∧¬M, then `out` under E∧¬M from `w` and under
    E∧M from `u`. `wrong` makes the E∧¬M write read `u`. -/
abbrev newM (L : Nat) (wrong : Bool := false) : Machine where
  State := NewS L
  Obs := Fin L → BitVec 32
  step s := match s.pc with
    | 0 => .next { s with pc := 1, u := cw (pm s) s.u (fun l => s.x l + 1) }
    | 1 => .next { s with pc := 2, w := cw (qm s) s.w (fun l => s.x l + 1) }
    | 2 =>
      let src := fun l => (if wrong then s.u l else s.w l) + 2
      .next { s with pc := 3, out := cw (qm s) s.out src }
    | 3 => .next { s with pc := 4, out := cw (pm s) s.out (fun l => s.u l + 2) }
    | _ => .done s.out

def oldInit (z : Input L) : (oldM L).State := ⟨0, z.x, z.t0, z.out0, z.E⟩
def newInit (z : Input L) : (newM L f).State := ⟨0, z.x, z.u0, z.w0, z.out0, z.E, z.M⟩

/-- Lane readers. Width-32 slots: 0 = x, 1 = t or u, 2 = w, 3 = out.
    Width-1 slots: 4 = E, 5 = M. -/
def bit (b : Bool) (w : Nat) : BitVec w := if b then 1 else 0

def oldRd (s : OldS L) (l : Fin L) : Reader := fun w slot =>
  match slot with
  | 0 => (s.x l).setWidth w | 1 => (s.t l).setWidth w | 3 => (s.out l).setWidth w
  | 4 => bit (s.E l) w | _ => 0

def newRd (s : NewS L) (l : Fin L) : Reader := fun w' slot =>
  match slot with
  | 0 => (s.x l).setWidth w' | 1 => (s.u l).setWidth w' | 2 => (s.w l).setWidth w'
  | 3 => (s.out l).setWidth w' | 4 => bit (s.E l) w' | 5 => bit (s.M l) w' | _ => 0

/-- Guards on the new side's mask bits. -/
def isSet (slot : Nat) (c : BitVec 1) : Atom :=
  .eq 1 (.newRead slot) (.const c)

/-- The per-lane cut relation of plan 3.8, as guarded atoms. -/
def cutRel : Relation :=
  [.guarded (isSet 4 1) (.guarded (isSet 5 1) (.eq 32 (.oldRead 1) (.newRead 1))),
   .guarded (isSet 4 1) (.guarded (isSet 5 0) (.eq 32 (.oldRead 1) (.newRead 2))),
   .guarded (isSet 4 0) (.eq 32 (.oldRead 3) (.newRead 3)),
   .eq 1 (.oldRead 4) (.newRead 4)]


theorem cutRel_iff (so : OldS L) (sn : NewS L) (l : Fin L) :
    cutRel.holds (oldRd so l) (newRd sn l) ↔
      (sn.E l = true → sn.M l = true → so.t l = sn.u l) ∧
      (sn.E l = true → sn.M l = false → so.t l = sn.w l) ∧
      (sn.E l = false → so.out l = sn.out l) ∧ so.E l = sn.E l := by
  simp only [cutRel, isSet, Relation.holds_cons, Relation.holds_nil, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, and_true]
  cases h1 : so.E l <;> cases h2 : sn.E l <;> cases h3 : sn.M l <;> simp [bit]

/-- The old prefix: one step to the cut. The new prefix: two steps to the cut. -/
def oldCut (z : Input L) : OldS L := ⟨1, z.x, cw z.E z.t0 (fun l => z.x l + 1), z.out0, z.E⟩

def newCut (z : Input L) : NewS L :=
  ⟨2, z.x, cw (fun l => z.E l && z.M l) z.u0 (fun l => z.x l + 1),
    cw (fun l => z.E l && !z.M l) z.w0 (fun l => z.x l + 1), z.out0, z.E, z.M⟩

theorem old_prefix (z : Input L) : (oldM L).run 1 (oldInit z) = .next (oldCut z) := rfl
theorem new_prefix (z : Input L) : (newM L).run 2 (newInit z) = .next (newCut z) := rfl

/-- The prefixes establish the cut relation on every lane, for arbitrary masks. -/
theorem cut_holds (z : Input L) (l : Fin L) :
    cutRel.holds (oldRd (oldCut z) l) (newRd (newCut z) l) := by
  rw [cutRel_iff]
  simp only [oldCut, newCut, cw]
  cases z.E l <;> cases z.M l <;> simp

/-- The final outputs of both suffixes. -/
def oldOut (s : OldS L) : Fin L → BitVec 32 := cw s.E s.out (fun l => s.t l + 2)

def newOut (s : NewS L) : Fin L → BitVec 32 :=
  cw (pm s) (cw (qm s) s.out (fun l => s.w l + 2)) (fun l => s.u l + 2)

/-- The suffixes give equal outputs on every lane from the cut relation. -/
theorem suffix_agree (so : OldS L) (sn : NewS L)
    (r : ∀ l, cutRel.holds (oldRd so l) (newRd sn l)) : oldOut so = newOut sn := by
  funext l
  obtain ⟨a, b, c, d⟩ := (cutRel_iff so sn l).mp (r l)
  simp only [oldOut, newOut, cw, pm, qm, d]
  by_cases hE : sn.E l = true <;> by_cases hM : sn.M l = true
  · simp [hE, hM, a hE hM]
  · simp only [Bool.not_eq_true] at hM; simp [hE, hM, b hE hM]
  · simp only [Bool.not_eq_true] at hE; simp [hE, c hE]
  · simp only [Bool.not_eq_true] at hE; simp [hE, c hE]

/-- `FunctionRefines` for arbitrary lane count and masks. -/
theorem lanes_refines :
    FunctionRefines (oldM L) (newM L) oldInit newInit (fun _ => True) (· = ·) := by
  intro z _ o ho
  have hold : (oldM L).run 3 (oldInit z) = .done (oldOut (oldCut z)) := rfl
  have hnew : (newM L).run 5 (newInit z) = .done (newOut (newCut z)) := rfl
  have := Returns.unique ho ⟨3, hold⟩
  subst this
  exact ⟨_, ⟨5, hnew⟩, suffix_agree _ _ (cut_holds z)⟩

/-- Negative: the E∧¬M write reads `u`. One lane, E = 1, M = 0, x = 4, entry u = 100. -/
def bad : Input 1 := ⟨fun _ => 4, fun _ => 0, fun _ => 100, fun _ => 0, fun _ => 0,
  fun _ => true, fun _ => false⟩

theorem wrong_old : (oldM 1).run 3 (oldInit bad) = .done (fun _ => 7) := rfl

theorem wrong_new : (newM 1 true).run 5 (newInit bad) = .done (fun _ => 102) := rfl

/-- The wrong variant needs `t = u` on all of E. The relation language decides
    that this need fails at the cut on the E∧¬M lane. -/
def wrongNeed : Relation := [.guarded (isSet 4 1) (.eq 32 (.oldRead 1) (.newRead 1))]

theorem wrong_need_fails :
    wrongNeed.test (oldRd (oldCut bad) 0) (newRd (newCut bad) 0) = false := by decide

theorem wrong_rejected :
    ¬ FunctionRefines (oldM 1) (newM 1 true) oldInit newInit (fun _ => True) (· = ·) := by
  intro h
  obtain ⟨o', ho', e⟩ := h bad trivial _ ⟨3, wrong_old⟩
  have := Returns.unique ho' ⟨5, wrong_new⟩
  subst e
  have := congrFun this 0
  exact absurd this (by decide)

end Lanes

end RegionRelationTest

#print axioms RegionRelationTest.Counter.counter_refines
#print axioms RegionRelationTest.Counter.counter_total
#print axioms RegionRelationTest.Counter.wrong_rejected
#print axioms RegionRelationTest.Slot.slot_refines
#print axioms RegionRelationTest.Slot.no_fallback_rejected
#print axioms RegionRelationTest.Lanes.lanes_refines
#print axioms RegionRelationTest.Lanes.wrong_rejected
