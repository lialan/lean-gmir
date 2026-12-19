import RegionCore

/-!
S14 and S15 records of plan 02: the coverage gap B07, a wrong
nondeterministic branch, and the wrong variant of B08.

All machines are abstract `RegionCore` machines. Nothing here imports GMIR.

## B01–B08: where the positive and the negative records are

| B   | positive: file, theorem                                   | negative: file, theorem                                   |
|-----|-----------------------------------------------------------|-----------------------------------------------------------|
| B01 | RegionLoop.lean, `RegionLoopTest.countMask_refines`;      | RegionLoop.lean, `RegionLoopTest.mask14_fails`,           |
|     | RegionMutableSlots.lean, `count_mask_slots`               | `RegionLoopTest.init1_fails`                              |
| B02 | RegionComposition.lean, `Diamond.refines`                 | RegionComposition.lean, `Diamond.swap_refuted`            |
|     |                                                           | (the two join PHI sources are swapped)                    |
| B03 | RegionMutableSlots.lean, `Swap.swap_refines`              | RegionMutableSlots.lean, `Swap.swap_wrong_rejected`       |
| B04 | RegionMutableSlots.lean, `count_mask_slots`               | RegionMutableSlots.lean, `early_rejected`,                |
|     | (entry and exit share slot A)                             | `same_slot_rejected`; RegionLoop.lean, `stuck_fails`      |
|     |                                                           | (the back edge passes `k` unchanged)                      |
| B05 | RegionMutableSlots.lean, `Partial.partial_refines`,       | RegionMutableSlots.lean, `Partial.partial_wrong_rejected` |
|     | `Partial.keep_unwritten`                                  |                                                           |
| B06 | RegionMutableSlots.lean, `Partial.field_keeps`;           | RegionMutableSlots.lean, `Partial.partial_wrong_rejected` |
|     | RegionRelation.lean, `Lanes.lanes_refines`;               | (mask 0x0F = `field 0 4`, kept bits are zeroed);          |
|     | RegionDiscoveryGiven.lean, `RD03.lanes_refines`           | RegionRelation.lean, `Lanes.wrong_rejected`;              |
|     |                                                           | RegionDiscoveryGiven.lean, `RD03.noKeep_rejected`         |
| B07 | this file, `Gap.gap_local_refines` (local part only)      | this file, `Gap.gap_arc_uncovered`,                       |
|     |                                                           | `Gap.gap_premise_false`, `Gap.gap_no_cutObligation`,      |
|     |                                                           | `Gap.gap_wrong_rejected`                                  |
| B08 | RegionMutableSlots.lean, `Extra.extra_refines`;           | this file, `Extra.extra_wrong_rejected`                   |
|     | this file, `Extra.extra_refines`                          |                                                           |

The names in RegionMutableSlots.lean are in namespace `RegionMutableSlotsTest`.
The names in RegionComposition.lean are in `RegionCompositionTest`. The names
in RegionRelation.lean are in `RegionRelationTest`. The names in
RegionDiscoveryGiven.lean are in `RegionDiscoveryTest`.

B02, B04 and B06 have negative records already. This file does not repeat them.

## Limits of the encoding

* RegionCore has no Boolean coverage check for a cut graph. `progressOK`
  checks progress only, and `sameNodes` compares two programs. So the B07
  gap is a negated proposition, not a check that evaluates to `false`.
* The coverage premise of `cutObligation_of_arcs` is semantic: its exit case
  says "the new side returns a related value". If the uncovered path is
  correct, a direct proof of that path can satisfy the exit case. So the
  premise is false only when the uncovered path is wrong
  (`gap_premise_false`). The arc part of the premise is false for both
  variants (`gap_arc_uncovered`).
* A `RegionCore.Machine` is deterministic. A nondeterministic successor is an
  oracle bit in the input. `FunctionRefines` quantifies over all inputs, so
  it quantifies over all oracle values: each branch must be correct.
-/

namespace RegionGapsTest

open RegionCore RegionCore.Machine

abbrev W := BitVec 32

/-- A concrete old return and a different concrete new return refute
    `FunctionRefines`. -/
theorem not_refines_of_runs {I : Type} {Mo Mn : Machine} {io : I → Mo.State}
    {inw : I → Mn.State} {A : I → Prop} {z : I} (az : A z) {o : Mo.Obs} {o' : Mn.Obs}
    {R : Mo.Obs → Mn.Obs → Prop} (ro : Mo.Returns (io z) o) (rn : Mn.Returns (inw z) o')
    (bad : ¬ R o o') : ¬ FunctionRefines Mo Mn io inw A R := by
  intro h
  obtain ⟨o'', rn', r⟩ := h z az o ro
  rw [Returns.unique rn' rn] at r
  exact bad r

/-! ## B07: an edge to an unknown target

Block 0 tests `k`. If `k = 0` it goes to the exit block 1. If not, it jumps
to `tgt`, a target that the state gives (an indirect jump). The cut graph has
the cut pairs 0 and 1 and the one arc `0 → 1`. The unknown target has no cut
pair. -/

namespace Gap

structure S where
  pc : Nat
  k : W
  a : W
  tgt : Nat

/-- Old: the unknown code returns `a + k`. -/
abbrev oldM : Machine where
  State := S
  Obs := W
  step s := match s.pc with
    | 0 => if s.k = 0 then .next { s with pc := 1 } else .next { s with pc := s.tgt }
    | 1 => .done s.a
    | _ => .done (s.a + s.k)

/-- New: the same graph. `bad` makes the unknown code return `a`. -/
abbrev newM (bad : Bool) : Machine where
  State := S
  Obs := W
  step s := match s.pc with
    | 0 => if s.k = 0 then .next { s with pc := 1 } else .next { s with pc := s.tgt }
    | 1 => .done s.a
    | _ => .done (if bad then s.a else s.a + s.k)

def init (z : S) : S := { z with pc := 0 }

/-- The cut pairs: 0 is the entry block, 1 is the exit block. Both sides are
    in the same state. -/
def V : Nat → S → S → Prop
  | 0, so, sn => so = sn ∧ so.pc = 0
  | 1, so, sn => so = sn ∧ so.pc = 1
  | _, _, _ => False

/-- The cut graph: one arc from the entry to the exit. -/
def arcs : List Arc := [⟨0, 1, true, true⟩]

theorem progress : progressOK arcs (fun _ => 0) (fun _ => 0) = true := by decide

/-- The cut relation of the covered part: at the entry, `k = 0`. -/
def VL : Nat → S → S → Prop
  | 0, so, sn => so = sn ∧ so.pc = 0 ∧ so.k = 0
  | 1, so, sn => so = sn ∧ so.pc = 1
  | _, _, _ => False

/-- (a) The local fact: on the covered part (`k = 0`) the cut theorem gives
    the default conclusion, for both variants. -/
theorem gap_local_refines (bad : Bool) :
    FunctionRefines oldM (newM bad) init init (fun z => z.k = 0) Eq := by
  refine functionRefines_of_cuts (V := VL) (fun z hz => ⟨0, rfl, rfl, hz⟩)
    (cutObligation_of_arcs progress ?_)
  intro i so sn v n o hn
  match i, v with
  | 0, ⟨e, hp, hk⟩ =>
    subst e
    refine .inr ⟨⟨0, 1, true, true⟩, List.mem_singleton.2 rfl, rfl,
      { so with pc := 1 }, { so with pc := 1 }, ⟨1, Nat.one_pos, ?_⟩, ?_, rfl, rfl⟩
    · rw [run_one]; simp [hp, hk]
    · exact Reaches.step (by simp [hp, hk])
  | 1, ⟨e, hp⟩ =>
    subst e
    have r : oldM.Returns so so.a := Returns.of_step (by simp [hp])
    exact .inl ⟨so.a, Returns.of_step (by simp [hp]), Returns.unique ⟨n, hn⟩ r⟩

/-- A state on the uncovered path: `k = 1`, the jump goes to block 2. -/
def s0 : S := ⟨0, 1, 0, 2⟩

theorem old_s0 : oldM.run 2 s0 = .done 1 := rfl
theorem new_s0_bad : (newM true).run 2 s0 = .done 0 := rfl

/-- From `s0` the old side has no state at a cut pair after a real leg. -/
theorem old_s0_leg (k : Nat) (to : S) (kpos : 0 < k) (h : oldM.run k s0 = .next to) :
    to.pc = 2 := by
  match k, kpos, h with
  | 1, _, h => cases h; rfl
  | k+2, _, h =>
    have : oldM.run (k+2) s0 = .done 1 := rfl
    rw [this] at h; cases h

/-- From `s0` no arc of the list is taken. -/
theorem no_arc_s0 (bad : Bool) :
    ¬ ∃ a ∈ arcs, a.src = 0 ∧ ArcLeg oldM (newM bad) V a s0 s0 := by
  intro ⟨a, mem, _, to, tn, ol, _, v⟩
  simp only [arcs, List.mem_singleton] at mem
  subst mem
  obtain ⟨k, kpos, hk⟩ := ol
  have := old_s0_leg k to kpos hk
  obtain ⟨_, hp⟩ := v
  rw [hp] at this; cases this

/-- (b1) The arc part of the coverage premise is false for both variants:
    from `s0` the old run returns, but no arc of the list is taken. -/
theorem gap_arc_uncovered (bad : Bool) :
    ¬ ∀ i so sn, V i so sn → ∀ n o, oldM.run n so = .done o →
      ∃ a ∈ arcs, a.src = i ∧ ArcLeg oldM (newM bad) V a so sn := by
  intro h
  exact no_arc_s0 bad (h 0 s0 s0 ⟨rfl, rfl⟩ 2 1 old_s0)

/-- (b2) The full coverage premise of `cutObligation_of_arcs` is false when
    the uncovered path is wrong. -/
theorem gap_premise_false :
    ¬ ∀ i so sn, V i so sn → ∀ n o, oldM.run n so = .done o →
      (∃ o', (newM true).Returns sn o' ∧ o = o') ∨
      ∃ a ∈ arcs, a.src = i ∧ ArcLeg oldM (newM true) V a so sn := by
  intro h
  rcases h 0 s0 s0 ⟨rfl, rfl⟩ 2 1 old_s0 with ⟨o', ret, e⟩ | arc
  · rw [Returns.unique ret ⟨2, new_s0_bad⟩] at e; cases e
  · exact no_arc_s0 true arc

/-- (b3) No rank gives `CutObligation` for this cut relation when the
    uncovered path is wrong. So `functionRefines_of_cuts` cannot be applied. -/
theorem gap_no_cutObligation (rank : Nat → Nat) :
    ¬ CutObligation oldM (newM true) V rank Eq := by
  intro h
  rcases h 0 s0 s0 ⟨rfl, rfl⟩ 2 1 old_s0 with ⟨o', ret, e⟩ |
      ⟨k, to, tn, i', kpos, hk, _, v⟩ | ⟨tn, i', _, lt, v⟩
  · rw [Returns.unique ret ⟨2, new_s0_bad⟩] at e; cases e
  · have := old_s0_leg k to kpos hk
    match i', v with
    | 0, ⟨_, hp⟩ => rw [hp] at this; cases this
    | 1, ⟨_, hp⟩ => rw [hp] at this; cases this
  · match i', v with
    | 0, _ => exact Nat.lt_irrefl _ lt
    | 1, ⟨_, hp⟩ => cases hp

/-- (c) The gap is not vacuous: the wrong pair is refuted on the full domain. -/
theorem gap_wrong_rejected :
    ¬ FunctionRefines oldM (newM true) init init (fun _ => True) Eq :=
  not_refines_of_runs (z := s0) trivial ⟨2, old_s0⟩ ⟨2, new_s0_bad⟩ (by decide)

end Gap

/-! ## B08 and the wrong nondeterministic branch

The old side takes one block per loop iteration. The new side splits the
iteration over block 0 and an extra block 1, so the path between two cut
points has one more step on the new side (B08).

The state has an oracle bit `c`. The old side never reads it. With `nd`, the
new block 0 has one more successor: if `c` holds it goes to block 2, which
returns 0. This is the wrong nondeterministic branch. With `clobber`, the
extra block 1 writes 0 to the observed slot `acc` (the wrong B08 variant). -/

namespace Extra

structure S where
  pc : Nat
  k : W
  acc : W
  c : Bool

/-- Old: one block per iteration. -/
abbrev oneM : Machine where
  State := S
  Obs := W
  step s := if s.k = 0 then .done s.acc else .next ⟨0, s.k - 1, s.acc + s.k, s.c⟩

/-- New: the iteration is split over block 0 and block 1. -/
abbrev twoM (nd clobber : Bool) : Machine where
  State := S
  Obs := W
  step s := match s.pc with
    | 0 => if s.k = 0 then .done s.acc
           else .next ⟨if nd && s.c then 2 else 1, s.k, s.acc + s.k, s.c⟩
    | 1 => .next ⟨0, s.k - 1, if clobber then 0 else s.acc, s.c⟩
    | _ => .done 0

/-- The input is the counter and the oracle bit. -/
def init (z : W × Bool) : S := ⟨0, z.1, 0, z.2⟩

/-- The cut relation: the new side is at block 0, the values agree, and the
    oracle does not select the extra branch. -/
def V (nd : Bool) (_ : Unit) (so sn : S) : Prop :=
  sn.pc = 0 ∧ sn.k = so.k ∧ sn.acc = so.acc ∧ (nd && sn.c) = false

/-- The cut obligation. The old leg has one step, the new leg has two. -/
theorem cuts (nd : Bool) : CutObligation oneM (twoM nd false) (V nd) (fun _ => 0) Eq := by
  rintro _ ⟨pco, ko, acco, co⟩ ⟨pcn, kn, accn, cn⟩ ⟨hp, hk, ha, hc⟩ n o hn
  simp only at hp hk ha hc
  subst hp hk ha
  by_cases h0 : kn = 0
  · have := Returns.unique ⟨n, hn⟩ (Returns.of_step (M := oneM) (s := ⟨pco, kn, accn, co⟩)
      (o := accn) (by simp [oneM, h0]))
    exact .inl ⟨accn, Returns.of_step (by simp [twoM, h0]), this⟩
  · have h0' : ¬kn = 0#32 := h0
    refine .inr (.inl ⟨1, ⟨0, kn - 1, accn + kn, co⟩, ⟨0, kn - 1, accn + kn, cn⟩, (),
      Nat.one_pos, by rw [run_one]; simp [oneM, h0'], ⟨2, ?_⟩, rfl, rfl, rfl, hc⟩)
    simp [run_succ, twoM, h0', hc]

/-- B08 positive: the pair without the extra branch refines, for every input. -/
theorem extra_refines :
    FunctionRefines oneM (twoM false false) init init (fun _ => True) Eq :=
  functionRefines_of_cuts (fun _ _ => ⟨(), rfl, rfl, rfl, rfl⟩) (cuts false)

/-- The same cut theorem still gives the result for the inputs that do not
    select the extra branch. This is a local result only. -/
theorem nd_refines_without_branch :
    FunctionRefines oneM (twoM true false) init init (fun z => z.2 = false) Eq :=
  functionRefines_of_cuts (fun z hz => ⟨(), rfl, rfl, rfl, by simp [init, hz]⟩) (cuts true)

theorem old_one (c : Bool) : oneM.run 2 (init (1, c)) = .done 1 := by cases c <;> rfl
theorem nd_one : (twoM true false).run 2 (init (1, true)) = .done 0 := rfl
theorem clobber_one : (twoM false true).run 3 (init (1, false)) = .done 0 := rfl

/-- S14: with the wrong nondeterministic branch the complete result is false.
    The oracle value `true` and `n = 1` give 0 where the old side gives 1. -/
theorem nd_wrong_rejected :
    ¬ FunctionRefines oneM (twoM true false) init init (fun _ => True) Eq :=
  not_refines_of_runs (z := (1, true)) trivial ⟨2, old_one true⟩ ⟨2, nd_one⟩ (by decide)

/-- With the wrong branch the cut obligation fails for every rank, at the cut
    relation without the oracle restriction. -/
def Vfull (_ : Unit) (so sn : S) : Prop := sn.pc = 0 ∧ sn.k = so.k ∧ sn.acc = so.acc

theorem nd_no_cutObligation (rank : Unit → Nat) :
    ¬ CutObligation oneM (twoM true false) Vfull rank Eq := by
  intro h
  have entry : Vfull () (init (1, true)) (init (1, true)) := ⟨rfl, rfl, rfl⟩
  have := returns_of_cuts h () _ _ entry 1 ⟨2, old_one true⟩
  obtain ⟨o', ret, e⟩ := this
  rw [Returns.unique ret ⟨2, nd_one⟩] at e
  cases e

/-- B08 wrong variant: the extra block writes 0 to `acc`. `n = 1` gives 0
    where the old side gives 1. -/
theorem extra_wrong_rejected :
    ¬ FunctionRefines oneM (twoM false true) init init (fun _ => True) Eq :=
  not_refines_of_runs (z := (1, false)) trivial ⟨2, old_one false⟩ ⟨3, clobber_one⟩ (by decide)

end Extra

end RegionGapsTest

#print axioms RegionGapsTest.Gap.gap_local_refines
#print axioms RegionGapsTest.Gap.gap_arc_uncovered
#print axioms RegionGapsTest.Gap.gap_premise_false
#print axioms RegionGapsTest.Gap.gap_no_cutObligation
#print axioms RegionGapsTest.Gap.gap_wrong_rejected
#print axioms RegionGapsTest.Extra.extra_refines
#print axioms RegionGapsTest.Extra.nd_refines_without_branch
#print axioms RegionGapsTest.Extra.nd_wrong_rejected
#print axioms RegionGapsTest.Extra.nd_no_cutObligation
#print axioms RegionGapsTest.Extra.extra_wrong_rejected
