import RegionCore.Simulation

/-!
The natural-loop induction rule of plan 02, section 6.2.

A `LoopProof` gives the seven obligations of the plan for one natural loop
whose cut pair is the pair of loop headers. The two machines can have
different state types, and each leg can have a different length on each side.

| Plan obligation | Where it is                                                   |
|-----------------|---------------------------------------------------------------|
| `init`          | hypothesis `init` of `LoopProof.functionRefines`               |
| `guard`         | field `guard`: both sides take the same branch at the header   |
| `body`          | field `body`: the loop body, from `Body` to `Latch`            |
| `backedge`      | field `backedge`: the parallel update, from `Latch` to `Inv`   |
| `progress`      | field `progress`: the old body leg has `bodyLen > 0` steps;    |
|                 | for the optional conclusion also `LoopTotal.decrease`          |
| `exit`          | field `exit`: the exit pair gives related observations         |
| `frame`         | field `frame`: the exit pair keeps the `Frame` relation        |

`LoopProof.refines` is the default conclusion. It needs no measure: it is an
instance of `returns_of_cuts` with the four cut pairs `header`, `body`,
`latch` and `post`. `LoopTotal` adds an old-side measure for the optional
conclusion `total_on_admissible_inputs`.
-/

namespace RegionCore

open Machine

namespace Machine

variable {M : Machine}

/-- A returning run still returns from each state that it reaches. -/
theorem Returns.rest {s t : M.State} {o : M.Obs} (r : M.Reaches s t) (h : M.Returns s o) :
    M.Returns t o := by
  obtain ⟨k, hk⟩ := r
  obtain ⟨n, hn⟩ := h
  exact ⟨n - k, (run_rest hn hk).2⟩

/-- A machine diverges from each state of a set that it never leaves. -/
theorem diverges_of_invariant (P : M.State → Prop)
    (H : ∀ s, P s → ∃ t, M.step s = .next t ∧ P t) : ∀ s, P s → M.Diverges s := by
  intro s ps n
  induction n generalizing s with
  | zero => exact ⟨s, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht, pt⟩ := H s ps
    rw [run_succ, ht]
    exact ih t pt

end Machine

/-- A leg of zero or more old steps, matched by zero or more new steps, that
    ends at a pair in `R`. -/
def Leg (Mo Mn : Machine) (R : Mo.State → Mn.State → Prop) (so : Mo.State) (sn : Mn.State) :
    Prop :=
  ∃ k to tn, Mo.run k so = .next to ∧ Mn.Reaches sn tn ∧ R to tn

/-- The evidence for one natural loop. Each obligation may assume that the old
    run from its start state returns: the default conclusion is vacuous for an
    old run that is undefined or does not terminate. -/
structure LoopProof (Mo Mn : Machine) (ObsRel : Mo.Obs → Mn.Obs → Prop) where
  /-- The header invariant. -/
  Inv : Mo.State → Mn.State → Prop
  /-- Both sides took the branch that stays in the loop. -/
  Body : Mo.State → Mn.State → Prop
  /-- Both sides finished the body and are before the back edge. -/
  Latch : Mo.State → Mn.State → Prop
  /-- Both sides took the exit branch. -/
  Post : Mo.State → Mn.State → Prop
  /-- The values outside the loop that both sides keep. -/
  Frame : Mo.State → Mn.State → Prop
  /-- The number of old steps of the body leg. -/
  bodyLen : Mo.State → Nat
  /-- `guard`: from the header both sides take the same branch. -/
  guard : ∀ so sn, Inv so sn → ∀ o, Mo.Returns so o → Leg Mo Mn Post so sn ∨ Leg Mo Mn Body so sn
  /-- `body`: the old side runs `bodyLen` steps, the new side follows. -/
  body : ∀ so sn, Body so sn → ∀ o, Mo.Returns so o →
    ∃ to tn, Mo.run (bodyLen so) so = .next to ∧ Mn.Reaches sn tn ∧ Latch to tn
  /-- `progress`: the old body leg is a real leg. -/
  progress : ∀ so sn, Body so sn → 0 < bodyLen so
  /-- `backedge`: the back edge rebuilds the header invariant. -/
  backedge : ∀ so sn, Latch so sn → ∀ o, Mo.Returns so o → Leg Mo Mn Inv so sn
  /-- `frame`: the exit pair keeps the frame. -/
  frame : ∀ so sn, Post so sn → Frame so sn
  /-- `exit`: from the exit pair both sides return related observations. -/
  exit : ∀ so sn, Post so sn → Frame so sn → ∀ o, Mo.Returns so o →
    ∃ o', Mn.Returns sn o' ∧ ObsRel o o'

/-- The four cut pairs of one loop iteration. -/
inductive LoopCut
  | header
  | body
  | latch
  | post

/-- The rank for the legs on which the old side may wait: guard legs go from
    `header` to `body` or `post`, back edges go from `latch` to `header`. -/
def LoopCut.rank : LoopCut → Nat
  | .header => 1
  | .body => 0
  | .latch => 2
  | .post => 0

namespace LoopProof

variable {Mo Mn : Machine} {ObsRel : Mo.Obs → Mn.Obs → Prop} (L : LoopProof Mo Mn ObsRel)

/-- `ValidAt` for the four cut pairs. -/
def V : LoopCut → Mo.State → Mn.State → Prop
  | .header => L.Inv
  | .body => L.Body
  | .latch => L.Latch
  | .post => L.Post

/-- A leg of zero or more old steps is a real leg or an old-side wait. -/
theorem leg_cases {ι : Type} {V : ι → Mo.State → Mn.State → Prop} {rank : ι → Nat}
    {i i' : ι} (lt : rank i' < rank i) {so : Mo.State} {sn : Mn.State}
    (h : Leg Mo Mn (V i') so sn) :
    (∃ k to tn i'', 0 < k ∧ Mo.run k so = .next to ∧ Mn.Reaches sn tn ∧ V i'' to tn) ∨
    (∃ tn i'', Mn.Reaches sn tn ∧ rank i'' < rank i ∧ V i'' so tn) := by
  obtain ⟨k, to, tn, hk, reach, v⟩ := h
  cases k with
  | zero =>
    simp only [run_zero, Step.next.injEq] at hk
    subst hk
    exact .inr ⟨tn, i', reach, lt, v⟩
  | succ k => exact .inl ⟨k+1, to, tn, i', Nat.succ_pos k, hk, reach, v⟩

/-- The loop evidence is a cut obligation. -/
theorem cutObligation : CutObligation Mo Mn L.V LoopCut.rank ObsRel := by
  intro i so sn v n o hn
  have ret : Mo.Returns so o := ⟨n, hn⟩
  cases i with
  | header =>
    rcases L.guard so sn v o ret with h | h
    · exact .inr (leg_cases (V := L.V) (i' := .post) (by decide) h)
    · exact .inr (leg_cases (V := L.V) (i' := .body) (by decide) h)
  | body =>
    obtain ⟨to, tn, hk, reach, l⟩ := L.body so sn v o ret
    exact .inr (.inl ⟨L.bodyLen so, to, tn, .latch, L.progress so sn v, hk, reach, l⟩)
  | latch =>
    exact .inr (leg_cases (V := L.V) (i' := .header) (by decide) (L.backedge so sn v o ret))
  | post => exact .inl (L.exit so sn v (L.frame so sn v) o ret)

/-- The default conclusion for the loop. No measure is needed. -/
theorem refines {so : Mo.State} {sn : Mn.State} (inv : L.Inv so sn) {o : Mo.Obs}
    (ret : Mo.Returns so o) : ∃ o', Mn.Returns sn o' ∧ ObsRel o o' :=
  returns_of_cuts L.cutObligation .header so sn inv o ret

/-- `FunctionRefines` from the loop evidence. `init` is the plan's `init`
    obligation: from each admissible entry both sides reach headers that
    satisfy the invariant. -/
theorem functionRefines {I : Type} {io : I → Mo.State} {inw : I → Mn.State} {A : I → Prop}
    (init : ∀ z, A z → ∃ so sn, Mo.Reaches (io z) so ∧ Mn.Reaches (inw z) sn ∧ L.Inv so sn) :
    FunctionRefines Mo Mn io inw A ObsRel := by
  intro z az o ho
  obtain ⟨so, sn, ro, rn, inv⟩ := init z az
  obtain ⟨o', ret, rel⟩ := L.refines inv (Returns.rest ro ho)
  exact ⟨o', Returns.of_reaches rn ret, rel⟩

end LoopProof

/-- Old-side termination for the optional conclusion. `μ` reads the old state
    only. Each iteration from a state of `OldInv` returns, or takes a real leg
    to a state of `OldInv` with a lower measure. -/
structure LoopTotal (Mo : Machine) where
  OldInv : Mo.State → Prop
  μ : Mo.State → Nat
  decrease : ∀ s, OldInv s → (∃ o, Mo.Returns s o) ∨
    ∃ k t, 0 < k ∧ Mo.run k s = .next t ∧ OldInv t ∧ μ t < μ s

/-- The old side returns from each state of the old invariant. -/
theorem LoopTotal.returns {Mo : Machine} (T : LoopTotal Mo) {s : Mo.State} (h : T.OldInv s) :
    ∃ o, Mo.Returns s o :=
  returns_of_measure T.OldInv T.μ T.decrease s h

/-- `FunctionTotal` from the loop evidence and the old-side measure. -/
theorem LoopProof.functionTotal {Mo Mn : Machine} {ObsRel : Mo.Obs → Mn.Obs → Prop}
    (L : LoopProof Mo Mn ObsRel) (T : LoopTotal Mo) {I : Type} {io : I → Mo.State}
    {inw : I → Mn.State} {A : I → Prop} (nonempty : ∃ z, A z)
    (init : ∀ z, A z → ∃ so sn, Mo.Reaches (io z) so ∧ Mn.Reaches (inw z) sn ∧
      L.Inv so sn ∧ T.OldInv so) :
    FunctionTotal Mo Mn io inw A ObsRel := by
  refine ⟨⟨nonempty, fun z az => ?_⟩, L.functionRefines fun z az => ?_⟩
  · obtain ⟨so, _, ro, _, _, t⟩ := init z az
    obtain ⟨o, ret⟩ := T.returns t
    exact ⟨o, Returns.of_reaches ro ret⟩
  · obtain ⟨so, sn, ro, rn, inv, _⟩ := init z az
    exact ⟨so, sn, ro, rn, inv⟩

end RegionCore
