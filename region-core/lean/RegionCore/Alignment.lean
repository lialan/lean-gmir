import RegionCore.Simulation

/-!
The arc graph of a phased alignment and the decidable `Progress` check of
plan 02, section 3.2.

A cut pair is a number. The number includes the phase: `(H,H,sync)` and
`(H,H,half)` are two different cut pairs. An arc says which sides execute real
steps between its two cut pairs. A side that does not move "waits".

`progressOK` is the check that Lean runs on the arc graph:
* no arc has both sides waiting;
* each arc on which the old side waits lowers `rankOld`;
* each arc on which the new side waits lowers `rankNew`.

Then the arcs on which the old side waits cannot form a cycle, and the same
for the new side (`no_old_wait_cycle`, `no_new_wait_cycle`). `rankOld` is the
`rank` argument of `CutObligation` (`cutObligation_of_arcs`).
-/

namespace RegionCore

/-- One arc of the alignment graph between two cut pairs. -/
structure Arc where
  src : Nat
  dst : Nat
  oldMoves : Bool
  newMoves : Bool
  deriving DecidableEq, Repr

/-- The decidable `Progress` check. -/
def progressOK (arcs : List Arc) (rankOld rankNew : Nat → Nat) : Bool :=
  arcs.all fun a =>
    (a.oldMoves || a.newMoves) &&
    (a.oldMoves || decide (rankOld a.dst < rankOld a.src)) &&
    (a.newMoves || decide (rankNew a.dst < rankNew a.src))

/-- The three conditions of `progressOK` for one arc of the list. -/
theorem progressOK_arc {arcs : List Arc} {rankOld rankNew : Nat → Nat}
    (h : progressOK arcs rankOld rankNew = true) {a : Arc} (mem : a ∈ arcs) :
    (a.oldMoves = true ∨ a.newMoves = true) ∧
    (a.oldMoves = false → rankOld a.dst < rankOld a.src) ∧
    (a.newMoves = false → rankNew a.dst < rankNew a.src) := by
  have := List.all_eq_true.mp h a mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨h1, fun e => ?_, fun e => ?_⟩
  · rw [e] at h2; simpa using h2
  · rw [e] at h3; simpa using h3

/-- `Path arcs p x y`: a nonempty chain of arcs of the list from `x` to `y`.
    Each arc of the chain satisfies `p`. -/
inductive Path (arcs : List Arc) (p : Arc → Bool) : Nat → Nat → Prop
  | one {a : Arc} : a ∈ arcs → p a = true → Path arcs p a.src a.dst
  | cons {a : Arc} {y : Nat} : a ∈ arcs → p a = true → Path arcs p a.dst y →
      Path arcs p a.src y

/-- A rank that each arc of a chain lowers is lower at the end of the chain. -/
theorem Path.rank_lt {arcs : List Arc} {p : Arc → Bool} {rank : Nat → Nat}
    (dec : ∀ a ∈ arcs, p a = true → rank a.dst < rank a.src) :
    ∀ {x y}, Path arcs p x y → rank y < rank x
  | _, _, .one mem pa => dec _ mem pa
  | _, _, .cons mem pa rest => Nat.lt_trans (rank_lt dec rest) (dec _ mem pa)

/-- The arcs on which the old side waits form no cycle. -/
theorem no_old_wait_cycle {arcs : List Arc} {rankOld rankNew : Nat → Nat}
    (h : progressOK arcs rankOld rankNew = true) (x : Nat) :
    ¬ Path arcs (fun a => !a.oldMoves) x x := by
  intro p
  have := Path.rank_lt (rank := rankOld) (fun a mem pa =>
    (progressOK_arc h mem).2.1 (by simpa using pa)) p
  exact Nat.lt_irrefl _ this

/-- The arcs on which the new side waits form no cycle. -/
theorem no_new_wait_cycle {arcs : List Arc} {rankOld rankNew : Nat → Nat}
    (h : progressOK arcs rankOld rankNew = true) (x : Nat) :
    ¬ Path arcs (fun a => !a.newMoves) x x := by
  intro p
  have := Path.rank_lt (rank := rankNew) (fun a mem pa =>
    (progressOK_arc h mem).2.2 (by simpa using pa)) p
  exact Nat.lt_irrefl _ this

/-- No arc lets both sides wait. -/
theorem no_double_wait {arcs : List Arc} {rankOld rankNew : Nat → Nat}
    (h : progressOK arcs rankOld rankNew = true) {a : Arc} (mem : a ∈ arcs) :
    ¬ (a.oldMoves = false ∧ a.newMoves = false) := by
  intro ⟨o, n⟩
  rcases (progressOK_arc h mem).1 with e | e
  · rw [o] at e; cases e
  · rw [n] at e; cases e

/-! ### Arcs as cut obligations -/

open Machine

/-- The old route of an arc: a real leg of `k > 0` steps, or no step. -/
def OldLeg (Mo : Machine) : Bool → Mo.State → Mo.State → Prop
  | true, so, to => ∃ k, 0 < k ∧ Mo.run k so = .next to
  | false, so, to => to = so

/-- The new route of an arc: zero or more steps, or no step. -/
def NewLeg (Mn : Machine) : Bool → Mn.State → Mn.State → Prop
  | true, sn, tn => Mn.Reaches sn tn
  | false, sn, tn => tn = sn

/-- The arc `a` is taken from `(so, sn)`: both sides follow their routes and
    the destination cut pair is valid. -/
def ArcLeg (Mo Mn : Machine) (V : Nat → Mo.State → Mn.State → Prop) (a : Arc)
    (so : Mo.State) (sn : Mn.State) : Prop :=
  ∃ to tn, OldLeg Mo a.oldMoves so to ∧ NewLeg Mn a.newMoves sn tn ∧ V a.dst to tn

/-- The `rankOld` certificate of `progressOK` is the `rank` argument of
    `CutObligation`. If each valid cut pair whose old run returns either exits
    with a related observation or takes one arc of the list, the cut
    obligation holds with `rank := rankOld`. The old-wait arcs give the third
    case of `CutObligation`, and `progressOK` gives their rank decrease. -/
theorem cutObligation_of_arcs {Mo Mn : Machine} {V : Nat → Mo.State → Mn.State → Prop}
    {ObsRel : Mo.Obs → Mn.Obs → Prop} {arcs : List Arc} {rankOld rankNew : Nat → Nat}
    (prog : progressOK arcs rankOld rankNew = true)
    (H : ∀ i so sn, V i so sn → ∀ n o, Mo.run n so = .done o →
      (∃ o', Mn.Returns sn o' ∧ ObsRel o o') ∨
      ∃ a ∈ arcs, a.src = i ∧ ArcLeg Mo Mn V a so sn) :
    CutObligation Mo Mn V rankOld ObsRel := by
  intro i so sn v n o hn
  rcases H i so sn v n o hn with done | ⟨a, mem, src, to, tn, ol, nl, v'⟩
  · exact .inl done
  · have reach : Mn.Reaches sn tn := by
      cases e : a.newMoves <;> rw [e] at nl
      · simp only [NewLeg] at nl; subst nl; exact Reaches.refl _
      · exact nl
    cases e : a.oldMoves <;> rw [e] at ol
    · simp only [OldLeg] at ol
      subst ol
      have lt := (progressOK_arc prog mem).2.1 e
      rw [src] at lt
      exact .inr (.inr ⟨tn, a.dst, reach, lt, v'⟩)
    · obtain ⟨k, kpos, hk⟩ := ol
      exact .inr (.inl ⟨k, to, tn, a.dst, kpos, hk, reach, v'⟩)

end RegionCore
