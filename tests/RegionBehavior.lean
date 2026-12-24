import RegionCore

/-!
Acceptance cases A01 to A10 of the behavioral contract (Phase 2.6, C02).

`menu S` is a machine that first chooses one entry of the list `S`. An entry
returns, has immediate UB or diverges, each with or without one event before.
`menu_behaviors` proves that its behavior set is exactly the list, and
`menu_refines` proves that the Boolean test `refinesB` decides the contract.
Thus each case below is a statement about machines, not about a test function.

`tests/test_behavior.py` compares `refinesB` on all pairs of nonempty subsets of
`entries` with a reference that it derives from the LLVM lattice.
-/

namespace RegionBehaviorTest
open RegionCore

/-! ## Finite machines -/

inductive Kind (ο : Type) where
  | ret (o : ο)
  | ub
  | spin

structure Code (ο : Type) where
  event : Bool
  kind : Kind ο

def Code.events {ο : Type} (c : Code ο) : List Unit := if c.event then [()] else []

def Code.outcome {ο : Type} (c : Code ο) : Outcome Unit ο :=
  match c.kind with
  | .ret o => .ret c.events o
  | .ub => .ub c.events
  | .spin => .div (fun l => l <+: c.events)

def menuStep {ο : Type} (S : List (Code ο)) : Option (Code ο) → Step (Option (Code ο)) ο → Prop
  | none, r => ∃ c ∈ S, r = .next (some c)
  | some c, r => r = match c.kind with
    | .ret o => .done o
    | .ub => .undef
    | .spin => .next (some c)

def menuLog {ο : Type} : Option (Code ο) → List Unit
  | none => []
  | some c => c.events

/-- The machine that chooses one entry of `c :: S`. -/
def menu {ο : Type} (c : Code ο) (S : List (Code ο)) : NMachine Unit where
  State := Option (Code ο)
  Obs := ο
  step := menuStep (c :: S)
  progress s := by
    cases s with
    | none => exact ⟨_, c, List.mem_cons_self, rfl⟩
    | some c => exact ⟨_, rfl⟩
  log := menuLog
  log_mono {s t} h := by
    cases s with
    | none => exact List.nil_prefix
    | some c =>
      obtain ⟨e, k⟩ := c
      cases k <;> simp only [menuStep] at h <;> cases h
      exact List.prefix_refl _

section Menu
variable {ο : Type} {c : Code ο} {S : List (Code ο)}

theorem menu_stay {n : Nat} {d : Code ο} {t : Option (Code ο)}
    (h : (menu c S).Steps n (some d) t) : t = some d := by
  induction n with
  | zero => exact (NMachine.Steps.zero_eq h).symm
  | succ n ih =>
    obtain ⟨u, hu, rest⟩ := NMachine.Steps.succ_cases h
    obtain ⟨e, k⟩ := d
    have hu : menuStep (c :: S) (some ⟨e, k⟩) (.next u) := hu
    cases k <;> simp only [menuStep] at hu <;> cases hu
    exact ih rest

theorem menu_reach {t : Option (Code ο)} (h : (menu c S).Reaches none t) :
    t = none ∨ ∃ d ∈ c :: S, t = some d := by
  obtain ⟨n, h⟩ := h
  cases n with
  | zero => exact .inl (NMachine.Steps.zero_eq h).symm
  | succ n =>
    obtain ⟨u, ⟨d, hd, e⟩, rest⟩ := NMachine.Steps.succ_cases h
    cases e
    exact .inr ⟨d, hd, menu_stay rest⟩

theorem menu_pick {d : Code ο} (hd : d ∈ c :: S) : (menu c S).Reaches none (some d) :=
  ⟨1, .cons (M := menu c S) (u := some d) ⟨d, hd, rfl⟩ (.refl _)⟩

theorem menu_behaviors {b : Outcome Unit ο} :
    (menu c S).behaviors none b ↔ ∃ d ∈ c :: S, b = d.outcome := by
  constructor
  · intro h
    cases b with
    | ret l o =>
      obtain ⟨t, r, st, rfl⟩ := h
      rcases menu_reach r with rfl | ⟨d, hd, rfl⟩
      · obtain ⟨_, _, e⟩ := st; cases e
      · refine ⟨d, hd, ?_⟩
        obtain ⟨e, k⟩ := d
        have st : menuStep (c :: S) (some ⟨e, k⟩) (.done o) := st
        cases k <;> simp only [menuStep] at st <;> cases st
        rfl
    | ub l =>
      obtain ⟨t, r, st, rfl⟩ := h
      rcases menu_reach r with rfl | ⟨d, hd, rfl⟩
      · obtain ⟨_, _, e⟩ := st; cases e
      · refine ⟨d, hd, ?_⟩
        obtain ⟨e, k⟩ := d
        have st : menuStep (c :: S) (some ⟨e, k⟩) .undef := st
        cases k <;> simp only [menuStep] at st <;> cases st
        rfl
    | div q =>
      obtain ⟨f, p, hq⟩ := h
      obtain ⟨d, hd, e1⟩ : ∃ d ∈ c :: S, f 1 = some d := by
        have h0 := p.2 0
        rw [p.1] at h0
        obtain ⟨d, hd, e⟩ := h0
        exact ⟨d, hd, Step.next.inj e⟩
      have all : ∀ n, f (n+1) = some d := by
        intro n
        have st := p.steps 1 n
        rw [e1, Nat.add_comm 1 n] at st
        exact menu_stay st
      refine ⟨d, hd, ?_⟩
      have spin : d.kind = .spin := by
        have h1 := p.2 1
        rw [all 1, e1] at h1
        obtain ⟨e, k⟩ := d
        have h1 : menuStep (c :: S) (some ⟨e, k⟩) (.next (some ⟨e, k⟩)) := h1
        cases k <;> simp only [menuStep] at h1 <;> first | rfl | cases h1
      have : q = fun l => l <+: d.events := by
        funext l
        refine propext ((hq l).trans ⟨?_, fun h => ⟨1, by rw [e1]; exact h⟩⟩)
        rintro ⟨n, hn⟩
        cases n with
        | zero =>
          rw [p.1] at hn
          rw [List.prefix_nil.mp hn]
          exact List.nil_prefix
        | succ n => rw [all n] at hn; exact hn
      simp only [Code.outcome, spin, this]
  · rintro ⟨d, hd, rfl⟩
    have r := menu_pick hd
    obtain ⟨e, k⟩ := d
    cases k with
    | ret o => exact ⟨_, r, rfl, rfl⟩
    | ub => exact ⟨_, r, rfl, rfl⟩
    | spin =>
      refine ⟨fun n => if n = 0 then none else some ⟨e, .spin⟩, ⟨rfl, fun n => ?_⟩, fun l => ?_⟩
      · cases n with
        | zero => exact ⟨_, hd, rfl⟩
        | succ n => exact rfl
      · refine ⟨fun h => ⟨1, h⟩, ?_⟩
        rintro ⟨n, hn⟩
        cases n with
        | zero => rw [List.prefix_nil.mp hn]; exact List.nil_prefix
        | succ n => exact hn

end Menu

/-! ## The Boolean test -/

def allowsB {ο π : Type} (r : ο → π → Bool) (s : Code ο) (t : Code π) : Bool :=
  match s.kind, t.kind with
  | .ub, _ => !s.event || t.event
  | .ret a, .ret b => s.event == t.event && r a b
  | .spin, .spin => s.event == t.event
  | _, _ => false

theorem events_prefix {ο π : Type} (s : Code ο) (t : Code π) :
    s.events <+: t.events ↔ (!s.event || t.event) = true := by
  obtain ⟨a, _⟩ := s
  obtain ⟨b, _⟩ := t
  cases a <;> cases b <;> simp [Code.events]

theorem events_eq {ο π : Type} (s : Code ο) (t : Code π) :
    s.events = t.events ↔ s.event = t.event := by
  obtain ⟨a, _⟩ := s
  obtain ⟨b, _⟩ := t
  cases a <;> cases b <;> simp [Code.events]

theorem allowsB_iff {ο π : Type} {r : ο → π → Bool} (s : Code ο) (t : Code π) :
    s.outcome.Allows (fun a b => r a b = true) t.outcome ↔ allowsB r s t = true := by
  have pre := events_prefix s t
  have same := events_eq s t
  obtain ⟨a, k⟩ := s
  obtain ⟨b, k'⟩ := t
  cases k <;> cases k' <;>
    simp only [Code.outcome, Outcome.Allows, Outcome.Shows, allowsB, Bool.and_eq_true, beq_iff_eq,
      Bool.false_eq_true] at pre same ⊢
  · rw [same]
  · exact pre
  · exact pre
  · exact ⟨fun ⟨_, m, p⟩ => pre.mp (p.trans m), fun h => ⟨_, List.prefix_refl _, pre.mpr h⟩⟩
  · rw [← same]
    refine ⟨fun h => ?_, fun h l => by rw [h]⟩
    have x := (h _).mp (List.prefix_refl _)
    have y := (h _).mpr (List.prefix_refl _)
    exact x.eq_of_length_le y.length_le

/-- Each entry of the target needs one entry of the source that allows it. -/
def refinesB {ο π : Type} (r : ο → π → Bool) (S : List (Code ο)) (T : List (Code π)) : Bool :=
  T.all fun t => S.any fun s => allowsB r s t

/-- `refinesB` decides the contract on these machines. -/
theorem menu_refines {ο π : Type} {r : ο → π → Bool} {c : Code ο} {S : List (Code ο)}
    {d : Code π} {T : List (Code π)} :
    SetRefines (fun a b => r a b = true) ((menu c S).behaviors none) ((menu d T).behaviors none) ↔
      refinesB r (c :: S) (d :: T) = true := by
  simp only [refinesB, List.all_eq_true, List.any_eq_true]
  constructor
  · intro h t ht
    obtain ⟨b, hb, a⟩ := h.2 _ (menu_behaviors.mpr ⟨t, ht, rfl⟩)
    obtain ⟨s, hs, rfl⟩ := menu_behaviors.mp hb
    exact ⟨s, hs, (allowsB_iff s t).mp a⟩
  · intro h
    refine ⟨NMachine.nonempty (M := menu d T) none, fun b hb => ?_⟩
    obtain ⟨t, ht, rfl⟩ := menu_behaviors.mp hb
    obtain ⟨s, hs, a⟩ := h t ht
    exact ⟨_, menu_behaviors.mpr ⟨s, hs, rfl⟩, (allowsB_iff s t).mpr a⟩

/-- The contract as a relation between two lists of entries with equal observations. -/
def Ref {ο : Type} [DecidableEq ο] (c : Code ο) (S : List (Code ο)) (d : Code ο)
    (T : List (Code ο)) : Prop :=
  BehaviorRefines (menu c S) (menu d T) (fun _ : Unit => none) (fun _ => none) (fun _ => True)
    (fun (a b : ο) => decide (a = b) = true)

instance {ο : Type} [DecidableEq ο] (c : Code ο) (S : List (Code ο)) (d : Code ο)
    (T : List (Code ο)) : Decidable (Ref c S d T) :=
  decidable_of_iff (refinesB (fun a b => decide (a = b)) (c :: S) (d :: T) = true)
    ⟨fun h _ _ => menu_refines.mpr h, fun h => menu_refines.mp (h () trivial)⟩

def v {ο : Type} (o : ο) : Code ο := ⟨false, .ret o⟩
def trap {ο : Type} : Code ο := ⟨false, .ub⟩
def loop {ο : Type} : Code ο := ⟨false, .spin⟩

/-! ## Cases -/

theorem A01_narrowing : Ref (v 0) [v 1] (v 0) [] := by decide
theorem A02_expansion : ¬ Ref (v 0) [] (v 0) [v 1] := by decide
theorem A03_identical : Ref (v 0) [v 1] (v 0) [v 1] ∧ Ref (v 0) [v 1] (v 1) [v 0] := by decide
theorem A04_disjoint : ¬ Ref (v 0) [] (v 1) [] ∧ ¬ Ref (v 1) [] (v 0) [] := by decide

/-- A05: the pair is one observation. Each component alone is allowed. -/
theorem A05_correlated :
    ¬ Ref (v (0, 0)) [v (1, 1)] (v (0, 1)) [] ∧
    Ref (v 0) [v 1] (v 0) [] ∧ Ref (v 0) [v 1] (v 1) [] := by decide

theorem A06_new_ub : ¬ Ref (v 0) [] trap [] ∧ ¬ Ref (v 0) [] (v 0) [trap] := by decide
theorem A07_new_divergence : ¬ Ref (v 0) [] loop [] ∧ ¬ Ref (v 0) [] (v 0) [loop] := by decide

/-- A07: divergence that the source has is allowed, and so is its removal if
    the source can also return. A source that only diverges does not allow a return. -/
theorem A07_divergence : Ref (loop : Code Nat) [] loop [] ∧ Ref (v 0) [loop] (v 0) [] ∧
    ¬ Ref loop [] (v 0) [] := by decide

/-- A08: an empty target set and a target with no return are both rejected. -/
theorem A08_empty {S : Behaviors Unit Nat} {R : Nat → Nat → Prop} :
    ¬ SetRefines R S (fun _ => False) := fun h => h.1.elim fun _ f => f
theorem A08_no_return : ¬ Ref (v 0) [] trap [loop] := by decide

/-- A09: source UB allows each result. A target that adds UB is rejected. -/
theorem A09_source_ub : Ref trap [] (v 7) [] ∧ Ref trap [] trap [loop, v 3] ∧
    Ref (v 0) [trap] (v 7) [] ∧ ¬ Ref (v 7) [] trap [] := by decide

/-! ### The two simple quantifier orders are not the contract -/

/-- The return clause of `FunctionRefines`, read on a nondeterministic machine. -/
def SourceDriven {ο : Type} (S T : Behaviors Unit ο) : Prop :=
  ∀ l o, S (.ret l o) → T (.ret l o)
/-- The same clause with the sides exchanged. -/
def TargetReturns {ο : Type} (S T : Behaviors Unit ο) : Prop :=
  ∀ l o, T (.ret l o) → S (.ret l o)

/-- The source-driven clause accepts the expansion of A02. -/
theorem sourceDriven_accepts_expansion :
    SourceDriven ((menu (v 0) []).behaviors none) ((menu (v 0) [v 1]).behaviors none) := by
  intro l o h
  obtain ⟨d, hd, e⟩ := menu_behaviors.mp h
  exact menu_behaviors.mpr ⟨d, by simp at hd ⊢; exact .inl hd, e⟩

/-- The exchanged clause alone accepts the target without a return of A08. -/
theorem targetReturns_accepts_divergence :
    TargetReturns ((menu (v 0) []).behaviors none) ((menu (loop : Code Nat) []).behaviors none) := by
  intro l o h
  obtain ⟨d, hd, e⟩ := menu_behaviors.mp h
  simp only [List.mem_singleton] at hd
  subst hd
  cases e

/-! ### Poison, unspecified values and UB: the LLVM lattice

`none` is poison. An unspecified value is the set of all defined values. The
order is immediate UB > poison > unspecified > concrete, and no step reverses. -/

def poisonR (a b : Option Bool) : Bool := a.isNone || a == b

def Lat (c : Code (Option Bool)) (S : List (Code (Option Bool))) (d : Code (Option Bool))
    (T : List (Code (Option Bool))) : Prop :=
  SetRefines (fun a b => poisonR a b = true) ((menu c S).behaviors none) ((menu d T).behaviors none)

instance (c d : Code (Option Bool)) (S T : List (Code (Option Bool))) : Decidable (Lat c S d T) :=
  decidable_of_iff _ menu_refines.symm

theorem lattice :
    (Lat trap [] (v none) [] ∧ ¬ Lat (v none) [] trap []) ∧
    (Lat (v none) [] (v (some false)) [v (some true)] ∧
      ¬ Lat (v (some false)) [v (some true)] (v none) []) ∧
    (Lat (v (some false)) [v (some true)] (v (some true)) [] ∧
      ¬ Lat (v (some true)) [] (v (some false)) [v (some true)]) := by decide

/-! ### Events -/

/-- An event cannot be dropped, added or moved after UB. Source UB before the
    event allows the target to show it or not. -/
theorem events_kept :
    ¬ Ref ⟨true, .ret 0⟩ [] (v 0) [] ∧ ¬ Ref (v 0) [] ⟨true, .ret 0⟩ [] ∧
    ¬ Ref (⟨true, .spin⟩ : Code Nat) [] loop [] ∧
    ¬ Ref (⟨true, .ub⟩ : Code Nat) [] trap [] ∧
    ¬ Ref ⟨true, .ub⟩ [] (v 0) [] ∧ Ref ⟨true, .ub⟩ [] ⟨true, .ret 5⟩ [] ∧
    Ref trap [] (v 0) [⟨true, .ret 0⟩] := by decide

/-! ### Choices and composition -/

/-- The source may choose after it sees the target choice. -/
theorem choice_order : SetRefines Eq
    (chosen fun b : Bool => fun s : Outcome Unit Bool => s = .ret [] b)
    (chosen fun b : Bool => fun s : Outcome Unit Bool => s = .ret [] !b) :=
  .choose ⟨true⟩ fun d => ⟨!d, .refl (fun _ => rfl) ⟨_, rfl⟩⟩

/-- A machine that chooses a bit late: start, middle, the bit. -/
def late : NMachine Empty where
  State := Option (Option Bool)
  Obs := Bool
  step
    | none, r => r = .next (some none)
    | some none, r => ∃ b, r = .next (some (some b))
    | some (some b), r => r = .done b
  progress
    | none => ⟨_, rfl⟩
    | some none => ⟨_, true, rfl⟩
    | some (some _) => ⟨_, rfl⟩
  log _ := []
  log_mono _ := List.prefix_refl _

/-- A machine that chooses the bit first and then takes a step of its own. -/
def early : NMachine Empty where
  State := Option (Bool × Bool)
  Obs := Bool
  step
    | none, r => ∃ b, r = .next (some (false, b))
    | some (false, b), r => r = .next (some (true, b))
    | some (true, b), r => r = .done b
  progress
    | none => ⟨_, true, rfl⟩
    | some (false, _) => ⟨_, rfl⟩
    | some (true, _) => ⟨_, rfl⟩
  log _ := []
  log_mono _ := List.prefix_refl _

/-- A simulation with a source leg of two steps and a source that waits once. -/
def lateEarly : TargetSim late early (· = ·) where
  V
    | none, none => True
    | some (some a), some (_, b) => a = b
    | _, _ => False
  rank
    | _, some (false, _) => 1
    | _, _ => 0
  log _ := rfl
  answer := by
    intro s t h
    right
    match s, t, h with
    | none, none, _ =>
      refine ⟨fun ⟨_, e⟩ => (nomatch e), fun _ ⟨_, e⟩ => (nomatch e), ?_⟩
      rintro _ ⟨b, e⟩
      cases e
      exact ⟨2, some (some b), .cons (M := late) (u := some none) rfl
        (.cons (M := late) (u := some (some b)) ⟨b, rfl⟩ (.refl _)), rfl, .inl (by decide)⟩
    | some (some a), some (false, b), h =>
      refine ⟨fun e => (nomatch e), fun _ e => (nomatch e), ?_⟩
      intro t' e
      cases e
      exact ⟨0, some (some a), .refl _, h, .inr Nat.one_pos⟩
    | some (some a), some (true, b), h =>
      refine ⟨fun e => (nomatch e), ?_, fun _ e => (nomatch e)⟩
      intro o' e
      cases e
      exact ⟨a, ⟨_, ⟨0, .refl _⟩, rfl, rfl⟩, h⟩

theorem late_refines_early : BehaviorRefines late early (fun _ : Unit => none) (fun _ => none)
    (fun _ => True) (· = ·) := lateEarly.behaviorRefines fun _ _ => trivial

/-! ### A10: the deterministic fragment -/

/-- Counts down from `n`, then returns. `stuck` never decreases. -/
def down (stuck : Bool) : Machine where
  State := Nat
  Obs := Unit
  step
    | 0 => .done ()
    | n+1 => .next (if stuck then n+1 else n)

theorem down_returns (n : Nat) : (down false).Returns n () := by
  induction n with
  | zero => exact ⟨1, rfl⟩
  | succ n ih => exact .of_reaches (.step (M := down false) (s := n+1) (t := n) rfl) ih

theorem stuck_diverges (n : Nat) : (down true).Diverges (n+1) :=
  Machine.diverges_of_cycle (M := down true) (k := 1) Nat.one_pos rfl

/-- A proof of the return clause and termination of the source give the contract. -/
theorem A10_bridge : BehaviorRefines (down false).nondet (down false).nondet (id : Nat → Nat) id
    (fun _ => True) (· = ·) :=
  FunctionRefines.behavior (fun _ _ o ho => ⟨o, ho, rfl⟩)
    fun z _ d => Machine.not_returns_of_diverges d (down_returns z)

/-- A07 on deterministic machines, with a checked cycle as the evidence. -/
theorem A07_cycle : ¬ BehaviorRefines (down false).nondet (down true).nondet (id : Nat → Nat) id
    (fun _ => True) (· = ·) :=
  not_behaviorRefines_of_return (z := 1) trivial (down_returns 1) fun _ h _ =>
    Machine.not_returns_of_diverges (stuck_diverges 0) h

/-- The termination hypothesis is needed. The return clause holds for a source
    that diverges, but the contract does not. -/
theorem divergence_hypothesis_needed :
    FunctionRefines (down true) (down false) (fun _ : Unit => (1 : Nat)) (fun _ => (1 : Nat)) (fun _ => True) (· = ·) ∧
    ¬ BehaviorRefines (down true).nondet (down false).nondet (fun _ : Unit => (1 : Nat)) (fun _ => (1 : Nat))
      (fun _ => True) (· = ·) :=
  ⟨fun _ _ _ h => absurd h (Machine.not_returns_of_diverges (stuck_diverges 0)),
   not_behaviorRefines_of_divergence (z := ()) trivial (stuck_diverges 0) fun d =>
     Machine.not_returns_of_diverges d (down_returns 1)⟩

/-- The contract is not total correctness: a program that diverges refines itself. -/
theorem contract_not_total :
    BehaviorRefines (down true).nondet (down true).nondet (fun _ : Unit => (1 : Nat)) (fun _ => (1 : Nat))
      (fun _ => True) (· = ·) ∧
    ¬ FunctionTotal (down true) (down true) (fun _ : Unit => (1 : Nat)) (fun _ => (1 : Nat)) (fun _ => True) (· = ·) :=
  ⟨.refl _ _ _ fun _ => rfl, fun h => by
    obtain ⟨o, ho⟩ := h.1.2 () trivial
    exact Machine.not_returns_of_diverges (stuck_diverges 0) ho⟩

/-- Verifier results that are not behaviors decide nothing. -/
theorem no_decision (P : Prop) (r : String) :
    ∀ j ∈ [Judgment.unknown, .unsupported r, .exhausted, .invalid r],
      (j : Judgment P).accepts = false ∧ j.rejects = false := by
  simp [Judgment.accepts, Judgment.rejects]

/-! ## The table for the independent reference -/

/-- Bit `i` of a set number selects entry `i`. -/
def entries : List (Code (Option Bool)) :=
  [v (some false), v (some true), v none, trap, loop,
   ⟨true, .ret (some false)⟩, ⟨true, .ub⟩, ⟨true, .spin⟩]

def subset (n : Nat) : List (Code (Option Bool)) :=
  (entries.zipIdx.filter fun p => n.testBit p.2).map (·.1)

/-- Each nonempty mask on the declared menu has an index. -/
abbrev MaskIndex := Fin (2 ^ entries.length - 1)

def indices := List.finRange (2 ^ entries.length - 1)

theorem indices_complete (i : MaskIndex) : i ∈ indices := by
  simp [indices]

def row (s : MaskIndex) : String :=
  String.ofList (indices.map fun t =>
    if refinesB poisonR (subset (s.val+1)) (subset (t.val+1)) then '1' else '0')

#eval indices.forM fun s => IO.println s!"table {row s}"

#print axioms menu_refines
#print axioms A05_correlated
#print axioms lattice
#print axioms late_refines_early
#print axioms TargetSim.refines
#print axioms behaviorRefines_iff
#print axioms behaviorRefines_of_lockstep
#print axioms functionTotal_iff
#print axioms not_refines_iff
#print axioms SetRefines.mustProgress
#print axioms BehaviorRefines.trans
#print axioms Judgment.sound
#print axioms Judgment.refutes

end RegionBehaviorTest
