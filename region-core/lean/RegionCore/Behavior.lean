import RegionCore.Simulation

/-!
The authoritative behavioral refinement contract (Phase 2.6, C02).

A program has a set of behaviors on each input. A behavior is a return with
its events and its observation, immediate undefined behavior after some events,
or divergence with the events that it shows. `SetRefines` relates the set of the source to the
set of the target: the target has a behavior, and the source allows each
behavior of the target.

`BehaviorRefines` is the function-level contract. `FunctionRefines` of
`Simulation.lean` is only its return part for deterministic machines. It is a
proof method, not a second contract. `behaviorRefines_iff` gives the exact
relation.

Unsupported semantics, resource exhaustion and invalid input are results of a
verifier (`Judgment`). They are not behaviors and have no constructor in
`Outcome`.
-/

namespace RegionCore

/-! ## Behaviors -/

/-- One complete behavior. `ε` is the type of observable events.
    * `ret l o`: the events `l`, then a normal return with observation `o`.
    * `ub l`: the events `l`, then immediate undefined behavior.
    * `div seen`: an infinite execution. `seen l` holds if `l` is a finite
      prefix of its events, so finite and infinite event traces are covered.
    Poison is not here: it is a value inside an observation. -/
inductive Outcome (ε ο : Type) where
  | ret (events : List ε) (o : ο)
  | ub (events : List ε)
  | div (seen : List ε → Prop)

/-- The behavior shows at least the events `l`. -/
def Outcome.Shows {ε ο : Type} : Outcome ε ο → List ε → Prop
  | .ret l' _, l => l <+: l'
  | .ub l', l => l <+: l'
  | .div d, l => ∃ l', d l' ∧ l <+: l'

/-- The source behavior on the left allows the target behavior on the right.
    Source UB allows everything that shows the events before the UB. Thus UB
    does not travel back over an event. LLVM permits that only with
    `willreturn`, so the rule here is the strict one. Nothing else allows
    target UB. Events are equal, and observations are related by `R` as one
    joint value. -/
def Outcome.Allows {ε ο π : Type} (R : ο → π → Prop) : Outcome ε ο → Outcome ε π → Prop
  | .ub l, t => t.Shows l
  | .ret l o, .ret l' o' => l = l' ∧ R o o'
  | .div d, .div d' => ∀ l, d l ↔ d' l
  | _, _ => False

/-- A set of behaviors. -/
abbrev Behaviors (ε ο : Type) := Outcome ε ο → Prop

/-- The refinement of behavior sets. The first part excludes a vacuous proof
    from an empty target set. Machines always satisfy it (`NMachine.nonempty`). -/
def SetRefines {ε ο π : Type} (R : ο → π → Prop) (S : Behaviors ε ο) (T : Behaviors ε π) : Prop :=
  (∃ t, T t) ∧ ∀ t, T t → ∃ s, S s ∧ s.Allows R t

section Sets
variable {ε ο π ρ : Type}

theorem Outcome.Allows.refl {R : ο → ο → Prop} (r : ∀ o, R o o) :
    ∀ s : Outcome ε ο, s.Allows R s
  | .ret _ o => ⟨rfl, r o⟩
  | .ub l => List.prefix_refl l
  | .div _ => fun _ => Iff.rfl

theorem Outcome.Shows.mono {s : Outcome ε ο} {l l' : List ε} (p : l <+: l') (h : s.Shows l') :
    s.Shows l := by
  cases s with
  | ret _ _ => exact p.trans h
  | ub _ => exact p.trans h
  | div _ => obtain ⟨m, hm, q⟩ := h; exact ⟨m, hm, p.trans q⟩

/-- An allowed behavior shows each event that the source behavior shows. -/
theorem Outcome.Allows.shows {R : ο → π → Prop} {l : List ε} :
    ∀ {s : Outcome ε ο} {t : Outcome ε π}, s.Allows R t → s.Shows l → t.Shows l
  | .ub _, _, h, g => Outcome.Shows.mono g h
  | .ret _ _, .ret _ _, h, g => h.1 ▸ g
  | .div _, .div _, h, ⟨m, hm, q⟩ => ⟨m, (h m).mp hm, q⟩
  | .ret _ _, .ub _, h, _ => h.elim
  | .ret _ _, .div _, h, _ => h.elim
  | .div _, .ub _, h, _ => h.elim
  | .div _, .ret _ _, h, _ => h.elim

theorem Outcome.Allows.trans {R : ο → π → Prop} {R' : π → ρ → Prop} {Q : ο → ρ → Prop}
    (c : ∀ a b c, R a b → R' b c → Q a c) :
    ∀ {s : Outcome ε ο} {t : Outcome ε π} {u : Outcome ε ρ},
      s.Allows R t → t.Allows R' u → s.Allows Q u
  | .ub _, _, _, h, g => g.shows h
  | .ret _ _, .ret _ _, .ret _ _, h, g => ⟨h.1.trans g.1, c _ _ _ h.2 g.2⟩
  | .div _, .div _, .div _, h, g => fun l => (h l).trans (g l)
  | .ret _ _, .ub _, _, h, _ => h.elim
  | .ret _ _, .div _, _, h, _ => h.elim
  | .div _, .ub _, _, h, _ => h.elim
  | .div _, .ret _ _, _, h, _ => h.elim
  | .ret _ _, .ret _ _, .ub _, _, g => g.elim
  | .ret _ _, .ret _ _, .div _, _, g => g.elim
  | .div _, .div _, .ub _, _, g => g.elim
  | .div _, .div _, .ret _ _, _, g => g.elim

/-- Reflexivity. An empty set is not a behavior set of a program. -/
theorem SetRefines.refl {R : ο → ο → Prop} (r : ∀ o, R o o) {S : Behaviors ε ο}
    (nonempty : ∃ s, S s) : SetRefines R S S :=
  ⟨nonempty, fun t ht => ⟨t, ht, .refl r t⟩⟩

/-- Transitivity. The only restriction is that the observation relations compose. -/
theorem SetRefines.trans {R : ο → π → Prop} {R' : π → ρ → Prop} {Q : ο → ρ → Prop}
    (c : ∀ a b c, R a b → R' b c → Q a c) {S : Behaviors ε ο} {T : Behaviors ε π}
    {U : Behaviors ε ρ} (h : SetRefines R S T) (g : SetRefines R' T U) : SetRefines Q S U := by
  refine ⟨g.1, fun u hu => ?_⟩
  obtain ⟨t, ht, a⟩ := g.2 u hu
  obtain ⟨s, hs, b⟩ := h.2 t ht
  exact ⟨s, hs, b.trans c a⟩

/-- Source UB on one execution allows each target that has a behavior and keeps
    the events before the UB. -/
theorem SetRefines.of_source_ub {R : ο → π → Prop} {S : Behaviors ε ο} {T : Behaviors ε π}
    {l : List ε} (u : S (.ub l)) (nonempty : ∃ t, T t) (keeps : ∀ t, T t → t.Shows l) :
    SetRefines R S T :=
  ⟨nonempty, fun t ht => ⟨.ub l, u, keeps t ht⟩⟩

/-- Behavior inclusion gives refinement. -/
theorem SetRefines.of_subset {R : ο → ο → Prop} (r : ∀ o, R o o) {S T : Behaviors ε ο}
    (nonempty : ∃ t, T t) (sub : ∀ t, T t → S t) : SetRefines R S T :=
  ⟨nonempty, fun t ht => ⟨t, sub t ht, .refl r t⟩⟩

/-- Without source UB and with equal observations, refinement is exactly the
    inclusion of a nonempty set. -/
theorem refines_eq_iff {S T : Behaviors ε ο} (noUB : ∀ l, ¬ S (.ub l)) :
    SetRefines Eq S T ↔ (∃ t, T t) ∧ ∀ t, T t → S t := by
  refine ⟨fun h => ⟨h.1, fun t ht => ?_⟩, fun h => .of_subset (fun _ => rfl) h.1 h.2⟩
  obtain ⟨s, hs, a⟩ := h.2 t ht
  cases s with
  | ub l => exact absurd hs (noUB l)
  | ret l o =>
    cases t with
    | ret l' o' => obtain ⟨rfl, rfl⟩ := a; exact hs
    | ub _ => exact a.elim
    | div _ => exact a.elim
  | div d =>
    cases t with
    | div d' => have : d = d' := funext fun l => propext (a l); exact this ▸ hs
    | ub _ => exact a.elim
    | ret _ _ => exact a.elim

/-- Soundness of refutation: one target behavior that no source behavior
    allows. A single pair of different executions is not enough. -/
theorem not_refines_of_behavior {R : ο → π → Prop} {S : Behaviors ε ο} {T : Behaviors ε π}
    {t : Outcome ε π} (ht : T t) (bad : ∀ s, S s → ¬ s.Allows R t) : ¬ SetRefines R S T := by
  intro h
  obtain ⟨s, hs, a⟩ := h.2 t ht
  exact bad s hs a

/-- Refutation is also complete for a target that has a behavior. -/
theorem not_refines_iff {R : ο → π → Prop} {S : Behaviors ε ο} {T : Behaviors ε π}
    (nonempty : ∃ t, T t) : ¬ SetRefines R S T ↔ ∃ t, T t ∧ ∀ s, S s → ¬ s.Allows R t := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    refine h ⟨nonempty, fun t ht => Classical.byContradiction fun k => g ⟨t, ht, fun s hs a => ?_⟩⟩
    exact k ⟨s, hs, a⟩
  · rintro ⟨t, ht, bad⟩
    exact not_refines_of_behavior ht bad

/-- Target UB needs source UB that is not later. -/
theorem SetRefines.target_ub {R : ο → π → Prop} {S : Behaviors ε ο} {T : Behaviors ε π}
    (h : SetRefines R S T) {l : List ε} (u : T (.ub l)) : ∃ l', S (.ub l') ∧ l' <+: l := by
  obtain ⟨s, hs, a⟩ := h.2 _ u
  cases s with
  | ub l' => exact ⟨l', hs, a⟩
  | ret _ _ => exact a.elim
  | div _ => exact a.elim

/-- Target divergence needs source UB after events that the target shows, or
    source divergence with the same events. -/
theorem SetRefines.target_div {R : ο → π → Prop} {S : Behaviors ε ο} {T : Behaviors ε π}
    (h : SetRefines R S T) {d : List ε → Prop} (v : T (.div d)) :
    (∃ l l', S (.ub l) ∧ d l' ∧ l <+: l') ∨ ∃ d', S (.div d') ∧ ∀ l, d' l ↔ d l := by
  obtain ⟨s, hs, a⟩ := h.2 _ v
  cases s with
  | ub l => obtain ⟨l', hl, p⟩ := a; exact .inl ⟨l, l', hs, hl, p⟩
  | ret _ _ => exact a.elim
  | div d' => exact .inr ⟨d', hs, a⟩

/-- If the source only returns, the target has a related return. Missing
    target returns cannot give a proof. -/
theorem SetRefines.target_returns {R : ο → π → Prop} {S : Behaviors ε ο} {T : Behaviors ε π}
    (h : SetRefines R S T) (only : ∀ s, S s → ∃ l o, s = .ret l o) :
    ∃ l o o', S (.ret l o) ∧ T (.ret l o') ∧ R o o' := by
  obtain ⟨t, ht⟩ := h.1
  obtain ⟨s, hs, a⟩ := h.2 t ht
  obtain ⟨l, o, rfl⟩ := only s hs
  cases t with
  | ret l' o' => obtain ⟨rfl, r⟩ := a; exact ⟨l, o, o', hs, ht, r⟩
  | ub _ => exact a.elim
  | div _ => exact a.elim

/-- The behaviors of a program that first makes a choice `c`. -/
def chosen {C : Type} (S : C → Behaviors ε ο) : Behaviors ε ο := fun s => ∃ c, S c s

/-- The quantifier order for choices: the source choice may depend on the
    target choice. The choice types can differ. -/
theorem SetRefines.choose {C D : Type} {R : ο → π → Prop} {S : C → Behaviors ε ο}
    {T : D → Behaviors ε π} (some : Nonempty D) (h : ∀ d, ∃ c, SetRefines R (S c) (T d)) :
    SetRefines R (chosen S) (chosen T) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨d⟩ := some
    obtain ⟨_, ⟨t, ht⟩, _⟩ := h d
    exact ⟨t, d, ht⟩
  · rintro t ⟨d, ht⟩
    obtain ⟨c, hc⟩ := h d
    obtain ⟨s, hs, a⟩ := hc.2 t ht
    exact ⟨s, ⟨c, hs⟩, a⟩

/-- Divergence that shows the finite list `l` of events and nothing more. -/
def Silent (d : List ε → Prop) (l : List ε) : Prop := d l ∧ ∀ l', d l' → l' <+: l

/-- The behaviors under the LLVM IR attribute `mustprogress`: silent
    divergence is undefined behavior. -/
def mustProgress (S : Behaviors ε ο) : Behaviors ε ο := fun s =>
  S s ∨ ∃ d l, s = .ub l ∧ S (.div d) ∧ Silent d l

/-- The contract keeps divergence defined. A proof stays valid for functions
    with `mustprogress`, so the choice can only lose proofs, not soundness. -/
theorem SetRefines.mustProgress {R : ο → π → Prop} {S : Behaviors ε ο} {T : Behaviors ε π}
    (h : SetRefines R S T) : SetRefines R (mustProgress S) (mustProgress T) := by
  refine ⟨h.1.imp fun _ ht => .inl ht, ?_⟩
  rintro t (ht | ⟨d, l, rfl, hd, hl, bound⟩)
  · obtain ⟨s, hs, a⟩ := h.2 t ht
    exact ⟨s, .inl hs, a⟩
  · rcases h.target_div hd with ⟨l₀, l', u, hl', p⟩ | ⟨d', hd', e⟩
    · exact ⟨.ub l₀, .inl u, p.trans (bound l' hl')⟩
    · exact ⟨.ub l, .inr ⟨d', l, rfl, hd', (e l).mpr hl, fun l' m => bound l' ((e l').mp m)⟩,
        List.prefix_refl l⟩

end Sets

/-! ## Nondeterministic machines -/

/-- A machine whose step is a relation. `progress` excludes a stuck state, so a
    model cannot lose a behavior by having no step. `log` is the list of events
    up to a state; a step can only extend it. A step that returns adds no
    event: an instance must log the last event in a state before the return. -/
structure NMachine (ε : Type) where
  State : Type
  Obs : Type
  step : State → Step State Obs → Prop
  progress : ∀ s, ∃ r, step s r
  log : State → List ε
  log_mono : ∀ {s t}, step s (.next t) → log s <+: log t

namespace NMachine

variable {ε : Type} (M : NMachine ε)

/-- `n` steps from the first state to the second. -/
inductive Steps : Nat → M.State → M.State → Prop
  | refl (s : M.State) : Steps 0 s s
  | cons {n : Nat} {s u t : M.State} : M.step s (.next u) → Steps n u t → Steps (n+1) s t

def Reaches (s t : M.State) : Prop := ∃ n, M.Steps n s t

def Returns (s : M.State) (l : List ε) (o : M.Obs) : Prop :=
  ∃ t, M.Reaches s t ∧ M.step t (.done o) ∧ M.log t = l

def Undefined (s : M.State) (l : List ε) : Prop :=
  ∃ t, M.Reaches s t ∧ M.step t .undef ∧ M.log t = l

/-- An infinite execution. -/
def Path (s : M.State) (f : Nat → M.State) : Prop :=
  f 0 = s ∧ ∀ n, M.step (f n) (.next (f (n+1)))

def Diverges (s : M.State) (d : List ε → Prop) : Prop :=
  ∃ f, M.Path s f ∧ ∀ l, d l ↔ ∃ n, l <+: M.log (f n)

/-- All behaviors from one state. -/
def behaviors (s : M.State) : Behaviors ε M.Obs
  | .ret l o => M.Returns s l o
  | .ub l => M.Undefined s l
  | .div d => M.Diverges s d

variable {M}

theorem Steps.zero_eq {s t : M.State} (h : M.Steps 0 s t) : s = t := by
  generalize e : 0 = n at h
  cases h with
  | refl => rfl
  | cons _ _ => cases e

theorem Steps.succ_cases {n : Nat} {s t : M.State} (h : M.Steps (n+1) s t) :
    ∃ u, M.step s (.next u) ∧ M.Steps n u t := by
  generalize e : n + 1 = m at h
  cases h with
  | refl => cases e
  | cons hs rest => cases e; exact ⟨_, hs, rest⟩

theorem Steps.trans {m n : Nat} {s t u : M.State} (a : M.Steps m s t) (b : M.Steps n t u) :
    M.Steps (m+n) s u := by
  induction a with
  | refl => simpa using b
  | cons h _ ih => rw [Nat.add_right_comm]; exact .cons h (ih b)

theorem Reaches.trans {s t u : M.State} (a : M.Reaches s t) (b : M.Reaches t u) :
    M.Reaches s u := by
  obtain ⟨_, a⟩ := a
  obtain ⟨_, b⟩ := b
  exact ⟨_, a.trans b⟩

theorem Steps.log {n : Nat} {s t : M.State} (a : M.Steps n s t) : M.log s <+: M.log t := by
  induction a with
  | refl => exact List.prefix_refl _
  | cons h _ ih => exact (M.log_mono h).trans ih

theorem Undefined.of_reaches {s t : M.State} {l : List ε} (a : M.Reaches s t)
    (b : M.Undefined t l) : M.Undefined s l := by
  obtain ⟨u, r, h⟩ := b
  exact ⟨u, a.trans r, h⟩

theorem Returns.of_reaches {s t : M.State} {l : List ε} {o : M.Obs} (a : M.Reaches s t)
    (b : M.Returns t l o) : M.Returns s l o := by
  obtain ⟨u, r, h⟩ := b
  exact ⟨u, a.trans r, h⟩

theorem Path.steps {s : M.State} {f : Nat → M.State} (p : M.Path s f) (n k : Nat) :
    M.Steps k (f n) (f (n+k)) := by
  induction k generalizing n with
  | zero => exact .refl _
  | succ k ih =>
    have := ih (n+1)
    rw [Nat.add_right_comm] at this
    exact .cons (p.2 n) this

end NMachine

/-- An infinite chain of a relation that an invariant keeps alive. -/
theorem exists_chain {α : Type} (r : α → α → Prop) (P : α → Prop)
    (H : ∀ a, P a → ∃ b, r a b ∧ P b) (a : α) (pa : P a) :
    ∃ f : Nat → α, f 0 = a ∧ (∀ n, r (f n) (f (n+1))) ∧ ∀ n, P (f n) := by
  let next : {a // P a} → {a // P a} := fun x =>
    ⟨Classical.choose (H x.1 x.2), (Classical.choose_spec (H x.1 x.2)).2⟩
  let g : Nat → {a // P a} := fun n => Nat.rec ⟨a, pa⟩ (fun _ x => next x) n
  exact ⟨fun n => (g n).1, rfl,
    fun n => (Classical.choose_spec (H (g n).1 (g n).2)).1, fun n => (g n).2⟩

namespace NMachine

variable {ε : Type} {M : NMachine ε}

/-- Each state has a behavior. This discharges the first part of `SetRefines`. -/
theorem nonempty (s : M.State) : ∃ b, M.behaviors s b := by
  by_cases u : ∃ l, M.Undefined s l
  · obtain ⟨l, u⟩ := u
    exact ⟨.ub l, u⟩
  by_cases r : ∃ l o, M.Returns s l o
  · obtain ⟨l, o, r⟩ := r
    exact ⟨.ret l o, r⟩
  obtain ⟨f, f0, fs, _⟩ := exists_chain (fun a b => M.step a (.next b)) (M.Reaches s)
    (by
      intro a ra
      obtain ⟨x, hx⟩ := M.progress a
      cases x with
      | next b => exact ⟨b, hx, ra.trans ⟨1, .cons hx (.refl _)⟩⟩
      | done o => exact absurd ⟨_, o, a, ra, hx, rfl⟩ r
      | undef => exact absurd ⟨_, a, ra, hx, rfl⟩ u) s ⟨0, .refl s⟩
  exact ⟨.div _, f, ⟨f0, fs⟩, fun _ => Iff.rfl⟩

/-- Each behavior shows the events up to the start state. -/
theorem shows_log {s : M.State} : ∀ b, M.behaviors s b → b.Shows (M.log s)
  | .ret _ _, ⟨_, ⟨_, r⟩, _, e⟩ => e ▸ r.log
  | .ub _, ⟨_, ⟨_, r⟩, _, e⟩ => e ▸ r.log
  | .div _, ⟨f, p, hd⟩ =>
    ⟨M.log s, (hd _).mpr ⟨0, by rw [p.1]; exact List.prefix_refl _⟩, List.prefix_refl _⟩

/-- Nonempty finite legs join to one infinite execution that visits each end. -/
theorem path_of_legs (h : Nat → M.State) (legs : ∀ k, ∃ n, M.Steps (n+1) (h k) (h (k+1))) :
    ∃ g, M.Path (h 0) g ∧ (∀ k, ∃ m, g m = h k) ∧ ∀ m, ∃ k, M.Reaches (g m) (h k) := by
  obtain ⟨n0, l0⟩ := legs 0
  obtain ⟨f, f0, fr, fp⟩ := exists_chain (α := M.State × Nat × Nat)
    (fun a b => M.step a.1 (.next b.1) ∧
      ((a.2.2 = b.2.2 + 1 ∧ b.2.1 = a.2.1) ∨ (a.2.2 = 0 ∧ b.2.1 = a.2.1 + 1)))
    (fun a => M.Steps a.2.2 a.1 (h (a.2.1+1)))
    (by
      rintro ⟨s, k, j⟩ st
      cases j with
      | zero =>
        have e : s = h (k+1) := Steps.zero_eq st
        subst e
        obtain ⟨n, l⟩ := legs (k+1)
        obtain ⟨u, hs, rest⟩ := Steps.succ_cases l
        exact ⟨⟨u, k+1, n⟩, ⟨hs, .inr ⟨rfl, rfl⟩⟩, rest⟩
      | succ j =>
        obtain ⟨u, hs, rest⟩ := Steps.succ_cases st
        exact ⟨⟨u, k, j⟩, ⟨hs, .inl ⟨rfl, rfl⟩⟩, rest⟩)
    (h 0, 0, n0+1) l0
  have finish : ∀ j m, (f m).2.2 = j → ∃ m', (f m').2 = ((f m).2.1, 0) := by
    intro j
    induction j with
    | zero => intro m e; exact ⟨m, Prod.ext rfl e⟩
    | succ j ih =>
      intro m e
      rcases (fr m).2 with ⟨a, b⟩ | ⟨a, _⟩
      · obtain ⟨m', hm⟩ := ih (m+1) (by omega)
        exact ⟨m', by rw [hm, b]⟩
      · omega
  have visit : ∀ k, ∃ m, (f m).2 = (k, 0) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨m, hm⟩ := finish _ 0 rfl
      rw [f0] at hm
      exact ⟨m, hm⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      rcases (fr m).2 with ⟨a, _⟩ | ⟨_, b⟩
      · rw [hm] at a; simp at a
      · obtain ⟨m', hm'⟩ := finish _ (m+1) rfl
        exact ⟨m', by rw [hm', b, hm]⟩
  refine ⟨fun n => (f n).1, ⟨congrArg Prod.fst f0, fun n => (fr n).1⟩, ?_, fun m => ⟨_, _, fp m⟩⟩
  intro k
  cases k with
  | zero => exact ⟨0, congrArg Prod.fst f0⟩
  | succ k =>
    obtain ⟨m, hm⟩ := visit k
    have st := fp m
    rw [hm] at st
    exact ⟨m, Steps.zero_eq st⟩

end NMachine

/-! ## The contract -/

/-- **The authoritative function-level contract.** On each admissible input the
    behaviors of the target refine the behaviors of the source. -/
def BehaviorRefines {ε I : Type} (Ms Mt : NMachine ε) (is : I → Ms.State) (it : I → Mt.State)
    (Admissible : I → Prop) (ObsRel : Ms.Obs → Mt.Obs → Prop) : Prop :=
  ∀ z, Admissible z → SetRefines ObsRel (Ms.behaviors (is z)) (Mt.behaviors (it z))

theorem BehaviorRefines.refl {ε I : Type} (M : NMachine ε) (i : I → M.State) (A : I → Prop)
    {R : M.Obs → M.Obs → Prop} (r : ∀ o, R o o) : BehaviorRefines M M i i A R :=
  fun z _ => .refl r (NMachine.nonempty (i z))

theorem BehaviorRefines.trans {ε I : Type} {Ma Mb Mc : NMachine ε} {ia : I → Ma.State}
    {ib : I → Mb.State} {ic : I → Mc.State} {A : I → Prop} {R : Ma.Obs → Mb.Obs → Prop}
    {R' : Mb.Obs → Mc.Obs → Prop} {Q : Ma.Obs → Mc.Obs → Prop}
    (c : ∀ a b c, R a b → R' b c → Q a c) (h : BehaviorRefines Ma Mb ia ib A R)
    (g : BehaviorRefines Mb Mc ib ic A R') : BehaviorRefines Ma Mc ia ic A Q :=
  fun z az => (h z az).trans c (g z az)

/-- One admissible input with a target behavior that the source does not allow. -/
theorem not_behaviorRefines {ε I : Type} {Ms Mt : NMachine ε} {is : I → Ms.State}
    {it : I → Mt.State} {A : I → Prop} {R : Ms.Obs → Mt.Obs → Prop} {z : I} (az : A z)
    {t : Outcome ε Mt.Obs} (ht : Mt.behaviors (it z) t)
    (bad : ∀ s, Ms.behaviors (is z) s → ¬ s.Allows R t) : ¬ BehaviorRefines Ms Mt is it A R :=
  fun h => not_refines_of_behavior ht bad (h z az)

/-- The result of a verifier for the proposition `P`. Only the first two results
    say something about `P`, and each carries its evidence. The other results
    are not behaviors and give neither `P` nor `¬ P`. -/
inductive Judgment (P : Prop) where
  | proved (evidence : P)
  | refuted (evidence : ¬ P)
  | unknown
  | unsupported (reason : String)
  | exhausted
  | invalid (reason : String)

def Judgment.accepts {P : Prop} : Judgment P → Bool
  | .proved _ => true
  | _ => false

def Judgment.rejects {P : Prop} : Judgment P → Bool
  | .refuted _ => true
  | _ => false

/-- Acceptance is sound. -/
theorem Judgment.sound {P : Prop} : ∀ j : Judgment P, j.accepts = true → P
  | .proved h, _ => h

/-- Refutation is sound. -/
theorem Judgment.refutes {P : Prop} : ∀ j : Judgment P, j.rejects = true → ¬ P
  | .refuted h, _ => h

/-! ## Composition -/

/-- A simulation that the target drives. `V` relates the states between two
    regions. For each step of the target, the source answers with a run that it
    chooses after it sees the step. The source may wait only while `rank`
    decreases, so an infinite target run gives an infinite source run. Source UB
    ends the obligation only if the source adds no event before it. -/
structure TargetSim {ε : Type} (Ms Mt : NMachine ε) (R : Ms.Obs → Mt.Obs → Prop) where
  V : Ms.State → Mt.State → Prop
  rank : Ms.State → Mt.State → Nat
  log : ∀ {s t}, V s t → Ms.log s = Mt.log t
  answer : ∀ {s t}, V s t → Ms.Undefined s (Mt.log t) ∨
    (¬ Mt.step t .undef ∧
     (∀ o', Mt.step t (.done o') → ∃ o, Ms.Returns s (Mt.log t) o ∧ R o o') ∧
     ∀ t', Mt.step t (.next t') →
       ∃ n s', Ms.Steps n s s' ∧ V s' t' ∧ (0 < n ∨ rank s' t' < rank s t))

namespace TargetSim

variable {ε : Type} {Ms Mt : NMachine ε} {R : Ms.Obs → Mt.Obs → Prop} (L : TargetSim Ms Mt R)
include L

/-- The source follows a finite target run, or has UB after events that the
    target has shown. -/
theorem follow {n : Nat} {t t' : Mt.State} (st : Mt.Steps n t t') :
    ∀ {s}, L.V s t → (∃ l, Ms.Undefined s l ∧ l <+: Mt.log t') ∨
      ∃ s', Ms.Reaches s s' ∧ L.V s' t' := by
  induction st with
  | refl => exact fun v => .inr ⟨_, ⟨0, .refl _⟩, v⟩
  | cons h rest ih =>
    intro s v
    rcases L.answer v with u | ⟨_, _, next⟩
    · exact .inl ⟨_, u, (Mt.log_mono h).trans rest.log⟩
    · obtain ⟨k, s1, r, v1, _⟩ := next _ h
      rcases ih v1 with ⟨l, u, p⟩ | ⟨s2, r2, v2⟩
      · exact .inl ⟨l, u.of_reaches ⟨k, r⟩, p⟩
      · exact .inr ⟨s2, NMachine.Reaches.trans ⟨k, r⟩ r2, v2⟩

/-- Along an infinite target run the source always has a next real leg. -/
theorem leg {t : Mt.State} {f : Nat → Mt.State} (p : Mt.Path t f) {s₀ : Ms.State}
    (nu : ∀ n x, Ms.Reaches s₀ x → L.V x (f n) → ¬ Ms.Undefined x (Mt.log (f n))) :
    ∀ r s n, L.rank s (f n) = r → L.V s (f n) → Ms.Reaches s₀ s →
      ∃ m s', n < m ∧ (∃ k, Ms.Steps (k+1) s s') ∧ L.V s' (f m) ∧ Ms.Reaches s₀ s' := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro s n e v reach
    rcases L.answer v with u | ⟨_, _, next⟩
    · exact absurd u (nu n s reach v)
    obtain ⟨k, s1, st, v1, lt⟩ := next _ (p.2 n)
    cases k with
    | succ k => exact ⟨n+1, s1, Nat.lt_succ_self n, ⟨k, st⟩, v1, reach.trans ⟨_, st⟩⟩
    | zero =>
      have e1 := NMachine.Steps.zero_eq st
      subst e1
      rcases lt with lt | lt
      · exact absurd lt (Nat.lt_irrefl 0)
      · obtain ⟨m, s', a, b⟩ := ih _ (e ▸ lt) s (n+1) rfl v1 reach
        exact ⟨m, s', by omega, b⟩

theorem diverges {s : Ms.State} {t : Mt.State} {d : List ε → Prop} {f : Nat → Mt.State}
    (v : L.V s t) (p : Mt.Path t f) (hd : ∀ l, d l ↔ ∃ n, l <+: Mt.log (f n))
    (nu : ∀ n x, Ms.Reaches s x → L.V x (f n) → ¬ Ms.Undefined x (Mt.log (f n))) :
    Ms.Diverges s d := by
  obtain ⟨g, g0, gr, gp⟩ := exists_chain (α := Ms.State × Nat)
    (fun a b => a.2 < b.2 ∧ ∃ k, Ms.Steps (k+1) a.1 b.1)
    (fun a => L.V a.1 (f a.2) ∧ Ms.Reaches s a.1)
    (by
      rintro ⟨x, n⟩ ⟨vx, rx⟩
      obtain ⟨m, y, lt, st, vy, ry⟩ := L.leg p nu _ x n rfl vx rx
      exact ⟨⟨y, m⟩, ⟨lt, st⟩, vy, ry⟩)
    (s, 0) ⟨by rw [p.1]; exact v, 0, .refl s⟩
  obtain ⟨q, qp, visit, onto⟩ := NMachine.path_of_legs (fun k => (g k).1) (fun k => (gr k).2)
  have start : (g 0).1 = s := by rw [g0]
  refine ⟨q, ⟨qp.1.trans start, qp.2⟩, fun l => (hd l).trans ⟨?_, ?_⟩⟩
  · rintro ⟨n, hn⟩
    have far : ∀ k, k ≤ (g k).2 := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => have := (gr k).1; omega
    obtain ⟨m, hm⟩ := visit n
    refine ⟨m, ?_⟩
    rw [hm, L.log (gp n).1]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (far n)
    rw [hj]
    exact hn.trans (p.steps n j).log
  · rintro ⟨m, hm⟩
    obtain ⟨k, _, r⟩ := onto m
    refine ⟨(g k).2, ?_⟩
    rw [← L.log (gp k).1]
    exact hm.trans r.log

/-- Soundness of region composition for nondeterministic machines. -/
theorem refines {s : Ms.State} {t : Mt.State} (v : L.V s t) :
    SetRefines R (Ms.behaviors s) (Mt.behaviors t) := by
  refine ⟨NMachine.nonempty t, ?_⟩
  intro b hb
  cases b with
  | div d =>
    obtain ⟨f, p, hd⟩ := hb
    by_cases nu : ∀ n x, Ms.Reaches s x → L.V x (f n) → ¬ Ms.Undefined x (Mt.log (f n))
    · exact ⟨.div d, L.diverges v p hd nu, fun _ => Iff.rfl⟩
    · have : ∃ n x, Ms.Reaches s x ∧ Ms.Undefined x (Mt.log (f n)) :=
        Classical.byContradiction fun no => nu fun n x r _ u => no ⟨n, x, r, u⟩
      obtain ⟨n, x, r, u⟩ := this
      exact ⟨.ub _, u.of_reaches r, _, (hd _).mpr ⟨n, List.prefix_refl _⟩, List.prefix_refl _⟩
  | ub l =>
    obtain ⟨t', ⟨_, st⟩, h, rfl⟩ := hb
    rcases L.follow st v with ⟨l, u, p⟩ | ⟨s', r, v'⟩
    · exact ⟨.ub l, u, p⟩
    · rcases L.answer v' with w | ⟨no, _⟩
      · exact ⟨.ub _, w.of_reaches r, List.prefix_refl _⟩
      · exact absurd h no
  | ret l o' =>
    obtain ⟨t', ⟨_, st⟩, h, rfl⟩ := hb
    rcases L.follow st v with ⟨l, u, p⟩ | ⟨s', r, v'⟩
    · exact ⟨.ub l, u, p⟩
    · rcases L.answer v' with w | ⟨_, ret, _⟩
      · exact ⟨.ub _, w.of_reaches r, List.prefix_refl _⟩
      · obtain ⟨o, ho, rel⟩ := ret o' h
        exact ⟨.ret _ o, ho.of_reaches r, rfl, rel⟩

theorem behaviorRefines {I : Type} {is : I → Ms.State} {it : I → Mt.State} {A : I → Prop}
    (entry : ∀ z, A z → L.V (is z) (it z)) : BehaviorRefines Ms Mt is it A R :=
  fun z az => L.refines (entry z az)

end TargetSim

/-! ## The deterministic fragment -/

/-- A deterministic machine as a machine with one step from each state. It has
    no event type: an instance with effects must use `NMachine` directly. -/
def Machine.nondet (M : Machine) : NMachine Empty where
  State := M.State
  Obs := M.Obs
  step s r := M.step s = r
  progress s := ⟨M.step s, rfl⟩
  log _ := []
  log_mono _ := List.prefix_refl _

namespace Machine

variable {M : Machine}

theorem steps_iff {n : Nat} {s t : M.State} : M.nondet.Steps n s t ↔ M.run n s = .next t := by
  induction n generalizing s with
  | zero =>
    exact ⟨fun h => congrArg Step.next (NMachine.Steps.zero_eq h),
      fun h => by cases h; exact .refl (M := M.nondet) _⟩
  | succ n ih =>
    rw [run_succ]
    constructor
    · intro h
      obtain ⟨u, hs, rest⟩ := NMachine.Steps.succ_cases h
      have hs' : M.step s = .next u := hs
      rw [hs']
      exact ih.mp rest
    · intro h
      cases e : M.step s with
      | next u => rw [e] at h; exact .cons (M := M.nondet) e (ih.mpr h)
      | done o => rw [e] at h; cases h
      | undef => rw [e] at h; cases h

/-- A property that each step keeps holds in each reached state. -/
theorem Reaches.invariant (P : M.State → Prop) (H : ∀ s t, P s → M.step s = .next t → P t)
    {s t : M.State} (h : M.Reaches s t) (hs : P s) : P t := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing s with
  | zero => cases hn; exact hs
  | succ n ih =>
    rw [run_succ] at hn
    cases e : M.step s with
    | next u => rw [e] at hn; exact ih (H s u hs e) hn
    | done o => rw [e] at hn; cases hn
    | undef => rw [e] at hn; cases hn

/-- A finished run has a last step. -/
theorem run_last {n : Nat} {s : M.State} {r : Step M.State M.Obs} (h : M.run n s = r)
    (fin : ∀ t, r ≠ .next t) : ∃ k t, M.run k s = .next t ∧ M.step t = r := by
  induction n generalizing s with
  | zero => exact absurd h.symm (fin s)
  | succ n ih =>
    rw [run_succ] at h
    cases e : M.step s with
    | next u =>
      rw [e] at h
      obtain ⟨k, t, hk, ht⟩ := ih h
      exact ⟨k+1, t, by rw [run_succ, e]; exact hk, ht⟩
    | done o => rw [e] at h; exact ⟨0, s, rfl, e.trans h⟩
    | undef => rw [e] at h; exact ⟨0, s, rfl, e.trans h⟩

theorem nondet_returns {s : M.State} {l : List Empty} {o : M.Obs} :
    M.nondet.Returns s l o ↔ l = [] ∧ M.Returns s o := by
  constructor
  · rintro ⟨t, ⟨n, st⟩, h, rfl⟩
    have h' : M.step t = .done o := h
    exact ⟨rfl, n+1, by rw [run_add, steps_iff.mp st]; exact (run_one t).trans h'⟩
  · rintro ⟨rfl, n, h⟩
    obtain ⟨k, t, hk, ht⟩ := run_last h (fun _ e => by cases e)
    exact ⟨t, ⟨k, steps_iff.mpr hk⟩, ht, rfl⟩

theorem nondet_undefined {s : M.State} {l : List Empty} :
    M.nondet.Undefined s l ↔ l = [] ∧ M.Undefined s := by
  constructor
  · rintro ⟨t, ⟨n, st⟩, h, rfl⟩
    have h' : M.step t = .undef := h
    exact ⟨rfl, n+1, by rw [run_add, steps_iff.mp st]; exact (run_one t).trans h'⟩
  · rintro ⟨rfl, n, h⟩
    obtain ⟨k, t, hk, ht⟩ := run_last h (fun _ e => by cases e)
    exact ⟨t, ⟨k, steps_iff.mpr hk⟩, ht, rfl⟩

theorem nondet_diverges {s : M.State} {d : List Empty → Prop} :
    M.nondet.Diverges s d ↔ (∀ l, d l ↔ l = []) ∧ M.Diverges s := by
  have seen : ∀ (f : Nat → M.State) (l : List Empty),
      (∃ n, l <+: M.nondet.log (f n)) ↔ l = [] := fun f l =>
    ⟨fun ⟨_, h⟩ => List.prefix_nil.mp h, fun h => ⟨0, List.prefix_nil.mpr h⟩⟩
  constructor
  · rintro ⟨f, p, hd⟩
    refine ⟨fun l => (hd l).trans (seen f l), fun n => ⟨f n, ?_⟩⟩
    have := p.steps 0 n
    rw [p.1, Nat.zero_add] at this
    exact steps_iff.mp this
  · rintro ⟨hd, h⟩
    obtain ⟨f, f0, fs, _⟩ := exists_chain (fun a b : M.State => M.step a = .next b) M.Diverges
      (by
        intro a ha
        obtain ⟨b, hb⟩ := ha 1
        rw [run_one] at hb
        refine ⟨b, hb, fun n => ?_⟩
        obtain ⟨t, ht⟩ := ha (n+1)
        rw [run_succ, hb] at ht
        exact ⟨t, ht⟩) s h
    exact ⟨f, ⟨f0, fs⟩, fun l => (hd l).trans (seen f l).symm⟩

/-- A set of states diverges if a nonempty run leads from each state back to the set. -/
theorem diverges_of_legs (P : M.State → Prop)
    (H : ∀ s, P s → ∃ k t, 0 < k ∧ M.run k s = .next t ∧ P t) :
    ∀ s, P s → M.Diverges s := by
  intro s ps n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    obtain ⟨k, t, pos, hk, pt⟩ := H s ps
    by_cases le : n ≤ k
    · cases e : M.run n s with
      | next u => exact ⟨u, rfl⟩
      | done o => have := run_done_mono e le; rw [hk] at this; cases this
      | undef => have := run_undef_mono e le; rw [hk] at this; cases this
    · obtain ⟨u, hu⟩ := ih (n - k) (by omega) t pt
      refine ⟨u, ?_⟩
      rw [show n = k + (n - k) by omega, run_add, hk]
      exact hu

/-- A state that a nonempty run reaches again diverges. This is checked
    evidence of divergence. A run that only exceeds its fuel is not. -/
theorem diverges_of_cycle {s : M.State} {k : Nat} (pos : 0 < k) (h : M.run k s = .next s) :
    M.Diverges s :=
  diverges_of_legs (· = s) (fun _ e => ⟨k, s, pos, e ▸ h, rfl⟩) s rfl

theorem Diverges.of_reaches {s t : M.State} (a : M.Reaches s t) (h : M.Diverges t) :
    M.Diverges s := by
  obtain ⟨k, hk⟩ := a
  intro n
  cases e : M.run n s with
  | next u => exact ⟨u, rfl⟩
  | done o =>
    obtain ⟨_, rest⟩ := run_rest e hk
    exact absurd ⟨_, rest⟩ (not_returns_of_diverges h)
  | undef =>
    obtain ⟨u, hu⟩ := h n
    have a := run_undef_mono e (Nat.le_add_left n k)
    rw [run_add, hk] at a
    rw [show M.run n t = .undef from a] at hu
    cases hu

end Machine

open Machine

/-- The exact meaning of the contract on two deterministic executions. If the
    source is undefined, both sides of the equivalence hold. -/
theorem refines_nondet_iff {Mo Mn : Machine} {R : Mo.Obs → Mn.Obs → Prop} {s : Mo.State}
    {t : Mn.State} : SetRefines R (Mo.nondet.behaviors s) (Mn.nondet.behaviors t) ↔
      (∀ o, Mo.Returns s o → ∃ o', Mn.Returns t o' ∧ R o o') ∧
      (Mo.Diverges s → Mn.Diverges t) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.1
    obtain ⟨a, ha, al⟩ := h.2 b hb
    constructor
    · intro o ho
      cases a with
      | ub _ => exact absurd ho (not_returns_of_undefined (nondet_undefined.mp ha).2)
      | div d => exact absurd ho (not_returns_of_diverges (nondet_diverges.mp ha).2)
      | ret l o1 =>
        cases b with
        | ret l' o' =>
          have e := Returns.unique (nondet_returns.mp ha).2 ho
          subst e
          exact ⟨o', (nondet_returns.mp hb).2, al.2⟩
        | ub _ => exact al.elim
        | div _ => exact al.elim
    · intro hd
      cases a with
      | ub _ =>
        obtain ⟨n, hn⟩ := (nondet_undefined.mp ha).2
        obtain ⟨u, hu⟩ := hd n
        rw [hn] at hu; cases hu
      | ret l o => exact absurd (nondet_returns.mp ha).2 (not_returns_of_diverges hd)
      | div d =>
        cases b with
        | div d' => exact (nondet_diverges.mp hb).2
        | ub _ => exact al.elim
        | ret _ _ => exact al.elim
  · rintro ⟨ret, dv⟩
    refine ⟨NMachine.nonempty (M := Mn.nondet) t, ?_⟩
    intro b hb
    rcases trichotomy s with ⟨o, ho⟩ | hu | hd
    · obtain ⟨o', ho', r⟩ := ret o ho
      refine ⟨.ret [] o, nondet_returns.mpr ⟨rfl, ho⟩, ?_⟩
      cases b with
      | ret l o1 =>
        obtain ⟨rfl, h1⟩ := nondet_returns.mp hb
        exact ⟨rfl, Returns.unique ho' h1 ▸ r⟩
      | ub _ => exact absurd ho' (not_returns_of_undefined (nondet_undefined.mp hb).2)
      | div d => exact absurd ho' (not_returns_of_diverges (nondet_diverges.mp hb).2)
    · exact ⟨.ub [], nondet_undefined.mpr ⟨rfl, hu⟩,
        NMachine.shows_log (M := Mn.nondet) b hb⟩
    · have hn := dv hd
      refine ⟨.div (fun l => l = []), nondet_diverges.mpr ⟨fun _ => Iff.rfl, hd⟩, ?_⟩
      cases b with
      | ret l o1 => exact absurd (nondet_returns.mp hb).2 (not_returns_of_diverges hn)
      | ub _ =>
        obtain ⟨n, hb⟩ := (nondet_undefined.mp hb).2
        obtain ⟨u, hu⟩ := hn n
        rw [hb] at hu; cases hu
      | div d => exact fun l => ((nondet_diverges.mp hb).1 l).symm

/-- Divergence through a relation on which both sides take one step. -/
theorem diverges_of_lockstep {Mo Mn : Machine} {V : Mo.State → Mn.State → Prop}
    (H : ∀ so sn, V so sn → ∀ to, Mo.step so = .next to → ∃ tn, Mn.step sn = .next tn ∧ V to tn)
    {so : Mo.State} {sn : Mn.State} (v : V so sn) (d : Mo.Diverges so) : Mn.Diverges sn := by
  suffices h : ∀ n so sn, V so sn → ∀ to, Mo.run n so = .next to → ∃ tn, Mn.run n sn = .next tn by
    intro n
    obtain ⟨to, hto⟩ := d n
    exact h n so sn v to hto
  intro n
  induction n with
  | zero => exact fun _ sn _ _ _ => ⟨sn, rfl⟩
  | succ n ih =>
    intro so sn v to h
    rw [run_succ] at h
    cases e : Mo.step so with
    | next u =>
      rw [e] at h
      obtain ⟨un, hu, vu⟩ := H so sn v u e
      rw [run_succ, hu]
      exact ih u un vu to h
    | done o => rw [e] at h; cases h
    | undef => rw [e] at h; cases h

section Bridge
variable {I : Type} {Mo Mn : Machine} {io : I → Mo.State} {inw : I → Mn.State} {A : I → Prop}
  {R : Mo.Obs → Mn.Obs → Prop}

/-- The divergence part that `FunctionRefines` does not state. -/
def KeepsDivergence (Mo Mn : Machine) (io : I → Mo.State) (inw : I → Mn.State)
    (A : I → Prop) : Prop :=
  ∀ z, A z → Mo.Diverges (io z) → Mn.Diverges (inw z)

/-- The contract on deterministic machines is `FunctionRefines` and the
    divergence part. Neither part follows from the other. -/
theorem behaviorRefines_iff :
    BehaviorRefines Mo.nondet Mn.nondet io inw A R ↔
      FunctionRefines Mo Mn io inw A R ∧ KeepsDivergence Mo Mn io inw A :=
  ⟨fun h => ⟨fun z a => (refines_nondet_iff.mp (h z a)).1,
    fun z a => (refines_nondet_iff.mp (h z a)).2⟩,
   fun h z a => refines_nondet_iff.mpr ⟨h.1 z a, h.2 z a⟩⟩

/-- A sufficient hypothesis: the source does not diverge on an admissible input. -/
theorem FunctionRefines.behavior (h : FunctionRefines Mo Mn io inw A R)
    (stops : ∀ z, A z → ¬ Mo.Diverges (io z)) : BehaviorRefines Mo.nondet Mn.nondet io inw A R :=
  behaviorRefines_iff.mpr ⟨h, fun z a d => absurd d (stops z a)⟩

/-- Total correctness is the contract and termination of the source on a
    nonempty set of inputs. It is stronger than the contract. -/
theorem functionTotal_iff :
    FunctionTotal Mo Mn io inw A R ↔
      OldTotal Mo io A ∧ BehaviorRefines Mo.nondet Mn.nondet io inw A R := by
  refine ⟨fun h => ⟨h.1, h.2.behavior fun z a d => ?_⟩, fun h => ⟨h.1, (behaviorRefines_iff.mp h.2).1⟩⟩
  obtain ⟨o, ho⟩ := h.1.2 z a
  exact not_returns_of_diverges d ho

/-- Refutation from a source return: the target has no related return. This
    covers a wrong result, target UB and target divergence. -/
theorem not_behaviorRefines_of_return {z : I} (az : A z) {o : Mo.Obs} (ho : Mo.Returns (io z) o)
    (bad : ∀ o', Mn.Returns (inw z) o' → ¬ R o o') :
    ¬ BehaviorRefines Mo.nondet Mn.nondet io inw A R := fun h => by
  obtain ⟨o', hn, r⟩ := (behaviorRefines_iff.mp h).1 z az o ho
  exact bad o' hn r

/-- Refutation from a divergent source and a target that does not diverge. -/
theorem not_behaviorRefines_of_divergence {z : I} (az : A z) (ho : Mo.Diverges (io z))
    (bad : ¬ Mn.Diverges (inw z)) : ¬ BehaviorRefines Mo.nondet Mn.nondet io inw A R :=
  fun h => bad ((behaviorRefines_iff.mp h).2 z az ho)

/-- The contract from a relation on which both sides take one step. This is
    the composition rule for block-aligned programs. -/
theorem behaviorRefines_of_lockstep {V : Mo.State → Mn.State → Prop}
    (entry : ∀ z, A z → V (io z) (inw z))
    (H : ∀ so sn, V so sn →
      match Mo.step so with
      | .undef => True
      | .done o => ∃ o', Mn.step sn = .done o' ∧ R o o'
      | .next to => ∃ tn, Mn.step sn = .next tn ∧ V to tn) :
    BehaviorRefines Mo.nondet Mn.nondet io inw A R := by
  refine behaviorRefines_iff.mpr ⟨fun z az o ho => ?_, fun z az => ?_⟩
  · refine returns_of_lockstep (R := V) (fun so sn v => ?_) _ _ (entry z az) o ho
    have h := H so sn v
    cases e : Mo.step so with
    | undef => trivial
    | done o => rw [e] at h; obtain ⟨o', x, y⟩ := h; exact ⟨o', Returns.of_step x, y⟩
    | next to => rw [e] at h; obtain ⟨tn, x, y⟩ := h; exact ⟨tn, Reaches.step x, y⟩
  · refine diverges_of_lockstep (V := V) (fun so sn v to e => ?_) (entry z az)
    have h := H so sn v
    rw [e] at h
    exact h

end Bridge

end RegionCore
