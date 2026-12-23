import GMIR.MemoryEffect

/-!
The two interfaces between memory effects and a claim about a function (Phase 2.8, 28G05).

* `MemorySemantics`: the results that one execution model permits for an effect in a state. `sequential` is the only
  instance. It is `MemoryEffect.run` for the supported effects.
* `ObservationPolicy`: the bytes that a caller can see after a normal return. The contract of a pair selects it, and
  neither program does.

The dependencies go in one direction: `MemoryEffect` names registers only, the semantics reads an effect and a state,
and the policy reads final states. So another execution model can use the same effects and states with an instance of its
own. An internal access is in no event log here: the policy compares final bytes, not lists of accesses.
-/

namespace GMIR

/-- One execution model. `allows e x none` is undefined behavior. An effect that `covers` excludes has no result, so it is
    neither undefined nor without effect. -/
structure MemorySemantics (σ : Type) where
  covers : MemoryEffect → Prop
  allows : MemoryEffect → σ → Option σ → Prop
  /-- A covered effect always has a result: no claim is true because an execution is missing. -/
  progress : ∀ e x, covers e → ∃ r, allows e x r
  closed : ∀ e x r, allows e x r → covers e

/-- **Sequential memory of one execution context**, under the assumption that no other agent changes or sees it. -/
def sequential : MemorySemantics World where
  covers e := e.supported = true
  allows e x r := e.supported = true ∧ r = e.run x
  progress _ _ h := ⟨_, h, rfl⟩
  closed _ _ _ h := h.1

/-- An unsupported effect has no result. In particular it is not an instruction that does nothing. -/
theorem sequential_refuses {e : MemoryEffect} (h : e.supported = false) (x : World) (r : Option World) :
    ¬ sequential.allows e x r := by
  rintro ⟨s, _⟩
  rw [h] at s
  cases s

/-- A volatile or atomic access is unsupported. -/
theorem MemoryEffect.supported_plain {e : MemoryEffect} (h : e.supported = true) : e.order = .plain := by
  simp only [supported, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

/-- Only a load and a store are supported. A bulk operation is not. -/
theorem MemoryEffect.supported_kind {e : MemoryEffect} (h : e.supported = true) : e.kind = .load ∨ e.kind = .store := by
  simp only [supported, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1

/-- The visible bytes: a store of `MemoryState` and an address. -/
structure ObservationPolicy where
  sees : Nat → Nat → Bool

/-- The policy `returns-and-final-memory` without a frame object: each byte is visible. -/
def ObservationPolicy.all : ObservationPolicy := ⟨fun _ _ => true⟩

/-- The final memory of the new side is one that the final memory of the old side permits. -/
def ObservationPolicy.Permits (P : ObservationPolicy) (old new : MemoryState) : Prop :=
  ∀ st a, P.sees st a = true → GMIR.Refines (old.bytes st a) (new.bytes st a)

theorem ObservationPolicy.Permits.refl (P : ObservationPolicy) (m : MemoryState) : P.Permits m m :=
  fun _ _ _ => .refl _

theorem ObservationPolicy.Permits.trans {P : ObservationPolicy} {a b c : MemoryState} (h : P.Permits a b)
    (g : P.Permits b c) : P.Permits a c :=
  fun st i s => Refines.trans (h st i s) (g st i s)

/-- A store to invisible bytes changes nothing that the policy compares. The premise is about each written byte. -/
theorem ObservationPolicy.permits_hidden {w : Nat} (P : ObservationPolicy) (m : MemoryState) {st at' n : Nat}
    (big : Bool) (x : Value w) (h : ∀ i, i < n → P.sees st (at' + i) = false) :
    P.Permits (m.store st at' n big x) m := by
  intro st' a s
  by_cases c : st' = st ∧ at' ≤ a ∧ a < at' + n
  · obtain ⟨rfl, lo, hi⟩ := c
    have := h (a - at') (by omega)
    rw [show at' + (a - at') = a by omega, s] at this
    cases this
  · rw [m.store_other big x c]
    exact .refl _

/-- Two different defined values in one visible byte are a difference, also if no register shows it. -/
theorem ObservationPolicy.not_permits {P : ObservationPolicy} {old new : MemoryState} {st a : Nat} {x y : BitVec 8}
    (s : P.sees st a = true) (ho : old.bytes st a = .val x) (hn : new.bytes st a = .val y) (ne : x ≠ y) :
    ¬ P.Permits old new := by
  intro h
  have := h st a s
  rw [ho, hn] at this
  rcases refines_iff.1 this with e | e
  · cases e
  · cases e; exact ne rfl

end GMIR
