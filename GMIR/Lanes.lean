import GMIR.Region

namespace GMIR

/-- Each lane has its own facts and poison. A repeated index observes the
    same stable inputs. A single map addresses both sides of every output. -/
def LaneValid (r : Rule) (n m : Nat) (indices : Fin m → Fin n) : Prop :=
  ∀ lanes : Fin n → Env, (∀ i, (lanes i).Sound) →
    (∀ j, r.guard.holds (lanes (indices j))) →
      ∀ o ∈ r.outputs, ∀ j, Refines (o.src.eval (lanes (indices j)))
                                   (o.dst.eval (lanes (indices j)))

theorem liftLanes {r : Rule} (valid : r.Valid) {n m : Nat} (indices : Fin m → Fin n) :
    LaneValid r n m indices := by
  intro lanes sound guard o member j
  exact valid _ (sound _) (guard j) o member

/-- A pointwise rule has the same semantics at every positive runtime scale.
    Scalar operands are shared in concrete executions. Allowing them to vary
    by lane strengthens the forward direction. A constant environment suffices
    to lift a counterexample in the reverse direction. -/
def Rule.ScalableValid (r : Rule) (factor : Nat) : Prop :=
  ∀ scale : Nat, 0 < scale → LaneValid r (scale * factor) (scale * factor) id

theorem scalableValid_iff {r : Rule} {factor : Nat} (pos : 0 < factor) :
    r.ScalableValid factor ↔ r.Valid := by
  constructor
  · intro h e sound guard o member
    exact h 1 (by decide) (fun _ => e) (fun _ => sound) (fun _ => guard)
      o member ⟨0, by simpa using pos⟩
  · intro h _ _
    exact liftLanes h id

end GMIR
