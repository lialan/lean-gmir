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

end GMIR
