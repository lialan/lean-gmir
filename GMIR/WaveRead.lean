import GMIR.Choice
import GMIR.AMDGPUIntrinsics

namespace GMIR.AMDGPU.WaveRead
open RegionCore

/-- One converged read or a tuple of reads at a common selector. A missing
    selection is observable as unavailable, never as a normal return. -/
structure Entry (width : Nat) where
  exec : BitVec width
  consumer : Fin width
  lanes : Fin width → Regs

variable {width : Nat}

def index (s : Entry width) (reg : Nat) (i : Fin width) : Option (BitVec 32) :=
  match s.lanes i 32 reg with
  | .val x => some x
  | .poison => none

def source (s : Entry width) (selector : Option Nat) : Option (Fin width) := do
  guard (s.exec.getLsbD s.consumer.val)
  let n ← match selector with
    | none => (List.range width).find? s.exec.getLsbD
    | some reg => do
      let x ← index s reg s.consumer
      guard ((List.finRange width).all fun i =>
        !s.exec.getLsbD i.val || index s reg i == some x)
      pure x.toNat
  if h : n < width then
    guard (s.exec.getLsbD n)
    pure ⟨n, h⟩
  else none

/-- The continuation sees only the broadcast tuple and constants. Evaluate
    its complete data dependence, including choices, at the selected source.
    Keep the source index so a change of participating lane is observable. -/
def observe (s : Entry width) (selector : Option Nat) (m : NMachine Empty)
    (init : Regs → m.State) : Option (Fin width × Behaviors Empty m.Obs) :=
  (source s selector).map fun i => (i, m.behaviors (init (s.lanes i)))

def Refines (width : Nat) (selector : Option Nat) (a b : NMachine Empty)
    (ia : Regs → a.State) (ib : Regs → b.State) (R : a.Obs → b.Obs → Prop) : Prop :=
  ∀ s : Entry width, match observe s selector a ia, observe s selector b ib with
    | some (i, x), some (j, y) => i = j ∧ SetRefines R x y
    | none, none => True
    | _, _ => False

theorem lift (width : Nat) (selector : Option Nat) {a b : NMachine Empty}
    {ia : Regs → a.State} {ib : Regs → b.State} {R : a.Obs → b.Obs → Prop}
    (h : BehaviorRefines a b ia ib (fun _ => True) R) :
    Refines width selector a b ia ib R := by
  intro s
  unfold observe
  cases source s selector with
  | none => trivial
  | some i => exact ⟨rfl, h (s.lanes i) trivial⟩

/-- A counterexample replicated over a full wave is valid only if its
    selector actually names an available lane in that wave. -/
def splat (width : Nat) (h : 0 < width) (z : Regs) : Entry width :=
  ⟨-1, ⟨0, h⟩, fun _ => z⟩

theorem onSplat {selector : Option Nat} {a b : NMachine Empty}
    {ia : Regs → a.State} {ib : Regs → b.State} {R : a.Obs → b.Obs → Prop}
    (h : Refines width selector a b ia ib R) (hw : 0 < width) (z : Regs)
    (ok : (source (splat width hw z) selector).isSome) :
    SetRefines R (a.behaviors (ia z)) (b.behaviors (ib z)) := by
  specialize h (splat width hw z)
  unfold observe at h
  cases hs : source (splat width hw z) selector <;> rw [hs] at ok h
  · contradiction
  exact h.2

end GMIR.AMDGPU.WaveRead
