/-!
Equality of two programs, for the coverage check of Phase 2.

A coverage proof shows Lean both complete programs. `append_congr` joins
kernel-checked chunks. `sameNodes` is the same test as a compiled function.
Phase 1 only measures both transports. No Phase 1 certificate uses this file.
-/

namespace RegionCore

/-- One instruction: operation code, type widths and operand numbers. -/
structure Node where
  op : Nat
  types : List Nat
  args : List Nat
  deriving DecidableEq

/-- Chunks that agree one by one form equal programs. -/
theorem append_congr {α : Type} {a b c d : List α} (h : a = b) (t : c = d) : a ++ c = b ++ d := by
  rw [h, t]

/-- A tail-recursive comparison of two programs. -/
def sameNodes : List Node → List Node → Bool
  | [], [] => true
  | a :: as, b :: bs => if a = b then sameNodes as bs else false
  | _, _ => false

theorem sameNodes_sound : ∀ {a b : List Node}, sameNodes a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameNodes] at h
  | _ :: _, [], h => by simp [sameNodes] at h
  | x :: as, y :: bs, h => by
    by_cases e : x = y
    · simp only [sameNodes, e, ite_true] at h
      rw [e, sameNodes_sound h]
    · simp [sameNodes, e] at h

end RegionCore
