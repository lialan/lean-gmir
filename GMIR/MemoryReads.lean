import GMIR.MemorySim

namespace GMIR
open RegionCore

/-- Check a common prefix of plain loads and deterministic address calculations.
    Both programs must execute the entire prefix, including unused range checks. -/
def sameReadsOK : List MemoryInst → Bool
  | [] => true
  | .pure (.det i) :: xs =>
    sameOK {} i {} &&
    (({} : MemRel).freeAll [.det i] && (MemRel.afterAll [.det i] {}).implies {}) &&
    sameReadsOK xs
  | .access e :: xs =>
    (e.kind == .load && twin {} e e && ({} : MemRel).clean e &&
     ({} : MemRel).free (e.w, e.reg) &&
     frameOK {} [(e.w, e.reg)] [(e.w, e.reg)] [(e.w, e.reg, e.reg)] [] [] {} &&
     (({} : MemRel).loaded e).implies {}) && sameReadsOK xs
  | _ => false

theorem MemorySim.sameReads {xs : List MemoryInst} (ok : sameReadsOK xs = true) :
    MemorySim {} {} xs xs {} {} := by
  induction xs with
  | nil => exact .nil _ _
  | cons x xs ih =>
    cases x with
    | access e =>
      obtain ⟨h, t⟩ := Bool.and_eq_true_iff.mp ok
      exact (MemorySim.load (eo := e) (en := e) (D' := {}) (J' := {}) (by simpa only [Bool.and_self] using h)).append (ih t)
    | pure i =>
      cases i with
      | det i =>
        simp only [sameReadsOK, Bool.and_eq_true] at ok
        have step : InstsSim {} [i] [i] {} := .step ok.1.1
        exact (MemorySim.pure (J := {}) (J' := {}) (.det step) (Bool.and_eq_true_iff.mpr ok.1.2)).append (ih ok.2)
      | _ => contradiction

/-- Run the source computation to record its bit facts before matching
    a shorter target read. The frame must hide every written location. -/
theorem InstsSim.oldBody {D : Rel} {A : List Inst} (ok : frameOK D (A.map Inst.def) [] [] [] [] D = true) :
    InstsSim D A [] D := by
  intro so sn hd t e
  rw [execInsts_pure e]
  exact ⟨sn, rfl, hd.frame ok (pureExec_keep A so) (fun _ _ _ => rfl) (by simp) (by simp) (by simp)⟩

/-- A single volatile read in global address space 1 followed by a pure
    continuation. The address is an incoming 64-bit register. A vector
    requests one transaction and receives one value per lane. -/
structure VolatileRead where
  addr : Nat
  align : Nat
  width : Nat
  lanes : Nat
  dst : Nat

/-- The externally visible request. Poison, misalignment and address wrap
    have no defined continuation. -/
def VolatileRead.request (r : VolatileRead) (z : Regs) : Option (Nat × Nat × Nat × Nat) :=
  match z 64 r.addr with
  | .poison => none
  | .val a =>
    if a.toNat % r.align = 0 ∧ a.toNat + r.width / 8 * r.lanes ≤ 2^64 then
      some (a.toNat, r.align, r.width, r.lanes)
    else none

def VolatileRead.resume (r : VolatileRead) (z : Regs) (reply : Nat → Value r.width) : Regs :=
  (List.range r.lanes).foldl (fun s k => s.set r.width (r.dst + k) (reply k)) z

/-- Both programs must issue the same request. The environment can fault
    or stop at that point on either side. For every successful response,
    compare the continuations with that very response, including poison.
    There are no further memory accesses. -/
def VolatileRead.RefinesWith (a b : VolatileRead) (continuation : (Regs → Prop) → Prop) : Prop :=
  a.dst = b.dst ∧ ∀ z, a.request z = b.request z ∧
    ∀ reply : Nat → Value a.width, (a.request z).isSome = true →
      continuation (fun s => s = a.resume z reply)

def VolatileRead.Refines (a b : VolatileRead) (p q : Program) : Prop :=
  a.RefinesWith b (p.RefinesOn q)

theorem VolatileRead.sameChoices {r : VolatileRead} {p q : ChoiceProgram} (h : p.Refines q) :
    r.RefinesWith r (p.RefinesOn q) :=
  ⟨rfl, fun _ => ⟨rfl, fun _ _ _ _ => h _ trivial⟩⟩

theorem VolatileRead.same {r : VolatileRead} {p q : Program} (h : p.Refines q) :
    r.Refines r p q :=
  ⟨rfl, fun _ => ⟨rfl, fun _ _ _ _ => h _ trivial⟩⟩

end GMIR
