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

end GMIR
