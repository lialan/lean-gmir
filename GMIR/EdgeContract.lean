import GMIR.MemoryFlow

/-!
Assemble the terminator check from individual edge certificates. The register
proof works for every related pair, hence also under the branch guard. Contextual
facts use Jump.Carries in addition. Memory edges use the taken guard directly.
The existing term_sound and memoryTerm_sound turn the assembled checks into
implications for the actual successor states, including parallel PHI transfer.
-/

namespace GMIR.EdgeContract

variable {Γ : Nat → Rel} {D : Rel} {c d t f : Nat} {a b x y : List Inst}

theorem direct (e : edgeOK D a x (Γ t) = true) :
    termOK Γ D (.br t a) (.br t x) = true := by
  simp [termOK, e]

theorem branch (guard : D.related 1 c d = true)
    (yes : edgeOK D a x (Γ t) = true) (no : edgeOK D b y (Γ f) = true) :
    termOK Γ D (.brcond c t a f b) (.brcond d t x f y) = true := by
  simp [termOK, guard, yes, no]

theorem exchanged (guard : (c, d) ∈ D.flips)
    (yes : edgeOK D a x (Γ t) = true) (no : edgeOK D b y (Γ f) = true) :
    termOK Γ D (.brcond c t a f b) (.brcond d f y t x) = true := by
  simp [termOK, guard, yes, no]

variable {C : MemoryContract} {Λ : Nat → MemRel} {J : MemRel}

def memoryEdge (D : Rel) (J : MemRel) (a x : List Inst) (R : Rel) (L : MemRel) : Bool :=
  crossEdgeOK D a x R && J.crosses a L

theorem memoryDirect (e : memoryEdge D J a x (Γ t) (Λ t) = true) :
    memoryTermOK C Γ Λ D J (.br t a) (.br t x) = true := by
  simpa [memoryTermOK, memoryEdge] using e

theorem memoryBranch (guard : D.related 1 c d = true)
    (yes : memoryEdge D (J.taken c true) a x (Γ t) (Λ t) = true)
    (no : memoryEdge D (J.taken c false) b y (Γ f) (Λ f) = true) :
    memoryTermOK C Γ Λ D J (.brcond c t a f b) (.brcond d t x f y) = true := by
  simp only [memoryEdge, Bool.and_eq_true] at yes no
  simp [memoryTermOK, guard, yes.1, yes.2, no.1, no.2]

end GMIR.EdgeContract
