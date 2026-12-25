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

/-- The target inverts a related i1 with a fresh constant before its branch.
    Only the complement enters the postcondition. Poison stays poison. -/
theorem invert {D' : Rel} (c r k d : Nat)
    (ok : (D.related 1 c r && r != k &&
      frameOK D [] [(1, k), (1, d)] [] [] [] D' [(c, d)]) = true) :
    InstsSim D [] [⟨1, k, .lit 1⟩, ⟨1, d, .bin .xor (.input r) (.input k)⟩] D' := by
  simp only [Bool.and_eq_true, bne_iff_ne] at ok
  intro so sn h to run
  cases run
  let s := sn.set 1 k (.val 1)
  refine ⟨s.set 1 d (Op.xor.eval (s 1 r) (s 1 k)), rfl,
    h.frame ok.2 (fun _ _ _ => rfl) ?_ (by simp) (by simp) (by simp) ?_⟩
  · intro w i m
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or] at m
    rw [Regs.set_other _ _ _ _ _ _ m.2]
    exact Regs.set_other _ _ _ _ _ _ m.1
  · intro a b m
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 m)
    rw [Regs.set_same]
    unfold s
    rw [Regs.set_same, Regs.set_other _ _ _ _ _ _ (fun e => ok.1.2 e.2)]
    exact flip_mono (h.related ok.1.1)

theorem memoryExchanged (guard : (c, d) ∈ D.flips)
    (yes : memoryEdge D (J.taken c true) a x (Γ t) (Λ t) = true)
    (no : memoryEdge D (J.taken c false) b y (Γ f) (Λ f) = true) :
    memoryTermOK C Γ Λ D J (.brcond c t a f b) (.brcond d f y t x) = true := by
  simp only [memoryEdge, Bool.and_eq_true] at yes no
  simp [memoryTermOK, guard, yes.1, yes.2, no.1, no.2]

end GMIR.EdgeContract
