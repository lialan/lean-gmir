import GMIR.MemoryRefute
import GMIR.MemorySites
import GMIR.MemoryFlow

/-!
Refutation with a choice that nobody reads (Phase 2.8, 28D11).

A refutation enumerates each execution of the old side. An unused `G_IMPLICIT_DEF` of a vector with 128 bits has `2 ^ 128`
results, so this is impossible, although none of the results matters. LLVM leaves such an instruction before a combine, for
example as the second operand of a shuffle that is already an extraction.

`MemoryProgram.without K` is the program without the sites that write a register of `K`. If no other instruction reads such a
register (`unread`), the smaller program is refined by the complete one. So each result that the smaller program does not allow
is a result that the complete one does not allow.

A choice can also have a reader that ignores it: the high bits of a load of 16 bits before a sign extension from bit 7. Then
another program stands between the two: `mid` has a zero extension in place of the choice, and `old` refines it. A proof with
the rules of the other files shows this. A result that `mid` does not allow is one that `old` does not allow
(`MemoryProgram.not_refines_through`).
-/

namespace GMIR
open RegionCore

/-- `K` is a set of register ids as in `Rel.kill`. -/
def MemoryInst.leaves (K : Nat) : MemoryInst → Bool
  | .pure i => i.chooses && K.testBit i.def.2
  | .access _ => false

def MemoryBlock.without (K : Nat) (b : MemoryBlock) : MemoryBlock := ⟨b.insts.filter fun i => !i.leaves K, b.term⟩

def MemoryProgram.without (K : Nat) (p : MemoryProgram) : MemoryProgram where
  blocks := p.blocks.map (MemoryBlock.without K)
  closed := by
    have e : (p.blocks.map (MemoryBlock.without K)).map MemoryBlock.term = p.blocks.map MemoryBlock.term := by
      rw [List.map_map]; rfl
    rw [e]
    exact p.closed
  supported := by
    have h := p.supported
    simp only [List.all_eq_true, List.mem_map] at h ⊢
    rintro _ ⟨b, m, rfl⟩ i hi
    exact h b m i (List.mem_filter.1 hi).1

/-- Both programs execute the instruction, and it reads no register of `K`. -/
def MemoryInst.shared (K : Nat) : MemoryInst → Bool
  | .pure (.det i) => sameOK ⟨K, [], [], [], []⟩ i ⟨K, [], [], [], []⟩
  | .pure i => siteOK ⟨K, [], [], [], []⟩ i i ⟨K, [], [], [], []⟩
  | .access e => twin ⟨K, [], [], [], []⟩ e e && match e.kind with
    | .load => frameOK ⟨K, [], [], [], []⟩ [(e.w, e.reg)] [(e.w, e.reg)] [(e.w, e.reg, e.reg)] [] [] ⟨K, [], [], [], []⟩
    | .store => e.supported && Rel.related ⟨K, [], [], [], []⟩ e.w e.reg e.reg
    | _ => false

/-- No instruction and no terminator reads a register of `K`, except an instruction that `without` removes. -/
def MemoryProgram.unread (C : MemoryContract) (K : Nat) (p : MemoryProgram) : Bool :=
  Rel.entryOK ⟨K, [], [], [], []⟩ && p.blocks.all fun b => b.insts.all (fun i => i.leaves K || i.shared K) &&
    memoryTermOK C (fun _ => ⟨K, [], [], [], []⟩) (fun _ => {}) ⟨K, [], [], [], []⟩ {} b.term b.term

theorem MemRel.implies_empty {J : MemRel} (d : J.dirty = []) (l : J.lost = []) : J.implies {} = true := by
  simp [MemRel.implies, retained_eq, d, l]

theorem MemRel.after_empty (i : ChoiceInst) : (MemRel.after {} i).implies {} = true := by
  refine MemRel.implies_empty (MemRel.after_dirty {} i) ?_
  unfold MemRel.after
  cases i <;> rfl

theorem MemoryInst.shared_sound {K : Nat} {i : MemoryInst} (ok : i.shared K = true) :
    MemorySim ⟨K, [], [], [], []⟩ {} [i] [i] ⟨K, [], [], [], []⟩ {} := by
  have free : ∀ j : ChoiceInst, (MemRel.freeAll {} [j] && (MemRel.afterAll [j] {}).implies {}) = true := fun j => by
    rw [Bool.and_eq_true]
    exact ⟨rfl, MemRel.after_empty j⟩
  cases i with
  | pure i =>
    cases i with
    | det i => exact .pure (A := [.det i]) (B := [.det i]) (ChoicesSim.det (A := [i]) (B := [i]) (.step ok)) (free _)
    | pick w d => exact .pure (A := [.pick w d]) (B := [.pick w d]) (.same ok) (free _)
    | freeze w d a => exact .pure (A := [.freeze w d a]) (B := [.freeze w d a]) (.same ok) (free _)
    | anyext v w d a => exact .pure (A := [.anyext v w d a]) (B := [.anyext v w d a]) (.same ok) (free _)
    | use w d a g => exact .pure (A := [.use w d a g]) (B := [.use w d a g]) (.same ok) (free _)
    | call k v w c run d a => exact .pure (A := [.call k v w c run d a]) (B := [.call k v w c run d a]) (.same ok) (free _)
    | call₂ k v w c run d a b => exact .pure (A := [.call₂ k v w c run d a b]) (B := [.call₂ k v w c run d a b]) (.same ok) (free _)
    | call₃ k v w c run d a b e =>
      exact .pure (A := [.call₃ k v w c run d a b e]) (B := [.call₃ k v w c run d a b e]) (.same ok) (free _)
  | access e =>
    simp only [MemoryInst.shared, Bool.and_eq_true] at ok
    obtain ⟨t, ok⟩ := ok
    split at ok
    · rename_i k
      refine .load ?_
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨⟨k, k⟩, t⟩, rfl⟩, rfl⟩, ok⟩, MemRel.implies_empty rfl rfl⟩
    · rename_i k
      simp only [Bool.and_eq_true] at ok
      refine .store ?_
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨k, k⟩, ok.1⟩, t⟩, ok.2⟩, MemRel.implies_empty rfl rfl⟩
    · cases ok

theorem MemoryInst.leaves_sound {K : Nat} {i : MemoryInst} (h : i.leaves K = true) :
    MemorySim ⟨K, [], [], [], []⟩ {} [] [i] ⟨K, [], [], [], []⟩ {} := by
  cases i with
  | access e => cases h
  | pure i =>
    simp only [MemoryInst.leaves, Bool.and_eq_true] at h
    refine .pure (A := []) (B := [i]) (.newSite ?_)
      (by rw [Bool.and_eq_true]; exact ⟨rfl, MemRel.implies_empty rfl rfl⟩)
    simp [frameOK, Rel.keeps_eq, h.1, h.2]

theorem MemoryInst.without_sound {K : Nat} : ∀ {A : List MemoryInst}, (A.all fun i => i.leaves K || i.shared K) = true →
    MemorySim ⟨K, [], [], [], []⟩ {} (A.filter fun i => !i.leaves K) A ⟨K, [], [], [], []⟩ {}
  | [], _ => .nil _ _
  | i :: A, ok => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at ok
    have rest := MemoryInst.without_sound (A := A) ok.2
    cases l : i.leaves K with
    | true =>
      rw [List.filter_cons_of_neg (by simp [l])]
      exact (MemoryInst.leaves_sound l).append rest
    | false =>
      rw [List.filter_cons_of_pos (by simp [l])]
      exact (MemoryInst.shared_sound (ok.1.resolve_left (by simp [l]))).append rest

/-- The complete program refines the program without the unread sites. -/
theorem MemoryProgram.without_refines {C : MemoryContract} {K : Nat} {p : MemoryProgram} (ok : p.unread C K = true) :
    (p.without K).Refines C p := by
  simp only [MemoryProgram.unread, Bool.and_eq_true] at ok
  obtain ⟨entry, blocks⟩ := ok
  refine MemoryProgram.refines_of_blocks (fun _ => ⟨K, [], [], [], []⟩) (fun _ => {}) (by rw [Bool.and_eq_true]; exact ⟨entry, rfl⟩) ?_
  have all : ∀ (bs : List MemoryBlock) (k : Nat), (bs.all fun b => b.insts.all (fun i => i.leaves K || i.shared K) &&
      memoryTermOK C (fun _ => ⟨K, [], [], [], []⟩) (fun _ => {}) ⟨K, [], [], [], []⟩ {} b.term b.term) = true →
      MemoryBlocksSim C (fun _ => ⟨K, [], [], [], []⟩) (fun _ => {}) k (bs.map (MemoryBlock.without K)) bs := by
    intro bs
    induction bs with
    | nil => exact fun k _ => .nil k
    | cons b bs ih =>
      intro k h
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact .cons (.mk (MemoryInst.without_sound h.1.1) h.1.2) (ih _ h.2)
  exact all p.blocks 0 blocks

/-- **Refutation without the unread sites.** The kernel enumerates only the smaller program. -/
theorem MemoryProgram.not_refines_without {C : MemoryContract} {old new : MemoryProgram} {w : MemoryWitness} (K : Nat)
    (ok : (old.unread C K && MemoryProgram.refutes C (old.without K) new w) = true) : ¬ old.Refines C new := by
  rw [Bool.and_eq_true] at ok
  exact fun r => MemoryProgram.not_refines_of_refutes ok.2 ((MemoryProgram.without_refines ok.1).trans r)

/-- **Refutation through a program with fewer choices.** -/
theorem MemoryProgram.not_refines_through {C : MemoryContract} {mid old new : MemoryProgram} (allows : mid.Refines C old)
    (differs : ¬ mid.Refines C new) : ¬ old.Refines C new := fun r => differs (allows.trans r)

end GMIR
