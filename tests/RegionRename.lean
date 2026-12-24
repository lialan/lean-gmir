import GMIR.Rename
import GMIR.Refute

/-!
The numbers of virtual registers carry no meaning (`GMIR/Rename.lean`).

`old` and `new` are one function. Only `new` has a dead constant, so its return
register has another number. Before the observation hid that number, the kernel
accepted a proof for `aligned` (the numbers of a composed proof) and a
refutation for `new` (the numbers of the claim).
-/

namespace RegionRename
open GMIR RegionCore

def loc : Nat := firstLocation + 7

def old : Program := ⟨[⟨[⟨32, 0, .input loc⟩, ⟨32, 1, .bin .and (.input 0) (.lit 15)⟩],
  .ret "ret" [(32, 1)]⟩], by decide +kernel⟩

/-- The target with the numbers of the proof: each shared instruction has the number of its partner. -/
def aligned : Program := ⟨[⟨[⟨32, 0, .input loc⟩, ⟨32, 3, .lit 77⟩,
  ⟨32, 1, .bin .and (.input 0) (.lit 15)⟩], .ret "ret" [(32, 1)]⟩], by decide +kernel⟩

/-- The target with the numbers of the claim: its instruction positions. -/
def new : Program := ⟨[⟨[⟨32, 0, .input loc⟩, ⟨32, 1, .lit 77⟩,
  ⟨32, 2, .bin .and (.input 0) (.lit 15)⟩], .ret "ret" [(32, 2)]⟩], by decide +kernel⟩

def D : Rel := { kill := 8 }

theorem proof_aligned : old.Refines aligned :=
  Program.refines_of_blocks (fun _ => D) (by decide +kernel)
    (.cons (.mk (D' := D)
      (InstsSim.append (D₁ := D) (A := [⟨32, 0, .input loc⟩]) (B := [⟨32, 0, .input loc⟩])
        (.same (by decide +kernel))
        (InstsSim.append (D₁ := D) (A := []) (B := [⟨32, 3, .lit 77⟩]) (.newOnly (by decide +kernel))
          (.same (by decide +kernel)))) (by decide +kernel)) (.nil _))

/-- The table sends 0, 1, 2, 3 to 0, 2, 3, 1: three intervals. -/
def table : Shifts := .node 1 (.leaf 0 0) (.node 3 (.leaf 1 2) (.leaf 3 1))

theorem table_ok : renamingOK 4 table = true := by decide +kernel
theorem table_at : [0, 1, 2, 3, 4].map (tableMap 4 table) = [0, 2, 3, 1, 4] := by decide +kernel
/-- The registers 0 and 1 have width 32, and block 0 writes them. Nothing writes 2 and 3. -/
def written : Layout := ⟨4, 4, .node 2 (.leaf (33, 0)) (.leaf (0, 0)), .leaf ⟨0, 0, 0, 2, 0⟩⟩
theorem reads_ok : old.readsOK written = true := by decide +kernel

theorem same_program : aligned.rename (tableMap 4 table) = new := rfl

/-- The proof is about the program of the claim. -/
theorem proof_new : old.Refines new := same_program ▸ proof_aligned.rename table_ok reads_ok rfl

/-- The refutation check is false on the same two programs, for each entry value of a small sample. -/
theorem no_refutation : ([0, 1, 15, 16, 77, 4294967295].all fun n =>
    !old.refutes new (entryRegs [(32, loc, n)]) (.stop 1) (.stop 1)) = true := by decide +kernel

/-- Together: no evidence refutes the pair at all. -/
theorem exclusive (z : Regs) (eo en : Ending) : old.refutes new z eo en = false := by
  cases h : old.refutes new z eo en
  · rfl
  · exact absurd proof_new (Program.not_refines_of_refutes h)

/-! A physical location is visible, so a return from another location is refuted. -/

def left : Program := ⟨[⟨[], .ret "ret" [(32, loc)]⟩], by decide +kernel⟩
def right : Program := ⟨[⟨[], .ret "ret" [(32, loc + 1)]⟩], by decide +kernel⟩
def virt : Program := ⟨[⟨[⟨32, 0, .input loc⟩], .ret "ret" [(32, 0)]⟩], by decide +kernel⟩

theorem places_differ : ¬ left.Refines right ∧ ¬ left.Refines virt :=
  ⟨Program.not_refines_of_refutes (z := entryRegs [(32, loc, 5), (32, loc + 1, 5)]) (eo := .stop 1)
    (en := .stop 1) (by decide +kernel),
   Program.not_refines_of_refutes (z := entryRegs [(32, loc, 5)]) (eo := .stop 1) (en := .stop 1)
    (by decide +kernel)⟩

/-! ## Rejected tables and programs -/

/-- Two registers get one number. -/
theorem not_injective : renamingOK 4 (.node 1 (.leaf 0 0) (.node 3 (.leaf 1 2) (.leaf 3 2))) = false := by
  decide +kernel
/-- Two intervals overlap in one number. -/
theorem overlap : renamingOK 4 (.node 2 (.leaf 0 0) (.leaf 2 1)) = false := by decide +kernel
/-- A number goes past the end, to a number that keeps its place. -/
theorem past_the_end : renamingOK 4 (.leaf 0 1) = false := by decide +kernel
/-- The interval of a leaf does not start where the tree reads it. -/
theorem wrong_start : renamingOK 4 (.node 2 (.leaf 0 0) (.leaf 3 2)) = false ∧
    renamingOK 4 (.node 5 (.leaf 0 0) (.leaf 5 5)) = false := by decide +kernel
/-- The table would reach the numbers of the physical locations. -/
theorem too_wide : renamingOK firstLocation (.leaf 0 0) = true ∧
    renamingOK (firstLocation + 1) (.leaf 0 0) = false := by decide +kernel

/-- The number that the pipeline gives to `$vgpr0` is a location that an observer sees. -/
theorem pipeline_location : place 1048576 = some 1048576 ∧ place 1048575 = none := by decide +kernel

/-- The source reads register 1, and nothing wrote it. -/
def unwritten : Program := ⟨[⟨[], .ret "ret" [(32, 1)]⟩], by decide⟩
theorem unwritten_read : unwritten.readsOK ⟨4, 4, .leaf (33, 0), .leaf ⟨0, 0, 0, 2, 0⟩⟩ = false ∧
    unwritten.readsOK ⟨4, 0, .leaf (33, 0), .leaf ⟨0, 0, 0, 0, 0⟩⟩ = false := by decide +kernel

/-- A layout cannot say that a register is written at the entry of the function: not by a PHI, not by an
    earlier block and not in the bit set. -/
theorem nothing_before_the_entry : unwritten.readsOK ⟨4, 4, .leaf (33, 0), .leaf ⟨0, 0, 2, 2, 0⟩⟩ = false ∧
    unwritten.readsOK ⟨4, 4, .leaf (33, 0), .leaf ⟨1, 0, 0, 2, 0⟩⟩ = false ∧
    unwritten.readsOK ⟨4, 0, .leaf (33, 0), .leaf ⟨0, 0, 0, 0, 2⟩⟩ = false := by decide +kernel

/-- Why that check is there: the claim holds, and it does not hold after a renaming. -/
theorem check_needed : unwritten.Refines unwritten ∧
    ¬ unwritten.Refines (unwritten.rename (tableMap 4 table)) :=
  ⟨.refl _, Program.not_refines_of_refutes (z := entryRegs [(32, 1, 5), (32, 2, 6)]) (eo := .stop 1)
    (en := .stop 1) (by decide +kernel)⟩

/-- A register that only one of two paths writes is not written at the join. -/
def oneSided : Program := ⟨[⟨[⟨1, 0, .input loc⟩], .brcond 0 1 [] 2 []⟩, ⟨[⟨32, 1, .lit 3⟩], .br 2 []⟩,
  ⟨[], .ret "ret" [(32, 1)]⟩], by decide +kernel⟩
def oneSidedWidths : Index (Nat × Nat) := .node 1 (.leaf (2, 0)) (.leaf (33, 1))
def oneSidedBlocks (last : Home) : Index Home := .node 1 (.leaf ⟨0, 0, 0, 1, 0⟩) (.node 2 (.leaf ⟨1, 1, 1, 2, 0⟩) (.leaf last))
/-- The join says that block 1 ran, or it does not. Then the bit set does the same for each register. -/
theorem one_sided_read : oneSided.readsOK ⟨4, 4, oneSidedWidths, oneSidedBlocks ⟨3, 0, 0, 0, 0⟩⟩ = false ∧
    oneSided.readsOK ⟨4, 4, oneSidedWidths, oneSidedBlocks ⟨1, 0, 0, 0, 0⟩⟩ = false ∧
    oneSided.readsOK ⟨4, 0, oneSidedWidths, .node 1 (.leaf ⟨0, 0, 0, 0, 0⟩) (.node 2 (.leaf ⟨0, 0, 0, 0, 1⟩)
      (.leaf ⟨0, 0, 0, 0, 3⟩))⟩ = false := by decide +kernel
/-- With the read in block 1 itself, and with a PHI on each edge, all reads are written. The last block
    reads a register of block 0, so its layout must say that block 0 ran. -/
def bothSides : Program := ⟨[⟨[⟨1, 0, .input loc⟩], .brcond 0 1 [] 2 [⟨32, 2, .lit 4⟩]⟩,
  ⟨[⟨32, 1, .lit 3⟩], .br 2 [⟨32, 2, .input 1⟩]⟩, ⟨[⟨32, 3, .input 2⟩], .ret "ret" [(32, 3), (1, 0)]⟩], by decide +kernel⟩
theorem both_sides : bothSides.readsOK ⟨4, 4, oneSidedWidths, oneSidedBlocks ⟨0, 2, 3, 4, 0⟩⟩ = false ∧
    bothSides.readsOK ⟨4, 4, .node 1 (.leaf (2, 0)) (.node 2 (.leaf (33, 1)) (.leaf (33, 2))),
      oneSidedBlocks ⟨1, 2, 3, 4, 0⟩⟩ = true := by decide +kernel
/-- A PHI that one edge does not write is not written in its block. -/
def missingPhi : Program := ⟨[⟨[⟨1, 0, .input loc⟩], .brcond 0 1 [] 2 []⟩,
  ⟨[⟨32, 1, .lit 3⟩], .br 2 [⟨32, 2, .input 1⟩]⟩, ⟨[], .ret "ret" [(32, 2)]⟩], by decide +kernel⟩
theorem missing_phi : missingPhi.readsOK ⟨4, 4, .node 1 (.leaf (2, 0)) (.node 2 (.leaf (33, 1)) (.leaf (33, 2))),
    oneSidedBlocks ⟨1, 2, 3, 3, 0⟩⟩ = false := by decide +kernel

/-- A write of width 1 does not define the register of width 32 with the same number. -/
def otherWidth : Program := ⟨[⟨[⟨1, 1, .input loc⟩], .ret "ret" [(32, 1)]⟩], by decide +kernel⟩
theorem other_width : otherWidth.readsOK ⟨4, 4, .node 1 (.leaf (0, 0)) (.leaf (2, 0)), .leaf ⟨0, 1, 1, 2, 0⟩⟩ = false ∧
    otherWidth.readsOK ⟨4, 4, .node 1 (.leaf (0, 0)) (.leaf (33, 0)), .leaf ⟨0, 1, 1, 2, 0⟩⟩ = false := by decide +kernel

/-- A gap: a register between two written ones that has a width is not skipped, and one without a width is. -/
def gap : Program := ⟨[⟨[⟨32, 0, .input loc⟩, ⟨32, 2, .input 0⟩], .ret "ret" [(32, 2)]⟩], by decide +kernel⟩
theorem gaps : gap.readsOK ⟨4, 4, .leaf (33, 0), .leaf ⟨0, 0, 0, 3, 0⟩⟩ = false ∧
    gap.readsOK ⟨4, 4, .node 1 (.leaf (33, 0)) (.node 2 (.leaf (0, 0)) (.leaf (33, 0))),
      .leaf ⟨0, 0, 0, 3, 0⟩⟩ = true := by decide +kernel

/-- The check in two parts gives the same fact. A part with a wrong end is not accepted. -/
def second : List Inst := [⟨32, 1, .bin .and (.input 0) (.lit 15)⟩]
theorem in_parts : readsInsts written 0 0 (fun _ _ => true) ([⟨32, 0, .input loc⟩] ++ (second ++ [])) 0 0 = true :=
  readsInsts_cut (n' := 1) (M' := 0) (.cons .nil) (by decide +kernel) (by decide +kernel)
theorem wrong_end : readsInsts written 0 0 (ends 2 0) ([⟨32, 0, .input loc⟩] ++ []) 0 0 = false := by decide +kernel

end RegionRename

#print axioms GMIR.Program.Refines.rename
#print axioms GMIR.Program.rename_refines
#print axioms GMIR.Program.entry_irrelevant
#print axioms RegionRename.proof_new
#print axioms RegionRename.exclusive
#print axioms RegionRename.places_differ
#print axioms RegionRename.check_needed
