import GMIR.Relabel

/-!
The block order of a program carries no meaning (`GMIR/Relabel.lean`).

Positive: a program with three blocks, relabelled so that its last two blocks
change places, is the program written in that order, and the two lists pass
the check. Negative: lists that are not inverse, lists that move the entry
block, and a list that names a block two times do not pass, so
`Program.Refines.relabel` cannot be used with them.
-/

namespace RegionRelabel
open GMIR RegionCore

/-- Block 0 jumps to block 2, block 2 jumps to block 1, block 1 returns. -/
def p : Program := ⟨[⟨[], .br 2 []⟩, ⟨[], .ret "r" [(32, 1)]⟩, ⟨[], .br 1 []⟩], by decide⟩

/-- The same control flow with the last two blocks in the other order. -/
def q : Program := ⟨[⟨[], .br 1 []⟩, ⟨[], .br 2 []⟩, ⟨[], .ret "r" [(32, 1)]⟩], by decide⟩

theorem ok : p.relabelOK [0, 2, 1] [0, 2, 1] = true := by decide

theorem same_blocks : (p.relabel [0, 2, 1] [0, 2, 1]).blocks.length = q.blocks.length := by decide

theorem same_targets :
    (p.relabel [0, 2, 1] [0, 2, 1]).blocks.map (fun b => match b.term with
      | .br t _ => [t] | .brcond _ t _ e _ => [t, e] | .ret _ _ => []) = [[1], [2], []] := by decide

/-- Each refinement into `p` is a refinement into its relabelled form. -/
theorem carried (old : Program) (h : old.Refines p) : old.Refines (p.relabel [0, 2, 1] [0, 2, 1]) :=
  h.relabel ok

theorem returns (z : Regs) (o : Obs) (h : p.machine.Returns (Program.init z) o) :
    (p.relabel [0, 2, 1] [0, 2, 1]).machine.Returns (Program.init z) o :=
  Program.relabel_returns ok z o h

/-! Negative cases. Each check is `false`, so no proof of `relabelOK … = true` exists. -/

/-- The lists are not inverse: block 1 would be found at the position of block 2. -/
theorem not_inverse : p.relabelOK [0, 2, 1] [0, 1, 2] = false := by decide

/-- The entry block moves. -/
theorem entry_moves : p.relabelOK [1, 0, 2] [1, 0, 2] = false := by decide

/-- One block is named two times, so another block is lost. -/
theorem repeated : p.relabelOK [0, 1, 1] [0, 1, 1] = false := by decide

/-- The list is too short: a block of `p` has no position. -/
theorem short : p.relabelOK [0, 2] [0, 1, 1] = false := by decide

example : ¬ (p.relabelOK [1, 0, 2] [1, 0, 2] = true) := by rw [entry_moves]; decide

/-- `relabel` needs the check, so it cannot make an invalid program. The first
    line is the control. -/
example : True := by
  have _control : Program := p.relabel [0, 2, 1] [0, 2, 1]
  fail_if_success have _p : Program := p.relabel [] []
  fail_if_success have _p : Program := p.relabel [0, 2] [0, 1, 1]
  trivial

end RegionRelabel

#print axioms RegionRelabel.carried
#print axioms RegionRelabel.returns
#print axioms RegionRelabel.ok
#print axioms GMIR.Program.Refines.relabel
#print axioms GMIR.Program.relabel_diverges
#print axioms GMIR.Program.relabel_closed
#print axioms GMIR.Program.relabel_returns
