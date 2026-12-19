import GMIR.Program

/-!
The order of the blocks of a program carries no meaning.

`Program.relabel` places the blocks of a program in another order and renames
each jump target. The result returns each observation that the first program
returns. The composition of a function uses this when the two sides list the
same control flow in different block orders: the simulation is proved against
the new side in the block order of the old side, and this file carries the
result to the block order that the compiler printed.
-/

namespace GMIR
open RegionCore RegionCore.Machine

def Jump.retarget (f : Nat → Nat) : Jump → Jump
  | .br t phis => .br (f t) phis
  | .brcond c t tp e ep => .brcond c (f t) tp (f e) ep
  | .ret tag obs => .ret tag obs

def Block.retarget (f : Nat → Nat) (b : Block) : Block := ⟨b.insts, b.term.retarget f⟩

/-- A block that only returns. It fills a position that names no block. -/
def Block.stop : Block := ⟨[], .ret "" []⟩

/-- `order[j]` is the index in `p` of the block at position `j` of the result.
    `inv[i]` is the position in the result of block `i` of `p`. -/
def Program.relabel (p : Program) (order inv : List Nat) : Program :=
  ⟨order.map fun i => ((p.blocks[i]?).getD Block.stop).retarget (fun t => inv.getD t 0)⟩

/-- The two lists are inverse on the blocks of `p`, and the entry block stays first. -/
def Program.relabelOK (p : Program) (order inv : List Nat) : Bool :=
  inv.getD 0 0 == 0 && (List.range p.blocks.length).all fun i => order[inv.getD i 0]? == some i

def Config.move (inv : List Nat) (c : Config) : Config := ⟨inv.getD c.pc 0, c.regs⟩

theorem Jump.retarget_exec (inv : List Nat) (j : Jump) (s : Regs) :
    (j.retarget (fun t => inv.getD t 0)).exec s =
      match j.exec s with
      | .next c => .next (c.move inv)
      | .done o => .done o
      | .undef => .undef := by
  cases j with
  | br t phis => rfl
  | brcond c t tp e ep =>
    simp only [Jump.retarget, Jump.exec]
    cases s 1 c with
    | poison => rfl
    | val x => by_cases h : x = 1#1 <;> simp [h, Config.move]
  | ret tag obs => rfl

theorem Block.retarget_exec (inv : List Nat) (b : Block) (s : Regs) :
    (b.retarget (fun t => inv.getD t 0)).exec s =
      match b.exec s with
      | .next c => .next (c.move inv)
      | .done o => .done o
      | .undef => .undef := by
  simp only [Block.retarget, Block.exec]
  cases execInsts b.insts s with
  | none => rfl
  | some t => exact Jump.retarget_exec inv b.term t

theorem Program.relabel_step {p : Program} {order inv : List Nat} (ok : p.relabelOK order inv = true)
    (c : Config) (b : Block) (hb : p.blocks[c.pc]? = some b) :
    (p.relabel order inv).step (c.move inv) =
      match p.step c with
      | .next d => .next (d.move inv)
      | .done o => .done o
      | .undef => .undef := by
  have lt : c.pc < p.blocks.length := by
    apply Classical.byContradiction
    intro h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hb
    cases hb
  have at_ : order[inv.getD c.pc 0]? = some c.pc := by
    have := (Bool.and_eq_true _ _).mp ok
    have all := List.all_eq_true.mp this.2 c.pc (List.mem_range.mpr lt)
    simpa using all
  have here : (p.relabel order inv).blocks[inv.getD c.pc 0]? =
      some (b.retarget (fun t => inv.getD t 0)) := by
    show (order.map _)[inv.getD c.pc 0]? = _
    rw [List.getElem?_map, at_]
    simp [hb]
  simp only [Program.step, Config.move, here, hb]
  exact Block.retarget_exec inv b c.regs

theorem run_succ_done {M : Machine} {n : Nat} {s : M.State} {o : M.Obs} :
    M.run (n+1) s = .done o ↔
      (M.step s = .done o ∨ ∃ t, M.step s = .next t ∧ M.run n t = .done o) := by
  rw [run_succ]
  cases h : M.step s with
  | next t => simp
  | done o' => simp
  | undef => simp

theorem Program.relabel_run {p : Program} {order inv : List Nat} (ok : p.relabelOK order inv = true) :
    ∀ (n : Nat) (c : Config) (o : Obs), p.machine.run n c = .done o →
      (p.relabel order inv).machine.run n (c.move inv) = .done o := by
  intro n
  induction n with
  | zero => intro c o h; cases h
  | succ n ih =>
    intro c o h
    have h' := run_succ_done.mp h
    apply run_succ_done.mpr
    cases hb : p.blocks[c.pc]? with
    | none =>
      have und : p.machine.step c = .undef := by
        show p.step c = .undef
        simp [Program.step, hb]
      rw [und] at h'
      rcases h' with h' | ⟨t, h', _⟩ <;> cases h'
    | some b =>
      have st := Program.relabel_step ok c b hb
      rcases h' with h' | ⟨t, h', rest⟩
      · left
        have hs : p.step c = .done o := h'
        rw [hs] at st
        exact st
      · right
        have hs : p.step c = .next t := h'
        rw [hs] at st
        exact ⟨t.move inv, st, ih t o rest⟩

/-- The relabelled program returns each observation of the first program. -/
theorem Program.relabel_returns {p : Program} {order inv : List Nat} (ok : p.relabelOK order inv = true)
    (z : Regs) (o : Obs) (h : p.machine.Returns (Program.init z) o) :
    (p.relabel order inv).machine.Returns (Program.init z) o := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have := Program.relabel_run ok n (Program.init z) o hn
  have entry : (Program.init z).move inv = Program.init z := by
    have := ((Bool.and_eq_true _ _).mp ok).1
    simp [Config.move, Program.init] at this ⊢
    exact this
  rw [entry] at this
  exact this

/-- The default conclusion does not depend on the block order of the new side. -/
theorem Program.Refines.relabel {old new : Program} {order inv : List Nat} (h : old.Refines new)
    (ok : new.relabelOK order inv = true) : old.Refines (new.relabel order inv) := by
  intro z a o ho
  obtain ⟨o', ret, rel⟩ := h z a o ho
  exact ⟨o', Program.relabel_returns ok z o' ret, rel⟩

end GMIR
