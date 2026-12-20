import GMIR.Program

/-!
The order of the blocks of a program carries no meaning.

`Program.relabel` places the blocks of a program in another order and renames
each jump target. The result returns each observation that the first program
returns, and diverges if the first program diverges. The composition of a
function uses this when the two sides list the same control flow in different
block orders: the simulation is proved against the new side in the block order
of the old side, and this file carries the result to the block order that the
compiler printed.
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

/-- The two lists are inverse on the blocks of `p`, and the entry block stays first. -/
def Program.relabelOK (p : Program) (order inv : List Nat) : Bool :=
  inv.getD 0 0 == 0 && (List.range p.blocks.length).all fun i => order[inv.getD i 0]? == some i

theorem Program.relabelOK_at {p : Program} {order inv : List Nat}
    (ok : p.relabelOK order inv = true) {i : Nat} (lt : i < p.blocks.length) :
    order[inv.getD i 0]? = some i := by
  simpa using List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 i (List.mem_range.mpr lt)

def relabelBlocks (bs : List Block) (order inv : List Nat) : List Block :=
  order.map fun i => ((bs[i]?).getD Block.stop).retarget (fun t => inv.getD t 0)

theorem Jump.retarget_targets (f : Nat → Nat) (j : Jump) :
    (j.retarget f).targets = j.targets.map f := by
  cases j <;> rfl

theorem Program.relabel_closed {p : Program} {order inv : List Nat}
    (ok : p.relabelOK order inv = true) : closedBlocks (relabelBlocks p.blocks order inv) = true := by
  have inside : ∀ i, i < p.blocks.length → inv.getD i 0 < order.length := fun i lt =>
    (List.getElem?_eq_some_iff.mp (Program.relabelOK_at ok lt)).1
  simp only [closedBlocks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, relabelBlocks,
    List.length_map, List.mem_map]
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (inside 0 p.entry_lt), ?_⟩
  rintro _ ⟨i, _, rfl⟩ t ht
  simp only [Block.retarget, Jump.retarget_targets, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  cases hb : p.blocks[i]? with
  | none => rw [hb] at hu; cases hu
  | some b =>
    rw [hb] at hu
    exact inside u (p.target_lt (List.mem_of_getElem? hb) hu)

/-- `order[j]` is the index in `p` of the block at position `j` of the result.
    `inv[i]` is the position in the result of block `i` of `p`. The check `ok`
    keeps the result a valid program. -/
def Program.relabel (p : Program) (order inv : List Nat)
    (ok : p.relabelOK order inv = true := by decide +kernel) : Program :=
  ⟨relabelBlocks p.blocks order inv, Program.relabel_closed ok⟩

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
    (p.relabel order inv ok).step (c.move inv) =
      match p.step c with
      | .next d => .next (d.move inv)
      | .done o => .done o
      | .undef => .undef := by
  have lt : c.pc < p.blocks.length := by
    apply Classical.byContradiction
    intro h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hb
    cases hb
  have at_ := Program.relabelOK_at ok lt
  have here : (p.relabel order inv ok).blocks[inv.getD c.pc 0]? =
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
      (p.relabel order inv ok).machine.run n (c.move inv) = .done o := by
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

theorem Program.relabel_entry {p : Program} {order inv : List Nat} (ok : p.relabelOK order inv = true)
    (z : Regs) : (Program.init z).move inv = Program.init z := by
  have := ((Bool.and_eq_true _ _).mp ok).1
  simp [Config.move, Program.init] at this ⊢
  exact this

/-- The relabelled program returns each observation of the first program. -/
theorem Program.relabel_returns {p : Program} {order inv : List Nat} (ok : p.relabelOK order inv = true)
    (z : Regs) (o : Obs) (h : p.machine.Returns (Program.init z) o) :
    (p.relabel order inv ok).machine.Returns (Program.init z) o := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have := Program.relabel_run ok n (Program.init z) o hn
  rw [Program.relabel_entry ok z] at this
  exact this

/-- The relabelled program diverges if the first program diverges. -/
theorem Program.relabel_diverges {p : Program} {order inv : List Nat}
    (ok : p.relabelOK order inv = true) (z : Regs) (h : p.machine.Diverges (Program.init z)) :
    (p.relabel order inv ok).machine.Diverges (Program.init z) := by
  refine diverges_of_lockstep (Mo := p.machine) (Mn := (p.relabel order inv ok).machine)
    (V := fun c d => d = c.move inv) ?_ (Program.relabel_entry ok z).symm h
  rintro c _ rfl t e
  have e' : p.step c = .next t := e
  cases hb : p.blocks[c.pc]? with
  | none => simp [Program.step, hb] at e'
  | some b =>
    have st := Program.relabel_step ok c b hb
    rw [e'] at st
    exact ⟨_, st, rfl⟩

/-- The default conclusion does not depend on the block order of the new side. -/
theorem Program.Refines.relabel {old new : Program} {order inv : List Nat} (h : old.Refines new)
    (ok : new.relabelOK order inv = true) : old.Refines (new.relabel order inv ok) := by
  obtain ⟨ret, dv⟩ := Program.refinesOn_iff.mp h
  refine Program.refinesOn_iff.mpr ⟨fun z a o ho => ?_, fun z a d => ?_⟩
  · obtain ⟨o', hn, rel⟩ := ret z a o ho
    exact ⟨o', Program.relabel_returns ok z o' hn, rel⟩
  · exact Program.relabel_diverges ok z (dv z a d)

end GMIR
