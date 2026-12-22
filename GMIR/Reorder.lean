import GMIR.Program
import GMIR.Mono

/-!
The order of independent instructions in a block carries no meaning.

Two instructions are independent if they write different registers and neither
reads the result of the other. Then both orders give the same state, and both
orders trap in the same states.

The composition of a function uses this. The two sides of a changed region must
each be one interval of the block. A vector operation gives one instruction for
each lane, so the regions of different lanes are interleaved. The simulation is
proved for blocks in a common order, and `Program.reorder` goes back to the
order that the compiler printed.

A local statement has each output once, also if several registers get it. The
last part gives each of these registers its own output.
-/

namespace GMIR
open RegionCore RegionCore.Machine

/-- Each register that `i` writes is not read or written by `j`. -/
def Inst.apart (i j : Inst) : Bool :=
  !(i.w == j.w && i.dst == j.dst) && j.e.monoOn fun w r => !(w == i.w && r == i.dst)

def Inst.independent (i j : Inst) : Bool := i.apart j && j.apart i

theorem Inst.apart_ne {i j : Inst} (h : i.apart j = true) : ¬ (i.w = j.w ∧ i.dst = j.dst) := by
  simp only [Inst.apart, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
  rintro ⟨a, b⟩
  rcases h.1 with h | h
  · exact h a
  · exact h b

/-- `j` has the same value and the same traps before and after `i`. -/
theorem Inst.apart_eval {i j : Inst} (h : i.apart j = true) (s : Regs) (x : Value i.w) :
    j.e.eval (s.set i.w i.dst x).env = j.e.eval s.env ∧ j.e.traps (s.set i.w i.dst x).env = j.e.traps s.env := by
  simp only [Inst.apart, Bool.and_eq_true] at h
  have same : ∀ w r, (!(w == i.w && r == i.dst)) = true → (s.set i.w i.dst x).env.read w r = s.env.read w r := by
    intro w r ok
    refine Regs.set_other _ _ _ _ _ _ ?_
    rintro ⟨rfl, rfl⟩
    simp at ok
  have there : ∀ w r, (!(w == i.w && r == i.dst)) = true →
      Refines ((s.set i.w i.dst x).env.read w r) (s.env.read w r) := fun w r ok => same w r ok ▸ Refines.refl _
  have back : ∀ w r, (!(w == i.w && r == i.dst)) = true →
      Refines (s.env.read w r) ((s.set i.w i.dst x).env.read w r) := fun w r ok => (same w r ok).symm ▸ Refines.refl _
  refine ⟨Refines.antisymm (Expr.eval_mono there _ h.2) (Expr.eval_mono back _ h.2), ?_⟩
  cases a : j.e.traps s.env with
  | false => exact Expr.traps_mono back _ h.2 a
  | true =>
    cases b : j.e.traps (s.set i.w i.dst x).env with
    | true => rfl
    | false => rw [Expr.traps_mono there _ h.2 b] at a; cases a

theorem Regs.set_comm (s : Regs) {w v a b : Nat} (x : Value w) (y : Value v) (ne : ¬ (w = v ∧ a = b)) :
    (s.set w a x).set v b y = (s.set v b y).set w a x := by
  funext u r
  by_cases h : u = w ∧ r = a
  · obtain ⟨rfl, rfl⟩ := h
    rw [Regs.set_same, Regs.set_other _ _ _ _ _ _ ne, Regs.set_same]
  · rw [Regs.set_other _ _ _ _ _ _ h]
    by_cases g : u = v ∧ r = b
    · obtain ⟨rfl, rfl⟩ := g
      rw [Regs.set_same, Regs.set_same]
    · rw [Regs.set_other _ _ _ _ _ _ g, Regs.set_other _ _ _ _ _ _ g, Regs.set_other _ _ _ _ _ _ h]

theorem execInsts_swap {i j : Inst} (h : i.independent j = true) (rest : List Inst) (s : Regs) :
    execInsts (i :: j :: rest) s = execInsts (j :: i :: rest) s := by
  simp only [Inst.independent, Bool.and_eq_true] at h
  obtain ⟨jv, jt⟩ := Inst.apart_eval h.1 s (i.e.eval s.env)
  obtain ⟨iv, it⟩ := Inst.apart_eval h.2 s (j.e.eval s.env)
  simp only [execInsts, Inst.exec]
  cases ti : i.e.traps s.env <;> cases tj : j.e.traps s.env <;>
    simp [jv, jt, iv, it, ti, tj, Regs.set_comm s _ _ (Inst.apart_ne h.1)]

theorem execInsts_front {x : Inst} : ∀ (before after : List Inst) (s : Regs),
    before.all (·.independent x) = true →
    execInsts (before ++ x :: after) s = execInsts (x :: (before ++ after)) s
  | [], _, _, _ => rfl
  | i :: before, after, s, ok => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rw [List.cons_append, List.cons_append, ← execInsts_swap ok.1]
    simp only [execInsts]
    cases i.exec s with
    | none => rfl
    | some t => simpa only [execInsts] using execInsts_front before after t ok.2

/-- Move instructions to the front, one after another. Each number is a position in the rest of the list.
    The instructions that no number names keep their order. -/
def pullInsts : List Inst → List Nat → List Inst
  | a, [] => a
  | a, k :: ks =>
    match a.drop k with
    | [] => a
    | x :: after => x :: pullInsts (a.take k ++ after) ks

/-- Each instruction is independent of the instructions that it moves over. -/
def pullOK : List Inst → List Nat → Bool
  | _, [] => true
  | a, k :: ks =>
    match a.drop k with
    | [] => true
    | x :: after => (a.take k).all (·.independent x) && pullOK (a.take k ++ after) ks

theorem execInsts_pull : ∀ (ks : List Nat) (a : List Inst) (s : Regs), pullOK a ks = true →
    execInsts (pullInsts a ks) s = execInsts a s
  | [], _, _, _ => rfl
  | k :: ks, a, s, ok => by
    unfold pullOK at ok
    unfold pullInsts
    cases h : a.drop k with
    | nil => rfl
    | cons x after =>
      simp only [h, Bool.and_eq_true] at ok
      have whole : a = a.take k ++ x :: after := by rw [← h, List.take_append_drop]
      have front := execInsts_front (a.take k) after s ok.1
      rw [← whole] at front
      rw [front]
      simp only [execInsts]
      cases x.exec s with
      | none => rfl
      | some t => exact execInsts_pull ks _ t ok.2

def Block.pull (b : Block) (ks : List Nat) : Block := ⟨pullInsts b.insts ks, b.term⟩

theorem Block.pull_exec {b : Block} {ks : List Nat} (ok : pullOK b.insts ks = true) (s : Regs) :
    (b.pull ks).exec s = b.exec s := by
  simp only [Block.pull, Block.exec, execInsts_pull ks b.insts s ok]

/-- One list of numbers for each block, in the order of the blocks. -/
def pullBlocks : List Block → List (List Nat) → List Block
  | [], _ => []
  | b :: bs, [] => b :: bs
  | b :: bs, ks :: rest => b.pull ks :: pullBlocks bs rest

def pullBlocksOK : List Block → List (List Nat) → Bool
  | b :: bs, ks :: rest => pullOK b.insts ks && pullBlocksOK bs rest
  | _, _ => true

theorem pullBlocks_terms : ∀ (bs : List Block) (kss : List (List Nat)),
    (pullBlocks bs kss).map Block.term = bs.map Block.term
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, ks :: rest => by simp [pullBlocks, Block.pull, pullBlocks_terms bs rest]

theorem pullBlocks_closed {bs : List Block} (kss : List (List Nat)) (h : closedBlocks bs = true) :
    closedBlocks (pullBlocks bs kss) = true := by
  have terms := pullBlocks_terms bs kss
  have len : (pullBlocks bs kss).length = bs.length := by simpa using congrArg List.length terms
  have shape : ∀ cs : List Block, closedBlocks cs =
      (decide (0 < cs.length) && (cs.map Block.term).all fun j => j.targets.all fun t => decide (t < cs.length)) := by
    intro cs
    simp [closedBlocks, List.all_map, Function.comp_def]
  rw [shape] at h ⊢
  rw [terms, len]
  exact h

theorem pullBlocks_get : ∀ (bs : List Block) (kss : List (List Nat)) (k : Nat) (s : Regs),
    pullBlocksOK bs kss = true →
    ((pullBlocks bs kss)[k]?).map (·.exec s) = (bs[k]?).map (·.exec s)
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | b :: bs, ks :: rest, k, s, ok => by
    simp only [pullBlocksOK, Bool.and_eq_true] at ok
    cases k with
    | zero => simp [pullBlocks, Block.pull_exec ok.1 s]
    | succ k => simpa [pullBlocks] using pullBlocks_get bs rest k s ok.2

/-- The program with the instructions of each block in another order. -/
def Program.reorder (p : Program) (kss : List (List Nat)) : Program :=
  ⟨pullBlocks p.blocks kss, pullBlocks_closed kss p.closed⟩

/-- Both programs are the same machine. -/
theorem Program.reorder_step {p : Program} {kss : List (List Nat)} (ok : pullBlocksOK p.blocks kss = true) :
    (p.reorder kss).step = p.step := by
  funext c
  have h := pullBlocks_get p.blocks kss c.pc c.regs ok
  simp only [Program.step, Program.reorder]
  cases a : (pullBlocks p.blocks kss)[c.pc]? <;> cases b : p.blocks[c.pc]? <;> simp_all

/-- The conclusion does not depend on the order of independent instructions on either side. -/
theorem Program.Refines.reorder {old new : Program} {ko kn : List (List Nat)} (h : old.Refines new)
    (okOld : pullBlocksOK old.blocks ko = true) (okNew : pullBlocksOK new.blocks kn = true) :
    (old.reorder ko).Refines (new.reorder kn) := by
  show BehaviorRefines (Machine.mk Config Obs (old.reorder ko).step).nondet
    (Machine.mk Config Obs (new.reorder kn).step).nondet Program.init Program.init (fun _ => True) ObsRefines
  rw [Program.reorder_step okOld, Program.reorder_step okNew]
  exact h

/-! ## Repeated outputs -/

/-- `q` has outputs of `r` only. Output `j` of `q` is the output `ks[j]` of `r`. -/
theorem Rule.Valid.repeated {r q : Rule} (ks : List Nat) (valid : r.Valid) (guard : r.guard = q.guard)
    (outputs : q.outputs = ks.filterMap fun k => r.outputs[k]?) : q.Valid := by
  intro e sound holds o mem
  rw [outputs, List.mem_filterMap] at mem
  obtain ⟨k, _, at_k⟩ := mem
  exact valid e sound (guard ▸ holds) o (List.mem_of_getElem? at_k)

end GMIR
