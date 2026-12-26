import Lean
import GMIR.Simulation

/-! Research checks on imported blocks. The scratch registers never enter Jump.ret. -/

namespace PrivateBits
open GMIR

private theorem partLogic {w v : Nat} (op : Op) (x y : Value w) (i : Nat)
    (h : op = .and ∨ op = .or ∨ op = .xor) :
    extractBits (v := v) i (op.eval x y) =
      op.eval (extractBits i x) (extractBits i y) := by
  rcases h with rfl | rfl | rfl <;> cases x <;> cases y <;>
    simp only [Op.eval, band, bor, bxor, strict, extractBits_val, extractBits_poison,
      BitVec.ushiftRight_and_distrib, BitVec.ushiftRight_or_distrib,
      BitVec.ushiftRight_xor_distrib, BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor]

def halves {w : Nat} (v : Nat) (op : Op) (x y : Expr w) : Expr w :=
  let part := fun i => (Expr.bin op (.part x i) (.part y i) : Expr v)
  .merge (.more (part 0) (.last (part 1)))

theorem halves_eval {w v : Nat} (op : Op) (x y : Expr w) (e : Env)
    (width : w = 2 * v) (h : op = .and ∨ op = .or ∨ op = .xor) :
    (halves v op x y).eval e = (Expr.bin op x y).eval e := by
  subst w
  have roundTrip := merge_parts (w := v) (.bin op x y) e
  have part := fun i => partLogic (v := v) op (x.eval e) (y.eval e) i h
  simp only [Expr.eval, Pieces.eval_more, Pieces.eval_last, part] at roundTrip
  simpa only [halves, Expr.eval, Pieces.eval_more, Pieces.eval_last] using roundTrip

-- Expand only the outer operation. The two half results use the same operands.
def distribute {w : Nat} (x : Expr w) : Expr w :=
  match x with
  | .bin op a b =>
    if w = 2 * (w / 2) ∧ (op = .and ∨ op = .or ∨ op = .xor) then
      halves (w / 2) op a b
    else x
  | _ => x

theorem distribute_eval {w : Nat} (x : Expr w) (e : Env) :
    (distribute x).eval e = x.eval e := by
  cases x <;> try rfl
  simp only [distribute]
  split
  · rename_i h
    exact halves_eval _ _ _ e h.1 h.2
  · rfl

structure Side where
  block : Block
  scratch : List Nat

def Side.forms (a : Side) (w : Nat) : List (Expr w) :=
  let σ := symExec a.block.insts (fun _ i => .input i)
  a.scratch.map fun i => distribute (σ w i)

theorem Side.values (a : Side) (w : Nat) (s : Regs) :
    (a.forms w).map (fun x => x.eval (plainEnv s)) =
      a.scratch.map (pureExec a.block.insts s w) := by
  simp only [Side.forms, List.map_map, Function.comp_def, distribute_eval]
  apply List.map_congr_left
  intro i _
  exact symExec_eval a.block.insts (fun _ j => .input j) s s (fun _ _ => rfl) w i

def Side.Completes (a : Side) : Prop :=
  ∀ s : Regs, a.block.exec s = .done ⟨"fixture-end", []⟩

theorem finish (a : Side) (exit : a.block.term = .ret "fixture-end" [])
    (safe : a.block.insts.all (fun i => !i.e.canTrap) = true) : a.Completes := by
  intro s
  simp only [Block.exec, execInsts_of_noTrap s safe, exit, Jump.exec, List.map_nil]

structure Comparison where
  w : Nat
  old : Side
  new : Side

def Comparison.Agrees (p : Comparison) : Prop :=
  p.old.Completes ∧ p.new.Completes ∧ ∀ s : Regs, ∃ t u,
    execInsts p.old.block.insts s = some t ∧ execInsts p.new.block.insts s = some u ∧
    p.old.scratch.map (t p.w) = p.new.scratch.map (u p.w)

theorem certify (p : Comparison)
    (a : p.old.block.term = .ret "fixture-end" []) (b : p.new.block.term = .ret "fixture-end" [])
    (ha : p.old.block.insts.all (fun i => !i.e.canTrap) = true)
    (hb : p.new.block.insts.all (fun i => !i.e.canTrap) = true)
    (same : p.old.forms p.w = p.new.forms p.w) : p.Agrees := by
  refine ⟨finish _ a ha, finish _ b hb, fun s =>
    ⟨pureExec p.old.block.insts s, pureExec p.new.block.insts s,
     execInsts_of_noTrap s ha, execInsts_of_noTrap s hb, ?_⟩⟩
  rw [← p.old.values, ← p.new.values, same]

end PrivateBits
