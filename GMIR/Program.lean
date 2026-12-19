import GMIR.Region
import RegionCore.Simulation

/-!
Complete GMIR programs for Phase 2.

A program is a list of basic blocks. A register is a width and a number; a
physical location is a register too. An instruction assigns one `Expr` over the
registers, so the meaning of each operation is `Expr.eval` and is not repeated
here. PHIs are parallel assignments on the edges, as in `FlowGraph/v1`.

One step runs one block. It gives the next block, a normal return with the
observed locations, or `undefined`. `undefined` has two sources: a branch on a
poison condition and a division that traps.
-/

namespace GMIR
open Lean RegionCore

/-- The register file. Each width has its own numbering. -/
abbrev Regs := (w id : Nat) → Value w

def Regs.set (s : Regs) (w id : Nat) (x : Value w) : Regs := fun w' i =>
  if h : w' = w then (if i = id then h ▸ x else s w' i) else s w' i

/-- No instruction uses value facts, so the facts carry no information. -/
def Regs.env (s : Regs) : Env := ⟨s, fun _ _ => ⟨0, 0⟩⟩

theorem Regs.env_sound (s : Regs) : s.env.Sound := by
  intro w i
  refine ⟨by simp [Regs.env], ?_⟩
  cases s.env.read w i <;> simp [Regs.env]

@[simp] theorem Regs.set_same (s : Regs) (w id : Nat) (x : Value w) : s.set w id x w id = x := by
  simp [Regs.set]

theorem Regs.set_other (s : Regs) (w id : Nat) (x : Value w) (w' i : Nat)
    (h : ¬ (w' = w ∧ i = id)) : s.set w id x w' i = s w' i := by
  unfold Regs.set
  by_cases hw : w' = w
  · subst hw
    have : i ≠ id := fun e => h ⟨rfl, e⟩
    simp [this]
  · simp [hw]

/-- A division traps on a zero or poison divisor and on signed overflow. Only
    the operation of the instruction itself is examined: `Expr.eval` gives an
    arbitrary value to a division that traps, and the step never uses it. -/
def Expr.traps (e : Env) : {w : Nat} → Expr w → Bool
  | w, .division signed _ _ a b =>
    match b.eval e with
    | .poison => true
    | .val y =>
      y == 0 || (signed && y == BitVec.allOnes w &&
        match a.eval e with
        | .poison => true
        | .val x => x == BitVec.intMin w)
  | _, _ => false

/-- `dst := e`, read in the state before the instruction. -/
structure Inst where
  w : Nat
  dst : Nat
  e : Expr w

def Inst.exec (s : Regs) (i : Inst) : Option Regs :=
  if i.e.traps s.env then none else some (s.set i.w i.dst (i.e.eval s.env))

/-- `none` is `undefined`. -/
def execInsts : List Inst → Regs → Option Regs
  | [], s => some s
  | i :: rest, s =>
    match i.exec s with
    | none => none
    | some t => execInsts rest t

/-- The parallel assignment of one edge: all values are read, then all are written. -/
def transfer (xs : List Inst) (s : Regs) : Regs :=
  xs.foldl (fun t i => t.set i.w i.dst (i.e.eval s.env)) s

inductive Jump where
  | br (target : Nat) (phis : List Inst)
  /-- `cond` is an `i1` register. A true condition takes the first edge. -/
  | brcond (cond : Nat) (thenTarget : Nat) (thenPhis : List Inst)
      (elseTarget : Nat) (elsePhis : List Inst)
  /-- `tag` is the return kind with its immediates. `observes` lists width and location. -/
  | ret (tag : String) (observes : List (Nat × Nat))

structure Block where
  insts : List Inst
  term : Jump

structure Program where
  blocks : List Block

/-- One observed location with its value. -/
structure Seen where
  w : Nat
  loc : Nat
  value : Value w

structure Obs where
  tag : String
  values : List Seen

structure Config where
  pc : Nat
  regs : Regs

def Jump.exec (s : Regs) : Jump → Step Config Obs
  | .br t phis => .next ⟨t, transfer phis s⟩
  | .brcond c t tp f fp =>
    match s 1 c with
    | .poison => .undef
    | .val x => if x = 1 then .next ⟨t, transfer tp s⟩ else .next ⟨f, transfer fp s⟩
  | .ret tag obs => .done ⟨tag, obs.map fun (w, r) => ⟨w, r, s w r⟩⟩

def Block.exec (b : Block) (s : Regs) : Step Config Obs :=
  match execInsts b.insts s with
  | none => .undef
  | some t => b.term.exec t

/-- A jump to a block that does not exist is outside the model: `undefined`. -/
def Program.step (p : Program) (c : Config) : Step Config Obs :=
  match p.blocks[c.pc]? with
  | none => .undef
  | some b => b.exec c.regs

def Program.machine (p : Program) : Machine := ⟨Config, Obs, p.step⟩

/-- The entry state. The input is the complete register file, so the theorem
    holds for each value of each live-in location, poison included. -/
def Program.init (z : Regs) : Config := ⟨0, z⟩

/-- Same return kind, same locations, and each new value refines the old one. -/
def SeenRefines (a b : Seen) : Prop :=
  a.loc = b.loc ∧ ∃ h : a.w = b.w, Refines (h ▸ a.value) b.value

def SeenAll : List Seen → List Seen → Prop
  | [], [] => True
  | a :: as, b :: bs => SeenRefines a b ∧ SeenAll as bs
  | _, _ => False

def ObsRefines (a b : Obs) : Prop :=
  a.tag = b.tag ∧ SeenAll a.values b.values

/-- Default conclusion for a pair of GMIR programs, for each input. -/
def Program.Refines (old new : Program) : Prop :=
  FunctionRefines old.machine new.machine Program.init Program.init (fun _ => True) ObsRefines

/-- Optional conclusion. `admissible` restricts the inputs. -/
def Program.Total (old new : Program) (admissible : Regs → Prop) : Prop :=
  FunctionTotal old.machine new.machine Program.init Program.init admissible ObsRefines

/-! Canonical JSON of a program. Strict replay compares it with the projection
    that the checker computes from the bound `FlowGraph/v1` files. -/

def Inst.json (i : Inst) : Json :=
  let (ref, nodes) := i.e.emit.run #[]
  toJson [toJson i.w, toJson i.dst, ref, toJson nodes]

def Jump.json : Jump → Json
  | .br t phis => toJson [toJson "br", toJson t, toJson (phis.map Inst.json)]
  | .brcond c t tp f fp =>
    toJson [toJson "brcond", toJson c, toJson t, toJson (tp.map Inst.json),
            toJson f, toJson (fp.map Inst.json)]
  | .ret tag obs => toJson [toJson "ret", toJson tag, toJson (obs.map fun (w, r) => [w, r])]

def Block.json (b : Block) : Json :=
  Json.mkObj [("insts", toJson (b.insts.map Inst.json)), ("term", b.term.json)]

def Program.json (p : Program) : Json :=
  Json.mkObj [("schema", "LeanProgram/v1"), ("blocks", toJson (p.blocks.map Block.json))]

/-- One line of an execution trace, for the comparison with the Python executor. -/
def Program.trace (p : Program) (fuel : Nat) (z : Regs) (watch : List (Nat × Nat)) : Json := Id.run do
  let render (s : Regs) := watch.map fun (w, r) =>
    match s w r with
    | .poison => Json.null
    | .val x => toJson x.toHex
  let mut c := Program.init z
  let mut rows : Array Json := #[]
  for _ in [0:fuel] do
    match p.step c with
    | .next d =>
      rows := rows.push (toJson [toJson d.pc, toJson (render d.regs)])
      c := d
    | .undef => return Json.mkObj [("status", "undefined"), ("steps", toJson rows)]
    | .done o =>
      let seen := o.values.map fun v =>
        match v.value with
        | .poison => Json.null
        | .val x => toJson x.toHex
      return Json.mkObj [("status", "done"), ("tag", o.tag), ("observed", toJson seen),
                         ("steps", toJson rows)]
  return Json.mkObj [("status", "limit"), ("steps", toJson rows)]

end GMIR
