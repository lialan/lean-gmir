import GMIR.Region
import RegionCore.Behavior

/-!
Complete GMIR programs for Phase 2.

A program is a list of basic blocks. A register is a width and a number; a
physical location is a register too. An instruction assigns one `Expr` over the
registers, so the meaning of each operation is `Expr.eval` and is not repeated
here. PHIs are parallel assignments on the edges, as in `FlowGraph/v1`.

One step runs one block. It gives the next block, a normal return with the
observed locations, or `undefined`. `undefined` has two sources: a branch on a
poison condition and a division that traps (`Program.undefined_cause`).

A program is valid by its type: it has an entry block and each jump goes to a
block that exists. Thus no claim, proof or refutation can name an invalid
program, and a missing block is never undefined behavior.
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
    arbitrary value to a division that traps. The step does not use it if the
    division is the top operation, which is the only place the renderer puts one.
    An `exact` division is a `requireBit` node on the division. The flag adds a
    poison condition and removes no trap. The remainder in that condition has the
    operands of the division, so it traps only if the division does. -/
def Expr.traps (e : Env) : {w : Nat} → Expr w → Bool
  | w, .division signed _ _ a b =>
    match b.eval e with
    | .poison => true
    | .val y =>
      y == 0 || (signed && y == BitVec.allOnes w &&
        match a.eval e with
        | .poison => true
        | .val x => x == BitVec.intMin w)
  -- A zero divisor of a fixed-point division is undefined behavior, also with saturation. A quotient
  -- that does not fit is too, without saturation. A product traps only in the reading `ub`.
  | _, .fix op scale edge ub a b up =>
    (op.div || ub) && !(op.runs scale edge (a.eval e) (b.eval e) (up.eval e)).isOne
  | w, .field _ ub _ o k => ub && !fieldRuns w (o.eval e) (k.eval e)
  | _, .requireBit _ a => a.traps e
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

def Jump.targets : Jump → List Nat
  | .br t _ => [t]
  | .brcond _ t _ f _ => [t, f]
  | .ret _ _ => []

/-- The entry block and each jump target exist. -/
def closedBlocks (bs : List Block) : Bool :=
  decide (0 < bs.length) && bs.all fun b => b.term.targets.all fun t => decide (t < bs.length)

/-- A valid program. For concrete blocks, `by decide +kernel` proves `closed`. It
    is an error if the entry block or a jump target is missing. -/
structure Program where
  blocks : List Block
  closed : closedBlocks blocks = true

/-- The numbers from here name physical locations. Smaller numbers are virtual registers.
    `LOCATIONS` of `integration/region_program.py` is the same number, and `render` puts that in each proof. -/
def firstLocation : Nat := 2 ^ 20

/-- What an observer knows about the source of an observed value: the physical
    location, or nothing. The number of a virtual register is not visible. -/
def place (r : Nat) : Option Nat := if r < firstLocation then none else some r

/-- One observed register with its value. -/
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

/-- The step is a total function on `Config`, so it needs a result for a `pc`
    with no block. No execution gets there (`Program.reaches_block`). -/
def Program.step (p : Program) (c : Config) : Step Config Obs :=
  match p.blocks[c.pc]? with
  | none => .undef
  | some b => b.exec c.regs

def Program.machine (p : Program) : Machine := ⟨Config, Obs, p.step⟩

/-- The entry state. The input is the complete register file, so the theorem
    holds for each value of each live-in location, poison included. -/
def Program.init (z : Regs) : Config := ⟨0, z⟩

theorem Jump.exec_target {j : Jump} {s : Regs} {c : Config} (h : j.exec s = .next c) :
    c.pc ∈ j.targets := by
  cases j with
  | br t phis => cases h; exact .head _
  | brcond r t tp f fp =>
    simp only [Jump.exec] at h
    split at h
    · cases h
    · split at h <;> cases h
      · exact .head _
      · exact .tail _ (.head _)
  | ret tag obs => cases h

theorem Program.entry_lt (p : Program) : 0 < p.blocks.length := by
  have ok := p.closed
  simp only [closedBlocks, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1

theorem Program.target_lt (p : Program) {b : Block} (hb : b ∈ p.blocks) {t : Nat}
    (ht : t ∈ b.term.targets) : t < p.blocks.length := by
  have ok := p.closed
  simp only [closedBlocks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  exact ok.2 b hb t ht

/-- An execution stays in the blocks of the program. -/
theorem Program.reaches_block {p : Program} {z : Regs} {c : Config}
    (h : p.machine.Reaches (Program.init z) c) : c.pc < p.blocks.length := by
  refine Machine.Reaches.invariant (M := p.machine) (fun a => a.pc < p.blocks.length) ?_ h p.entry_lt
  intro a b la st
  have st : p.step a = .next b := st
  have hb := List.getElem?_eq_getElem la
  simp only [Program.step, hb, Block.exec] at st
  split at st
  · cases st
  · exact p.target_lt (List.getElem_mem la) (Jump.exec_target st)

/-- Undefined behavior comes from a block that the program has: an instruction
    traps, or the block ends in a branch on poison. -/
theorem Program.undefined_cause {p : Program} {z : Regs}
    (h : p.machine.Undefined (Program.init z)) :
    ∃ c b, p.machine.Reaches (Program.init z) c ∧ p.blocks[c.pc]? = some b ∧
      (execInsts b.insts c.regs = none ∨
        ∃ s r t tp f fp, execInsts b.insts c.regs = some s ∧ b.term = .brcond r t tp f fp ∧
          s 1 r = .poison) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, c, hk, st⟩ := Machine.run_last hn (fun _ e => by cases e)
  have reach : p.machine.Reaches (Program.init z) c := ⟨k, hk⟩
  obtain ⟨⟨insts, j⟩, hb⟩ : ∃ b, p.blocks[c.pc]? = some b :=
    ⟨_, List.getElem?_eq_getElem (Program.reaches_block reach)⟩
  refine ⟨c, _, reach, hb, ?_⟩
  have st : p.step c = .undef := st
  simp only [Program.step, hb, Block.exec] at st
  split at st
  · exact .inl (by assumption)
  · rename_i s e
    refine .inr ⟨s, ?_⟩
    cases j with
    | br t phis => cases st
    | ret tag obs => cases st
    | brcond r t tp f fp =>
      refine ⟨r, t, tp, f, fp, e, rfl, ?_⟩
      simp only [Jump.exec] at st
      split at st
      · assumption
      · split at st <;> cases st

/-- Same return kind, same places, and each new value refines the old one. A
    virtual register has no name outside the function, so only its position in
    the list of observed values counts. -/
def SeenRefines (a b : Seen) : Prop :=
  place a.loc = place b.loc ∧ ∃ h : a.w = b.w, Refines (h ▸ a.value) b.value

def SeenAll : List Seen → List Seen → Prop
  | [], [] => True
  | a :: as, b :: bs => SeenRefines a b ∧ SeenAll as bs
  | _, _ => False

def ObsRefines (a b : Obs) : Prop :=
  a.tag = b.tag ∧ SeenAll a.values b.values

theorem SeenRefines.refl (a : Seen) : SeenRefines a a := by
  refine ⟨rfl, rfl, ?_⟩
  show GMIR.Refines a.value a.value
  cases a.value <;> trivial

theorem SeenRefines.trans {a b c : Seen} (h : SeenRefines a b) (g : SeenRefines b c) :
    SeenRefines a c := by
  obtain ⟨w, l, x⟩ := a
  obtain ⟨w', l', y⟩ := b
  obtain ⟨w'', l'', z⟩ := c
  obtain ⟨e, e', r⟩ := h
  obtain ⟨f, f', r'⟩ := g
  dsimp only at e e' r f f' r'
  subst e' f'
  refine ⟨e.trans f, rfl, ?_⟩
  dsimp only at r r' ⊢
  cases x <;> cases y <;> cases z <;> simp_all [GMIR.Refines]

theorem SeenAll.refl : ∀ as : List Seen, SeenAll as as
  | [] => trivial
  | a :: as => ⟨.refl a, SeenAll.refl as⟩

theorem SeenAll.trans : ∀ {as bs cs : List Seen}, SeenAll as bs → SeenAll bs cs → SeenAll as cs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h, g => ⟨h.1.trans g.1, SeenAll.trans h.2 g.2⟩

theorem ObsRefines.refl (a : Obs) : ObsRefines a a := ⟨rfl, .refl _⟩

theorem ObsRefines.trans {a b c : Obs} (h : ObsRefines a b) (g : ObsRefines b c) :
    ObsRefines a c := ⟨h.1.trans g.1, h.2.trans g.2⟩

/-- The behavioral contract of `RegionCore/Behavior.lean` on the inputs `A`. -/
def Program.RefinesOn (old new : Program) (A : Regs → Prop) : Prop :=
  BehaviorRefines old.machine.nondet new.machine.nondet Program.init Program.init A ObsRefines

/-- Default conclusion for a pair of GMIR programs: the contract on each input. -/
def Program.Refines (old new : Program) : Prop := old.RefinesOn new (fun _ => True)

/-- Optional conclusion: the contract on the admissible inputs, and the old
    program returns on each of them. -/
def Program.Total (old new : Program) (admissible : Regs → Prop) : Prop :=
  OldTotal old.machine Program.init admissible ∧ old.RefinesOn new admissible

/-- The exact content of the contract for these deterministic programs. -/
theorem Program.refinesOn_iff {old new : Program} {A : Regs → Prop} :
    old.RefinesOn new A ↔
      FunctionRefines old.machine new.machine Program.init Program.init A ObsRefines ∧
      KeepsDivergence old.machine new.machine Program.init Program.init A :=
  behaviorRefines_iff

theorem Program.total_iff {old new : Program} {A : Regs → Prop} :
    old.Total new A ↔
      FunctionTotal old.machine new.machine Program.init Program.init A ObsRefines :=
  functionTotal_iff.symm

/-- The return part of the contract. -/
theorem Program.RefinesOn.returns {old new : Program} {A : Regs → Prop} (h : old.RefinesOn new A) :
    FunctionRefines old.machine new.machine Program.init Program.init A ObsRefines :=
  (Program.refinesOn_iff.mp h).1

theorem Program.Refines.returns {old new : Program} (h : old.Refines new) :
    FunctionRefines old.machine new.machine Program.init Program.init (fun _ => True) ObsRefines :=
  Program.RefinesOn.returns h

/-- The return part is enough if the old program does not diverge. -/
theorem Program.RefinesOn.of_returns {old new : Program} {A : Regs → Prop}
    (h : FunctionRefines old.machine new.machine Program.init Program.init A ObsRefines)
    (stops : ∀ z, A z → ¬ old.machine.Diverges (Program.init z)) : old.RefinesOn new A :=
  h.behavior stops

theorem Program.Refines.refl (p : Program) : p.Refines p :=
  BehaviorRefines.refl p.machine.nondet Program.init (fun _ => True) ObsRefines.refl

theorem Program.Refines.trans {a b c : Program} (h : a.Refines b) (g : b.Refines c) :
    a.Refines c :=
  BehaviorRefines.trans (Ma := a.machine.nondet) (Mb := b.machine.nondet)
    (Mc := c.machine.nondet) (R := ObsRefines) (R' := ObsRefines) (Q := ObsRefines)
    (fun _ _ _ => ObsRefines.trans) h g

/-! ## Local statements

A region or value-slice claim states `Rule.Valid`. It is the same contract, for
two machines that return all outputs of the rule in one step. Thus local and
function claims have one definition of refinement. -/

/-- The machine of one side. The state is the environment of the inputs. The
    observation is the joint value of all outputs. -/
def Rule.machine (r : Rule) (side : (o : Output) → Expr o.width) : Machine where
  State := Env
  Obs := (o : Output) → o ∈ r.outputs → Value o.width
  step e := .done fun o _ => (side o).eval e

theorem Rule.returns {r : Rule} {side : (o : Output) → Expr o.width} (e : Env) :
    (r.machine side).Returns e fun o _ => (side o).eval e :=
  Machine.Returns.of_step (M := r.machine side) rfl

/-- The local claim is the contract on each input that satisfies the guard. -/
theorem Rule.valid_iff (r : Rule) :
    r.Valid ↔ BehaviorRefines (r.machine Output.src).nondet (r.machine Output.dst).nondet
      (fun e : Env => e) (fun e => e) (fun e => e.Sound ∧ r.guard.holds e)
      (fun a b => ∀ o h, GMIR.Refines (a o h) (b o h)) := by
  constructor
  · intro valid
    refine FunctionRefines.behavior (Mo := r.machine Output.src) (Mn := r.machine Output.dst)
      (fun e ⟨sound, guard⟩ x hx => ?_) fun e _ d =>
        Machine.not_returns_of_diverges d (Rule.returns e)
    cases Machine.Returns.unique hx (Rule.returns e)
    exact ⟨_, Rule.returns e, fun o h => valid e sound guard o h⟩
  · intro h e sound guard o m
    obtain ⟨x, hx, rel⟩ := (behaviorRefines_iff.mp h).1 e ⟨sound, guard⟩ _ (Rule.returns e)
    cases Machine.Returns.unique hx (Rule.returns e)
    exact rel o m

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
