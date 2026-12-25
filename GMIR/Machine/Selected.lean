import GMIR.Bridge.GMIRToMachine
import GMIR.Machine.Renaming
import Lean.Data.Json

/-! A single selected SSA block at the physical COPY boundary. The importer resolves
the two SSA uses through their definitions and the result through its unique output
COPY. Every other output COPY must be the identity. A temporary has no architectural
location. SI_RETURN names the same logical continuation on both sides. -/

namespace GMIR.Machine.Selected
open Bridge

/-- Inline scalar constants only. WRITELANE has a tied destination and ignores EXEC.
The scalar comparison defines SCC independently of EXEC. -/
inductive Suffix where
  | done
  | writeLane (dst : Reg) (value : Word) (lane : Lane)
  | compare (lhs rhs : Word)

structure Code where
  op : Add
  suffix : Suffix

/-- PC already names the continuation after the mapped add. The suffix belongs to
the same block, with no further exit or branch. This is not a byte layout of MIR. -/
def Code.run (p : Code) (s : State) : State :=
  let t := p.op.run s
  match p.suffix with
  | .done => t
  | .writeLane dst value lane =>
      { t with vgpr := fun r l => if r = dst ∧ l = lane then value else t.vgpr r l }
  | .compare x y => { t with control := { t.control with scc := x == y } }

/-- Canonical logical IDs after SSA copy propagation. No MIR number is reserved. -/
def mapping : RegisterMapping where
  input := Fin.val
  result := 256
  distinct := fun _ _ h => Fin.ext h
  fresh := fun r => Nat.ne_of_lt r.isLt

/-- After resolving COPYs, one GMIR instruction remains. The same operand
register in both positions gives one shared entry value. -/
def instruction (a : Add) : Inst :=
  ⟨32, mapping.result, .bin .add (.input (mapping.input a.lhs)) (.input (mapping.input a.rhs))⟩

def outputs (a : Add) (rs : List Reg) : List (Nat × Nat) :=
  rs.map fun r => (32, mapping.exit a.dst r)

def program (a : Add) (rs : List Reg) : Program :=
  ⟨[⟨[instruction a], .ret "SI_RETURN" (outputs a rs)⟩], by rfl⟩

/-- Exact return of the imported scalar program on every executing work-item,
for any ordered list of physical outputs. Nonexecuting items stay at entry. -/
theorem step (a : Add) (rs : List Reg) (s : Source) (l : Lane)
    (active : s.control.active l = true) :
    (program a rs).step (Program.init (s.regs l)) =
      (Jump.ret "SI_RETURN" (outputs a rs)).exec ((gAdd mapping a s).regs l) := by
  simp only [gAdd, active, ↓reduceIte]
  rfl

def source (a : Add) (s : Source) : Source :=
  { s with
    regs := fun l =>
      if s.control.active l then (execInsts [instruction a] (s.regs l)).get (by rfl)
      else (s.regs l).set 32 mapping.result (s.regs l 32 (mapping.input a.dst))
    control := s.control.fallThrough }

theorem source_eq (a : Add) : source a = gAdd mapping a := by
  funext s
  unfold source gAdd
  congr 1
  funext l
  cases h : s.control.active l <;> rfl

def Lowering (a : Add) (b : Code) : Prop :=
  RegionCore.BehaviorRefines (block (source a)).nondet (block (observe b.run)).nondet
    Prod.fst Prod.snd (Entry mapping) (Exit mapping a)

def Preserved (a b : Code) : Prop :=
  RegionCore.BehaviorRefines (block a.run).nondet (block b.run).nondet id id (fun _ => True) Eq

theorem lower (a : Add) : Lowering a ⟨a, .done⟩ := by
  rw [Lowering, source_eq]
  exact add_refines mapping a

theorem preserve (a : Code) : Preserved a a :=
  (block_iff _ _ _ _ _ _).mpr fun _ _ => rfl

/-- A solver model assigns one hardware work-item. Extend its values uniformly
to a complete register file. The remaining frame can be the same on both sides. -/
structure Witness where
  mask : Word
  scc : Bool
  values : List (Reg × Word)
  reg : Reg
  lane : Lane

def Witness.state (w : Witness) : State where
  vgpr r _ := (w.values.lookup r).getD 0
  control := ⟨fun _ => 0, w.mask, 0, w.scc, 0, 0⟩
  memory := ⟨fun _ _ => 0, fun _ _ => 0⟩

def Witness.source (w : Witness) : Source where
  regs l n i := .val ((w.state.vgpr (Fin.ofNat 256 i) l).setWidth n)
  control := w.state.control
  memory := ⟨fun _ _ => .val 0, fun _ _ => 0⟩

theorem legal (w : Witness) : Entry mapping (w.source, w.state) := by
  refine ⟨(by intro r l h; cases h), ⟨?_, ⟨rfl, fun _ _ => rfl⟩, rfl⟩⟩
  intro r l
  simp [Witness.source, mapping, Fin.ofNat, Nat.mod_eq_of_lt r.isLt, Concretizes]

def Witness.read (w : Witness) (s : State) := (s.vgpr w.reg w.lane, s.control.scc)

def Separates (a b : Code) (w : Witness) : Bool :=
  w.read (a.run w.state) != w.read (b.run w.state)

theorem wrong (a b : Code) (w : Witness) (h : Separates a b w) : ¬ Preserved a b := by
  intro ok
  have same : a.run w.state = b.run w.state := (block_iff _ _ _ _ _ _).mp ok w.state trivial
  simp [Separates, same] at h

/-- The source observation has no poison at any physical location. Hence a
difference in a concrete cell really separates the two related executions. -/
theorem wrongLowering (a : Add) (b : Code) (w : Witness) (h : Separates ⟨a, .done⟩ b w) :
    ¬ Lowering a b := by
  rw [Lowering, source_eq]
  intro ok
  have bad := (block_iff _ _ _ _ _ _).mp ok _ (legal w)
  have good := add_related mapping a (legal w).2
  have cell := bad.1.regs w.reg w.lane
  have orig := good.1.regs w.reg w.lane
  have defined (r : Reg) (l : Lane) :
      w.source.regs l 32 (mapping.input r) = .val (w.state.vgpr r l) := by
    simp [Witness.source, mapping, Fin.ofNat, Nat.mod_eq_of_lt r.isLt]
  have same : (a.run w.state).vgpr w.reg w.lane = (b.run w.state).vgpr w.reg w.lane := by
    by_cases hr : w.reg = a.dst
    · rw [hr]
      simp only [RegisterMapping.exit, hr, ↓reduceIte, gAdd, Regs.set_same, defined, observe] at cell orig
      cases active : w.source.control.active w.lane <;>
        simp [active, add, strict, Concretizes] at cell orig <;> exact orig.symm.trans cell
    · simp only [RegisterMapping.exit, hr, ↓reduceIte, gAdd, observe] at cell orig
      rw [Regs.set_other _ _ _ _ _ _ (fun h' => mapping.fresh w.reg h'.2), defined] at cell orig
      exact Eq.trans (Eq.symm orig) cell
  have ctrl : (a.run w.state).control = (b.run w.state).control :=
    good.1.control.symm.trans bad.1.control
  simp [Separates, Witness.read, show (Code.mk a .done).run w.state = a.run w.state from rfl,
    same, ctrl] at h

def Code.json (p : Code) : Lean.Json :=
  Lean.toJson ([p.op.dst.val, p.op.lhs.val, p.op.rhs.val] ++ match p.suffix with
    | .done => []
    | .writeLane r x l => [r.val, x.toNat, l.val]
    | .compare x y => [x.toNat, y.toNat])

end GMIR.Machine.Selected
