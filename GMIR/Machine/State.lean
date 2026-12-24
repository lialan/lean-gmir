import GMIR.Machine.SemanticProfile

namespace GMIR.Machine

/-- Ordinary SGPRs and the implicit state. MODE includes the FP controls.
PC is the byte address of the current instruction. -/
structure Control where
  sgpr : Fin 102 → Word
  execMask : BitVec 32
  vcc : BitVec 32
  scc : Bool
  pc : BitVec 64
  fpMode : BitVec 32

/-- The sequential store and address-space indices of GMIR.MemoryState. -/
structure Memory where
  bytes : Nat → Nat → BitVec 8
  access : Nat → Nat → Nat

structure State where
  vgpr : Reg → Lane → Word
  memory : Memory
  control : Control

def Control.fallThrough (c : Control) : Control := { c with pc := c.pc + 4 }

def Control.active (c : Control) (l : Lane) : Bool := c.execMask.getLsbD l.val

end GMIR.Machine
