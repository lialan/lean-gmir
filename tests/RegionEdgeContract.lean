import GMIR

namespace EdgeChecks
open GMIR

def inputs : EntryContract := ⟨[(32, firstLocation)]⟩
def start : Regs := entryRegs [(32, firstLocation, 0x7fffffff)]
def before : List Inst :=
  [⟨32, 0, .input firstLocation⟩, ⟨32, 1, Flags.addNSW (.input 0) (.lit 1)⟩]
def after : Regs := pureExec before start
def mask : Inst := ⟨32, 2, .bin .and (.input 1) (.lit 255)⟩

example : EntryContract.Holds inputs start :=
  EntryContract.of_entryRegs inputs (xs := [(32, firstLocation, 0x7fffffff)]) (by decide)

-- Executing the branch delivers the very same register file.
example : (Block.mk before (.br 1 [])).exec start = .next ⟨1, after⟩ := rfl
example : after 32 0 = .val 0x7fffffff := rfl
example : after 32 1 = .poison := rfl
example : mask.e.eval after.env = .poison := rfl

-- Even overlapping PHIs read both incoming values before the first write.
def exchange : List Inst := [⟨32, 0, .input 1⟩, ⟨32, 1, .input 0⟩]

example (s : Regs) : transfer exchange s 32 0 = s 32 1 ∧ transfer exchange s 32 1 = s 32 0 :=
  ⟨rfl, rfl⟩

open GMIR.Machine GMIR.Bridge

-- The cut has no new Domain assumption. Each active or inactive lane keeps
-- the same mask bit at the second add, even for aliased registers.
example (m n : RegisterMapping) (a b : Machine.Add) (link : n.input = m.exit a.dst)
    (s : Source) (t : State) (h : Related m.input s t) :
    Exit n b (gAdd n b (gAdd m a s)) (observe (fun x => b.run (a.run x)) t) ∧
    (b.run (a.run t)).control.execMask = t.control.execMask :=
  ⟨addPair m n a b link h, rfl⟩

example (a : Machine.Add) (s : State) (onLane offLane : Lane)
    (active : s.control.active onLane = true) (inactive : s.control.active offLane = false) :
    let cut := a.run s
    (a.run cut).vgpr a.dst offLane = s.vgpr a.dst offLane ∧
    ((a.run cut).vgpr a.dst onLane).toNat =
      ((cut.vgpr a.lhs onLane).toNat + (cut.vgpr a.rhs onLane).toNat) % 2^32 :=
  ⟨(a.inactive (a.run s) offLane inactive).trans (a.inactive s offLane inactive),
   a.active (a.run s) onLane active⟩

example (s : State) :
    let c := { s.control with execMask := 1 }
    c.active 0 = true ∧ c.active 1 = false := ⟨rfl, rfl⟩

end EdgeChecks
