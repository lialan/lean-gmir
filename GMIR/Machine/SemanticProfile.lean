import Std

namespace GMIR.Machine

/-! One ready gfx1250 Wave32 with bank zero and EXEC contained in the VGPR
write mask. The fragment contains only whole, unmodified VOP2 VGPR operands.
The lane index is a hardware work-item, independent of the GMIR value width. -/

abbrev Lane := Fin 32
abbrev Reg := Fin 256
abbrev Word := BitVec 32

/-- The only accepted instruction form. A repeated operand reads the same cell. -/
structure Add where
  dst : Reg
  lhs : Reg
  rhs : Reg

/-- A partial description never defaults to the supported target or operand mapping.
The opcode denotes the complete bare register form, including its implicit EXEC use. -/
def resolve (cpu : String) (wave : Nat) (opcode : String) (mapping : Option Add) :
    Except String Add := do
  unless cpu == "gfx1250" && wave == 32 do
    throw "UNSUPPORTED: expected gfx1250 Wave32"
  unless opcode == "V_ADD_U32_e32" do
    throw "UNSUPPORTED: expected an unmodified no-carry VGPR add"
  let some a := mapping | throw "UNSUPPORTED: missing register mapping"
  return a

end GMIR.Machine
