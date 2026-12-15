import GMIR.Choices
import Lean.Data.Json

open Lean GMIR

/-- Enumerate every admissible source fill for a defined input byte.
    An outside observer fixes the fill to the high byte of its observation. -/
def probe (a : BitVec 8) : IO Json := do
  let mut literal := #[]
  let mut swap := #[]
  let mut broken := #[]
  for i in [:256] do
    let fill := BitVec.ofNat 16 (i * 256)
    let v := anyext (.val a) fill
    let .val _ := v | throw (IO.userError "unexpected poison")
    let target : Value 16 := .val (a.setWidth 16)
    if bxor v (.val 0x1200) == target then literal := literal.push i
    if bxor v (.val 0x1201) == target then broken := broken.push i
    if (resizeVal false (reverseVal true v) : Value 8) == .val a then swap := swap.push i
  return Json.mkObj [("literal", toJson literal), ("bswap", toJson swap), ("broken", toJson broken)]

def main : IO Unit := do
  for i in [:256] do
    IO.println (← probe (BitVec.ofNat 8 i)).compress
