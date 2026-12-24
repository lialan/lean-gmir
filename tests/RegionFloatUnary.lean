import GMIR.FPCompare

/-! 29D09. The finite domain contains each possible operand exactly once.
The kernel proves coverage and uniqueness. The class, negation and absolute
value comparisons and counts below are an execution audit using #eval. -/

open GMIR
namespace FloatUnary

def domain := List.finRange (2 ^ 16)

theorem complete (x : BitVec 16) : x.toFin ∈ domain := by
  exact List.mem_finRange x.toFin

theorem unique : domain.Nodup := List.nodup_finRange _

/-- An independent decode by fields, in the order of LLVM's FPClassTest bits. -/
def index (fraction n : Nat) : Nat :=
  let negative := n ≥ 32768
  let e := n / 2 ^ fraction % 2 ^ (15 - fraction)
  let m := n % 2 ^ fraction
  if e + 1 = 2 ^ (15 - fraction) then
    if m = 0 then if negative then 2 else 9
    else if 2 * m < 2 ^ fraction then 0 else 1
  else if e ≠ 0 then if negative then 3 else 8
  else if m ≠ 0 then if negative then 4 else 7
  else if negative then 5 else 6

def audit (bf : Bool) : IO Unit := do
  let mut counts := Array.replicate 10 0
  let mut errors := 0
  for i in domain do
    let x : BitVec 16 := ⟨i⟩
    let k := index (if bf then 7 else 10) i.val
    let cls := if bf then FPBits.classBit (FPBits.widened x) else FPBits.classBit x
    let neg := BitVec.ofNat 16 (i.val + 32768)
    let mag := BitVec.ofNat 16 (i.val % 32768)
    if cls != 2 ^ k || FPBits.signOp true (.val x) != .val neg ||
        FPBits.signOp false (.val x) != .val mag then
      errors := errors + 1
    counts := counts.modify k (· + 1)
  let name := if bf then "bf16" else "f16"
  IO.println s!"{name} {counts} differences {errors}"
  unless errors == 0 && counts.toList.sum == 65536 do
    throw (IO.userError name)

#eval audit false
#eval audit true

end FloatUnary
