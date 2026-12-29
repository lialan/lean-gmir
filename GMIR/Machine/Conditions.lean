import GMIR.FPBits

namespace GMIR.Machine.Conditions

/-- AArch64 scalar booleans use zero or one in a W register. -/
def word (b : Bool) : BitVec 32 := if b then 1 else 0

structure NZCV where
  n : Bool
  z : Bool
  c : Bool
  v : Bool

/-- FCMP with exceptions masked and subnormals preserved. The unordered
    case sets both C and V, even for a signaling NaN. -/
def fcmp (order : Nat) : NZCV :=
  match order with
  | 1 => ⟨false, true, true, false⟩
  | 2 => ⟨false, false, true, false⟩
  | 4 => ⟨true, false, false, false⟩
  | _ => ⟨false, false, true, true⟩

def subs (x y : BitVec 32) : NZCV :=
  let d := x - y
  ⟨d.msb, x == y, !(x.ult y), x.msb != y.msb && x.msb != d.msb⟩

def ands (d : BitVec 32) : NZCV := ⟨d.msb, d == 0, false, false⟩

def holds (f : NZCV) (cc : Nat) : Bool :=
  match cc with
  | 0 => f.z
  | 1 => !f.z
  | 2 => f.c
  | 3 => !f.c
  | 4 => f.n
  | 5 => !f.n
  | 6 => f.v
  | 7 => !f.v
  | 8 => f.c && !f.z
  | 9 => !f.c || f.z
  | 10 => f.n == f.v
  | 11 => f.n != f.v
  | 12 => !f.z && f.n == f.v
  | 13 => f.z || f.n != f.v
  | _ => true

/-- Expand the eight immediate bits of FMOV to binary32 or binary64. -/
def fmov (w imm : Nat) : BitVec w :=
  let frac := if w == 32 then 23 else 52
  let exp := (if imm.testBit 6 then 2^(w-frac-2) - 4 else 2^(w-frac-2))
  BitVec.ofNat w (imm / 128 * 2^(w-1) + exp * 2^frac + imm % 64 * 2^(frac-4))

/-- OEQ is symmetric, including signed zeros and unordered operands. -/
theorem swapEq {w} (x y : BitVec w) :
    (FPBits.orderBit x y &&& 1 != 0) = (FPBits.orderBit y x &&& 1 != 0) := by
  simp only [FPBits.orderBit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  repeat' first | rfl | split
  all_goals grind

abbrev Input := Nat → BitVec 64
abbrev Program := Input → List (BitVec 64)

def agrees (a b : Program) := ∀ input, a input = b input

/-- Sparse probes include signed zero, signaling and quiet NaNs, and a
    noncanonical word whose low bit is clear. Failure proves nothing. -/
def probe (a b : Program) (inputs : List Nat) : Input :=
  let values : List (BitVec 64) := [0, 1, 2, 0x80000000, 0x7f800001, 0x7fc00000,
    0x8000000000000000, 0x7ff0000000000001, 0x7ff8000000000000]
  let states := inputs.flatMap fun i => values.map fun v =>
    fun j => if i == j then v else BitVec.ofNat 64 (j+1)
  (states.find? fun s => a s != b s).getD (fun _ => 0)

theorem mismatch (a b : Program) (i : Input) (h : a i ≠ b i) : ¬ agrees a b :=
  fun eq => h (eq i)

end GMIR.Machine.Conditions
