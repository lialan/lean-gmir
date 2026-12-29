import GMIR.Scalar

namespace GMIR

variable {w : Nat}

inductive Overflow where
  | uadd | sadd | usub | ssub | umul | smul

def Overflow.all : List Overflow := [.uadd,.sadd,.usub,.ssub,.umul,.smul]

def Overflow.name : Overflow → String
  | .uadd => "G_UADDO" | .sadd => "G_SADDO"
  | .usub => "G_USUBO" | .ssub => "G_SSUBO"
  | .umul => "G_UMULO" | .smul => "G_SMULO"

def Overflow.eval (op : Overflow) (a b : Value w) : Value w × Value 1 :=
  let pair (f : BitVec w → BitVec w → BitVec w) (g : BitVec w → BitVec w → Bool) :=
    (strict f a b, match a,b with
      | .val x, .val y => .val (BitVec.ofBool (g x y))
      | _, _ => .poison)
  match op with
  | .uadd => uaddo a b
  | .sadd => pair (· + ·) BitVec.saddOverflow
  | .usub => pair (· - ·) BitVec.usubOverflow
  | .ssub => pair (· - ·) BitVec.ssubOverflow
  | .umul => pair (· * ·) BitVec.umulOverflow
  | .smul => pair (· * ·) BitVec.smulOverflow

theorem uaddOverflow_zero (x : BitVec w) : x.uaddOverflow 0#w = false := by
  simp [BitVec.uaddOverflow, Nat.not_le.mpr x.isLt]

theorem saddOverflow_zero (x : BitVec w) : x.saddOverflow 0#w = false := by
  simp [BitVec.saddOverflow, Int.not_le.mpr (BitVec.toInt_lt (x := x)), Int.not_lt.mpr x.le_toInt]

theorem smulOverflow_zero (x : BitVec w) : x.smulOverflow 0#w = false := by
  have h : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
  simp [BitVec.smulOverflow, Int.not_le.mpr h, Int.le_of_lt h]

-- At narrow widths the bit pattern for two can denote zero or a negative number.
theorem smulOverflow_two (x : BitVec w) (h : (2#w).toInt = 2) :
    x.smulOverflow 2#w = x.saddOverflow x := by
  simp only [BitVec.smulOverflow, BitVec.saddOverflow, h, show x.toInt * 2 = x.toInt + x.toInt by omega]

theorem umulOverflow_two (x : BitVec w) (h : (2#w).toNat = 2) :
    x.umulOverflow 2#w = x.uaddOverflow x := by
  simp only [BitVec.umulOverflow, BitVec.uaddOverflow, h, Nat.mul_two]

theorem saddOverflow_comm (x y : BitVec w) : x.saddOverflow y = y.saddOverflow x := by
  simp only [BitVec.saddOverflow, Int.add_comm x.toInt y.toInt]

theorem Overflow.poison (op : Overflow) (x : Value w) :
    op.eval .poison x = (.poison,.poison) ∧ op.eval x .poison = (.poison,.poison) := by
  cases op <;> cases x <;> exact ⟨rfl,rfl⟩

def sat (w : Nat) (signed : Bool) (x : Int) : BitVec w :=
  let r : Int := 2^(w-1)
  let lo := if signed then -r else 0
  let hi := if signed then r-1 else 2*r-1
  BitVec.ofInt w (max lo (min x hi))

def polynomialProduct (x y : BitVec w) : Nat :=
  (List.range w).foldl (fun acc i =>
    if y.getLsbD i then acc ^^^ (x.toNat <<< i) else acc) 0

end GMIR
