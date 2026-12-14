import Std

namespace GMIR

/-- Poison is a value in the scalar fragment. No admitted opcode has immediate UB. -/
inductive Value (w : Nat) where
  | val (bits : BitVec w)
  | poison
  deriving DecidableEq, Repr

variable {w : Nat}

def Refines : Value w → Value w → Prop
  | .poison, _ => True
  | .val a, .val b => a = b
  | .val _, .poison => False

def PairRefines {v : Nat} (s t : Value w × Value v) : Prop :=
  Refines s.1 t.1 ∧ Refines s.2 t.2

structure Facts (w : Nat) where
  zero : BitVec w
  one : BitVec w
  deriving Repr

def Facts.Contains (f : Facts w) (x : Value w) : Prop :=
  f.zero &&& f.one = 0 ∧
  match x with
  | .poison => True
  | .val a => a &&& f.zero = 0 ∧ a &&& f.one = f.one

def strict (op : BitVec w → BitVec w → BitVec w) : Value w → Value w → Value w
  | .val a, .val b => .val (op a b)
  | _, _ => .poison

def band : Value w → Value w → Value w := strict (· &&& ·)
def bor : Value w → Value w → Value w := strict (· ||| ·)
def bxor : Value w → Value w → Value w := strict (· ^^^ ·)
def add : Value w → Value w → Value w := strict (· + ·)
def sub : Value w → Value w → Value w := strict (· - ·)

def uaddo (a b : Value w) : Value w × Value 1 :=
  (add a b, match a, b with
            | .val x, .val y => .val (BitVec.ofBool (x.uaddOverflow y))
            | _, _ => .poison)

/-- An arbitrary stable choice at this definition, reused by all its reads. -/
def freeze (x : Value w) (choice : BitVec w) : Value w :=
  match x with
  | .poison => .val choice
  | .val v => .val v

def anyext {v : Nat} (x : Value w) (choice : BitVec v) : Value v :=
  match x with
  | .poison => .poison
  | .val a => .val (a.setWidth v ||| (choice &&& ~~~((BitVec.allOnes w).setWidth v)))

end GMIR
