import GMIR.Choices

open GMIR

-- The observer fixes the high byte. Both outputs must use one fill.
example (a b : BitVec 8) :
    (∃ fill : BitVec 16,
      let v := anyext (.val a) fill
      (bxor v (.val 0x1200), v) =
        (Value.val (a.setWidth 16), anyext (.val a) (b.setWidth 16 <<< 8))) ↔ b = 0x12 :=
  sharedXor a b

example (a b : BitVec 8) :
    (∃ fill : BitVec 16,
      let v := anyext (.val a) fill
      (resizeVal false (reverseVal true v), v) =
        (Value.val a, anyext (.val a) (b.setWidth 16 <<< 8))) ↔ a = b :=
  sharedSwap a b

example (a : BitVec 8) :
    ¬ ∃ fill, bxor (anyext (.val a) fill) (.val 0x1201#16) = .val (a.setWidth 16) :=
  badFill a
