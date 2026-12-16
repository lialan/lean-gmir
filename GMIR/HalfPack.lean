import Std

namespace GMIR.HalfPack

private def pair (a b : BitVec 32) :=
  (a &&& 65535#32) ||| ((b &&& 65535#32) <<< 16)

private theorem packed (a b : BitVec 32) :
    pair a b = b.setWidth 16 ++ a.setWidth 16 := by
  have mask (x : BitVec 32) : x &&& 65535#32 = (x.setWidth 16).setWidth 32 := by
    rw [BitVec.setWidth_eq_append (show 16 ≤ 32 by decide)]
    exact BitVec.and_setWidth_allOnes 16 16 x
  unfold pair
  rw [mask, mask, BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  rfl

/-- The high halfword is a witness for the source ANYEXT. The bitcast
    preserves all half and bfloat payloads, including signaling NaNs. -/
theorem three (a b c : BitVec 32) :
    pair c 0 ++ pair a b =
      (0#16 ++ c.setWidth 16) ++ (b.setWidth 16 ++ a.setWidth 16) := by
  simp [packed]

/-- Truncating the three doublewords drops the entire implicit definition,
    independently of the chosen padding bits. -/
theorem five (a b c d e : BitVec 32) (pad : BitVec 64) :
    (pad ++ (pair 0 0 ++ pair e 0) ++ (pair c d ++ pair a b)).setWidth 96 =
      (0#16 ++ e.setWidth 16) ++ ((d.setWidth 16 ++ c.setWidth 16) ++
        (b.setWidth 16 ++ a.setWidth 16)) := by
  rw [BitVec.setWidth_append (v := 64) (w := 128)]
  simp [packed, BitVec.setWidth_append (v := 64) (w := 64),
    BitVec.setWidth_append (v := 32) (w := 32)]

end GMIR.HalfPack
