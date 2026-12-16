import GMIR.Med3

namespace GMIR.AMDGPU

/-- Model the packed conversion by an arbitrary pair of result bytes. The
    converter overwrites one word and preserves the other word of VDstIn. -/
def pack (high : Bool) (old : BitVec 32) (bytes : BitVec 16) : BitVec 32 :=
  if high then (old &&& 0xffff) ||| (bytes.zeroExtend 32 <<< 16)
  else (old &&& 0xffff0000) ||| bytes.zeroExtend 32

theorem packedMask (high ones : Bool) (bytes : BitVec 16) (z : BitVec 32) :
    let mask : BitVec 32 := if high then 0xffff else 0xffff0000
    let result := pack high (if ones then -1 else 0) bytes
    if ones then ((z &&& ~~~mask) ||| result) = (z ||| result)
    else ((z ||| mask) &&& result) = (z &&& result) := by
  cases high <;> cases ones <;> simp [pack]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [show 65535#32 = (BitVec.allOnes 16).setWidth 32 by rfl,
      show 4294901760#32 = ~~~((BitVec.allOnes 16).setWidth 32) by rfl,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    grind

/-- A virtual SGPR reads the captured value even after the physical SP moves. -/
inductive SavedSP where
  | physical
  | captured (sp : BitVec 32)

def SavedSP.read (reg : SavedSP) (current : BitVec 32) :=
  match reg with
  | .physical => current
  | .captured sp => sp

/-- Observe both the private pointer returned by stacksave and the wave
    offset written by stackrestore. A virtual register permits direct reuse. -/
def saveRestore (shift : Nat) (reg : SavedSP) (before after : BitVec 32) :=
  let saved := reg.read before >>> shift
  (saved, match reg with
    | .captured _ => reg.read after
    | .physical => saved <<< shift)

theorem stackCapture (shift : Nat) (before after : BitVec 32)
    (aligned : before &&& (BitVec.allOnes shift).setWidth 32 = 0) :
    saveRestore shift (.captured before) before after = (before >>> shift, before) ∧
    saveRestore shift .physical before after = (before >>> shift, before) := by
  simp [saveRestore, SavedSP.read]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun x : BitVec 32 => x.getLsbD i) aligned
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] at h ⊢
  grind

theorem staleRead : SavedSP.physical.read 128 ≠ (SavedSP.captured 64).read 128 := by
  decide

theorem med3Nnan (x : BitVec 32) :
    Refines (Med3.maxMin true x 0x40000000 0x40800000)
      (Med3.median x 0x40000000 0x40800000) :=
  Med3.guarded true x _ _ (by decide) (.inl rfl)

end GMIR.AMDGPU
