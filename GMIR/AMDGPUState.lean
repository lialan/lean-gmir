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

/-- An opaque memory transition returns a word and the new memory.
    The observable event includes the operation, address space, byte
    address and GDS size. M0 and SCC are dead after selection. -/
structure DSEvent where
  append : Bool
  gds : Bool
  address : BitVec 16
  size : BitVec 16

def selectedDS (append gds : Bool) (offset : BitVec 16) (m0 : BitVec 32) : DSEvent :=
  if gds then ⟨append, true, m0.extractLsb' 16 16, m0.setWidth 16⟩
  else ⟨append, false, offset, 0⟩

theorem lds (append init : Bool) (address offset : Nat)
    (ok : address < 65536 ∧ address % 4 = 0 ∧ offset = address)
    (State : Type) (run : DSEvent → State → BitVec 32 × State)
    (m0 : BitVec 32) (s : State) :
    address < 65536 ∧ address % 4 = 0 ∧
    run ⟨append, false, BitVec.ofNat 16 address, 0⟩ s =
      run (selectedDS append false (BitVec.ofNat 16 offset) (if init then -1 else m0)) s := by
  rw [ok.2.2]
  exact ⟨ok.1, ok.2.1, rfl⟩

def packM0 (address size : BitVec 16) : BitVec 32 :=
  (address.setWidth 32 <<< 16) ||| size.setWidth 32

theorem gds (append : Bool) (size address : BitVec 16)
    (State : Type) (run : DSEvent → State → BitVec 32 × State) (s : State) :
    run ⟨append, true, address, size⟩ s =
      run (selectedDS append true 0 (packM0 address size)) s := by
  have eq : packM0 address size = address ++ size := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [packM0, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    grind
  rw [eq]
  have hi : (address ++ size).extractLsb' 16 16 = address := by
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    grind
  have lo : (address ++ size).setWidth 16 = size := BitVec.setWidth_append_eq_right
  simp [selectedDS, hi, lo]

theorem constantGDS (append : Bool) (size address : BitVec 16) (m0 : BitVec 32)
    (packed : m0 = packM0 address size)
    (State : Type) (run : DSEvent → State → BitVec 32 × State) (s : State) :
    run ⟨append, true, address, size⟩ s = run (selectedDS append true 0 m0) s := by
  rw [packed]
  exact gds _ _ _ State run s

end GMIR.AMDGPU
