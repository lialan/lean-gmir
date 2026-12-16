import GMIR.FloatingFold

namespace GMIR.BFloat

/-- Keep the upper half of binary32 with ties rounded to even. The final
    truncation discards any carry out of the 32-bit addition. -/
def round (x : BitVec 32) : BitVec 16 :=
  BitVec.ofNat 16 ((x.toNat + 0x7fff + x.toNat / 65536 % 2) / 65536)

def truncate (x : BitVec 32) : BitVec 16 :=
  if FloatingFold.nan x then (FloatingFold.quiet x >>> 16).setWidth 16 else round x

/-- AArch64 arithmetic on extended bfloat16 operands produces quiet NaNs.
    Both the preferred NaN and quieted input payloads have zero low bits. -/
theorem skipNaN (x : BitVec 32)
    (h : FloatingFold.nan x → x.toNat % 65536 = 0 ∧ FloatingFold.quiet x = x) :
    truncate x = round x := by
  unfold truncate
  split
  · rename_i hn
    obtain ⟨hz, hq⟩ := h hn
    rw [hq]
    apply BitVec.eq_of_toNat_eq
    simp [round, Nat.shiftRight_eq_div_pow]
    congr 1
    omega
  · rfl

/-- Rounding to odd at bit 8 keeps exact multiples of 512 and maps the
    interior of each 512-wide interval to its midpoint, including negatives. -/
def odd (n : Int) : Int :=
  n / 512 * 512 + if n % 512 = 0 then 0 else 256

/-- Rounding to the nearest multiple of twice the half spacing, ties to even. -/
def nearest (n half : Int) : Int :=
  let q := n / (2 * half)
  let r := n % (2 * half)
  if r > half ∨ (r = half ∧ q % 2 = 1) then q + 1 else q

theorem oddPreserves (n : Int) (shift : Nat) (h : 17 ≤ shift) (k : shift ≤ 24) :
    nearest (odd n) (2^(shift-1)) = nearest n (2^(shift-1)) := by
  have hs : shift = 17 ∨ shift = 18 ∨ shift = 19 ∨ shift = 20 ∨
      shift = 21 ∨ shift = 22 ∨ shift = 23 ∨ shift = 24 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [odd, nearest] <;> split <;> split <;> split <;> omega

/-- The low byte and carry determine bit 8. Higher bits pass through OR. -/
def sticky (x : Nat) := x ||| ((x &&& 2^8 - 1) + 255)

theorem stickyBit (x : Nat) :
    sticky x / 256 * 256 = (odd x).toNat := by
  have low : ∀ i : Fin 512, sticky i.val / 256 = if i.val = 0 then 0 else 1 :=
    by decide +kernel
  have h₁ : sticky x % 512 = sticky (x % 512) := by
    unfold sticky
    rw [show (512 : Nat) = 2^9 from rfl, Nat.or_mod_two_pow]
    simp only [Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^9)]
    rw [Nat.mod_eq_of_lt (by omega : x % 2^8 + 255 < 2^9)]
  have h₂ : sticky x / 512 = x / 512 := by
    unfold sticky
    rw [show (512 : Nat) = 2^9 from rfl, Nat.or_div_two_pow,
        Nat.and_two_pow_sub_one_eq_mod, Nat.div_eq_of_lt (by omega : x % 2^8 + 255 < 2^9),
        Nat.or_zero]
  have h₃ := low ⟨x % 512, by omega⟩
  simp only [← h₁] at h₃
  unfold odd
  split <;> split at h₃ <;> omega

end GMIR.BFloat
