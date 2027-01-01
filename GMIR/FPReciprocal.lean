import GMIR.FloatingFold
import GMIR.Choice

/-!
The approximate reciprocal of AMDGPU, `G_AMDGPU_RCP_IFLAG`.

LLVM gives these facts at the pin:

* The result can have an error of 1 ulp (AMDGPUCodeGenPrepare.cpp, `expandDivRemToFloatImpl` and `optimizeWithRcp`).
* The result is exact if the rounded reciprocal is 1 (AMDGPUBaseInfo.cpp, `evaluateRcp`, which `performRcpCombine` uses
  for this operation).

LLVM does not give the value that the device selects. So a site can have each result in the limit, and two sites with one
operand can have different results. The set contains the value of the device. Thus the model is for the new side only, and it
gives a proof but no counterexample.

An operand outside the range of `ordinary` is negative, a NaN, infinite, zero, denormal or so large that the reciprocal can be
denormal. Then each number is a permitted result, because no proof needs a smaller set.
-/

namespace GMIR
open FloatingFold

namespace Reciprocal

def one : BitVec 32 := 0x3f800000#32

/-- The correctly rounded reciprocal. -/
def nearest (x : BitVec 32) : BitVec 32 := (binary "FDIV" 1 one x).1

/-- From 2^-126 to 2^125. The reciprocal is a normal number. -/
def ordinary (x : BitVec 32) : Bool := decide (0x00800000 ≤ x.toNat ∧ x.toNat ≤ 0x7e000000)

/-- `|c * x - 1| ≤ ulp * x` in units of the smallest denormal number. The ulp is the one of the rounded reciprocal. -/
def near (x c : BitVec 32) : Bool :=
  let product := units c * units x
  let unit := scale 32 * scale 32
  !c.msb && decide ((product - unit) + (unit - product) ≤ 2 ^ ((nearest x).toNat / 2 ^ 23 - 1) * units x)

/-- The choice number is the result if it is a permitted one. -/
def run (x n : Nat) : Nat :=
  let a := BitVec.ofNat 32 x
  if ordinary a then
    if nearest a ≠ one ∧ near a (BitVec.ofNat 32 n) then n else (nearest a).toNat
  else n

/-- For 3 the two numbers next to the exact reciprocal are permitted, and no others. -/
example : nearest 0x40400000#32 = 0x3eaaaaab#32 ∧ near 0x40400000#32 0x3eaaaaaa#32 ∧ near 0x40400000#32 0x3eaaaaab#32 ∧
    ¬ near 0x40400000#32 0x3eaaaaa9#32 ∧ ¬ near 0x40400000#32 0x3eaaaaac#32 ∧ ¬ near 0x40400000#32 0xbeaaaaab#32 ∧
    ¬ near 0x40400000#32 0x7f800000#32 := by decide +kernel

theorem run_one (n : Nat) : run one.toNat n = one.toNat := by
  have h : ordinary (BitVec.ofNat 32 one.toNat) = true ∧ nearest (BitVec.ofNat 32 one.toNat) = one := by decide +kernel
  simp only [run, h.1, h.2, ne_eq, not_true_eq_false, false_and, ite_true, ite_false]

/-- The one constant operand with a result that does not depend on the choice. -/
theorem exact_site {x : Value 32} {n : Nat} (h : x = .val one) : siteValue 32 run n x = .val one := by
  subst h
  rw [siteValue, run_one]
  rfl

/-- The rounded reciprocal is a permitted result for each ordinary operand. -/
theorem run_nearest {x : BitVec 32} (h : ordinary x = true) : run x.toNat (nearest x).toNat = (nearest x).toNat := by
  simp only [run, BitVec.ofNat_toNat, BitVec.setWidth_eq, h, ite_self]

end Reciprocal
end GMIR
