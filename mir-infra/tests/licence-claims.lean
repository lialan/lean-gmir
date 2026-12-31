import GMIR

/-!
Extensions of a function that a driver could write. The flags permit only the ones with the result `true`.
-/

open GMIR RegionCore
open GMIR.Permit (Act extendsOK)

abbrev Entry := FPInst × Act

def copyOf (d s : Nat) : FPInst := .base (.det ⟨32, d, .input (n := 32) s⟩)
def number (d : Nat) (x : BitVec 32) : FPInst := .base (.det ⟨32, d, .lit x⟩)
def pick (d : Nat) : FPInst := .base (.pick 1 d)
def choice (d p x y : Nat) : FPInst :=
  .base (.det ⟨32, d, .select (.input (n := 1) p) (.input (n := 32) x) (.input (n := 32) y)⟩)
def flags (op : String) (l : List FPPermit) (d s : Nat) (f : FPFormat := .single) : FPInst := .mark (.hole ⟨op, l⟩ f) d s
def freeSign (d s : Nat) : FPInst := .mark (.flip .single) d s
def fma (d a b c : Nat) : FPInst := .wide (.fma .single) d a b c
def moded (op : FPArithOp) (d a b c : Nat) : FPInst := .wide (.moded .ieee .preserveSign (.arith op) .single) d a b c
/-- The result is poison if one of the two registers is a NaN. -/
def notNaN (d r s : Nat) : FPInst :=
  .base (.det ⟨32, d, .requireBit (.fpClass 1020 (.input (n := 32) r)) (.requireBit (.fpClass 1020 (.input (n := 32) s)) (.input s))⟩)

def returned : Nat := 3145736
def keep (l : List FPInst) : List Entry := l.map (·, .keep)
def added (l : List FPInst) : List Entry := l.map (·, .new)
def inputs : List Entry := keep [copyOf 0 1048576, copyOf 1 1048577, copyOf 2 1048578, copyOf 3 1048579]
def bitsOfOne : BitVec 32 := 0x3f800000

/-- The register 5 has the second expression `x` or the value 8195, and the function returns it. -/
def site (f : FPPermit) (x : Nat) : List Entry :=
  [(pick 131090, .new), (choice 5 131090 x 8195, .site f true), (copyOf returned 5, .keep)]

def accepted (l : List FPPermit) (e : List Entry) : Bool := extendsOK l [(32, returned)] (e.map (·.1)) (e.map (·.2))

/-- The registers 0 to 2 are x, y and z. The old function is `x * y + z`. -/
def fusedCase (second : List Entry) (x : Nat := 131073) (l : List FPPermit := [.contract]) : Bool :=
  accepted l (inputs ++ keep [.arith .mul .single 8192 0 1, flags "G_FMUL" [.contract] 8193 8192, copyOf 4 8193,
    .arith .add .single 8194 4 2, flags "G_FADD" [.contract] 8195 8194] ++ second ++ site .contract x)

/-- The old function is `x / y`. -/
def quotientCase (second : List Entry) (div : Nat → Nat → Nat → FPInst := .arith .div .single) : Bool :=
  accepted [.arcp] (inputs ++ keep [div 8192 0 1, flags "G_FDIV" [.arcp] 8195 8192] ++ second ++ site .arcp 131077)

def unitOver (c : BitVec 32 := bitsOfOne) (div : Nat → Nat → Nat → FPInst := .arith .div .single) : List Entry :=
  added [number 131072 c, div 131073 131072 1, flags "G_FDIV" [.arcp] 131074 131073]

/-- The old function is `(x + y) + z`. The first sum has the flags `l`. -/
def sumCase (l : List FPPermit) (second : List Entry) (x : Nat := 131073) : Bool :=
  accepted [.reassoc] (inputs ++ keep [.arith .add .single 8192 0 1, flags "G_FADD" l 8193 8192, copyOf 4 8193,
    .arith .add .single 8194 4 2, flags "G_FADD" [.reassoc] 8195 8194] ++ second ++ site .reassoc x)

/-- `x + (y + z)` -/
def otherSum : List Entry :=
  added [.arith .add .single 65536 1 2, flags "G_FADD" [.reassoc] 131072 65536, .arith .add .single 65537 0 131072,
    flags "G_FADD" [.reassoc] 131073 65537]

section Correct
example : fusedCase (added [fma 131072 0 1 2, flags "G_FMA" [.contract] 131073 131072]) = true := by decide +kernel
example : quotientCase (unitOver ++ added [.arith .mul .single 131076 0 131074, flags "G_FMUL" [.arcp] 131077 131076]) = true := by
  decide +kernel
example : sumCase [.reassoc] otherSum = true := by decide +kernel
end Correct

section FreeSign
/-! A result with a free sign of a zero. No instruction has `nsz`. -/
example : fusedCase (added [fma 131072 0 1 2, flags "G_FMA" [.contract] 131073 131072, freeSign 131075 131073]) 131075 = false := by
  decide +kernel
example : sumCase [.reassoc] (otherSum ++ added [freeSign 131075 131073]) 131075 = false := by decide +kernel
example : sumCase [.reassoc] (added [freeSign 131073 8195]) = false := by decide +kernel
/-! The free sign is behind another site. -/
example : quotientCase (unitOver ++ added [freeSign 131075 131074, .arith .mul .single 131080 131072 131074,
    flags "G_FMUL" [.arcp] 131081 131080, pick 131082] ++ [(choice 131083 131082 131081 131075, .site .arcp false)] ++
    added [.arith .mul .single 131076 0 131083, flags "G_FMUL" [.arcp] 131077 131076]) = false := by decide +kernel
end FreeSign

section Mode
/-! An arithmetic operation with a mode has three operands. The result is poison if the third one is poison. -/
def divide (d a b : Nat) : FPInst := moded .div d a b a
def modeCase (c : Nat) : Bool :=
  quotientCase (unitOver bitsOfOne divide ++ added [moded .mul 131076 0 131074 c, flags "G_FMUL" [.arcp] 131077 131076]) divide
example : modeCase 0 = true := by decide +kernel
example : modeCase 3 = false := by decide +kernel
end Mode

section BFloat
/-! The class test of 16 bits has the format `half`. So it is no test of a `bfloat` value. -/
def half (d s : Nat) : FPInst := .base (.det ⟨16, d, .input (n := 16) s⟩)
def tested (d : Nat) (l : List Nat) (s : Nat) : FPInst :=
  .base (.det ⟨16, d, l.foldr (fun r e => .requireBit (.fpClass 1020 (.input (n := 16) r)) e) (.input s)⟩)
def testedCase (f : FPFormat) : Bool :=
  extendsOK [.contract] [(16, returned)] (code.map (·.1)) (code.map (·.2))
where
  code : List Entry := keep [half 0 1048576, half 1 1048577, half 2 1048578,
      .arith .mul f 8192 0 1, tested 8196 [0, 1, 8192] 8192, flags "G_FMUL" [.contract] 8193 8196 f,
      .arith .add f 8194 8193 2, tested 8197 [8193, 2, 8194] 8194, flags "G_FADD" [.contract] 8195 8197 f] ++
    added [.wide (.fma f) 131072 0 1 2, tested 131074 [0, 1, 2, 131072] 131072, flags "G_FMA" [.contract] 131073 131074 f,
      pick 131090] ++
    [(.base (.det ⟨16, 5, .select (.input (n := 1) 131090) (.input (n := 16) 131073) (.input (n := 16) 8195)⟩), .site .contract true),
      (half returned 5, .keep)]
example : testedCase .half = true := by decide +kernel
example : testedCase .bfloat = false := by decide +kernel
end BFloat

section Others
/-! A factor and the addend are exchanged. -/
example : fusedCase (added [fma 131072 0 2 1, flags "G_FMA" [.contract] 131073 131072]) = false := by decide +kernel
/-! An operand has a second definition. -/
example : fusedCase (added [copyOf 2 1048579, fma 131072 0 1 2, flags "G_FMA" [.contract] 131073 131072]) = false := by decide +kernel
/-! The list has a flag that no site uses. -/
example : fusedCase (added [fma 131072 0 1 2, flags "G_FMA" [.contract] 131073 131072]) (l := [.contract, .reassoc]) = false := by
  decide +kernel
/-! The new instruction has a flag that the old ones do not have. -/
example : fusedCase (added [fma 131072 0 1 2, flags "G_FMA" [.contract, .arcp] 131073 131072]) = false := by decide +kernel
/-! The new instruction gives poison for a NaN, and the old ones have no `nnan`. -/
example : fusedCase (added [fma 131072 0 1 2, notNaN 131074 0 131072, flags "G_FMA" [.contract] 131073 131074]) = false := by
  decide +kernel
/-! The numerator is -1. -/
example : quotientCase (unitOver 0xbf800000 ++ added [.arith .mul .single 131076 0 131074,
    flags "G_FMUL" [.arcp] 131077 131076]) = false := by decide +kernel
/-! The inner sum does not have the flag. -/
example : sumCase [] otherSum = false := by decide +kernel
end Others

section ZeroSign
/-! `x - (y + z)` as `(x - y) - z`. With x = y = -0 and z = +0 the first one is -0 and the second one is +0. So each old
instruction needs `nsz`, which is a `flip` on each operand. -/
def subtractCase (first second : Bool) : Bool :=
  let args := fun (nsz : Bool) (d a b : Nat) => if nsz then [freeSign d a, freeSign (d + 1) b] else [copyOf d a, copyOf (d + 1) b]
  accepted [.reassoc] (inputs ++ keep (args first 8200 1 2 ++ [.arith .add .single 8192 8200 8201, flags "G_FADD" [.reassoc] 8193 8192,
      copyOf 4 8193] ++ args second 8202 0 4 ++ [.arith .sub .single 8194 8202 8203, flags "G_FSUB" [.reassoc] 8195 8194]) ++
    added [.arith .sub .single 65536 0 1, flags "G_FSUB" [.reassoc] 131072 65536, .arith .sub .single 65537 131072 2,
      flags "G_FSUB" [.reassoc] 131073 65537] ++ site .reassoc 131073)
example : subtractCase true true = true := by decide +kernel
example : subtractCase true false = false := by decide +kernel
example : subtractCase false true = false := by decide +kernel
example : subtractCase false false = false := by decide +kernel
end ZeroSign

section Exchange
/-! The order of the factors has no effect on the set of fusions. -/
example : fusedCase (added [fma 131072 1 0 2, flags "G_FMA" [.contract] 131073 131072]) = true := by decide +kernel
/-! Only a commutative operation has a second order. A `G_FMA` can exchange its factors, and the addend stays. -/
example : (FPInst.arith .add .single 0 1 2).exchange = .arith .add .single 0 2 1 := rfl
example : (FPInst.arith .sub .single 0 1 2).exchange = .arith .sub .single 0 1 2 := rfl
example : (FPInst.arith .div .single 0 1 2).exchange = .arith .div .single 0 1 2 := rfl
example : (FPInst.wide (.fma .single) 0 1 2 3).exchange = .wide (.fma .single) 0 2 1 3 := rfl
example : (FPInst.wide (.moded .preserveSign .ieee (.arith .sub) .single) 0 1 2 1).exchange =
    .wide (.moded .preserveSign .ieee (.arith .sub) .single) 0 1 2 1 := rfl
end Exchange

run_cmd IO.println "LICENCE_CLAIMS_CHECKED"
