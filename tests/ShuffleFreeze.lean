import Std.Tactic.BVDecide

/-! A shuffle and a freeze, from LLVM 338731e791. A program generated the text.
Each x is a 16-bit input lane, p its poison flag and c an arbitrary freeze choice.
Lane zero occupies the low bits. Only defined source lanes constrain the result.
The generator requires frozen inputs and in-range shifts before using total bitvectors.
-/

namespace ShuffleFreeze
set_option linter.unusedVariables false

theorem shufflevector_v2s16_v2s16_0_undef
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v3 := (if p1 then c0 else x1) ++
    (if p0 then c1 else x0)
  let v10 := v3 >>> 0
  let v12 := v10 &&& (65535 : BitVec 32)
  let v15 := (0 : BitVec 32) <<< 16
  let v11 := v12 ||| v15
  (p0 = false → BitVec.extractLsb' 0 16 v11 = x0) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_undef_0
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v4 := (if p1 then c0 else x1) ++
    (if p0 then c1 else x0)
  let v10 := v4 >>> 0
  let v13 := v10 &&& (65535 : BitVec 32)
  let v15 := v13 <<< 16
  let v11 := (0 : BitVec 32) ||| v15
  (p0 = false → BitVec.extractLsb' 16 16 v11 = x0) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_0_1
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v3 := (if p1 then c0 else x1) ++
    (if p0 then c1 else x0)
  let v15 := v3 >>> 0
  let v11 := v3 >>> 16
  let v17 := v15 &&& (65535 : BitVec 32)
  let v19 := v11 <<< 16
  let v16 := v17 ||| v19
  (p0 = false → BitVec.extractLsb' 0 16 v16 = x0) ∧
  (p1 = false → BitVec.extractLsb' 16 16 v16 = x1) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_1_0
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v3 := (if p1 then c0 else x1) ++
    (if p0 then c1 else x0)
  let v14 := v3 >>> 16
  let v10 := v3 >>> 0
  let v17 := v10 &&& (65535 : BitVec 32)
  let v18 := v17 <<< 16
  let v15 := v14 ||| v18
  (p1 = false → BitVec.extractLsb' 0 16 v15 = x1) ∧
  (p0 = false → BitVec.extractLsb' 16 16 v15 = x0) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_0_0
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v3 := (if p1 then c0 else x1) ++
    (if p0 then c1 else x0)
  let v9 := v3 >>> 0
  let v11 := v9 &&& (65535 : BitVec 32)
  let v13 := v11 <<< 16
  let v10 := v11 ||| v13
  (p0 = false → BitVec.extractLsb' 0 16 v10 = x0) ∧
  (p0 = false → BitVec.extractLsb' 16 16 v10 = x0) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_1_1
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v3 := (if p1 then c0 else x1) ++
    (if p0 then c1 else x0)
  let v10 := v3 >>> 16
  let v13 := v10 <<< 16
  let v11 := v10 ||| v13
  (p1 = false → BitVec.extractLsb' 0 16 v11 = x1) ∧
  (p1 = false → BitVec.extractLsb' 16 16 v11 = x1) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_2_2
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v3 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2)
  let v9 := v3 >>> 0
  let v11 := v9 &&& (65535 : BitVec 32)
  let v13 := v11 <<< 16
  let v10 := v11 ||| v13
  (p2 = false → BitVec.extractLsb' 0 16 v10 = x2) ∧
  (p2 = false → BitVec.extractLsb' 16 16 v10 = x2) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_2_undef
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v3 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2)
  let v10 := v3 >>> 0
  let v12 := v10 &&& (65535 : BitVec 32)
  let v15 := (0 : BitVec 32) <<< 16
  let v11 := v12 ||| v15
  (p2 = false → BitVec.extractLsb' 0 16 v11 = x2) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_undef_2
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v4 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2)
  let v10 := v4 >>> 0
  let v13 := v10 &&& (65535 : BitVec 32)
  let v15 := v13 <<< 16
  let v11 := (0 : BitVec 32) ||| v15
  (p2 = false → BitVec.extractLsb' 16 16 v11 = x2) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_2_3
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v3 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2)
  let v15 := v3 >>> 0
  let v11 := v3 >>> 16
  let v17 := v15 &&& (65535 : BitVec 32)
  let v19 := v11 <<< 16
  let v16 := v17 ||| v19
  (p2 = false → BitVec.extractLsb' 0 16 v16 = x2) ∧
  (p3 = false → BitVec.extractLsb' 16 16 v16 = x3) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_3_2
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v3 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2)
  let v14 := v3 >>> 16
  let v10 := v3 >>> 0
  let v17 := v10 &&& (65535 : BitVec 32)
  let v18 := v17 <<< 16
  let v15 := v14 ||| v18
  (p3 = false → BitVec.extractLsb' 0 16 v15 = x3) ∧
  (p2 = false → BitVec.extractLsb' 16 16 v15 = x2) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_undef_3
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v4 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2)
  let v11 := v4 >>> 16
  let v15 := v11 <<< 16
  let v12 := (0 : BitVec 32) ||| v15
  (p3 = false → BitVec.extractLsb' 16 16 v12 = x3) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_3_undef
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v3 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2)
  let v11 := v3 >>> 16
  let v15 := (0 : BitVec 32) <<< 16
  let v12 := v11 ||| v15
  (p3 = false → BitVec.extractLsb' 0 16 v12 = x3) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_3_3
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 : BitVec 16) :
  let v3 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2)
  let v10 := v3 >>> 16
  let v13 := v10 <<< 16
  let v11 := v10 ||| v13
  (p3 = false → BitVec.extractLsb' 0 16 v11 = x3) ∧
  (p3 = false → BitVec.extractLsb' 16 16 v11 = x3) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_0_2
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 c2 c3 : BitVec 16) :
  let v3 := (if p1 then c0 else x1) ++
    (if p0 then c1 else x0)
  let v15 := v3 >>> 0
  let v6 := (if p3 then c2 else x3) ++
    (if p2 then c3 else x2)
  let v11 := v6 >>> 0
  let v17 := v15 &&& (65535 : BitVec 32)
  let v18 := v11 &&& (65535 : BitVec 32)
  let v20 := v18 <<< 16
  let v16 := v17 ||| v20
  (p0 = false → BitVec.extractLsb' 0 16 v16 = x0) ∧
  (p2 = false → BitVec.extractLsb' 16 16 v16 = x2) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_3_0
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 c2 c3 : BitVec 16) :
  let v3 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2)
  let v15 := v3 >>> 16
  let v6 := (if p1 then c2 else x1) ++
    (if p0 then c3 else x0)
  let v11 := v6 >>> 0
  let v18 := v11 &&& (65535 : BitVec 32)
  let v19 := v18 <<< 16
  let v16 := v15 ||| v19
  (p3 = false → BitVec.extractLsb' 0 16 v16 = x3) ∧
  (p0 = false → BitVec.extractLsb' 16 16 v16 = x0) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_0_3
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 c2 c3 : BitVec 16) :
  let v3 := (if p1 then c0 else x1) ++
    (if p0 then c1 else x0)
  let v16 := v3 >>> 0
  let v6 := (if p3 then c2 else x3) ++
    (if p2 then c3 else x2)
  let v12 := v6 >>> 16
  let v18 := v16 &&& (65535 : BitVec 32)
  let v20 := v12 <<< 16
  let v17 := v18 ||| v20
  (p0 = false → BitVec.extractLsb' 0 16 v17 = x0) ∧
  (p3 = false → BitVec.extractLsb' 16 16 v17 = x3) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_1_2
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 c2 c3 : BitVec 16) :
  let v3 := (if p1 then c0 else x1) ++
    (if p0 then c1 else x0)
  let v15 := v3 >>> 16
  let v6 := (if p3 then c2 else x3) ++
    (if p2 then c3 else x2)
  let v11 := v6 >>> 0
  let v18 := v11 &&& (65535 : BitVec 32)
  let v19 := v18 <<< 16
  let v16 := v15 ||| v19
  (p1 = false → BitVec.extractLsb' 0 16 v16 = x1) ∧
  (p2 = false → BitVec.extractLsb' 16 16 v16 = x2) := by
  bv_decide

theorem shufflevector_v2s16_v2s16_2_1
    (x0 x1 x2 x3 : BitVec 16) (p0 p1 p2 p3 : Bool)
    (c0 c1 c2 c3 : BitVec 16) :
  let v3 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2)
  let v16 := v3 >>> 0
  let v6 := (if p1 then c2 else x1) ++
    (if p0 then c3 else x0)
  let v12 := v6 >>> 16
  let v18 := v16 &&& (65535 : BitVec 32)
  let v20 := v12 <<< 16
  let v17 := v18 ||| v20
  (p2 = false → BitVec.extractLsb' 0 16 v17 = x2) ∧
  (p1 = false → BitVec.extractLsb' 16 16 v17 = x1) := by
  bv_decide

theorem shufflevector_v2s16_v4s16_1_0
    (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 16) (p0 p1 p2 p3 p4 p5 p6 p7 : Bool)
    (c0 c1 c2 c3 : BitVec 16) :
  let v3 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2) ++
    (if p1 then c2 else x1) ++
    (if p0 then c3 else x0)
  let v15 := BitVec.extractLsb' 0 32 v3
  let v18 := v15 >>> 16
  let v9 := BitVec.extractLsb' 0 32 v3
  let v11 := v9 >>> 0
  let v23 := v11 &&& (65535 : BitVec 32)
  let v24 := v23 <<< 16
  let v21 := v18 ||| v24
  (p1 = false → BitVec.extractLsb' 0 16 v21 = x1) ∧
  (p0 = false → BitVec.extractLsb' 16 16 v21 = x0) := by
  bv_decide

theorem shufflevector_v2s16_v4s16_1_3
    (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 16) (p0 p1 p2 p3 p4 p5 p6 p7 : Bool)
    (c0 c1 c2 c3 : BitVec 16) :
  let v3 := (if p3 then c0 else x3) ++
    (if p2 then c1 else x2) ++
    (if p1 then c2 else x1) ++
    (if p0 then c3 else x0)
  let v17 := BitVec.extractLsb' 0 32 v3
  let v19 := v17 >>> 16
  let v9 := BitVec.extractLsb' 32 32 v3
  let v12 := v9 >>> 16
  let v25 := v12 <<< 16
  let v22 := v19 ||| v25
  (p1 = false → BitVec.extractLsb' 0 16 v22 = x1) ∧
  (p3 = false → BitVec.extractLsb' 16 16 v22 = x3) := by
  bv_decide

end ShuffleFreeze
