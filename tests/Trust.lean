import GMIR
import GMIR.IntegerFold
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean GMIR

run_cmd do
  let proofs := [``ChoicesSim.insertFreezes, ``ChoicesSim.fixSource,
                 ``MemorySim.storeLanes, ``MemorySim.sameReads, ``MemoryProgram.refines_of_divided, ``MemoryProgram.refines_of_object, ``MemoryProgram.refuted_in_object, ``MemoryProgram.refinesOn_of_joined, ``MemoryProgram.refines_of_opened, ``MemoryProgram.not_refinesOn_of_loses, ``BankLegalize.widenFreeze, ``BankLegalize.splitFreeze, ``BankLegalize.scalarFreeze,
                 ``BankLegalize.addStore, ``BankLegalize.mulStore, ``BankLegalize.maskReturn,
                 ``testField, ``AMDGPU.packedMask, ``AMDGPU.stackCapture, ``AMDGPU.staleRead,
                 ``WordSym.norm_sound, ``WordSym.same_sound, ``WordSym.check_sound,
                 ``Refines.trans, ``WordSym.reduceBin_sound, ``WordSym.reduceSrc_sound,
                 ``WordSym.refinesOutput_sound, ``WordSym.checkRefine_sound,
                 ``WordSym.findFact_sound, ``WordSym.guardedBin_sound, ``WordSym.guardNorm_sound,
                 ``WordSym.guardOutput_sound, ``WordSym.checkGuard_sound,
                 ``WordSym.bitEq, ``WordSym.subXor, ``andOrSum, ``subsetSub,
                 ``disjoint, ``contained, ``disjointXor, ``covered,
                 ``classify_required, ``excluded_class, ``select_rejected_arm, ``chosen_arith_site, ``keep_sign,
                 ``flip_neg, ``number_neg, ``sub_neg_result,
                 ``Machine.Conditions.swapEq, ``Machine.Conditions.mismatch,
                 ``Selection.substituteBytes, ``Selection.merge, ``Selection.unmerge, ``Selection.unmergeLanes,
                 ``Selection.buildBytes, ``Selection.bankTransfer,
                 ``Selection.insertBits, ``Selection.shuffle, ``Selection.shuffleMismatch, ``Policies.splat, ``Policies.stack, ``Policies.salvage,
                 ``Policies.mipsBank, ``Policies.maskPhi, ``Policies.splitLoad,
                 ``AMDGPU.med3Nnan, ``signedMatcher, ``unsignedMatcher, ``unsignedHalves,
                 ``signedRange, ``unsignedRange, ``narrowDiv,
                 ``FPBits.normalBits, ``FPBits.narrowHalf, ``BFloat.stickyBit, ``BFloat.oddPreserves, ``BFloat.skipNaN,
                 ``Med3.guarded, ``Med3.oldGuard, ``Legalizer.insertFP,
                 ``Legalizer.waterfall, ``Legalizer.volatileV3I16,
                 ``paddedMask, ``bufferMask, ``bufferIndexMask, ``fullBitField, ``zeroMaskedField,
                 ``BFloat.arithmetic, ``BFloat.unguarded, ``BFloat.convert32, ``BFloat.convert64,
                 ``AArch64.sqaddCopies, ``AArch64.volatileSplit, ``AArch64.roundArithmetic, ``AArch64.roundBinary,
                 ``FloatingFold.frexpChoice, ``FloatingFold.frexpResize, ``FloatingFold.extendScale, ``FloatingFold.ldexpNarrow,
                 ``Legalizer.countedExit, ``Legalizer.countedMask, ``Legalizer.countedDivergence,
                 ``Legalizer.readAnyLane, ``Legalizer.readFirstUniform, ``Legalizer.divergentReads,
                 ``AArch64.volatileResult, ``AArch64.neonCopies,
                 ``AArch64.interleavedStore, ``AArch64.storeInterleave, ``AArch64.swappedStore,
                 ``Legalizer.forbidWiden, ``Mips.word, ``Mips.boundaries,
                 ``Legalizer.classifyExit, ``Legalizer.constantBank,
                 ``AMDGPU.lds, ``AMDGPU.gds, ``AMDGPU.constantGDS,
                 ``X86.vector, ``X86.featureBounds,
                 ``InlineAsm.glue,
                 ``HalfPack.three, ``HalfPack.five,
                 ``BFloat.roundToOdd32, ``BFloat.roundToOdd64, ``BFloat.arithmeticBits,
                 ``Legalizer.waveExit, ``Legalizer.exitMask, ``Legalizer.exitRead, ``Legalizer.temporalDivergence,
                 ``Legalizer.volatileEvents, ``FixedDivision.unsignedZero, ``FixedDivision.signedZero, ``Freeze.project,
                 ``FixedDivision.maskSelect, ``FixedDivision.promote,
                 ``FixedDivision.signedExtend, ``FixedDivision.signedConstant,
                 ``FixedDivision.widen, ``FixedDivision.lowerWide, ``FixedDivision.splitScale, ``FixedDivision.truncationWrong,
                 ``FixedDivision.unsignedZeroFits, ``FixedDivision.maskedFits, ``FixedDivision.signedExtendFits,
                 ``FixedDivision.signedConstantFits, ``FixedDivision.signedExtendTooWide, ``FixedDivision.halfwordOverflow,
                 ``FixedDivision.lower, ``FixedDivision.xorSign, ``Legalizer.insertMask, ``Legalizer.slideZero,
                 ``Legalizer.insertReturns_of_valid, ``Legalizer.insertReturns_mismatch,
                 ``Legalizer.slideRV32, ``Legalizer.insertSelf, ``Freeze.matchChoices, ``Freeze.wrongInput, ``Freeze.splitChoice,
                 ``widenRotate, ``truncateRotate, ``Transfer.minMax3, ``Transfer.orcKnown,
                 ``Transfer.preserve, ``Transfer.signRoundTrip, ``Transfer.orcMask,
                 ``Count.trailingSentinel, ``getLsbD_swapBytes,
                 ``dropCheck, ``refineCheck, ``refineBin, ``liftLanes, ``scalableValid_iff, ``Overflow.poison, ``Carry.poison, ``extractInsert, ``extractMerge, ``mergeParts, ``Count.dropZeroPoison, ``FPBits.doubleNeg, ``FPBits.absNeg, ``boundedOnesImpossible, ``xorFill, ``badFill, ``swapFill, ``sharedFill, ``sharedSwap, ``sharedXor, ``andSubNSW, ``extendTruncated,
                 ``maskZero, ``xorZero, ``xorObservations, ``xorCancel, ``orXor, ``absorb,
                 ``orDist, ``xorDist, ``maskedAnd, ``weakenedMask, ``subtractMask, ``andSub,
                 ``swapped, ``sumAndCarry, ``splitFreeze, ``cancelAdd, ``disjointAdd, ``singleProof,
                 ``cubeSound, ``cubeFeasible, ``cubeImplies,
                 ``Binary32.floatIntFloat, ``Binary32.intFloatInt, ``convertExtended, ``convertZeroExtended, ``maxAbs, ``productTest, ``maskBridge, ``dropNSW, ``dropNUW, ``negShiftNSW, ``orShiftNUW]
  for name in proofs do
    let .thmInfo info ← getConstInfo name | throwError "expected theorem {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"
    logInfo m!"{name} {axioms} {info.type}"
  for name in [``logic, ``joint, ``carryRule, ``checkedRules] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"
    logInfo m!"{name} {axioms}"

-- Concrete controls for the arithmetic models that do not have CLI syntax.
example : FixedDivision.spec true false 1 (-7#8) 3 = some (-5#8) := by decide
example : FixedDivision.spec true false 1 7#8 (-3#8) = some (-5#8) := by decide
example : FixedDivision.spec true true 0 (-128#8) (-1) = some 127 := by decide
example : FixedDivision.spec true false 0 (-128#8) (-1) = none := by decide
example : FixedDivision.spec false true 2 255#8 2 = some 255 := by decide
example : FixedDivision.spec false true 1 7#8 0 = none := by decide

-- MIR immediates are signed 64-bit values. These exceed the wire digit limit.
#guard (IntegerFold.request "G_ASSERT_ALIGN" 0#64 64 0 (some (2^62)) []).toOption.isSome
#guard (IntegerFold.request "G_ASSERT_ALIGN" 0#64 64 0 (some (2^63)) []).toOption.isNone

open FloatingFold in
example {w : Nat} (x y : BitVec w) (hx : nan x = true) (hy : nan y = false) :
    minmax "FMINNUM" x y = y ∧ minmax "FMINNUM" y x = y ∧
    minmax "FMAXNUM" x y = y ∧ minmax "FMAXNUM" y x = y := by
  simp [minmax, hx, hy]

-- A signaling NaN or a payload entirely in the discarded bits needs handling.
example : BFloat.truncate 0x7f800001 ≠ BFloat.round 0x7f800001 := by decide
example : BFloat.truncate 0x7fc10000 = BFloat.round 0x7fc10000 := by decide
example : BFloat.round 0x3f808000 = 0x3f80 ∧ BFloat.round 0x3f818000 = 0x3f82 := by decide
