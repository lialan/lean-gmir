import GMIR
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean GMIR

run_cmd do
  let proofs := [``testField, ``AMDGPU.packedMask, ``AMDGPU.stackCapture, ``AMDGPU.staleRead,
                 ``AMDGPU.med3Nnan, ``Med3.guarded, ``Med3.oldGuard,
                 ``FPBits.normalBits, ``FPBits.narrowHalf, ``BFloat.stickyBit, ``BFloat.oddPreserves, ``BFloat.skipNaN, ``Legalizer.volatileV3I16,
                 ``BFloat.arithmetic, ``BFloat.unguarded, ``BFloat.convert32, ``BFloat.convert64,
                 ``AArch64.sqaddCopies, ``AArch64.volatileSplit, ``AArch64.roundArithmetic, ``AArch64.roundBinary,
                 ``FloatingFold.frexpResize, ``FloatingFold.extendScale,
                 ``Legalizer.countedExit, ``Legalizer.countedMask, ``Legalizer.countedDivergence,
                 ``Legalizer.readAnyLane, ``Legalizer.readFirstUniform, ``Legalizer.divergentReads,
                 ``AArch64.volatileResult, ``AArch64.neonCopies,
                 ``AArch64.interleavedStore, ``AArch64.swappedStore,
                 ``Legalizer.forbidWiden, ``Mips.word, ``Mips.boundaries,
                 ``Legalizer.classifyExit, ``Legalizer.constantBank,
                 ``AMDGPU.lds, ``AMDGPU.gds, ``AMDGPU.constantGDS,
                 ``X86.vector, ``X86.featureBounds,
                 ``InlineAsm.glue,
                 ``HalfPack.three, ``HalfPack.five,
                 ``BFloat.roundToOdd32, ``BFloat.roundToOdd64, ``BFloat.arithmeticBits,
                 ``Legalizer.waveExit, ``Legalizer.exitMask, ``Legalizer.exitRead, ``Legalizer.temporalDivergence,
                 ``Legalizer.volatileEvents, ``FixedDivision.unsignedZero, ``FixedDivision.signedZero, ``Freeze.project,
                 ``FixedDivision.signedExtend, ``FixedDivision.signedConstant,
                 ``FixedDivision.widen, ``FixedDivision.lowerWide, ``FixedDivision.splitScale, ``FixedDivision.truncationWrong,
                 ``FixedDivision.lower, ``FixedDivision.xorSign, ``Legalizer.insertFP, ``Legalizer.insertMask, ``Legalizer.slideZero,
                 ``Legalizer.slideRV32, ``Legalizer.insertSelf, ``Freeze.matchChoices, ``Freeze.wrongInput, ``Freeze.splitChoice,
                 ``widenRotate, ``truncateRotate, ``Transfer.minMax3, ``Transfer.orcKnown,
                 ``Transfer.preserve, ``Transfer.signRoundTrip, ``Transfer.orcMask,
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
