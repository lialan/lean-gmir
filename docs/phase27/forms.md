# F0 forms of Phase 2.7

`python3 -B -S tests/form_probes.py table` makes this file from [coverage.json](../phase26/coverage.json), and
[test_forms.py](../../tests/test_forms.py) compares the two. [g0-f0.md](g0-f0.md) explains the classes and the columns.
`F0` is the baseline of the phase, and `F1` is the measurement of stage D. An answer about a probe is no acceptance of a form.

| Class | Forms | Opcodes with this first class |
| --- | --- | --- |
| mandatory | 89 | 113 |
| preserved | 13 | 23 |
| deferred | 16 | 147 |
| version-inapplicable | 10 | 0 |
| ambiguous | 23 | 0 |
| Total | 151 | 283 |

## Mandatory forms: the denominator

| Form | Opcodes | Package | Acceptance | Function, F0 | Function, F1 | Rewrite, F0 | Rewrite, F1 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `S.CONSTANT` | CONSTANT | B | 27B01, 27B16, 27B17 | 1 PROVED | 1 PROVED | 1 PROVED | 1 PROVED |
| `S.IMPLICIT_DEF` | IMPLICIT_DEF | B | 27B01, 27B16, 27B17, 27A15 | 1 PROVED | 1 PROVED | 1 UNSUPPORTED | 1 UNSUPPORTED |
| `S.FREEZE` | FREEZE | B | 27B01, 27B16, 27B17, 27A16 | 1 PROVED | 1 PROVED | 2 PROVED, 1 UNSUPPORTED | 2 PROVED, 1 UNSUPPORTED |
| `S.ANYEXT` | ANYEXT | B | 27B01, 27B16, 27B17, 27B12 | 3 PROVED | 3 PROVED | 5 PROVED, 1 REFUTED, 2 UNSUPPORTED | 5 PROVED, 1 REFUTED, 2 UNSUPPORTED |
| `S.ASSERT_EXT` | ASSERT_SEXT ASSERT_ZEXT | A, B | 27B01, 27B16, 27B17, 27A14, 27A15, 27A17 | 2 UNSUPPORTED | 2 PROVED | 2 PROVED | 2 PROVED |
| `S.ASSERT_ALIGN.int` | ASSERT_ALIGN | A, B | 27B01, 27B16, 27B17, 27A14 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `S.BARRIER` | CONSTANT_FOLD_BARRIER | B | 27B01, 27B16, 27B17, 27B15 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `S.WRAP` | ADD SUB MUL | B | 27B01, 27B16, 27B17, 27A05, 27A06 | 9 PROVED | 9 PROVED | 9 PROVED | 9 PROVED |
| `S.LOGIC` | AND XOR | B | 27B01, 27B16, 27B17, 27A01, 27A09 | 2 PROVED | 2 PROVED | 2 PROVED | 2 PROVED |
| `S.OR` | OR | B | 27B01, 27B16, 27B17, 27A03 | 2 PROVED | 2 PROVED | 2 PROVED | 2 PROVED |
| `S.MINMAX` | SMIN SMAX UMIN UMAX | B | 27B01, 27B16, 27B17 | 4 PROVED | 4 PROVED | 4 PROVED | 4 PROVED |
| `S.ABD` | ABDS ABDU | B | 27B01, 27B16, 27B17, 27B11 | 2 PROVED | 2 PROVED | 2 PROVED | 2 PROVED |
| `S.AVG` | UAVGFLOOR UAVGCEIL SAVGFLOOR SAVGCEIL | B | 27B01, 27B16, 27B17, 27B11 | 4 PROVED | 4 PROVED | 4 PROVED | 4 PROVED |
| `S.ABS` | ABS | B | 27B01, 27B16, 27B17 | 1 PROVED | 1 PROVED | 1 PROVED | 1 PROVED |
| `S.ICMP.s1` | ICMP | B | 27B01, 27B16, 27B17, 27A04, 27B08 | 1 PROVED, 1 REGIONS_PROVED | 2 PROVED | 2 PROVED | 2 PROVED |
| `S.ICMP.wide` | ICMP | B | 27B01, 27B16, 27B17, 27B08 | 1 REGIONS_PROVED | 1 PROVED | 1 INVALID_INPUT | 1 INVALID_INPUT |
| `S.CMP3` | SCMP UCMP | B | 27B01, 27B16, 27B17, 27B08 | 2 PROVED | 2 PROVED | 2 PROVED | 2 PROVED |
| `S.SELECT.s1` | SELECT | B | 27B01, 27B16, 27B17, 27B08 | 1 PROVED, 1 UNSUPPORTED | 2 PROVED | 1 INVALID_INPUT, 1 PROVED | 2 PROVED |
| `S.SELECT.wide` | SELECT | B | 27B01, 27B16, 27B17, 27B08 | 1 REGIONS_PROVED | 1 REGIONS_PROVED | 1 INVALID_INPUT | 1 INVALID_INPUT |
| `S.BRCOND.wide` | BRCOND | B | 27A11, 27B01, 27B08, 27B16, 27B17 | 1 UNSUPPORTED | 1 REGIONS_PROVED | - | - |
| `S.UDIV` | UDIV | B | 27B01, 27B16, 27B17, 27A07, 27A09 | 2 PROVED | 2 PROVED | 2 UNSUPPORTED | 2 UNSUPPORTED |
| `S.SDIV` | SDIV | B | 27B01, 27B16, 27B17, 27A07, 27A09 | 2 PROVED | 2 PROVED | 2 UNSUPPORTED | 2 UNSUPPORTED |
| `S.UREM` | UREM | B | 27B01, 27B16, 27B17, 27A07, 27A09 | 1 PROVED | 1 PROVED | 1 UNSUPPORTED | 1 UNSUPPORTED |
| `S.SREM` | SREM | B | 27B01, 27B16, 27B17, 27A07, 27A09 | 1 PROVED | 1 PROVED | 1 UNSUPPORTED | 1 UNSUPPORTED |
| `S.UDIVREM` | UDIVREM | B | 27B01, 27B16, 27B17, 27B13 | 1 PROVED | 1 PROVED | 1 UNSUPPORTED | 1 UNSUPPORTED |
| `S.SDIVREM` | SDIVREM | B | 27B01, 27B16, 27B17, 27B13 | 1 PROVED | 1 PROVED | 1 UNSUPPORTED | 1 UNSUPPORTED |
| `S.TRUNC` | TRUNC | B | 27B01, 27B16, 27B17, 27B12 | 3 PROVED | 3 PROVED | 3 PROVED | 3 PROVED |
| `S.ZEXT` | ZEXT | B | 27B01, 27B16, 27B17, 27A01, 27B12 | 2 PROVED | 2 PROVED | 2 PROVED | 2 PROVED |
| `S.SEXT` | SEXT | B | 27B01, 27B16, 27B17, 27A02, 27B12 | 1 PROVED | 1 PROVED | 1 PROVED | 1 PROVED |
| `S.SEXT_INREG` | SEXT_INREG | B | 27B01, 27B16, 27B17, 27A02, 27B12 | 1 PROVED | 1 PROVED | 1 PROVED | 1 PROVED |
| `S.TRUNC_SAT` | TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U | B | 27B01, 27B16, 27B17, 27B12 | 3 PROVED | 3 PROVED | 3 PROVED | 3 PROVED |
| `S.SHL` | SHL | B | 27B01, 27B16, 27B17, 27A10, 27B09 | 3 PROVED | 3 PROVED | 3 PROVED | 3 PROVED |
| `S.SHR` | LSHR ASHR | B | 27B01, 27B16, 27B17, 27A10, 27B09 | 4 PROVED | 4 PROVED | 4 PROVED | 4 PROVED |
| `S.FUNNEL` | FSHL FSHR | B | 27B01, 27B16, 27B17, 27B09 | 2 PROVED | 2 PROVED | 2 PROVED | 2 PROVED |
| `S.ROTATE` | ROTL ROTR | B | 27B01, 27B16, 27B17, 27B09 | 2 PROVED | 2 PROVED | 2 PROVED | 2 PROVED |
| `S.BFX` | UBFX SBFX | B | 27B01, 27B16, 27B17, 27B02, 27B03 | 2 PROVED, 6 REGIONS_PROVED | 2 PROVED, 6 REGIONS_PROVED | 2 PROVED, 6 UNSUPPORTED | 2 PROVED, 6 UNSUPPORTED |
| `S.EXTRACT` | EXTRACT | B | 27B01, 27B16, 27B17, 27B04 | 1 PROVED | 1 PROVED | 1 PROVED | 1 PROVED |
| `S.INSERT` | INSERT | B | 27B01, 27B16, 27B17, 27B04 | 1 PROVED | 1 PROVED | 1 PROVED | 1 PROVED |
| `S.COUNT` | CTPOP CTLZ CTTZ | B | 27B01, 27B16, 27B17, 27B10 | 6 PROVED | 6 PROVED | 6 PROVED | 6 PROVED |
| `S.CTLS` | CTLS | B | 27B01, 27B16, 27B17, 27B10 | 2 PROVED | 2 PROVED | 1 INVALID_INPUT, 1 PROVED | 1 INVALID_INPUT, 1 PROVED |
| `S.COUNT_ZP` | CTLZ_ZERO_POISON CTTZ_ZERO_POISON | B | 27B01, 27B16, 27B17, 27B10 | 4 PROVED | 4 PROVED | 2 INVALID_INPUT, 2 PROVED | 2 INVALID_INPUT, 2 PROVED |
| `S.BITREVERSE` | BITREVERSE | B | 27B01, 27B16, 27B17 | 1 PROVED | 1 PROVED | 1 PROVED | 1 PROVED |
| `S.BSWAP` | BSWAP | B | 27B01, 27B16, 27B17 | 1 PROVED | 1 PROVED | 1 PROVED | 1 PROVED |
| `S.OVERFLOW` | UADDO SADDO USUBO SSUBO UMULO SMULO | B | 27B01, 27B16, 27B17, 27B13 | 6 PROVED | 6 PROVED | 6 PROVED | 6 PROVED |
| `S.CARRY` | UADDE SADDE USUBE SSUBE | B | 27B01, 27B16, 27B17, 27B13, 27B14 | 4 PROVED | 4 PROVED | 4 PROVED | 4 PROVED |
| `S.OVERFLOW.wide` | UADDO SADDO USUBO SSUBO UMULO SMULO | B | 27B01, 27B16, 27B17, 27B13 | 6 UNSUPPORTED | 6 PROVED | 6 INVALID_INPUT | 6 INVALID_INPUT |
| `S.CARRY.wide` | UADDE SADDE USUBE SSUBE | B | 27B01, 27B16, 27B17, 27B13, 27B14 | 4 UNSUPPORTED | 4 REGIONS_PROVED | 4 INVALID_INPUT | 4 INVALID_INPUT |
| `S.MULH` | UMULH SMULH | B | 27B01, 27B16, 27B17, 27B11 | 2 PROVED | 2 PROVED | 2 PROVED | 2 PROVED |
| `S.ADDSUB_SAT` | UADDSAT SADDSAT USUBSAT SSUBSAT | B | 27B01, 27B16, 27B17, 27B12 | 4 PROVED | 4 PROVED | 4 PROVED | 4 PROVED |
| `S.SHL_SAT` | USHLSAT SSHLSAT | B | 27B01, 27B16, 27B17, 27B09, 27B12 | 2 PROVED | 2 PROVED | 2 PROVED | 2 PROVED |
| `S.CLMUL` | CLMUL CLMULH CLMULR | B | 27B01, 27B16, 27B17, 27B11 | 3 PROVED | 3 PROVED | 3 PROVED | 3 PROVED |
| `S.MULFIX` | SMULFIX UMULFIX | B | 27B01, 27B16, 27B17, 27B05 | 2 UNSUPPORTED | 2 UNSUPPORTED | 2 INVALID_INPUT | 2 UNSUPPORTED |
| `S.MULFIXSAT` | SMULFIXSAT UMULFIXSAT | B | 27B01, 27B16, 27B17, 27B05, 27B07 | 2 UNSUPPORTED | 2 PROVED | 2 INVALID_INPUT | 2 UNSUPPORTED |
| `S.DIVFIX` | SDIVFIX UDIVFIX | B | 27B01, 27B16, 27B17, 27B06 | 2 UNSUPPORTED | 2 UNSUPPORTED | 2 UNSUPPORTED | 2 UNSUPPORTED |
| `S.DIVFIXSAT` | SDIVFIXSAT UDIVFIXSAT | B | 27B01, 27B16, 27B17, 27B06, 27B07 | 2 UNSUPPORTED | 2 PROVED | 2 UNSUPPORTED | 2 UNSUPPORTED |
| `S.MERGE` | MERGE_VALUES | B | 27B01, 27B16, 27B17, 27B14 | 3 PROVED, 2 REGIONS_PROVED | 5 PROVED | 2 INVALID_INPUT, 3 PROVED | 5 PROVED |
| `S.UNMERGE` | UNMERGE_VALUES | B | 27B01, 27B16, 27B17, 27B14 | 5 PROVED | 5 PROVED | 5 PROVED | 5 PROVED |
| `S.BITCAST` | BITCAST | B | 27B01, 27B16, 27B17 | 1 PROVED | 1 PROVED | 1 PROVED | 1 PROVED |
| `BRIDGE.COPY` | TargetOpcode::COPY | B, C | 27B01, 27C20 | 1 PROVED, 1 UNSUPPORTED | 2 PROVED | 2 PROVED | 2 PROVED |
| `BRIDGE.COPY.class` | TargetOpcode::COPY | B, C | 27B01, 27C20 | 1 PROVED | 1 PROVED | - | - |
| `V.BUILD` | BUILD_VECTOR | C | 27C01, 27C03 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `V.BUILD_TRUNC` | BUILD_VECTOR_TRUNC | C | 27C02 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `V.CONCAT` | CONCAT_VECTORS | C | 27C04 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `V.SPLAT` | SPLAT_VECTOR | C | 27C03 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `V.INSERT_SUBVECTOR` | INSERT_SUBVECTOR | C | 27C07 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `V.EXTRACT_SUBVECTOR` | EXTRACT_SUBVECTOR | C | 27C04, 27C07 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `V.INSERT_ELT` | INSERT_VECTOR_ELT | C | 27C05, 27C06 | 2 UNSUPPORTED | 2 PROVED | 1 PROVED, 1 UNSUPPORTED | 1 PROVED, 1 UNSUPPORTED |
| `V.EXTRACT_ELT` | EXTRACT_VECTOR_ELT | C | 27C01, 27C05, 27C06 | 3 UNSUPPORTED | 3 PROVED | 2 PROVED, 1 UNSUPPORTED | 2 PROVED, 1 UNSUPPORTED |
| `V.SHUFFLE` | SHUFFLE_VECTOR | C | 27C08, 27C09 | 2 UNSUPPORTED | 2 PROVED | 1 INVALID_INPUT, 1 PROVED | 1 INVALID_INPUT, 1 PROVED |
| `V.BITCAST` | BITCAST | C | 27C15, 27C16 | 3 UNSUPPORTED | 3 PROVED | 2 PROVED, 1 UNSUPPORTED | 2 PROVED, 1 UNSUPPORTED |
| `V.UNMERGE` | UNMERGE_VALUES | C | 27C04, 27C15 | 2 UNSUPPORTED | 2 PROVED | 2 PROVED | 2 PROVED |
| `V.UNMERGE.regroup` | UNMERGE_VALUES | C | 27C15, 27C16 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `V.PHI` | PHI | C | 27C17, 27A13 | 1 UNSUPPORTED | 1 PROVED | - | - |
| `V.FREEZE` | FREEZE | C | 27C03, 27C17 | 1 UNSUPPORTED | 1 PROVED | 3 PROVED, 1 REFUTED | 3 PROVED, 1 REFUTED |
| `V.WRAP` | ADD SUB MUL | C | 27C10, 27C20, 27C11 | 9 UNSUPPORTED | 9 PROVED | 9 PROVED | 9 PROVED |
| `V.LOGIC` | AND OR XOR | C | 27C10, 27C20 | 4 UNSUPPORTED | 4 PROVED | 4 PROVED | 4 PROVED |
| `V.MINMAX` | SMIN SMAX UMIN UMAX | C | 27C10, 27C20 | 4 UNSUPPORTED | 4 PROVED | 4 PROVED | 4 PROVED |
| `V.SHIFT` | SHL LSHR ASHR | C | 27C10, 27C20, 27C13 | 7 UNSUPPORTED | 7 PROVED | 7 PROVED | 7 PROVED |
| `V.TRUNC` | TRUNC | C | 27C10, 27C20, 27C13 | 3 UNSUPPORTED | 3 PROVED | 3 PROVED | 3 PROVED |
| `V.ZEXT` | ZEXT | C | 27C10, 27C20, 27C13 | 2 UNSUPPORTED | 2 PROVED | 2 PROVED | 2 PROVED |
| `V.SEXT` | SEXT | C | 27C10, 27C20, 27C13 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `V.ANYEXT` | ANYEXT | C | 27C10, 27C20, 27C13 | 3 UNSUPPORTED | 3 PROVED | 1 PROVED, 2 UNSUPPORTED | 1 PROVED, 2 UNSUPPORTED |
| `V.ICMP` | ICMP | C | 27C10, 27C20, 27C12 | 2 UNSUPPORTED | 2 PROVED | 1 INVALID_INPUT, 1 PROVED | 1 INVALID_INPUT, 1 PROVED |
| `V.SELECT.lane` | SELECT | C | 27C10, 27C20, 27C12 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `V.SELECT.lane.wide` | SELECT | C | 27C10, 27C20, 27C12 | 1 UNSUPPORTED | 1 REGIONS_PROVED | 1 INVALID_INPUT | 1 INVALID_INPUT |
| `V.SELECT.whole` | SELECT | C | 27C10, 27C20, 27C12 | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `V.SELECT.whole.wide` | SELECT | C | 27C10, 27C20, 27C12 | 1 UNSUPPORTED | 1 REGIONS_PROVED | 1 INVALID_INPUT | 1 INVALID_INPUT |
| `V.REDUCE.same` | VECREDUCE_ADD VECREDUCE_MUL VECREDUCE_AND VECREDUCE_OR VECREDUCE_XOR VECREDUCE_SMAX VECREDUCE_SMIN VECREDUCE_UMAX VECREDUCE_UMIN | C | 27C14 | 9 UNSUPPORTED | 9 PROVED | 9 PROVED | 9 PROVED |
| `V.REDUCE.wide` | VECREDUCE_ADD VECREDUCE_MUL VECREDUCE_AND VECREDUCE_OR VECREDUCE_XOR VECREDUCE_SMAX VECREDUCE_SMIN VECREDUCE_UMAX VECREDUCE_UMIN | C | 27C14 | 9 UNSUPPORTED | 9 PROVED | 9 INVALID_INPUT | 9 INVALID_INPUT |

## Preserved support

| Form | Opcodes | Reason | Function, F0 | Function, F1 | Rewrite, F0 | Rewrite, F1 |
| --- | --- | --- | --- | --- | --- | --- |
| `PRES.PHI.scalar` | PHI | Section 8 says to preserve PHI and existing control flow. | 1 PROVED | 1 PROVED | - | - |
| `PRES.BRANCH.s1` | BR BRCOND | Section 8 says to preserve existing supported control flow. The condition has 1 bit. A branch on poison is immediate UB. A wider condition is S.BRCOND.wide. | 2 PROVED | 2 PROVED | - | - |
| `PRES.VECTOR.elementwise` | ABS ABDS ABDU UAVGFLOOR UAVGCEIL SAVGFLOOR SAVGCEIL UADDSAT SADDSAT USUBSAT SSUBSAT USHLSAT SSHLSAT UMULH SMULH CLMUL CLMULH CLMULR ROTL ROTR FSHL FSHR BSWAP BITREVERSE CTPOP CTLZ CTTZ CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON SEXT_INREG TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U SCMP UCMP CONSTANT_FOLD_BARRIER ASSERT_SEXT ASSERT_ZEXT | The rewrite path supports this form, and no mandatory list has it. Section 9 lists the element-wise core, and these opcodes are not in it. | 78 UNSUPPORTED | 72 PROVED, 6 UNSUPPORTED | 78 PROVED | 78 PROVED |
| `PRES.ASSERT_ALIGN.vector` | ASSERT_ALIGN | The MachineVerifier permits a vector of integers, and the rewrite path expands the assertion for each lane (integration/fixed.py). No package lists the form. | 1 UNSUPPORTED | 1 UNSUPPORTED | 1 PROVED | 1 PROVED |
| `PRES.VECTOR.division` | SDIV UDIV SREM UREM SDIVREM UDIVREM | The rewrite path supports this form, and no mandatory list has it. Section 9 excludes vector division from completion through scalar support. One zero or poison divisor lane is immediate UB for the complete operation. | 27 UNSUPPORTED | 27 PROVED | 18 PROVED, 21 UNSUPPORTED | 18 PROVED, 21 UNSUPPORTED |
| `PRES.VECTOR.multi` | UADDO SADDO USUBO SSUBO UMULO SMULO | The rewrite path supports this form, and no mandatory list has it. Section 9 excludes more multi-result vector forms. | 12 UNSUPPORTED | 12 PROVED | 12 PROVED | 12 PROVED |
| `PRES.VECTOR.carry` | UADDE SADDE USUBE SSUBE | The rewrite path supports this form, and no mandatory list has it. Section 9 excludes more multi-result vector forms. The form is legal for each of the four opcodes: pinned tests use each of them with vectors, and the legalizer splits each of them into lanes. | 8 UNSUPPORTED | 8 PROVED | 8 PROVED | 8 PROVED |
| `PRES.IMPLICIT_DEF.vector` | IMPLICIT_DEF | A local statement expands a vector G_IMPLICIT_DEF to lanes and accepts it as the source of G_FREEZE (integration/frozen.py). A store model accepts it as padding (integration/models.py). Section 9 asks to keep the freeze support. | 1 UNSUPPORTED | 1 PROVED | 1 PROVED | 1 PROVED |
| `PRES.VECTOR_COMPRESS.adapter` | VECTOR_COMPRESS | The research adapter integration/vectors.py expands this opcode to selects and checks the expansion. Its tests (tests/test_vectors.py) need the checkout of the rule synthesizer, so no run of this repository alone measures it. No production path accepts the opcode. | - | - | - | - |
| `PRES.FP` | FNEG FABS FCOPYSIGN FPEXT FPTRUNC FPTOSI FPTOUI FPTOSI_SAT FPTOUI_SAT SITOFP UITOFP FCMP IS_FPCLASS | The rewrite path supports this form, and no mandatory list has it. Floating point is phase 2.9. | 13 UNSUPPORTED | 13 PROVED | 13 PROVED | 13 PROVED |
| `PRES.FP.models` | FLDEXP FFREXP | The rewrite path accepts these only in shape-specific models. Floating point is phase 2.9. | - | - | 2 PROVED | 2 PROVED |
| `PRES.POINTER` | INTTOPTR PTRTOINT PTR_ADD PTRMASK | The rewrite path supports this form, and no mandatory list has it. Pointers are phase 2.8. | 4 UNSUPPORTED | 4 PROVED | 4 PROVED | 4 PROVED |
| `PRES.INTRINSIC` | INTRINSIC INTRINSIC_CONVERGENT | The rewrite path has a closed list of target intrinsics (integration/intrinsics.py). Each other intrinsic is deferred. Section 3 keeps general intrinsics outside the core claim. | - | - | - | - |

## Deferred forms

| Form | Opcodes | Reason | Function, F0 | Function, F1 | Rewrite, F0 | Rewrite, F1 |
| --- | --- | --- | --- | --- | --- | --- |
| `DEF.SCALABLE` | STEP_VECTOR VSCALE | Scalable vectors stay outside the core claim (section 3). G_STEP_VECTOR has only a scalable result. The scalable form of each other opcode is deferred too. The rewrite path accepts some scalable pointwise forms, and that support is to be preserved. | - | - | - | - |
| `DEF.VECTOR_COMPRESS` | VECTOR_COMPRESS | Section 9 says that this opcode is not mandatory unless it is already supported. No production path supports it. Decision of F0: the support of the research adapter (PRES.VECTOR_COMPRESS.adapter) does not make a production form mandatory. | 1 UNSUPPORTED | 1 UNSUPPORTED | 1 UNSUPPORTED | 1 UNSUPPORTED |
| `DEF.IMPLICIT_DEF.vector` | IMPLICIT_DEF | Each use other than those in PRES.IMPLICIT_DEF.vector. Section 9 does not list the vector form of G_IMPLICIT_DEF. Decision of F0: it stays out of the denominator. An undefined lane can come from a scalar G_IMPLICIT_DEF through G_BUILD_VECTOR, which is mandatory (V.BUILD). | 1 UNSUPPORTED | 1 PROVED | 1 UNSUPPORTED | 1 UNSUPPORTED |
| `DEF.FIX.vector` | SMULFIX UMULFIX SMULFIXSAT UMULFIXSAT SDIVFIX UDIVFIX SDIVFIXSAT UDIVFIXSAT | Section 9 keeps complex vector fixed arithmetic outside completion. The rewrite path has some shape-specific models with vector fixed-point division (integration/models.py), and that support is to be preserved. | 8 UNSUPPORTED | 8 UNSUPPORTED | 4 INVALID_INPUT, 4 UNSUPPORTED | 8 UNSUPPORTED |
| `DEF.ASSERT_ALIGN.ptr` | ASSERT_ALIGN | The alignment of a pointer needs the pointer model of phase 2.8. The rewrite path reads a p0 source and a vector of p0, and that support is to be preserved. | - | - | - | - |
| `DEF.POINTER_TYPED` | ICMP SELECT PHI FREEZE IMPLICIT_DEF MERGE_VALUES UNMERGE_VALUES BUILD_VECTOR SPLAT_VECTOR INSERT_VECTOR_ELT EXTRACT_VECTOR_ELT SHUFFLE_VECTOR CONCAT_VECTORS BITCAST INSERT_SUBVECTOR EXTRACT_SUBVECTOR | These opcodes also accept pointers or pointer vectors. Pointer semantics are phase 2.8. Existing p0 support, such as G_ICMP on p0, is to be preserved. | - | - | - | - |
| `DEF.FP` | FCONSTANT FCANONICALIZE FMINNUM FMAXNUM FMINNUM_IEEE FMAXNUM_IEEE FMINIMUM FMAXIMUM FMINIMUMNUM FMAXIMUMNUM FADD FSUB FMUL FMA FMAD FDIV FREM FMODF FPOW FPOWI FEXP FEXP2 FEXP10 FLOG FLOG2 FLOG10 FCEIL FCOS FSIN FSINCOS FTAN FACOS FASIN FATAN FATAN2 FCOSH FSINH FTANH FSQRT FFLOOR FRINT FNEARBYINT INTRINSIC_FPTRUNC_ROUND INTRINSIC_TRUNC INTRINSIC_ROUND INTRINSIC_LRINT INTRINSIC_LLRINT INTRINSIC_ROUNDEVEN LROUND LLROUND | Floating point is phase 2.9. The repository uses some of these names only in shape-specific rewrite models (integration/models.py) and in the folding probes of integration/opcheck.py. | - | - | - | - |
| `DEF.FP.reduction` | VECREDUCE_SEQ_FADD VECREDUCE_SEQ_FMUL VECREDUCE_FADD VECREDUCE_FMUL VECREDUCE_FMAX VECREDUCE_FMIN VECREDUCE_FMAXIMUM VECREDUCE_FMINIMUM VECREDUCE_FMAXIMUMNUM VECREDUCE_FMINIMUMNUM | Floating reductions are phase 2.9. | - | - | - | - |
| `DEF.FP.strict` | STRICT_FADD STRICT_FSUB STRICT_FMUL STRICT_FDIV STRICT_FREM STRICT_FMA STRICT_FSQRT STRICT_FLDEXP STRICT_FCMP STRICT_FCMPS | Strict floating point has side effects and stays outside the core claim. | - | - | - | - |
| `DEF.FP.env` | GET_FPENV SET_FPENV RESET_FPENV GET_FPMODE SET_FPMODE RESET_FPMODE GET_ROUNDING SET_ROUNDING | These opcodes read or write the floating-point environment. | - | - | - | - |
| `DEF.MEMORY` | LOAD SEXTLOAD ZEXTLOAD FPEXTLOAD INDEXED_LOAD INDEXED_SEXTLOAD INDEXED_ZEXTLOAD STORE FPTRUNCSTORE INDEXED_STORE MEMCPY MEMCPY_INLINE MEMMOVE MEMSET BZERO MEMSET_INLINE PREFETCH | Sequential memory is phase 2.8. Loads can stay as diagnostics. Some shape-specific models of the rewrite path contain loads and stores (integration/models.py), and that support is to be preserved. For an atomic or volatile access see DEF.MEMORY.ordered. | 2 UNSUPPORTED | 2 PROVED | - | - |
| `DEF.MEMORY.ordered` | LOAD SEXTLOAD ZEXTLOAD STORE | An atomic access with an ordinary opcode is deferred to multi-wave verification (docs/verification-scope.md). A volatile access is an effect without a model. Both stay refused. They are never erased and never pure. | 8 UNSUPPORTED | 8 UNSUPPORTED | - | - |
| `DEF.ATOMIC` | ATOMIC_CMPXCHG_WITH_SUCCESS ATOMIC_CMPXCHG ATOMICRMW_XCHG ATOMICRMW_ADD ATOMICRMW_SUB ATOMICRMW_AND ATOMICRMW_NAND ATOMICRMW_OR ATOMICRMW_XOR ATOMICRMW_MAX ATOMICRMW_MIN ATOMICRMW_UMAX ATOMICRMW_UMIN ATOMICRMW_FADD ATOMICRMW_FSUB ATOMICRMW_FMAX ATOMICRMW_FMIN ATOMICRMW_FMAXIMUM ATOMICRMW_FMINIMUM ATOMICRMW_FMAXIMUMNUM ATOMICRMW_FMINIMUMNUM ATOMICRMW_UINC_WRAP ATOMICRMW_UDEC_WRAP ATOMICRMW_USUB_COND ATOMICRMW_USUB_SAT FENCE | deferred to multi-wave verification: the result of an atomic access depends on the order of the agents, and a fence orders accesses for other agents (docs/verification-scope.md). The forms stay refused. They are never erased and never pure. | 26 UNSUPPORTED | 26 UNSUPPORTED | - | - |
| `DEF.ADDRESS` | ADDRSPACE_CAST FRAME_INDEX GLOBAL_VALUE PTRAUTH_GLOBAL_VALUE CONSTANT_POOL BLOCK_ADDR JUMP_TABLE DYN_STACKALLOC STACKSAVE STACKRESTORE VASTART VAARG | These opcodes make or use addresses, or change the stack. | - | - | - | - |
| `DEF.CONTROL` | BRINDIRECT BRJT INVOKE_REGION_START | Indirect control flow and exception regions are outside the supported control flow. | - | - | - | - |
| `DEF.EFFECT` | INTRINSIC_W_SIDE_EFFECTS INTRINSIC_CONVERGENT_W_SIDE_EFFECTS READCYCLECOUNTER READSTEADYCOUNTER READ_REGISTER WRITE_REGISTER TRAP DEBUGTRAP UBSANTRAP | These opcodes have side effects, and the program model has no events (docs/phase26/refinement.md). A barrier of the target is a convergent intrinsic of this form. Its synchronization is deferred to multi-wave verification (docs/verification-scope.md). | 1 UNSUPPORTED | 1 UNSUPPORTED | - | - |

## Version-inapplicable forms

| Form | Opcodes | Reason | Function, F0 | Function, F1 | Rewrite, F0 | Rewrite, F1 |
| --- | --- | --- | --- | --- | --- | --- |
| `INAPP.ONE_LANE` | Each opcode with a vector type. | A fixed vector with one lane is not a legal type in this revision. GlobalISel uses the scalar. This applies to each opcode. | - | - | - | - |
| `INAPP.SMULL_UMULL` | G_SMULL and G_UMULL. | G_SMULL and G_UMULL are not target-independent opcodes in the pin. The last opcodes of the multiply group in GenericOpcodes.td are G_UMULH and G_SMULH. The pin has AArch64 target opcodes with the same two names. The upstream revision has the target-independent opcodes. | - | - | - | - |
| `INAPP.CONSTANT.vector` | CONSTANT | A vector result is an invalid encoding. | - | - | - | - |
| `INAPP.BFX.vector` | SBFX UBFX | A vector result is an invalid encoding. The source has the type of the result (type index 0), so a vector source is invalid too. The verifier has no rule for the type of the offset and the size (AMB.BFX_VECTOR_RANGE). | 2 UNSUPPORTED | 2 INVALID_INPUT | 2 INVALID_INPUT | 2 INVALID_INPUT |
| `INAPP.MERGE.vector` | MERGE_VALUES | A vector source or result is an invalid encoding. Section 9 asks for compatible MERGE_VALUES, and for vectors there is none. | - | - | - | - |
| `INAPP.ASSERT_ALIGN.range` | ASSERT_ALIGN | An alignment below 1 or of 2^63 and more is an invalid encoding. The immediate is an int64_t, so 2^63 becomes a negative value. The parser rejects a literal that does not fit in 64 bits. | - | - | - | - |
| `INAPP.REG_OPERAND` | COPY and each opcode with a register operand. | Three register operands are invalid encodings. (1) A subregister index on a physical register. (2) A subregister index on a generic virtual register, which is a virtual register with no register class. (3) A generic virtual register use with the undef flag. These rules apply to COPY also. | - | - | - | - |
| `INAPP.BSWAP.odd` | BSWAP | A width that is not a multiple of 16 is an invalid encoding. | - | - | - | - |
| `INAPP.BITFIELD.dynamic` | EXTRACT INSERT EXTRACT_SUBVECTOR INSERT_SUBVECTOR SEXT_INREG | The position or size must be an immediate. A register operand is an invalid encoding. | - | - | - | - |
| `INAPP.STEP_VECTOR.fixed` | STEP_VECTOR | The result must be a scalable vector. | - | - | - | - |

## Ambiguous forms

| Form | Opcodes | Reason | Function, F0 | Function, F1 | Rewrite, F0 | Rewrite, F1 |
| --- | --- | --- | --- | --- | --- | --- |
| `AMB.BFX_RANGE` | SBFX UBFX | Result for lsb + width > N, lsb >= N or width = 0. The documents state the range as a property of the operands and give no result outside it. canCreateUndefOrPoison says that the opcodes create no poison, which does not fit a poison rule. | 4 REGIONS_PROVED | 4 REGIONS_PROVED | 4 INVALID_INPUT | 4 INVALID_INPUT |
| `AMB.BFX_VECTOR_RANGE` | SBFX UBFX | A scalar source and result with a vector offset and a vector size. The offset and the size have their own type index, and MachineVerifier tests only the result, so it accepts the form. The document gives one range for one value and no meaning for lanes. | 2 UNSUPPORTED | 2 UNSUPPORTED | 2 INVALID_INPUT | 2 INVALID_INPUT |
| `AMB.MULFIX_OVERFLOW` | SMULFIX UMULFIX | Effect of a result that does not fit. LangRef says undefined behavior. The intrinsics are marked speculatable, and the legalizer expands to a truncation. The effect of a poison operand depends on the same answer. | - | - | - | - |
| `AMB.FIX_ROUND_EDGE` | SMULFIX UMULFIX SDIVFIX UDIVFIX | The exact result lies between the largest representable value and the next one. Rounding down fits and rounding up does not. The pin does not say if the fit is tested before or after rounding. | - | - | - | - |
| `AMB.CARRY_WIDE` | UADDO SADDO USUBO SSUBO UMULO SMULO UADDE SADDE USUBE SSUBE | Four cases of a carry or an overflow result wider than 1 bit. (1) A carry input that is neither zero nor the true value of the target. (2) A wide carry input on a target whose true value is all ones: value tracking reads bit 0, but the generic lowering adds the zero-extended input. (3) A target with undefined boolean content: only bit 0 has a meaning. (4) Vector carry or overflow lanes wider than 1 bit. AArch64 uses all ones for a true vector lane, and no pinned rule connects that content to these opcodes. The clear cases are in S.OVERFLOW.wide and S.CARRY.wide. | 10 UNSUPPORTED | 6 PROVED, 4 REGIONS_PROVED | 10 INVALID_INPUT | 10 INVALID_INPUT |
| `AMB.COPY_PHYS_BITS` | TargetOpcode::COPY with a physical register | Contents of a physical register whose size is not the size of the copied type. (1) The place of the value: AMDGPU call lowering reads s16 as the low bits of a 32-bit copy, but s1 in $vcc is in a lane mask register. No general text gives the place. (2) The other bits of the register after a write. (3) A read with an LLT that is not the LLT of the write. | - | - | - | - |
| `AMB.CLASS_OPERAND` | COPY and each opcode, with a register operand that has a register class or is physical | Operands that the MachineVerifier accepts because they are not generic virtual registers. (1) A subregister index on a virtual register that has a register class which supports the index. The LLT rules then use the type of the complete register, and COPY omits the size test. The layout of the subregister comes from the target. (2) The undef flag on a physical register or on a virtual register with a register class. No text gives the value that an LLT reader of that operand gets. | 1 UNSUPPORTED | 1 UNSUPPORTED | - | - |
| `AMB.TYPE_UNCHECKED` | BUILD_VECTOR_TRUNC CONCAT_VECTORS INSERT_VECTOR_ELT EXTRACT_VECTOR_ELT | Type or count mismatches that the MachineVerifier accepts. (1) G_BUILD_VECTOR_TRUNC with a source count that is not the lane count. (2) G_CONCAT_VECTORS with another element type on the result. (3) An inserted element or an extracted result whose type is not the element type. The builder asserts (3) and, through the total size, a part of (2). No text gives a meaning. | 4 UNSUPPORTED | 1 INVALID_INPUT, 3 UNSUPPORTED | 4 INVALID_INPUT | 4 INVALID_INPUT |
| `AMB.COUNT_NARROW` | CTPOP CTLZ CTTZ CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON | Result type that cannot hold each count of a defined input: 2^M <= N for CTPOP, CTLZ and CTTZ, and 2^M < N for CTLS and the ZERO_POISON opcodes. Examples are G_CTLZ from s32 to s5 and G_CTLS from s32 to s4. The type indices permit it. No text says if the count wraps. | 6 REGIONS_PROVED | 6 REGIONS_PROVED | 6 INVALID_INPUT | 6 INVALID_INPUT |
| `AMB.WIDE_BOOL` | ICMP SELECT BRCOND | A wide scalar condition or condition lane that is not the true value of the target, and targets with undefined boolean content. DOC says zero or nonzero. The boolean content can define only bit 0. | - | - | - | - |
| `AMB.ASSERT_VIOLATED` | ASSERT_SEXT ASSERT_ZEXT ASSERT_ALIGN | Meaning of a false assertion. No text says poison or UB. The optimizer uses the promise as a fact. The documents permit replacement of the result by the source. | - | - | - | - |
| `AMB.ASSERT_ALIGN.npot` | ASSERT_ALIGN | An alignment below 2^63 that is not a power of two. The MachineVerifier accepts it. Value tracking uses the rounded-down logarithm. | 2 INVALID_INPUT | 2 INVALID_INPUT | 2 INVALID_INPUT | 2 INVALID_INPUT |
| `AMB.ASSERT_ALIGN.large` | ASSERT_ALIGN | A power of two below 2^63 with log2(align) > N, for example s8 with 512. This is possible only for N <= 61. N is the width of the scalar, of one lane or of the pointer. The MachineVerifier accepts it, because it tests only align >= 1. Value tracking then sets more low bits than the value has, and APInt asserts that this does not occur. No text says if the form is invalid or if it promises the value 0. | 2 INVALID_INPUT | 2 INVALID_INPUT | 2 INVALID_INPUT | 2 INVALID_INPUT |
| `AMB.UNDEF_MULTI_USE` | IMPLICIT_DEF ANYEXT VECREDUCE_ADD VECREDUCE_MUL VECREDUCE_AND VECREDUCE_OR VECREDUCE_XOR VECREDUCE_SMAX VECREDUCE_SMIN VECREDUCE_UMAX VECREDUCE_UMIN | Can two uses of one register with unspecified bits observe different values? LangRef says yes for undef. The GMIR documents say only undefined and unspecified. | - | - | - | - |
| `AMB.BITCAST_PARTIAL_POISON` | BITCAST UNMERGE_VALUES | A result lane that has both poison and defined bits. LangRef states a rule for the byte type. For integers it says only as if stored to memory and read back. | - | - | - | - |
| `AMB.UNMERGE_BIG_ENDIAN` | UNMERGE_VALUES | Bit order of <k x sN> to sT on a big-endian target. DOC orders results from low to high bits and does not define the low bits of a vector. | - | - | - | - |
| `AMB.SINGLE_PIECE` | MERGE_VALUES UNMERGE_VALUES | One source or one result of equal size. The MachineVerifier accepts it. The builder asserts at least two merge sources. | 2 INVALID_INPUT | 2 INVALID_INPUT | 2 INVALID_INPUT | 2 INVALID_INPUT |
| `AMB.SCALAR_BITCONTAINER.vector` | EXTRACT INSERT | G_EXTRACT and G_INSERT with a vector. DOC lists them as scalar operations. The MachineVerifier tests only total sizes, and the legalizer has code for a vector source. | 2 UNSUPPORTED | 2 UNSUPPORTED | 1 INVALID_INPUT, 1 UNSUPPORTED | 1 INVALID_INPUT, 1 UNSUPPORTED |
| `AMB.REDUCE_SHAPE` | VECREDUCE_ADD VECREDUCE_MUL VECREDUCE_AND VECREDUCE_OR VECREDUCE_XOR VECREDUCE_SMAX VECREDUCE_SMIN VECREDUCE_UMAX VECREDUCE_UMIN | A result narrower than the element, or a scalar source. The MachineVerifier tests only that the result is scalar. The legalizer has code for a scalar source. | 18 UNSUPPORTED | 18 UNSUPPORTED | 9 INVALID_INPUT, 9 UNSUPPORTED | 9 INVALID_INPUT, 9 UNSUPPORTED |
| `AMB.SHUFFLE_NEGATIVE` | SHUFFLE_VECTOR | Mask elements below -1. The parser accepts a negative literal and the MachineVerifier skips each negative value. Only -1 has a meaning. | 1 UNSUPPORTED | 1 UNSUPPORTED | 1 INVALID_INPUT | 1 INVALID_INPUT |
| `AMB.LANE_COUNT_UNCHECKED` | SHL LSHR ASHR ROTL ROTR FSHL FSHR USHLSAT SSHLSAT UADDO SADDO USUBO SSUBO UMULO SMULO CTPOP CTLZ CTTZ CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON | Two type indices with different lane counts. For shifts and rotates the MachineVerifier tests only vector against scalar. For the others it has no rule. No text gives a meaning. | 27 UNSUPPORTED | 6 INVALID_INPUT, 21 UNSUPPORTED | 27 INVALID_INPUT | 27 INVALID_INPUT |
| `AMB.NEGATIVE_OFFSET` | EXTRACT INSERT | A negative bit offset. The MachineVerifier adds it to the size and compares with the register size, so it can accept the form. | 2 UNSUPPORTED | 2 UNSUPPORTED | 2 INVALID_INPUT | 2 INVALID_INPUT |
| `AMB.FLAG_ON_OTHER_OPCODE` | Each opcode whose form does not list the flag. | A poison flag on an opcode that has no rule for it, such as nuw G_AND. The parser accepts each flag on each opcode and the MachineVerifier tests no poison flag. The same applies to unpredictable on an opcode other than G_SELECT, because LangRef permits the metadata only on a branch, a select and a switch. | 5 UNSUPPORTED | 5 UNSUPPORTED | 5 INVALID_INPUT | 5 INVALID_INPUT |
