# Integer Legalizer functions of LLVM

Each file has complete functions of the file with the same name in
`llvm/test/CodeGen/AMDGPU/GlobalISel`. The head comment and the functions are copied byte for byte. The other
functions of the source files are left out.

| Item | Value |
|---|---|
| Source | The checked-out files of the local LLVM tree at `dad0d102e174a2df80d81c311c09a45d080bfe66`, the source commit of the frozen `llc` in `../24.0.0git/identity.json` |
| Input | The MIR body of the function |
| Output | The `CHECK` lines of the function. `update_mir_test_checks.py` wrote them from the output of `llc -run-pass=legalizer` |

## Limits

- The output is a recorded text, not a MIR dump. `tests/legalizer_cases.py` replaces the FileCheck names of the registers
  with numbers and changes nothing else. Nobody ran `llc` for these files in this repository. The untouched captures
  of real runs are in `../24.0.0git/legalizer-integer` and `../24.0.0git/legalizer-carry`.
- The files are not compared with the model pin (`HEADER["llvm"]` in integration/worker.py).

## Verdicts

`tests/legalizer_cases.py` has the expected verdict of each function and its mutant. These correct pairs have no proof:

| Function | Reason |
|---|---|
| `test_add_s33` | The high 31 bits of a `G_ANYEXT` result become a sum. The search has no plan for this choice |
| `test_mul_s64`, `test_mul_s96` | A product as 32-bit products. The strategy `words` is linear |
| `saddsat_s16` | A planned `G_ANYEXT` and a saturating sum in the high half. The Lean budget ends |
| `saddsat_s64` | A signed comparison of a sum of two words. No strategy has both |
| `test_uadde_s64`, `test_merge_s64_s16_s16_s16_s16` | `register-alias`: an output register is a part of another input register, or the reverse |
