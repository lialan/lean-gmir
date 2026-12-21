# Package D: index of D01 to D20

Package D has M01, integer instructions with two results, and M02, bit-level
composition. Each row names pairs that `gmir diff` and strict replay run, in the
column of their function verdict.

| Issue | Cases | Case file | Pipeline test | Definitions |
| --- | --- | --- | --- | --- |
| M01 | D01 to D10 | `cases()` in [test_multi_result.py](../../tests/test_multi_result.py) | [test_multi_result.py](../../tests/test_multi_result.py) | [multi-result.md](multi-result.md) |
| M02 | D11 to D20 | [bit_cases.py](../../tests/bit_cases.py) | [test_bits.py](../../tests/test_bits.py) | [bit-composition.md](bit-composition.md) |

The documents in the last column have the complete lists of pairs for each case, the
independent checks of the definitions, the LLVM sources and the limits.
`LEDGER` in test_bits.py checks the M02 rows against the case file.
[coverage.json](coverage.json) is the opcode coverage inventory of all P0 issues.

## Package completion (spec 7.4)

| Requirement | M01 | M02 |
| --- | --- | --- |
| MIR input support | 12 instructions, `region_graph.PAIRS` | 5 instructions, `region_graph.check_operands` |
| Authoritative semantic definitions | `Overflow.eval`, `Carry.eval`, `divRem` | `Pieces.eval`, `extractBits`, `insertBits`, copy for `G_BITCAST` |
| Definedness semantics | Poison operands, and the immediate UB of a division | Poison of the whole value, no immediate UB |
| Function-level verification | D04, D06, D07, D09, D10 | D11, D12, D14, D15, D17, D18, D19 |
| Counterexamples | D01 to D03, D05 to D08 | D13, D16, D17, D18, D20 |
| Composition | `crossing`, `real_add_carry` (D10) | `crossing` (D19): both parts of an unchanged unmerge cross a region boundary |
| Strict replay | `Functions.test_strict_replay_decides_again` | `Functions.test_strict_replay_decides_again` |

## The two issues together

- An unmerge is an operation with several results, as the M01 instructions are. Both
  use one Lean instruction for each result, next to each other, with the same
  operands. `region_program.Program.where` places result k of n at the instruction
  n - k from the end. For two results this is the rule of M01.
- `region_graph.results` counts the results of both kinds: 2 for an M01
  instruction, 2 to 64 for an unmerge. Another count is `INVALID_INPUT`. Another
  operation with several results stays `unmodeled-multi-result`.

```sh
PYTHONPATH=tests:region-core/tests python3 -B -S -m unittest test_multi_result test_bits test_coverage
```
