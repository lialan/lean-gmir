# The frozen inventory of Phase 2.8

The data is in the part `memory` of the one registry, [coverage.json](../phase26/coverage.json).
[test_memory_registry.py](../../tests/test_memory_registry.py) checks it. This page explains it and does not repeat it.

| Key | Content | Item |
| --- | --- | --- |
| `dependencies`, `ownership`, `interfaces` | The accepted base, one owner for each component, and what a stage waits for | 28G01 |
| `target`, `addressSpaces`, `refusedSpaces`, `access` | The layout of the target, with a citation for each row | 28G02 |
| `forms`, `origins`, `vocabulary` | Opcode, form, space, width, alignment and observability, with the source of each field | 28G03 |
| `compilers`, `historicalCases`, `workloads` | The inputs and their expected results | 28G04 |
| `acceptance` | The ledger: 62 items with 218 subcases | All |
| `evidence` | The cited lines of the model pin | All |

The stage base is `c7b6d980c8b2b49da5d8336c82a0f115148454dc`. The model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.

## Rules for a later stage

- Change only `status` and `evidence` of a subcase, `status` of an interface, and the capture of a workload. Remove no row.
- The expected result was written before the run. If a source shows that it is wrong, add the source and the old value.
- `evidence` of a subcase names a file, or a file and a test.
- PASS of a subcase and the verdict of the program are two things. If the expected result is REFUTED and the program says REFUTED, the subcase has PASS.
  If the expected result is PROVED and the program says UNKNOWN, it has FAIL.

## Decisions of stage G

The preparation left some rows open. These are the decisions.

| Subject | Decision | Source |
| --- | --- | --- |
| Triple | `amdgcn-amd-amdhsa` with gfx1250. Unaligned access mode is on there | GCNSubtarget.cpp:99-100 |
| Integer of another width in `G_PTRTOINT` and `G_INTTOPTR` | Mandatory: zero extension or truncation | LangRef and the lowering agree |
| `nonnull` on an address space cast | Mandatory: null gives poison | LangRef, `addrspacecast` |
| `nuw` and `nusw` on `G_PTR_ADD` | Mandatory: the rules of `getelementptr`. The IR translator copies the flags | LangRef, IRTranslator.cpp:2411 |
| `inbounds` | Deferred: it needs the extent of the allocated object | LangRef, `getelementptr` |
| Any-extending load to s64 from 1, 2 and 4 bytes | Mandatory, as an input of the legalizer | legalize-load-global.mir |
| Buffer pointers | Excluded. Acceptance by the legalizer is no evidence of support: a general test runs before the rule that refuses them | AMDGPULegalizerInfo.cpp:1682-1691 |
| Store to space 4 | Ambiguous: no source gives a meaning. No verdict | AMDGPUUsage |
| `G_MEMCPY_INLINE` with equal ranges | Ambiguous: LangRef contradicts itself. No verdict if the answer depends on it | LangRef, `llvm.memcpy.inline` |
| Indexed accesses | AMDGPU has none. The cross-check target is AArch64, and its results are no AMDGPU results | AMDGPULegalizerInfo.cpp:2331-2334 |
| Constant pool, `G_BZERO` | AMDGPU has no rule for them | No use in `lib/Target/AMDGPU` |

## Two compilers

`llc` with the SHA-256 `2c404c90…` made the historical captures. It is also the only `llc` on the machine. Its stamp is `4991ea57…`,
so its source is older than the model pin. The field `sourceCommit` in the older file `identity.json` names the head of the
checkout and not the source of the binary.

There is no binary of the model pin. The CHECK lines of its tests say what it prints. For the nine cases,
`Pinned.test_the_captures_agree_with_the_check_lines` compares the input and the output of the captures with the tests at the pin: they are the same.
The Legalizer files have no capture yet, and the registry says `NOT RUN`.

`baseline` of a combiner file has the number of functions for each status, from the unchanged product of the stage base, and the answer of
strict replay. `NO EVIDENCE` says that the product admitted no function of the file, so there is nothing to replay. No file has a function
verdict there.

## The nine historical cases

At the stage base each case has the result `REGIONS_REFUTED`, and no function verdict. The local counterexample gives the loaded value
`ffffffff` or `80000000`, and no byte in memory gives this value. So it is no refutation of the function. The expected result of 28B is PROVED,
with one mutant for each case that is REFUTED. The captures are in
[historical-loads](../../tests/gmir/fixtures/historical-loads/README.md).

## Check

```sh
lake build
lake env lean tests/MemoryModel.lean
python3 -B -S -m unittest discover -s tests -p "test_memory_registry.py"
python3 -B -S -m unittest discover -s tests -p "test_memory_contract.py"
```
