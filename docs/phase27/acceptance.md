# Phase 2.7 acceptance record

Phase 2.7 gives contextual integer facts, dynamic fields, fixed-point arithmetic and fixed-length integer vectors to the function
theorem. This page is the entry of the phase. It has the identity of the runs, the results, the open limits and the commands. It repeats
no rule: the documents in the table [Documents](#documents) are the authority.

- The acceptance items 27A01 to 27C20 are `PASS`: 56 IDs with 2180 cases. 1034 cases are `PROVED` and 828 are `REFUTED`, and strict replay accepted each claim. The other cases must have no claim, or they are correct pairs without a proof. The items 27D01 to 27D12 are below.
- Each of the 89 mandatory forms of F0 has a function proof and a function refutation.
- The corpus has 224 function proofs, 94 more than the baseline of the phase, and the same 10 refutations. No claim is lost.
- Of the changed functions in scope in the AMDGPU Legalizer set, 54.0 % are `PROVED`. The rest is [listed](#forms-without-a-verdict).
- The proof of 100,009 instructions in one file needs 8.8 GB and not 56.3 GB (F26-058).

The gate of stage D runs the complete regression matrix, the batches, the probes, the workloads, the corpus and the performance runs
again on the delivered source, and the stage has a commit only if this gate passes. Its log is `.build/phase27/D.gate.log`, which is not in
the repository. The numbers below come from the runs of the implementation, on the same product source.

## Identity

| Item | Value |
| --- | --- |
| Baseline of the phase (F0) | `c7b6d980c8b2b49da5d8336c82a0f115148454dc` |
| Base of stage D | `bdcce72070eb1e716ffc404a453fe13e6eb709f5` |
| Candidate | The commit that adds this page. A file cannot name its own commit |
| Checker digest | `0c78a434eb7b363d142d6439e86b5c306e620b2096a48a2847777d074b1d54da`. Each manifest of the runs below has it |
| LLVM model pin | `37a1706d0eac1774701a0a44d9fb4fa542f56fde` |
| `llc` | LLVM `4991ea572754f3b9411c6ec4afc8ccf506369633`, SHA-256 `2c404c906bbdee1b01d51bd47396cf2019fd771e545d40458796f68a8a1de53f`. It is not built from the model pin |
| Lean | `leanprover/lean4:v4.37.0`, no packages |
| Targets | `amdgcn-amd-amdhsa` with `gfx1250` and `+wavefrontsize32`. AArch64 is a comparison set. Each target is little-endian |
| Corpus | 83 directories: 81 pairs with 771 functions, and 2 captures that failed |

The claims are about one execution context, at most one wave ([verification-scope.md](../verification-scope.md)). A claim with a memory
access has the interference assumption of Phase 2.8 in its row.

## Documents

| Subject | Document |
| --- | --- |
| The one inventory with F0 and F1 | [coverage.json](../phase26/coverage.json). [forms.md](forms.md) is a view that a command makes |
| Entry gate G01 to G05, F0 and the complete ledger | [g0-f0.md](g0-f0.md) |
| Facts, edges, assertions, poison (A) | [facts.md](facts.md), [joins.md](joins.md), [batch-a.md](batch-a.md) |
| Fields, fixed point, wide truth values, carries, two results (B) | [fields-and-fixed-point.md](fields-and-fixed-point.md), [scalar-forms.md](scalar-forms.md), [integer-flows.md](integer-flows.md), [batch-b.md](batch-b.md) |
| Fixed-length vectors (C) | [vectors.md](vectors.md), [vector-operations.md](vector-operations.md), [vector-flow.md](vector-flow.md), [batch-c.md](batch-c.md) |
| Where a rule belongs | [families.md](../families.md) and one page for each family |

## Acceptance of stage D

| ID | Scope | State | Evidence |
| --- | --- | --- | --- |
| 27D01 | Repository | PASS | Clean `lake build`. The gate refuses `sorry`, `axiom` and `native_decide`. `tests/Trust.lean` and the audits print the axioms. `region-core/` builds alone, and it has no target rule ([Trusted parts](#trusted-parts)) |
| 27D02 | Production function | PASS | The complete matrix, with the modules of the Phases 2.5 and 2.6 (`count_mask` and its mutants, choices, several results, default and total requests) |
| 27D03 | Production function | PASS | `test_acceptance_27.Entries`: one pair of each package through `diff`, `diff --forward`, `offline` and `pass`, with one statement and one verdict. Another direction or a total request has another identity |
| 27D04 | Production function | PASS | Strict replay accepted each claim of the batches, the probes, the workloads and the corpus. No evidence was absent |
| 27D05 | Production function | PASS | `test_acceptance_27.Tampering`: one change at a time in source, target, direction, conclusion, flag, width, shape, lane map, predicate, outputs, assumption, edge, choice and version. No altered claim is accepted |
| 27D06 | Production function | PASS | `test_acceptance_27.Cache`: cold and warm runs agree. An upstream fact, a data layout and a semantic revision invalidate what depends on them. An empty scope, a skipped unit, a local result and an unsupported function fail strict CI |
| 27D07 | Production function | PASS | [Workloads](#workloads): the combiner corpus, 56 files of the AMDGPU Legalizer and 14 files of AArch64. The changed inputs of the batches are not in these numbers |
| 27D08 | Production function | PASS | [Pull request](#pull-request): a stored capture of LLVM PR 253730 with real `llc` output, through `verify --pr`. It is no live request |
| 27D09 | Production function | PASS | [History](#history): no claim is lost, and each new one has a class |
| 27D10 | Performance | PASS | [Performance](#performance) and [Long functions](#long-functions) |
| 27D11 | Repository | PASS | [One owner for each rule](#one-owner-for-each-rule) |
| 27D12 | Repository | PASS | [Tracker issues](#tracker-issues). `form_evidence.py trace A01` prints the way from the issue to the cases, theorems and tests |

## F1 against F0

[form_evidence.py](../../tests/form_evidence.py) writes the key `f1` of the inventory. It reads the outputs of the batches and of the
workloads. A form has evidence only if the MIR text of a decided case has the form and strict replay accepted the case. Nobody writes a
state by hand, and a support table is no evidence. `measured` is F0, and the gate compares it with the base: the 89 mandatory forms and their
classes are the same.

| Class | Forms | With a function proof | With a function refutation | With strict replay | Decided in a real compiler output |
| --- | --- | --- | --- | --- | --- |
| `mandatory` | 89 | 89 | 89 | 89 | 56 |
| `ambiguous` | 23 | 0 | 0 | 0 | 0 |
| `deferred` | 16 | 2 | 2 | 2 | 0 |
| `preserved` | 13 | 7 | 7 | 7 | 2 |
| `version-inapplicable` | 10 | 0 | 0 | 0 | 0 |

Each of the 89 mandatory forms has a proof, a refutation and strict replay. 33 of them have no decided function in the real outputs: `S.FREEZE`, `S.ASSERT_ALIGN.int`, `S.BARRIER`, `S.ABD`, `S.AVG`, `S.ICMP.wide`, `S.CMP3`, `S.SELECT.wide`, `S.BRCOND.wide`, `S.SDIV`, `S.SREM`, `S.UDIVREM`, `S.SDIVREM`, `S.TRUNC_SAT`, `S.CTLS`, `S.COUNT_ZP`, `S.CLMUL`, `S.MULFIX`, `S.MULFIXSAT`, `S.DIVFIX`, `S.DIVFIXSAT`, `S.BITCAST`, `BRIDGE.COPY.class`, `V.SPLAT`, `V.INSERT_SUBVECTOR`, `V.EXTRACT_SUBVECTOR`, `V.UNMERGE.regroup`, `V.PHI`, `V.FREEZE`, `V.SELECT.lane.wide`, `V.SELECT.whole.wide`, `V.REDUCE.same`, `V.REDUCE.wide`.

These deferred forms have evidence too, and F0 keeps them out of the denominator: `DEF.IMPLICIT_DEF.vector`, `DEF.ASSERT_ALIGN.ptr`.

One ambiguous form has another `handling` than at F0, and its class is the same. `AMB.CARRY_WIDE`:
`setBooleanVectorContents(ZeroOrOneBooleanContent)` of AMDGPU decides a lane of a carry. On AArch64 a true lane is all ones, and the
function has no verdict.

## Workloads

[workloads.py](workloads.py) runs the passes, and it takes the scope of a function from its text and the inventory and never from its
verdict. The three rates are separate, and the last one is no kind of success.

|  | Combiners (corpus) | AMDGPU Legalizer | AArch64 |
| --- | --- | --- | --- |
| Files requested | 83 | 56 | 14 |
| Files captured | 81 | 56 | 14 |
| Functions | 771 | 1058 | 225 |
| Unchanged | 218 | 196 | 53 |
| Changed | 553 | 862 | 172 |
| Changed, in scope | 204 | 661 | 155 |
| Changed, out of scope | 349 | 201 | 17 |
| Changed, not classified | 0 | 0 | 0 |
| `PROVED`, in scope | 174 (85.3 %) | 357 (54.0 %) | 80 (51.6 %) |
| `REFUTED`, in scope | 10 (4.9 %) | 2 (0.3 %) | 0 (0.0 %) |
| No function verdict, in scope | 9.8 % | 45.7 % | 48.4 % |
| `PROVED`, all changed | 224 (40.5 %) | 358 (41.5 %) | 83 (48.3 %) |
| `REFUTED`, all changed | 10 (1.8 %) | 2 (0.2 %) | 0 (0.0 %) |
| No function verdict, all changed | 57.7 % | 58.2 % | 51.7 % |
| `UNSUPPORTED`, all changed | 291 | 408 | 79 |

The two failed captures of the corpus have their reasons in the inventory (`f1.corpora`). Older reports did not show them.

### Two defects in the output of LLVM

The Legalizer of this `llc` gives these outputs from the tests of LLVM. The answers of the tool are correct:

- `legalize-rotl-rotr`: `rotl_i64` and `rotr_i64` are `REFUTED`. With the amount 0 both shifts give the operand, and
  `disjoint G_OR %x, %x` is poison for each operand that is not 0. The input of the counterexample is `x = 1` with the amount 0.
- 10 functions with shifts and carries of odd widths, for example `test_shl_s65_s32`, are `INVALID_INPUT`. The output reads `%22` in
  `%5:_(s32) = G_TRUNC %22(s64)`, 13 instructions before the only definition of `%22`.

### Forms without a verdict

These are the reasons for the changed functions in scope without a verdict, over the three sets. They are the order of the next work.

| Reason | Functions | Smallest function |
| --- | --- | --- |
| `nondeterministic-value` | 163 | Combiners (corpus): `postlegalizer-combiner-buildvector-identities/v2s16_undefhi` |
| `unmodeled-type` | 86 | AMDGPU Legalizer: `legalize-freeze/test_freeze_s448` |
| `bounded search exhausted with an open Lean goal` | 61 | Combiners (corpus): `combine-shift-imm-chain-shlsat/sshlsat_1` |
| `no observable output` | 18 | Combiners (corpus): `regbankcombiner-smed3/test_max_K0min_K1Val__v2i16` |
| `register-view` | 11 | AMDGPU Legalizer: `legalize-extract-vector-elt/extract_vector_elt_var_v8i32` |
| `definition after its use` | 10 | AMDGPU Legalizer: `legalize-shl/test_shl_s65_s32_constant8` |
| `unmodeled-flag` | 10 | AArch64: `combine-select/select_icmp_sge_t_f_t_f_smax_t_f` |
| `Lean budget exhausted` | 8 | Combiners (corpus): `combine-shift-imm-chain-shlsat/sshlsat_i64` |
| `unowned-node` | 8 | AMDGPU Legalizer: `legalize-freeze/test_freeze_v3s8` |
| `no reason` | 6 | AMDGPU Legalizer: `legalize-smulh/test_smulh_s64` |
| `composition` | 5 | Combiners (corpus): `postlegalizer-combiner-trunc-bitcast-buildvector/s32_trunc_v2s32_buildvector_multiple_users` |
| `DAG exceeds node or poison case budget` | 4 | AMDGPU Legalizer: `legalize-insert-vector-elt/insert_vector_elt_v4s32_s32_look_through_trunc_0` |

## History

`report.py corpus` compares the baseline of the phase with the candidate, on the same 81 pairs. No claim is lost or contradicted.

| Change | Functions | Class |
| --- | --- | --- |
| `UNSUPPORTED` to `PROVED` | 84 | New proof |
| `UNSUPPORTED` to `NO_GMIR_CHANGE` | 27 | The text of the function is equal on both sides |
| `UNSUPPORTED` to `UNKNOWN` | 15 | No function claim in either run |
| `REGIONS_REFUTED` to `PROVED` | 9 | New proof |
| `REGIONS_PROVED` to `PROVED` | 1 | New proof |
| `UNSUPPORTED` to `REGIONS_PROVED` | 1 | No function claim in either run |

The baseline refused a function with an unknown operation before it compared the two sides. The trunk also has the stages of the Phases 2.8 and 2.9, so the new proofs are not all from this phase: the row of each function is in `changes.csv` of the gate.

## Pull request

[pr_capture.py](../../tests/pr_capture.py) runs `gmir verify --pr` with a real Git repository and the byte-exact inputs in
`tests/gmir/fixtures/pr-253730/`. The MIR of this capture was made by `llc` before and after the change of
[LLVM PR 253730](https://github.com/llvm/llvm-project/pull/253730). The answers of GitHub are recorded. So the capture shows the unified
driver and the binding of the revisions. It shows no live automation, and no test expectation is an input.

## Performance

Both revisions ran on one host with 32 cores at the same time, so both had the same load. The wall time is the best run, `Slowest` is the other end of
its range, and the CPU time is the median. The peak is the largest process. With one to three runs, no percentile is given. `old` is the baseline
of the phase. It has no verdict for contextual facts and vectors, so these two have no old time: this is a gap of the measurement.

| Workload | Runs | Wall old, s | Wall new, s | Slowest new, s | CPU old, s | CPU new, s | CPU ratio | Peak old, MB | Peak new, MB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Bit fields | 3 | 8.45 | 8.29 | 9.54 | 9.12 | 9.35 | 1.03 | 1720 | 1761 |
| Several blocks | 3 | 4.98 | 4.77 | 6.22 | 4.83 | 4.82 | 1.00 | 1600 | 1627 |
| Choices | 3 | 10.1 | 10.35 | 12.25 | 10.99 | 10.9 | 0.99 | 1616 | 1650 |
| Contextual facts | 3 | - | 10.98 | 11.49 | - | 15.27 | - | - | 1658 |
| Arithmetic with flags | 3 | 6.93 | 7.18 | 7.92 | 7.88 | 7.88 | 1.00 | 1632 | 1667 |
| Local change, empty cache | 1 | 22.41 | 32.32 | 32.32 | 112.49 | 67.37 | 0.60 | 2444 | 1940 |
| Local change, warm cache | 3 | 6.68 | 6.39 | 6.68 | 7.63 | 6.45 | 0.85 | 2457 | 1892 |
| 512 instructions | 3 | 39.47 | 65.54 | 72.74 | 119.37 | 66.75 | 0.56 | 3446 | 2816 |
| Loop (`count_mask`) | 3 | 6.49 | 5.58 | 5.74 | 6.19 | 6.13 | 0.99 | 1621 | 1649 |
| Two results | 3 | 8.15 | 8.05 | 8.36 | 11.67 | 11.58 | 0.99 | 1695 | 1758 |
| Small rewrite | 3 | 4.44 | 4.52 | 4.62 | 4.65 | 4.64 | 1.00 | 1601 | 1630 |
| Vectors | 3 | - | 6.36 | 6.45 | - | 9.77 | - | - | 1674 |
| Strict replay: Bit fields | 1 | 5.53 | 6.22 | 6.22 | 5.23 | 5.36 | 1.02 | 1713 | 1755 |
| Strict replay: Several blocks | 1 | 2.71 | 2.51 | 2.51 | 2.62 | 2.51 | 0.96 | 1610 | 1619 |
| Strict replay: Choices | 1 | 4.99 | 4.8 | 4.8 | 4.64 | 4.45 | 0.96 | 1628 | 1647 |
| Strict replay: Contextual facts | 1 | - | 5.48 | 5.48 | - | 6.16 | - | - | 1657 |
| Strict replay: Arithmetic with flags | 1 | 4.43 | 4.18 | 4.18 | 3.98 | 3.77 | 0.95 | 1613 | 1653 |
| Strict replay: 512 instructions | 1 | 29.86 | 65.17 | 65.17 | 121.94 | 65.41 | 0.54 | 3427 | 2804 |
| Strict replay: Loop (`count_mask`) | 1 | 3.43 | 2.83 | 2.83 | 3.21 | 3.16 | 0.98 | 1616 | 1652 |
| Strict replay: Two results | 1 | 6.03 | 7.14 | 7.14 | 7.5 | 7.61 | 1.01 | 1692 | 1723 |
| Strict replay: Small rewrite | 1 | 2.33 | 2.3 | 2.3 | 2.39 | 2.34 | 0.98 | 1595 | 1632 |
| Strict replay: Vectors | 1 | - | 5.55 | 5.55 | - | 6.32 | - | - | 1676 |

- Each other result is `PROVED` or `ACCEPTED` with both revisions.
- **512 instructions**, and the first run of the incremental case, need more wall time and about half of the CPU time. The commands of one
  file run one after the other now. In parallel they took more CPU time and memory than they saved ([Long functions](#long-functions)).
  A file in chunks still uses several processes.

### Long functions

This closes F26-058. The proof reads the register numbers in parts ([Reads.lean](../../GMIR/Reads.lean)), each block has its own
definition, and Lean elaborates the commands of a file in order. No verdict changed. 1 GB is 10^9 bytes.

One chain of 100,009 instructions, one run, on one host with other jobs:

| Mode | Wall before, s | Wall now, s | Peak before, GB | Peak now, GB |
| --- | --- | --- | --- | --- |
| One file | 380 | 416 | 56.3 | 8.8 |
| Chunks | 309 | 188 | 50.3 | 2.8 |

Phase 2.6 recorded 49.6 GB for one file, and Phase 2.5 recorded 8.1 GB. `before` is the base of this stage.

Functions with many blocks, [diamonds.py](../phase26/diamonds.py). The time is the smaller CPU time of two runs:

| Diamonds | Blocks | CPU before, s | CPU now, s | Ratio |
| --- | --- | --- | --- | --- |
| 25 | 76 | 7.4 | 5.0 | 0.68 |
| 50 | 151 | 14.4 | 8.6 | 0.60 |
| 100 | 301 | 34.8 | 17.9 | 0.51 |
| 200 | 601 | 106.3 | 33.8 | 0.32 |
| 400 | 1201 | 352.3 | 68.7 | 0.20 |

The largest cost was not the check of the register numbers. One table for all blocks was unfolded again for each block, and the commands that ran at the same
time waited for each other. The gate permits a factor of 3 for two times the blocks, and 16 GB for the longest chain.

## Trusted parts

| Part | Added by Phase 2.7 | Check |
| --- | --- | --- |
| Lean statements | The meanings of the assertions, fields, fixed-point operations, truth values and lanes in `GMIR/` | A reader must accept these definitions. Interpreters of the tests that use nothing of the pipeline agree with each verdict of the case tables |
| Lean proofs | Facts, joins, lane operations, reads of registers | The kernel, `leanchecker` on the library, and the axioms `propext`, `Classical.choice` and `Quot.sound` only |
| Importer | The families in `integration/families/`, `region_vector.py`, `region_vector_ops.py`, `region_asserts.py` | It writes the Lean term from MIR. Strict replay writes it again and compares |
| Search | `region_facts.py`, `region_joins.py`, `region_invariants.py` | Not trusted. Lean refuses a wrong fact (`test_facts`, `test_joins`) |

## One owner for each rule

| Definition | State | Path |
| --- | --- | --- |
| Meaning, check and tactic of an operation | Reused by the scalar and the vector path | `integration/families/`, for example `truths.py`: the scalar reader, each lane of a vector and the standalone rewrite read one rule |
| Function theorem and strict replay | Reused | `integration/region_program.py`, `integration/region_replay.py` |
| Policy of a verdict and of the exit codes | Reused | `integration/verdict.py` |
| Names of the fixed-point operations | Changed: two tables became one | `integration/families/fixedpoint.py` |
| Rounding, one direction | Changed: the theorem gives both directions | `GMIR/FixedBoth.lean` |
| Check of the register numbers | Changed: one table became parts | `GMIR/Reads.lean`, `integration/region_reads.py` |
| Live-in registers of the test inputs | Two private copies retired | `tests/region_fixtures.py`, used by `legal_mir.py`, `legal_pairs.py` and `store_cases.py` |
| Inventory | Reused. F1 is a key of the same file | `docs/phase26/coverage.json` |
| Issues | No database. `form_evidence.py export` prints rows for a tracker, and nothing publishes them | `tests/form_evidence.py` |

`test_entry_parity` and `test_acceptance_27.Entries` compare the ways into the one checker. `test_families` refuses a rule outside of the registry.

An open item is as visible as a closed one: the export has `DEF.SCALABLE` with its class, its reason and the first stage without evidence.

## Tracker issues

The owner of the tracker decides if an issue closes. `form_evidence.py check` refuses a recommendation to close without the evidence.

| Issue | Subject | Acceptance IDs | Forms with a proof and with a refutation | Open | Recommendation |
| --- | --- | --- | --- | --- | --- |
| A01 | Contextual integer assertions and the constant barrier | 19 PASS | 3 and 3 of 3 | G_ASSERT_ALIGN on a pointer needs the pointer model. Phase 2.8 (28A) has its records in `memory`. | Close the integer part. Keep the part with pointers open or split it. |
| I03 | Dynamic fields, bit insertion, fixed point | 6 PASS | 7 and 7 of 7 | A field or a scale without a proof of its range has no result in the pin, so it has no claim. | Close. |
| V01 | Fixed-length integer vectors | 20 PASS | 29 and 29 of 29 | Scalable vectors, vectors of pointers and floating-point lanes. A byte order other than little-endian is refused. | Close for fixed-length integer vectors. Keep DEF.SCALABLE open. |
| X02 | The pin, the upstream difference and G_ORC_B | - | 0 and 0 of 10 | None. `upstream` and `outsideUniverse` have the records: G_SMULL and G_UMULL are not in the pin, and G_ORC_B is no generic opcode there. | Close. The evidence is test_forms.Pin and not a proof. |
| D01 | Memory | - | 0 and 0 of 4 | Phase 2.8 owns it. | Keep open. |
| D02 | Memory in historical combines | - | 0 and 0 of 2 | Phase 2.8 owns it. | Keep open. |
| F01 | Floating point | - | 0 and 0 of 6 | Phase 2.9 owns it. | Keep open. |
| X01 | Other effects and target instructions | - | 0 and 0 of 3 | No stage of this phase has it. | Keep open. |

## Open limits

A correct pair without a verdict is a limit and no error. No acceptance ID and no mandatory form needs one of these:

- **One undefined value as the divisor and the dividend.** A correct pair with this value has no proof (`OPEN` in
  [shared_choice_cases.py](../../tests/shared_choice_cases.py)).
- **Relations of values between blocks.** A fact has bits, an interval, or two equal PHIs of one block ([joins.md](joins.md)).
- **An operation that needs a direction of rounding in the function theorem.** The lowerings of the fixed-point divisions are standalone proofs
  (`test_scalar_pairs.STANDALONE`), and the function pairs change their operands.
- **A poison lane next to a defined lane in a wider lane** gives no refutation ([vector operations](vector-operations.md#bit-conversions)).
  Stage D enforces this rule of F0, so two refutations of batch C are withdrawn: `c15_poison_spreads_back` and
  `c15_same_group_is_poison_back`.
  In a function with memory the search uses defined input registers only. A lane that an arithmetic flag makes poison is not
  examined there.
- **Scalable vectors, vectors of pointers and big-endian lanes** have no model.
- **Free lanes and wide types of the Legalizer** are most of the [open reasons](#forms-without-a-verdict).

## Illegal test inputs

`test_machine_verifier_accepts_each_input` runs MachineVerifier on both sides of each production pair. A class names its deliberately illegal inputs
in `ILLEGAL`. The test requires that LLVM rejects each of them, and another test of the class checks the reason of the refusal:

| Inputs | LLVM rejects | Class |
| --- | --- | --- |
| `operand_*`, `effect_no_operand*`, `*_no_operand`, `vector_gap_two*` | No memory operand, two of them, or one that contradicts the instruction | `test_loads.Operands`, `test_memory.Effects`, `test_composition.Refusals`, `test_memory_forms.Vectors` |
| `shared_loop_late` | A physical register that is live into a block of a loop | `test_loads.Shared` |
| `frame_undeclared` | A frame index without its object | `test_objects.Frames` |

## Skipped tests

These tests of the complete matrix skip themselves. The gate compares this table with the logs.

| Test | Reason in the log | Note |
| --- | --- | --- |
| `test_region_discovery.RD04.test_RD04_two_phase_alignment_end_to_end` | GMIR pipeline: the aligner gives no sync/half phase plan | A plan of the alignment. No item of this phase needs it |
| `test_region_alignment.FixedMachine.test_every_length_is_proved_in_both_modes` | set GMIR_FIXED_MACHINE=1 | The chains with up to 100,009 instructions. The gate runs them alone |
| `test_vector_flow.Provenance.test_the_upstream_input_is_the_file_of_the_pin` | set LLVM_SRC to a checkout of LLVM | The gate runs it with this variable |

RD03 and RD05 skipped themselves before. RD03 runs now for the lanes of an LLVM vector. A write under EXEC, the mask of the hardware lanes, is
no generic operation of the pin, so it stays out of scope. RD05 runs with the memory model of Phase 2.8.

## Deferred findings

Each open finding of Phase 2.7, and each finding of Phase 2.6 that moved to this stage, has one of these results. A test without a file name is in
[test_deferred_27.py](../../tests/test_deferred_27.py).

| Finding | Result |
| --- | --- |
| F26-058 | Fixed. [Long functions](#long-functions) has the measurements before and after |
| F26-063 | Fixed. [choices.md](../phase26/choices.md) and [bit-composition.md](../phase26/bit-composition.md) separate the bits of a floating-point register from arithmetic. `Graphs.test_a_choice_of_a_floating_point_register` |
| F26-064 | Fixed. The gate counts open and moved findings apart |
| F27-001, F27-002 | Fixed. `Families.test_a_directory_that_is_a_link`, `Families.test_an_incomplete_declaration` |
| F27-003 | Fixed. `Families.test_a_result_number_is_written` |
| F27-009, F27-015 | Fixed. [reverse_requests.py](../../tests/reverse_requests.py) runs the mode, and `verdicts.py` compares it. `test_families` |
| F27-010, F27-011 | Fixed. A claim is a field that states an answer. `test_families.Records.test_the_text_of_an_input_is_no_claim` |
| F27-012 | Repaired before this stage. `test_families.Requests.test_a_request_keeps_its_attributes_target_and_mode` |
| F27-013 | Repaired before this stage. `test_families.Records.test_each_result_of_a_rewrite_is_one_answer` |
| F27-014 | Fixed. Each part of the gate takes the shared slots |
| F27-020, F27-024 | Fixed. The probes of `V.DIV_REM` have `i1` lanes, and the domains are measured again |
| F27-021, F27-025 | Fixed. [g0-f0.md](g0-f0.md) names the measured models and the test of `promotedDivision` |
| F27-023, F27-027 | Fixed. `form_probes.domains` decodes one time |
| F27-028 | Repaired before this stage. The rows of G02 separate deterministic, free and divergent runs |
| F27-029 | Repaired before this stage. `DEF.MEMORY.ordered` has the volatile and the atomic probes |
| F27-030 | Repaired before this stage. `test_forms` reads the status and refuses both claims |
| F27-031 | Fixed. The matrix has each test one time, and `test_region_report` is a part of it |
| F27-032, F27-034, F27-035 | Fixed. `Contexts` |
| F27-037 | Fixed. `region_fixtures.module` gives a snapshot from before the legalizer, and MachineVerifier reads both sides of each production pair |
| F27-039 | Fixed. `region_fixtures.COMMAND_LIMIT` is the one limit, and slow classes are groups of their own |
| F27-041 | Fixed. `Search.test_the_poison_cases_of_a_condition_count` |
| F27-042 | Fixed. `test_vector_ops`: an exchange of the shapes of two exits is a change |
| F27-044 | Fixed. `Graphs.test_an_operation_that_depends_on_the_revision` |
| F27-045 | Fixed. The search has [poison inputs](facts.md#poison-inputs), and `c05_bounded_same_back` is `REFUTED` |
| F27-046 | Fixed. The groups are divided, and each one keeps its own result |
| F27-049 | Fixed. `test_scalar_pairs.changed` counts only an operation that takes part in the change |
| F27-051 | Fixed. The refutation binds its entry in `GMIR/InRange.lean` |
| F27-053 | Fixed. `Graphs.test_a_definition_with_a_flag_stays` |
| F27-058 | Fixed. `Mixed`, with [mixed_cases.py](../../tests/mixed_cases.py) |
| F27-061, F27-062, F27-067 | Fixed. `Search` |
| F27-063 | Fixed. `Graphs.test_the_bank_of_an_extension_assertion` |
| F27-064 | Fixed. `test_joins.Combiner.test_an_inverted_branch_is_proved` |
| F27-066 | Fixed. `test_joins.Production.test_each_edge_has_its_reason` compares the condition, its direction and the definitions of each edge |
| F27-068, F27-098 | Fixed. The tests take a slot for each Lean check and each MachineVerifier run |
| F27-069 | Fixed. [batch_results.py](../../tests/batch_results.py) takes the state from the logs. `Results` |
| F27-070 | Repaired before this stage. The interface rows separate facts of registers, of loads and of two loads |
| F27-076 | Fixed. [FixedBoth.lean](../../GMIR/FixedBoth.lean): each accepted form holds for both directions of rounding |
| F27-077 | Fixed. `test_fixed_point.Choices.test_the_legal_form_of_each_pair` |
| F27-078 | Fixed. `Families.test_one_table_of_fixed_point_names` |
| F27-079, F27-080, F27-083 | Fixed. `Graphs.test_the_operand_types_of_a_field` |
| F27-090, F27-094 | Fixed. `choice_joint_kept` and `choice_joint_zero` are `PROVED` |
| F27-092 | Repaired before this stage. `batch_a.evidence_of` uses the pass, the function and the comparison |
| F27-093 | Fixed. The gate reads each log alone and compares the number of skipped tests |
| F27-095 | Repaired before this stage. `vector_passes.py` compares the module text too |
| F27-099 | Fixed. The sample is unique, and [scalar-domains.json](scalar-domains.json) is new |
| F27-100 | Fixed. `test_readings.Lean` runs the three files, and the matrix has no second job for them |
| F27-102, F27-103 | Fixed. The interpreter gives each register and lane its value, and it reads the choices of the counterexample |
| F27-104 | Fixed. New cases in [shared_choice_cases.py](../../tests/shared_choice_cases.py) for quotient and remainder, unmerge, indexed stores and wide truth lanes |
| F27-105 | Fixed. `test_integer_flows` has the inputs of the specification with 64 bits |

## Commands

Run them from the repository root after `lake build`.

```sh
export LLC=<llc> GMIR_LLC=<llc> GMIR_LONG=1 PYTHONPATH=tests:region-core/tests
python3 -B -S tests/matrix.py jobs > .build/matrix.jobs
python3 -B -S tests/run_groups.py .build/matrix.jobs --logs .build/matrix --jobs 16 --slots

# A batch: b is a, b or c. `record` in the place of `check` writes docs/phase27/batch-b.json.
python3 -B -S tests/batch_b.py inputs .build/b/in --llc <llc>
python3 -B -S tests/verdicts.py record . .build/b/in .build/b/out --replay --jobs 16
python3 -B -S tests/batch_b.py check .build/b/in .build/b/out .build/b/read --tests .build/matrix

# The workloads and the history. <base> is a build of c7b6d980 in another directory.
python3 -B docs/phase27/workloads.py inputs .build/work --llvm <llvm-project> --llc <llc>
python3 -B docs/phase26/measure.py corpus . .build/work/amdgpu-legalizer .build/run/amdgpu-legalizer --replay
python3 -B docs/phase27/workloads.py account .build/work/amdgpu-legalizer .build/run/amdgpu-legalizer
python3 -B docs/phase26/measure.py corpus <base> <corpus> .build/corpus-old
python3 -B docs/phase26/measure.py corpus . <corpus> .build/corpus-new --replay
python3 -B docs/phase26/report.py corpus .build/corpus-old .build/corpus-new --check --inputs <corpus>

# F1. `account` output of each set goes to a file with the name of the set.
python3 -B -S tests/form_evidence.py check <batches> historical.json amdgpu-legalizer.json aarch64.json
python3 -B -S tests/form_evidence.py trace A01

# Performance and long functions.
python3 -B docs/phase26/measure.py perf . .build/perf-new
GMIR_FIXED_MACHINE=1 GMIR_BENCH_OUT=.build/chains.json python3 -B -S -m unittest test_region_alignment.FixedMachine
python3 -B docs/phase26/diamonds.py . 25 50 100 200 400
```
