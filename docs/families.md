# Instruction families

One file in [integration/families](../integration/families) declares one instruction family. The central
modules read the declarations. They have no list of operations.
[family.py](../integration/family.py) defines each field. The pages of the families are in
[docs/families](families).

## Target GMIR families

The [AMDGPU GMIR family](../integration/families/amdgpu_gmir.py) declares an `Extension` and owns `TargetOperation` values.
Its namespace, version, model sources and steps determine the semantic dependencies of original operations.
The [pure operation procedure](phase211/semantic-extensions.md#adding-a-pure-operation) covers the Lean theorem, declaration, tests and replay requirements.
Keep these operations out of the generic opcode inventory. A target opcode can occur before selection even with a register bank.
See the [MIN3 example](phase211/architecture.md) for the path from original reads to function composition.

## What a family declares

| Subject | Field | Reader |
| --- | --- | --- |
| [Pre-ISel target models](phase211/semantic-extensions.md) and [contract binding](phase211/migration.md) | `Family.extension`, `TargetOperation` in `Family.operations` | `families.collect`, `region_graph.resolve_extensions`, `region_replay.project` |
| Operand and type rules | `Operation.operands`, `types`, `limits`, `gap`, `declared`, `formats`, `variadic`, `literals`, `derived` | `region_graph.py`, `region_program.py` |
| Immediate | `Operation.immediate` | `region_graph.py`, `mir.py` |
| Results | `Operation.outs`, and one `lean` text for each result | `region_program.py` |
| Flags | `Operation.flags` | `mir.py`, `region_program.py` |
| Lean value | `Operation.lean`, `expand` or `copy` | `region_program.py`, `mir.py` |
| Executable semantics | `Operation.run`, `raw`, `limit` | `region_semantics.py` |
| Traps | `Operation.traps` | `region_graph.py`, `region_semantics.py`, `traps.py` |
| Rounding direction | `Operation.rounding` | `region_graph.py`, `region_choice.py`, `region_semantics.py` |
| Another reading of the graph | `Family.lower`, `project`, `Operation.derived`, `transparent` | `region_graph.py`, `region_replay.py` |
| Choices | `Choice`, `Site` | `region_choice.py` |
| Proof strategies | `Strategy`, `Step`, and the files in `lemmas` | `proof.py` |
| Replay checks | `Operation.stable`, `Family.pair`, `refutation` | `region_replay.py`, `region_graph.py`, `region_program.py` |
| Tests and document | `Family.tests`, `document`, `Operation.samples` | `integration/check.sh`, `tests/matrix.py`, `tests/test_families.py` |

Generation and strict replay read the same declarations. There is no second table for replay.

## The families

The boundaries follow the shared rules in the code. Operations are in one family if they share a type rule,
a Lean constructor or a proof strategy.

| Family | Shared rule |
| --- | --- |
| [arithmetic](families/arithmetic.md) | `Expr.bin` on equal widths, and `G_ABS` |
| [logic](families/logic.md) | Bitwise operations and permutations of bits and bytes |
| [shifts](families/shifts.md) | An amount of any width |
| [counts](families/counts.md) | `Expr.count` with a result that holds the largest count |
| [compare](families/compare.md) | Comparisons, and the select that reads them |
| [casts](families/casts.md) | A change of the width, and the copies |
| [division](families/division.md) | Immediate undefined behavior |
| [carries](families/carries.md) | Two results from one exact value |
| [fields](families/fields.md) | Parts of a value at a bit offset |
| [choices](families/choices.md) | A nondeterministic result |
| [assertions](families/assertions.md) | A promise about the operand. A wrong promise gives poison |
| [fixedpoint](families/fixedpoint.md) | A scale and a rounding direction |
| [conversions](families/conversions.md) | An integer on one side and a floating-point value on the other |
| [floats](families/floats.md) | Formats, the environment and NaN choices |
| [vectors](families/vectors.md) | One scalar operation for each lane |
| [pointers](families/pointers.md) | Addresses of AMDGPU as integers |
| [loads](families/loads.md) | Indexed loads, vector loads and vector stores as ordinary accesses |
| [transfers](families/transfers.md) | Copies, moves and fills of a fixed length as ordinary accesses |
| [truths](families/truths.md) | A truth value with more than one bit |

A new family does not need a line in this table. Its page in `docs/families` is its entry.

## Collection

[families/\_\_init\_\_.py](../integration/families/__init__.py) reads its own directory and no other place.

- The order is the sorted order of the file names.
- Each `NAME.py` must have one `FAMILY` with the name `NAME`. `family.check` examines each field.
- `_NAME.py` is a helper. One family at least must import it.
- A duplicate opcode, site or proof name is an error. An unknown entry, a link or a subdirectory is an error too.
  After an error, no command runs.
- No option, environment variable or package entry point adds a family.
- An operation without a family stays `UNSUPPORTED`, with the reason `unmodeled-opcode`.
  In a declared target namespace the corresponding gap is `unmodeled-target-opcode`.
  A registered target value without a checked instruction binding has the gap `missing-semantic-justification`.

`dependencies.CHECKER` contains `integration/families/*.py`. The checker identity thus has each family file.
A new, changed or removed file makes old evidence stale (`checkerDeps`). This also applies to a change that affects
only the search, for example a change of `run`.

## How to add a family

1. Write `integration/families/NAME.py`. Start from the family with the most similar rule.
2. Write `docs/families/NAME.md`. Name each opcode, its LLVM source and its limits.
3. Write `tests/test_NAME.py`. Include one pair that is `PROVED`, one that is `REFUTED`, and a strict replay.
   A class with the name `Production` runs as one job. If an operation has flags, compare each of them with a definition,
   as `tests/test_flags.py` does.
4. If the family has lemmas, write `GMIR/NAME.lean` and add one line `import GMIR.NAME` to `GMIR.lean`.
5. Run `python3 -B -S -m unittest discover -s tests -p "test_families.py"`, the tests of the family, and
   `python3 -B -S -m unittest discover -s tests -p "test_region_alignment.py" -k Evaluator`.

Do not edit `integration/dependencies.py`, `integration/check.sh`, `tests/matrix.py` or `docs/reference.md`.
They collect the family.

The checker fields (`types`, `limits`, `lean`, `expand`, `flags`, `stable`, `derived`, `rounding`, `lower`, `project`, `pair`,
`refutation`) are trusted
code. A wrong type rule or a wrong reading of an operand can state another program. Give the source for each
of them. `run` and `traps` only guide the search. The Evaluator test compares `run` with Lean.

### The Lean value

| The operation is | Declare | Lean change |
| --- | --- | --- |
| A combination of operations that Lean has | `expand`. `mir.py` replaces the opcode in a local statement by its nodes, as it does for flags | None |
| A copy of its operand | `copy=True`, `statement="COPY"` | None |
| Another reading of the graph, for example lanes or pointers | `lower`, which rewrites the FlowGraph before all later steps | None |
| New arithmetic | `lean`, and `syntax=True` if local statements contain the opcode | A constructor of `Expr` |

A constructor of `Expr` has one definition for local statements, programs, replay and refutation. It thus
needs lines in `GMIR/Region.lean`, `GMIR/Decode.lean`, `GMIR/Mono.lean` and each other file with a complete match on `Expr`.
The families cannot move these lines, because a second definition would be a second semantics. Use `expand` if
it can state the value.

If the types of a graph do not decide the meaning, `lower` or `project` can write an operation that is `derived`. The reader of MIR gives
such an opcode no meaning. If the hook is in another family, `derived` is the name of that family.
[conversions](families/conversions.md) is an example.

If `lower` writes several instructions for one MIR instruction, the name of each one must start with the name of the MIR
instruction, and they must stand next to each other. Then they read one value for a register without a value, and the
family needs no rule for it ([choices](phase26/choices.md#one-instruction-in-several-parts)).

### Lines that two branches add

`GMIR.lean` has one import in each line. `.gitattributes` gives it the `union` merge, so two branches can add a line at
one place. All other lists are collected. `tests/test_families.py` merges two branches that add one family each.
Do not edit `GMIR.checkedRules` in a branch for a family: the union merge would keep both versions of a changed line,
and the build would fail.

`tests/matrix.py` and `integration/check.sh` have one entry in each line for tests that belong to no family.

## Changes that are not a family

Some work changes the theorem or the engine and not an operation. It edits the central file that owns the subject.

| Subject | File |
| --- | --- |
| Library check, its cache, its time limits and its counters | [library_check.py](../integration/library_check.py) |
| Process control | `integration/worker.py` |
| General tactics (`wordSym`, `bitwise`, `facts`, `semantics`) | `integration/proof.py` |
| Shape of a function claim or a composition step | `integration/region_program.py`, `integration/region_compose.py` |
| Placement of choice sites | `integration/region_choice.py` |
| Undefined behavior with another condition than a division has | `integration/traps.py`, `GMIR/Traps.lean`, `Expr.traps` in `GMIR/Program.lean` |

## Porting table

This table is for the drafts that were made before the families, and for a merge with a branch of that structure.

| Old location | New location |
| --- | --- |
| `region_opcodes.json`: an entry of `operations` | An `Operation` of the family |
| `region_opcodes.json`: an entry of `stable` | `Operation.stable` |
| `region_graph.py`: `UNARY`, `TERNARY`, `CARRY` in `check_operands` | `Operation.operands` |
| `region_graph.py`: a type rule in `check_operands`, `COUNTS`, `AMOUNTS` | `Operation.types` |
| `region_graph.py`: an immediate in `Builder.operation` and `Syntax.render`, `IMMEDIATE`, `table_name` | `Operation.immediate`, `families.modeled`, `families.exact` |
| `region_graph.py`: `TRAPS` | `Operation.traps` |
| `region_graph.py`: an `unmodeled-type` rule for one opcode | `Operation.gap` |
| `region_graph.py`: a call around `Builder.build` in `build_graph` (`region_vector.lower`, `region_pointer.lower`) | `Family.lower(graph, source)`. `source.text`, `source.side` and `source.other()` replace the argument `machine` |
| `region_replay.py`: a call in `project` (`region_float.projected`) | `Family.project`. `region_graph.graph_of` does not call it |
| `region_replay.py`, `regions.py`: the argument `other` of `project` | `source.other()`. Both callers already give it |
| `region_graph.py`, `region_choice.py`, `region_program.py`: a branch for `fixed_point` | `Operation.rounding` |
| `region_replay.py`: the keys of `region_convert` and `float_ops` in `statement_failure` | `Operation.stable` and `derived` |
| `region_replay.py`: a view check in `semantic_profile` | `Family.pair` |
| `region_program.py`: `SHAPES`, `BINARY`, `COUNT`, `SATURATE`, `RESULTS` | `Operation.lean` |
| `region_program.py`: a branch of `lean_expr`, `result_tree` or `Program.instruction` | `Operation.lean`, `limits`, `literals`, `outs` |
| `region_program.py`: `FLAGGED` and a condition in `flag_tree` | `Operation.flags` |
| `region_program.py`: `COPIES` | `Operation.copy` |
| `region_program.py`: a precondition in `render_refutation` (`region_pointer.require_layout`) | `Family.refutation` |
| `region_semantics.py`: `binary`, `shift`, `unary`, `pair` or a branch of `function` | `Operation.run` |
| `region_semantics.py`: `traps`, `limit` | `Operation.traps`, `Operation.limit` |
| `region_semantics.py`: another method of `Semantics` | No hook. Add the method there |
| `region_choice.py`: `SITES` and a branch of `ChoiceProgram.instructions` | `Choice.site` |
| `region_choice.py`: a branch of `site_reads`, `written_value`, `run_one` or `numbers` (kind `call`) | The fields of a `Site` |
| `region_choice.py`: `plannable`, `lean_planned` | `Operation.planned`, `Operation.lean` |
| `region_rank.py`: `STRICT` and the rules for defined results | `Operation.defined` |
| `traps.py`: `DIVISIONS` | `Operation.traps` |
| `mir.py`: a flag in `FLAGS` | `Operation.flags` |
| `mir.py`: a name in `OPS` | `Operation.syntax`, or `Operation.expand` without a Lean change |
| `proof.py`: `x_candidate` and `x_theorem`, a branch of `tactics`, `proof_source` and `prove_batch` | `Strategy(name, order, candidate, theorem)` |
| `proof.py`: `narrow_div`, `buffer_mask`, `field_step` and `specialized_step` | `Step(name, rule)` |
| `proof.py`: `atoms`, `semantic_scope` | `family.py` |
| `proof.py`: `STATS`, `count`, `check_library`, `replay_limit`, `Rejected` | `library_check.py`. `proof.py` imports the names, so `proof.STATS` stays valid |
| `dependencies.py`: a line for a new module of a family | None. Use `integration/families/NAME.py`, or `_NAME.py` for a helper |
| `integration/check.sh`, `tests/matrix.py`: a suite of a family | `Family.tests` |
| `docs/reference.md`: a link to the document of a family | `Family.document` |

For each draft in `../../lookahead`:

| Draft | Modules of the family | Edits that stay central |
| --- | --- | --- |
| 27-Acore (facts) | None: it adds facts to the engine | `proof.py`, `region_compose.py`, `region_program.py`, `regions.py`, `traps.py`, `mir.py` |
| 27-A (joins, assertions) | `region_asserts.py`: `Operation` with an immediate and `expand`. Its `size` and `legal` are the immediate and `types`, its `tree` is `expand` | The facts at joins in `region_program.py` and `region_choice.py`. `mir.py` already reads `G_ASSERT_*` in local statements: keep one reading |
| 27-Bcore, 27-B (scalar forms, fixed point) | `fixed_point.py`: a new family. Bit fields: `fields.py` | `Expr` constructors. The claim over several readings (`region_partial.py`) in `region_program.py` |
| 27-Ccore, 27-Clanes, 27-C (vectors) | `region_vector.py`, `region_vector_ops.py`: `lower` and `pair`. `indexed.py`: a `Strategy` | The schedule in `region_compose.py` |
| 28-Acore (pointers) | `region_pointer.py`: `lower` and `refutation` | `Semantics.place` in `region_semantics.py`, the aperture registers in `region_graph.units` |
| 29-Acore, 29-A, 29-B (formats, environment, fused) | `region_float.py`, `float_env.py`, `float_wide.py`: `lower`, `Choice` and `Site` | None |
| 29-Bcore, 29-C, 29-Ccore (arithmetic, conversions) | `float_ops.py`, `region_convert.py`: `Operation` and `Strategy` | `Expr` constructors |

The drafts 26-Cache, 26-Cache2, 26-Skip, B1, B3, B4, C1, D1, D1-a2, Integration and Integration-b3 are earlier forms of Phase 2.6
work that is in the stage base. They need no port.

This table comes from a reading of the diffs. The merge with `ece85c3b` ported the drafts that were on `main` then. Stage 27-A ported
the drafts 27-Acore and 27-A. The new families have the names `assertions`, `fixedpoint`, `vectors`, `pointers`, `floats` and
`conversions`. The modules `region_*.py`, `fixed_point.py`, `float_*.py`, `indexed.py`, `words.py` and `special.py` stay in
`integration/`, and the families call them.

### Merge with main

`origin/main` was the stage base `b332bac` when this structure was made. For a merge with a branch that still
has the central lists:

1. Take this structure for each conflict in a central file.
2. Find each operation, strategy, site and test that the other branch added. `git diff BASE OTHER -- integration/region_opcodes.json`
   lists the operations. Git reports a conflict for this file, because this structure deletes it. Keep it deleted.
3. Move each addition with the first table of this section.
4. Compare the merged checkout with both parents ([comparison](#comparison-with-the-earlier-structure)).

## Comparison with the earlier structure

`tests/verdicts.py` records the answers of two checkouts for the same inputs and compares them. It compares
each verdict, reason, theorem text, program and local statement, and the content of each certificate. With `--replay`, `record` also gives
each output of `diff`, `offline`, `pass`, `review`, `validate` and `verify` to strict replay.

```sh
python3 -B -S tests/verdicts.py inputs INPUTS --corpus CORPUS
PYTHONPATH=tests:region-core/tests python3 -B -S tests/production_requests.py collect INPUTS
PYTHONPATH=tests:region-core/tests python3 -B -S tests/production_requests.py check INPUTS --corpus CORPUS
python3 -B -S tests/verdicts.py record OLD_CHECKOUT INPUTS OLD
python3 -B -S tests/verdicts.py record . INPUTS NEW --replay
python3 -B -S tests/verdicts.py compare OLD NEW --identities IDENTITIES
```

`inputs` writes the case tables, the fixtures, the corpus and the example files. `collect` runs the tests and adds each
other request that they give to `gmir`, with its attributes, target, mode and settings. It needs `llc` in `LLC`.
A request is a process with the product, also behind another program, or a direct call in the test process: `verify_batch`,
`prove_batch`, `prove_many`, `Batch.local` with `finish`, `fx.extract`, `fx.check_slice` or `gisel.diff`.
`tests/production_requests.py` has two lists: the test modules whose requests are compared, and the modules that are excluded,
each with its reason. A test module that a family declares is compared without an entry. `check` fails in these cases:

- A module that can reach the checker, or a case table, is in no list.
- A module changed after `collect`.
- A call in a compared module can reach the checker, and `collect` saw no request from it. `requests.json` has the requests of
  each call. The list `UNSEEN` has the exceptions, each with its reason.
- A saved request has another input, mode or setting than the recorded one.

A gate can run the commands and the reader as two steps: `verdicts.py commands` writes the commands, and `verdicts.py read`
makes the record from their saved output.

With `--replay`, the reader binds each PROVED or REFUTED answer to its own evidence. It fails if one of these is not true:

- The answers and the index `run.json` are the same list in the same order. The place of an answer in the report (run, function,
  direction) gives the comparison, the input and the position in the index. So the evidence of one function, direction, occurrence
  or rewrite cannot stand for another one.
- Each copy of an answer is the same: stdout and `report.json`, the runs and the table of functions of `offline`, the counts and the
  summary. A claim at a place that the reader does not know is an error.
- For a function, the manifest has its theorem or its refutation, and each file and certificate of the manifest is there with
  the recorded digest. The snapshots of the evidence are the files before and after the change for this direction.
- For a rewrite, the manifest `RegionStatement/v1` and the certificate are those of this entry of `results`, for this input file and
  with the same answer in each direction.
- Strict replay accepted this manifest, with the same status, basis and conclusion. The replay names the output directory that
  this command printed, so the replay of another request is an error.

`gmir prove` writes no evidence directory. The reader compares its certificate with the input, the status and each direction. It does
not run strict replay for it. An answer without a claim needs no evidence.

`compare` fails for each difference, and also if a record has no theorem, no program, no local statement or no certificate. Only fields
with hashes of files can differ. `IDENTITIES` lists them.

The comparison of this structure with `b332bac` had 1410 commands and 3637 answers: the case tables of the tests, the
fixtures, the historical corpus, the example files and 1060 other requests of 37 test modules. Each entry of a batch `verify` is
one answer. The two records have the same 1438 theorems, 2876 programs, 2683 local statements and 1761 certificates. There was
no difference, and strict replay accepted each output with a claim. `check` prints the requests that are not compared: ten whose
answer depends on a time limit, `verify --pr` with its random pull requests, five with false tools on their PATH, and two with a
checker that the test changed. These fields with hashes of files are different:

| Field | Why it contains hashes of files |
| --- | --- |
| `provenance.opcodeTable` of a profile | The digest of `integration/family.py` and `integration/families/*.py`. Before: of `region_opcodes.json` |
| `profileRef` of a graph, `graphs` of a claim | The digest of the profile, and of a graph with `profileRef` |
| `semanticKey`, `statementKey`, `instanceKey` | They contain `checkerDeps` or the digest of the profile |
| `id` of a region, `alignment` and `contract` of a round in `alignmentRounds` | The digest of the contract, or of a document that contains it. A reason can name the id of a region |
| `checkerDeps`, `searchDeps` and the hashes of the evidence files in a manifest | The digests of the checker files and of the search files |
| `dependencies` of a certificate, `certificateSHA256` | The hash of each checker file. `compare` reads the other content of a certificate |
