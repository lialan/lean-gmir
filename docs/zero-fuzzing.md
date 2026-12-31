# Formal discovery in the production verifier

Cut removes concrete input search. A proposal carries no verdict. A function
claim requires a theorem about both original programs under the recorded
contract. A local counterexample alone cannot refute the function.

The source letters below follow the P0 order. **a** denotes a theorem or
verified rewrite, **b** symbolic execution, **c** a decision procedure or
solver, **d** sound abstract interpretation, **e** induction, **f** program
structure and **g** a complete split checked in Lean. Deleted code and explicit
evaluation make no proposals.

The section on the C++ driver is about the product. The sections after it record
the review of the Python driver, which is retired. They name functions and
modules of `integration/` and `region-core/python/` that no longer exist. Paths
beginning with `core/` were relative to `region-core/python/region_core/`. The
revision [029a2012](https://github.com/lialan/lean-gmir/tree/029a2012) is the
last one that has all these files. The rows for `GMIR` still describe the Lean
library.

## C++ driver

Before this repair, the driver wrote lists of fixed values into the Lean claim
or into a batch for the evaluator. Lean executed both programs on each row and
the first row with a mismatch became the witness. These lists are gone. The
rule covers a witness that the kernel accepted: a trial must not find it.

`GMIR/Separate` now has one query for all these claims. It executes both
complete programs on Boolean circuits over the unknown entry registers, the
entry bytes with their permissions and the choices of the new side (b). The
CaDiCaL solver of the Lean toolchain gets the statement that no permitted result
of the old side allows the result of the new side (c). Its local search and its
random decisions are off. The driver reduces the first model to the least model
in a fixed order of the bits. The result can be larger than the least model in
three cases. First, the number of queries has a limit. Its default depends only
on the size of the circuit. Above it the remaining bits come from the last model.
Second, each reduction query stops after 4000 conflicts. A bit whose query stops
in this way keeps its value from the last model. After 8 such queries the default
reduction ends. This is a count and not a time. With `--witness-queries` the
reduction does not end for this reason. Third, the time limit of the
Lean process can stop the reduction. The driver then uses the last model that
the process printed. So the value of a witness can differ between two runs. The
time does not decide between PROVED and REFUTED: it can only stop the reduction,
or give TIMEOUT before the first model or before the end of the kernel check. The
field `witnessSearch` of the result names the limit that stopped the reduction.
A second process puts the model into the claim as definitions, without a query.
The theorem after them uses the original programs and the original checker, and
the kernel must accept it. An unsatisfiable query, an exhausted conflict budget and an
operation without a circuit give an error. The claim then has no refutation and
the verdict stays UNKNOWN. If the solver does not start, the command stops with
exit code 2 and the diagnostic `SOLVER_START`, and the claim gets no verdict.

| Function in `mir-infra/gmir` | Removed search | Source | Constraint or check |
| --- | --- | --- | --- |
| `leanSource` in `Proof.cpp` | `samples`: bounds of the known bits, 16 fixed integers, three signaling NaNs, shift limits, one input at a time and one poison input at a time | b, c | `Separate.rewrite` states the guard and a mismatch of one output. For a target conversion or a source number choice it also has the operand premises of the theorem. `Assignment.refute` checks the original rule. |
| `findRewriteWitness` in `Tracking.cpp` | all rows up to 10 bits, else one-bit patterns and their complements | deleted | The query above covers the complete domain. |
| `programRefutation` in `ControlProof.cpp` | `candidates`: 12 fixed integers, powers of two and short trip counts, then a trace for repeated states | b, c | `Separate.program` joins the paths of each step and returns the entry with the lead and the period of a cycle. `Program.not_refines_of_refutes` and `Program.not_total_of_endings` check it. |
| `emitFixedProof` in `Effects.cpp` | `probes`: zero, one, all ones and one missing register | b, c | `Separate.choice` keeps each source choice free. `ChoiceProgram.not_refines_of_refutes` or `ChoiceProgram.not_refinesOn_of_returns` checks all source choices. |
| `emitReadProof`, `emitStoreWitness` in `Effects.cpp` | fixed addresses, fixed bytes and 64 positions of a target choice | b, c | `Separate.memory` solves for the registers, permissions, bytes and target choices. `MemoryProgram.not_refines_of_refutes` checks them. A volatile reply comes from `Separate.choice` or `Separate.program`. |
| `emitCanonicalization`, `emitFPControl` in `Canonicalize.cpp` | `probes`: NaNs, infinities, neighbors of one, rounding limits and fixed target choices | b, c | `Separate.floating` encodes each `FPInst` with its rounding, denormal and NaN results. It gives up a constant where `FPProgram.refutes` does. That checker decides the claim for each environment. |
| `waveSource` in `Selected.cpp` | nested loops over registers, zero and one, EXEC and SCC | b, c | `Separate.selected` compares the cells of the two blocks. `wrong` and `wrongLowering` check the cell. |
| `fpSelectWitness` in `Driver.cpp` | one fixed input for each form of a lane, with a fixed signaling NaN | b, c | `Separate.lanes` encodes the comparison, the select and the maximum of each lane over one unknown input and the choice of the new side. `FPSelect.mismatch` checks the lane for each source choice. |
| `emitConditions` in `Conditions.cpp` | removed earlier | b, c | State the inequality of both complete blocks over the entry registers for the Lean bit vector solver. Take the least model. The kernel checks the model against `Program` with the original ordering, flags and condition codes. |

Replay makes no query for a claim. (Only if the check of the facts of a claim
was `undecided`, replay makes the query of this check again, because the
evidence has no proof for it.) The claim of a rewrite, of a floating-point program and of
a condition contains the recorded assignment. The certificate of a floating-point
claim records the choices of the new side in `choices`. Each other claim has one
line with the recorded model of its query. Replay generates the claim again with
this line, compares it with the recorded claim, and the Lean kernel checks the
witness on the original programs. So replay accepts each witness that the kernel
accepts, and not only the least one.

### Permitted sites in the C++ driver

`tests/no_fuzzing.py` has one exception for each of these sites. Each exception
names this section.

| Function in `mir-infra/gmir` | Source | Reason |
| --- | --- | --- |
| `emitCanonicalization`, choice of a source NaN | a, g | The target result is known and the claim needs the choice number that gives it. The list has a number for each result that no environment can change. This is proved for each function that the driver searches with: `nanFixed_choices` for `nanFixed` and `FPOp.fixed_choices` for `FPOp.fixed`, both over `nanChoices`, and `FPWide.fixed_choices` for `FPWide.fixed` over `wideChoices`. The kernel checks the refinement for every target choice. |
| `emitCanonicalization`, signs of a closed block | g | `matchingSigns` splits on every assignment of at most six source sign choices. The block has no input. The kernel checks the assignment against every target execution. |
| `emitRegisterBytes`, `storeWitness`, `frozenRule` | a, f | Two different symbolic bytes or choices differ when one is nonzero. The witness names this byte or choice. |
| `rotateTerm` in `ClosedRewrite.cpp` | a, f | The loops write one theorem for each registered width and direction. The mask literal is a part of the program template. They have no operand value. |
| `emitLanes` in `Lanes.cpp` | b, f | The query gives an assignment for the rule of one lane. `onLane` puts it on the inputs of a lane of the complete rule that uses this rule. The kernel checks it against the complete rule. `onLane` gives each input that the lane does not read the value 0. This is not a trial value: `Output.onLane_local` in `GMIR/LaneLift.lean` proves that the two results of the lane do not depend on these inputs, so no other value can change the difference that the query found. |
| `packedMaskTerm` in `ClosedRewrite.cpp` | a, f | The loops build one program template for each conversion format, destination selector and mask form. The two values are immediate operands of the template. The function names a theorem only if the complete DAG is equal to the template. No program is executed. |
| `emitSignBits` in `Proof.cpp` | a | Write one equation between the sign mask and `BitVec.intMin` for each lane width. Lean proves each equation. |
| `volatileHalfwords` in `Policies.cpp` | f | The list has the alignments of the three loads at the byte offsets 0, 2 and 4. The function compares the LLVM text with them. |
| `firstFPRWidth` in `RegisterBytes.cpp` | f | The lists have the byte sizes of the AArch64 register classes and of the instruction names. The function compares names. |
| `supportsReferenceLayout` in `RunOptions.cpp` | f | The list has the integer types whose alignment the data layout must limit. |
| `Projection.h`, set of freezes | f | One bit of a set for each freeze that an output uses. |
| `inferIndexTarget` in `mir-infra/llvm/Tracking.h` | f | One bit of a set for each LLVM target that knows the register or the opcode name. |
| `leanSource`, `emitCanonicalization`, `emitAssignment`, `emitConditions`, `totalClaim` | f | These definitions put the answer of a query or the recorded certificate into the claim. The kernel checks them. |
| `emitFixedProof`, `emitReadProof` | f | `input` converts the answer of the query to registers. The address of a volatile request is the declared alignment, which is legal for the request, and the reply comes from the query. |
| `makePlan` in `Licence.cpp` | f | A fast-math flag permits a finite number of other forms of the new function. The loop compares the instructions of each form with the old function. It has no operand value. |
| `FlowProof::provePart` in `Licence.cpp` | f | The same for each part of a function with blocks, loads and stores. |
| `emitFloatFlow` in `Licence.cpp` | b, c | `solveFloatingMemory` gives the entry values, the choices of the new side and the addresses of the bytes to compare. `FPMemoryProgram.refutedOn_of_refutes` checks the witness for all choices of the old side. The report prints the bytes at these addresses. |
| `emitFinalBytes` in `Effects.cpp` | b | Print the bytes at the addresses that the programs of the checked witness write. |

### Audit scope

`tests/no_fuzzing.py` reads each `.cpp`, `.h` and `.patch` file in
`mir-infra`. It applies its rules to the C++ code and to the Lean text in the
string literals. It reports these forms:

- Generators and names of trial values.
- A search in a list, also as a filter with a read of the first result.
- A loop over a list with three or more literal numbers, and nested loops over
  literal values.
- A loop over each value of a small word, for example with the bound `1u << Bits`.
- A one-bit pattern from a loop index.
- A signaling NaN, or a positive quiet NaN with a payload, in each format.
- Each emitted definition of an entry state or a choice.

The rules for lists, loops, bit patterns and NaN literals do not depend on the
name of a variable. The audit reads the text and does not follow a value through
a call. A list with two literals outside nested loops is not reported. An exception has the digest of
one statement and must name a heading of this document.

### Expected answers in tests

A test does not calculate the meaning of MIR in Python. Its expected answer is in a stated
table, or it is an answer of the product that the Lean kernel checked. The audit rejects the
names of the deleted interpreters, as a module and as an import. It also rejects a table with
two or more functions that calculate with bits, such as one function for each opcode. This
rule finds the usual form of an interpreter and not each possible form.

The files `tests/data/scalar-results.txt`, `vector-results.txt` and `lane-results.txt` state
results of Lean functions on fixed rows. The interpreters gave these results one time before
their deletion, and the Lean functions gave the same results.

## Pre-ISel verification E

| Function | Source | Constraint or check |
| --- | --- | --- |
| `integration/region_pointer.meaning`, `lower` | a, f | Require the target layout and a full-width integral index. Lower a differently sized mask by unsigned resize and AND as in `Pointer.resize_mask`. |
| `integration/region_memory.access` | f | Decode the exact byte range, base alignment and pointer-info offset of the single memory operand. |
| `integration/region_memory_search.Memory.loaded` | a, f | Order the component registers before the whole-vector check using the lane count from `MemoryProgram.lanes`. Lean checks `MemRel.implies` and reconstructs each byte with `MemRel.gather`. |
| `integration/region_weave_search.expression` | a, d | Propagate bit origins and all strict operands of merges, unmerges and extractions in the existing memory planner. |
| `GMIR.Weave.slice`, `prepend`, `Expr.weave`, `Pieces.weave` | a, d | Reconstruct the bit map in Lean. `Of.slice`, `Of.prepend` and the mutual soundness proof cover source and target definedness. |
## Pre-ISel verification Close

| Function | Source | Constraint or check |
| --- | --- | --- |
| `_amdgpu_float.lane_site`, `element`, `region_float_lanes.accepts`, `emit` | f | Exact typed vector signature and ordered lane projection. Each output reads the same index of the input. |
| `_expansion.checked`, `_amdgpu_float.application`, `obligation` | f, a | Recount sites from MIR and check each emitted site with `AMDGPUFloat.checked` during generation and strict replay. |
| `region_pointer.lower` | f, a | Require integral address layout and scalar field type ties. Reuse the checked fields operations without changing the operands. |
| `region_vector_ops.accepts`, `emit`, `field` | f, a | Divide the literal bit offset by the lane width exactly. Only complete elements enter the existing subvector projection and insertion rules. |
| `test_dfp.Evidence.test_mandatory_controls.live` | f | Follow output copy dependencies backwards to associate named transformations with their expected verdicts. |

## Pre-ISel verification G

| Function | Source | Constraint or check |
| --- | --- | --- |
| `families.collect`, `families.original_opcode`, `region_graph.Builder.build`, `resolve_extensions` | f | Match the original opcode and ID exactly, check target and preserve unregistered effects. |
| `_amdgpu_intrinsics.check_context`, `pair`, `region_replay.entry_origins`, `core/storage.units` | f | Read explicit launch, layout and storage facts. Only the adapter introduces immutable context locations. |
| `_amdgpu_intrinsics.application`, `obligation`, `_expansion.instructions`, `obligation`, `checked` | f, a | Check the actual steps against the ID-specific theorem using the shared X location or the fixed LDS count from both snapshots. No layout choice enters the solver. |
| `WaveContext.firstSource`, `readFirstLane`, `readLane`, `read` | b, g | Exact Wave32 selection and uniformity over the whole EXEC domain. The independent bridge checks least active lane and successful reads. |

## Pre-ISel verification C

| Function | Source | Constraint or check |
| --- | --- | --- |
| `region_graph.Builder.operation`, `region_float.imported` | f, a | Check declared target LLTs before format erasure. The existing `ubyte_steps` theorem checks the expansion on bits. |

## Pre-ISel verification Dround

| Function | Source | Constraint or check |
| --- | --- | --- |
| `float_env.read`, `_amdgpu_float.application`, `_expansion.checked` | f, a | Read function attributes, machine fields and LLTs from the original snapshot. Require the extension and checked application before releasing a site. |
| `_amdgpu_float.obligation`, its `operands`, `region_float.conversion`, `float_wide.integral_lean` | f, a | Bind the opcode, ordered SSA reads, format, modes and result to `AMDGPUFloat.Application` and the emitted instruction. |
| `float_wide.integral`, its `minimum`, `outcomes`, `run`, `choices`, `region_float.Moded` | b, g | Evaluate exact operands and both median readings. Lean checks the site outcomes, NaN witnesses and choice bounds. |
| `symbolic_float_sites.integral`, its `up`, `selection`, its `pick` and `minimum` | b, c | Bit formulas for every exponent, remainder, tie, ordered comparison and NaN branch. |
| `symbolic_float_sites.wide`, `payloads` | b, c | Encode flushes, payload sources and both ordered minima for the solver. A refutation requires Lean checking of the whole function. |
| `FPIntegral.value`, `integral`, `median`, `minimum`, `saturate`, `run`, `FPWide.outcomes`, `FPWide.silentAlts` | b, g | Execute the specified operations. `FPWide.run_outcome` checks completeness. Unresolved symbolic operands retain the full bit pattern. |

## Pre-ISel verification Dfp

| Function | Source | Constraint or check |
| --- | --- | --- |
| `region_float.declared`, `region_float.imported` | f | Explicit definition LLTs, homogeneous parts and checked field widths. No format search. |
| `region_float_lanes.accepts`, `reinterprets`, `bitcast` | f, a | Use the operand and result shapes and the checked vector bit regrouping rules. |
| `region_float_lanes.literals` | b, f | Forward only an earlier exact literal through a same-width representation change in the block. |
| `region_float_search.FloatComposer.values`, `old_unit`, `region_float_memory_search.recanon` | a, f | Match the previous definition and the full canonicalization site. `FPSim.recanon` checks the surviving fact and relation. |
| `region_float_search.FloatComposer.exacts`, `number_of` | a, b, g | Compute unary constants under `FPOp.exact`. `FPOp.values_all` covers all mode readings and choice residues. |
| `region_float.new_fold`, `recanon` | a | Reconstruct `FPSim.newConstant` and `FPSim.recanon` with their operand and frame obligations. |
## Pre-ISel verification E

| Function | Source | Constraint or check |
| --- | --- | --- |
| `integration/region_pointer.meaning`, `lower` | a, f | Require the target layout and a full-width integral index. Lower a differently sized mask by unsigned resize and AND as in `Pointer.resize_mask`. |
| `integration/region_memory.access` | f | Decode the exact byte range, base alignment and pointer-info offset of the single memory operand. |
| `integration/region_memory_search.Memory.loaded` | a, f | Order the component registers before the whole-vector check using the lane count from `MemoryProgram.lanes`. Lean checks `MemRel.implies` and reconstructs each byte with `MemRel.gather`. |
| `integration/region_weave_search.expression` | a, d | Propagate bit origins and all strict operands of merges, unmerges and extractions in the existing memory planner. |
| `GMIR.Weave.slice`, `prepend`, `Expr.weave`, `Pieces.weave` | a, d | Reconstruct the bit map in Lean. `Of.slice`, `Of.prepend` and the mutual soundness proof cover source and target definedness. |

## Pre-ISel verification Bvec

| Function | Source | Constraint or check |
| --- | --- | --- |
| `integration/region_vector_ops.parts`, `fans` | f | Derive lane and container sizes and the arity of each merge from the types and the existing number of parts. |
| `integration/region_graph.integer`, `families/fields.packed_result`, `symbolic_program.Execution`, `symbolic_ops.operation` | b, f | Permit a wide packed intermediate for equal-width pieces. Concatenate existing symbolic bits in operand order and project slices with the poison of the packed word. |
| `_vector_composition.applies`, `unstable` | f | Inspect the step kind and both projected graphs. Require the pinned LLVM revision for each revision-dependent operation even when a local statement exceeded its limit. |
| `integration/regions.Case.compose_joint_return`, `integration/families/_vector_composition.proposal` | f | Recognize two returning blocks with fixed vectors after ordinary composition, refutation, realignment and contextual proofs. Require the original entry and observation contract. |
| `_vector_composition.witnesses`, `GMIR.returnBits` | b, f | Follow moves, resizes and select arms back from each output. Forward one target word to a source site or align the sites by position. An unassigned coin uses the program's zero default. No alternative values are tried. |
| `_vector_composition.render`, `GMIR.ChoiceProgram.refinesOn_of_jointReturn` | a, b, c | Reconstruct the proposal and symbolically reduce both complete programs for all admitted entries and target choices. One source execution must refine every observation. Use slice theorems, mask bounds and bit extensionality. |

The existing symbolic function refuter checks counterexamples. Named MIR
regressions and quantified Lean proofs replace input sampling.

## Phase 2.11 F

| Function | Source | Constraint or check |
| --- | --- | --- |
| `integration/families/choices.wide_minimum` | f | Recognize a single returning block per side with a wide source pick and signed minimum. |
| `integration/region_cycle.refute_choices`, `families/choices.minimum_separation`, `Signs.operation` | b, c, d | Solve for one shared entry and target execution against every source pick. Keep the exact sign by `GMIR.smin_sign` and universally quantify the remaining bits on both sides. A miss goes to exact transfer. |
| `families/choices.Exact.enumeration`, `region_plan.Logic.operation`, `region_cycle.Transfer.separating` | b, c | Use signed order on every bit and quantify all source choices in the decision diagram. The symbolic return theorem below replaces enumeration. Exhaustion remains inconclusive. |
| `integration/families/choices.minimum_proof`, `region_program.render_refutation`, `separateMinima` | a, b, c | Reduce the exact joint return in Lean. Integer order and `omega` discharge the separation premise of `ChoiceProgram.not_refinesOn_of_returns` for all source coins. |

## gfx1250 opcode batch

| Function | Source | Constraint or check |
| --- | --- | --- |
| `family.TargetOperation.accepts`, `region_graph.resolve_extensions`, `region_replay.target_compiler` | f | Check ordered LLTs and the original target, stage and compiler identity before projection. No candidate values or new proof search. |
| `region_capture.compiler_identity` | f | Read the compiler version line and its own build header separately. A missing revision remains unknown. |
| `tests/gfx1250/capture.bodies`, `representation` | f | Read named functions and printed stage flags from frozen LLVM snapshots. |
| `tests/gfx1250/capture.observed` | f | Trace explicit physical outputs through straight-line definitions and record the observed target result indices. |
| `tests/test_gfx1250.Freeze.inventory` | f | Count changed pass pairs with a new target opcode on the output path. No concrete inputs or verifier hints are generated. |

## Phase 2.10 entry counterexamples

| Function | Source | Constraint or check |
| --- | --- | --- |
| `region_unread.unread`, `symbolic_program.Execution`, `region_cycle.refute_choices` | b, f | Inspect all operands, branch conditions, edge transfers and observations. Exclude unread virtual source choices from the integer enumeration budget. Whole-function search needs no symbolic word for an unread pick on either side. Keep the original programs, local path bindings and target coin positions. |
| `symbolic_float.target_block`, `symbolic_float.execute`, `symbolic_float_memory.joint` | b, f | Use the declared site operands and destinations to identify unread virtual picks. Omit their symbolic words while preserving each target row and instruction index. Lean checks the full FP programs and memory accesses. |
| `region_float_search.FloatComposer.values` | f, a | Number read picks by occurrence within each block. Unread virtual picks retain their instruction rows. Lean checks the proposed pairing and each operand relation on both complete programs. |
| `region_unread.only_unread_picks`, `region_rank.certificate`, `ChoiceProgram.total_of_certificate` | a, d, e, f | Rank the deterministic source only when all sites are unread picks. Check its lift against the source after unread-site elimination. Transfer termination to every original execution and require full refinement, including contextual steps. |
| `ChoiceProgram.totalRefutedInRange_of_refuted` | a, g | Use the admissible entry and original target trace to refute the refinement conjunct in every reading. Retain the source and target operand checks. |
| `region_pointer.require_each_place` | d | A pick reads no object address. Track its destination as an unknown word independent of placement. It supplies no constant offset for address arithmetic. |
| `region_float.square_bound` | a, f | Count every pick at its original instruction position. Only a shared 32-bit pick can supply the operand to `FPSquare.moded` or `FPSquare.gradual`. Lean checks the observation on both full programs. |
| `region_unread.deterministic`, `region_cycle.refute`, `symbolic_program.propose`, `region_program.render_refutation` | a, b, c, f | If all choices on both sides are unread, check a repeated control slice or a return difference above the partial entry for every aperture. `Program.withChoices_refinesOn` binds the deterministic blocks. `ChoiceProgram.not_refinesOn_without_both` matches full source behaviors with the reduced source and reduced target behaviors with the full target. |
| `region_unread.range_reads`, `ChoiceProgram.refutedInRangeAt_without` | a, e, f, g | For a cycle, check `Program.not_refinesInSomeAt` and bind both reduced programs in every reading and rounding direction. Transfer `DecidedAt` to all executions of both original programs at the legal entry. An unranged loop needs no finite trace. |
| `region_program.render_refutation`, `ChoiceProgram.totalRefutedInRangeAt_of_refuted` | a, g | After both simulations, use the cycle separation to contradict the refinement conjunct of `ChoiceProgram.Total`. For ranged operations retain the same entry and both range checks across all readings. |
| `region_program.render_refutation`, `ChoiceProgram.not_refinesOn_without` | a, g | Check the proposed omissions by block simulation. Every full source execution is matched by the reduced source, whose choices are checked exhaustively at the same legal entry. |
| `region_unread.range_reads`, `ChoiceProgram.refutedInRangeOn_without` | a, e, f, g | Check the simulation and separation in every reading. Induct over full source steps and instructions to preserve all range operands on the proposed register slice. Check the original target path and entry. |
| `core/closure.own_nodes`, `region_compose.classify` | a, f | Keep unread choices as coverage gaps with node identities. Lean checks the frames of the one-sided steps in program order. The verifier compares both complete programs with the Lean output and records their digests. |
| `integration/symbolic_program.propose` | b, c | Prefer target UB with defined inputs, then defined inputs alone, before unrestricted separation. |
| `integration/symbolic_float.overflow_cancellation` | b, c | Follow copies and plain `G_TRUNC` from entry, retaining the low bits and poison flag. Constrain the exponent sum, signs and significands so only the intermediate multiply overflows. |
| `integration/region_program.wide_anyext`, `symbolic_float.clash` | b, f | Represent arbitrary high bits by shared symbolic literals when a source extension exceeds the enumeration budget. |
| `GMIR.ChoiceProgram.not_refinesOn_of_symbolic` | a | Check the original integer programs via base instructions and prove that compilation recovers each program. |
| `integration/region_program.render_refutation` | a, g | For a wide source extension, try the symbolic theorem first. If it fails, check the same entry, fuel and target choices against every source execution with `ChoiceProgram.refutes`. |

Both solver preferences retain the unrestricted query on a miss or conflict
limit. Lean checks the legal entry and the full function counterexample.

`test_region_fused.Production.test_29b10` checks the function verdicts
and strictly replayed witnesses for fusion and splitting. Each narrow
operand comes from the low 16 bits of an i32 live-in. The separate product
overflows and the fused result stays finite under both bf16 readings.

## Phase 2.10 C

| Function | Source | Constraint or check |
| --- | --- | --- |
| `integration/region_memory_search.compose` | a, f | After the ordinary search fails, apply the vector-to-word theorem to the reconstructed programs. |
| `integration/families/_packing.plan` | f | Check store shapes, sizes, alignment, address space, return and access expansion. |
| `_packing.operands`, `_packing.lane_proofs` and its `resolve`, `binary`, `literal` helpers | a, f | Follow def-use, width, mask and shift constants. Only a required entry slot or a freeze supplies defined bits. |
| `_packing.document`, `_packing.render` | a, f | Rebuild a single complete step. Lean checks both instruction prefixes, each target choice and all observable bytes. |
| `_packing.plan`, `_packing.pure`, `_packing.vector_parts` | a, f | Admit unread virtual picks in either prefix or tail. Keep every choice at its instruction index. `Packing.refines` checks the complete lists under the defined-entry premise. |
| `_packing.reverse_plan`, `region_memory_search.refutation` | b, c, f | For a frozen pack versus a vector store, check the whole range before the lane writes in the symbolic query. This reads the initial bytes into an unused temporary. The writes still require permission for every byte. No choice moves. |
| `_packing.refutation`, `Packing.separates`, `Packing.not_refines` | a, b | Check the original target expansion with `vector_store_runs`, including the final range check and the full choice row. Bind the source by equality at `FPEnv.none`. Use `symOldMemory_ok` and `SEnd.clash_ok` to separate all source returns from the observed target bytes at the legal entry. |
| `symbolic_memory.query`, `symbolic_float_memory.linear` | a, b, c, f | Check unread picks against all blocks before following constant branches. Symbolic execution keeps a target coin slot for every instruction. Lean checks source independence with `MemoryProgram.not_refinesOn_without` and executes the original target on the solver witness. |

The existing exact symbolic memory solver finds refutation candidates.
Lean checks the entry, executions and observations. Named regressions and
quantified theorems replace sampling.

## Phase 2.10 A

| Function | Source | Constraint or check |
| --- | --- | --- |
| `integration/gisel.staged`, `core/profiles.representation` | f | Check the printed pipeline flags and the requested pass cut. |
| `core/profiles.resolve`, `profile_name`, `check` | f | Validate both representations and the fixed model identifiers against the reviewed GMIR pair. |
| `core/contract.interface`, `build`, `integration/region_replay.semantic_profile` | f | Use graph entry reads, ordered exits, loops, pointer types and effects before search. |

## Phase 2.9 signed zeros in extrema

| Function | Source | Constraint or check |
| --- | --- | --- |
| `float_flags.Expansion.extreme` | a, f | Use the declared opcode, both original reads, two zero tests and one shared pick. Lean checks the resulting selects and the ordinary extremum on the whole function. Strict replay reconstructs them from MIR. |

`RegionFastMathTest.extreme_other` covers every input outside a zero pair.
`extreme_zeros` checks the complete zero domain in all four formats in the kernel (g).

## Phase 2.9 Dcore

These functions use the existing instruction families and solver. The paths in
this table are under `integration/`. Evidence reconstruction starts from the
snapshots. A solver model alone gives no verdict.

| Function | Source | Constraint or check |
| --- | --- | --- |
| `region_float_lanes.literals` | f | Copy the bits of a direct, earlier scalar literal in the same block. |
| `region_float.compared`, `separate`, `expanded`, `written` | f | Lower the actual operands, preserving the instruction owner and common reads. |
| `region_choice.sharing` | f | Check the consumer of a derived comparison read. |
| `region_float_search.FloatComposer.values`, `rows`, `arrange` | f, a | Match definitions, choice positions, constants and extension operands. Lean checks every relation. |
| `region_compose.Composer.facts`, `region_plan.Window.pair_outside` | f, a | Keep related physical lanes and match unique inputs by value number. Lean checks the frame and the rewritten window. |
| `region_memory_search.Planner.block`, `Memory.forget`, `Memory.after` | f | Retain available site facts only until a conflicting write or the block end. |
| `region_float_memory_search.pairing` | a, f | Match the two operation shapes or a proved flag weakening. |
| `region_float_memory_search.extends` | a | Check the format and mode prerequisites of a round trip. |
| `region_float_memory_search.steps` | a, f | Derive candidate steps from related inputs, prior conversions and equal results. Lean checks `FPMemoryStep`. |
| `region_float_memory_search.missed_trips`, `region_memory_search.Planner.solve` | a, f | After a successor fails, use the completed chains and matching conversion operands to retry a round trip before a twin. Rebuild the edge relations under the same step limit. |
| `float_wide.number`, `outcomes`, `selected`, `choices` | b, g | Evaluate the mode readings and flush alternatives of the operands. Lean covers the union in `FPWide`. |
| `symbolic_float_sites.wide`, `symbolic_float.execute` | b | Encode each rounding and execute guarded instructions with a shared register and write state. |
| `symbolic_float.projected`, `separation`, `solve` | b, c | A disjoint projection suffices to propose a large vector clash. Lean checks the entire return. |
| `symbolic_float_memory.SiteMemory.access_path`, `read`, `observe` | b | Guard Phase 2.8 accesses, aliasing, writes and observable bytes on the same path. |
| `symbolic_memory.query`, `symbolic_float_memory.joint` | b, c | Solve for one entry state, target choices and byte probes separating joint outcomes. `FPMemoryProgram.refuted_of_refutes` checks the witness. |

Named fixed regressions, the quantified Lean results and the exact symbolic
constraints replace the draft request for generated comparisons. No search
reads a regression input.

## P0 acceptance on 24 December 2026

The pre-P0 revision is `cc0fd0c8158e7632417e56125bda991b3a58953b`.
Accept started from `cd4b34b2bbdb64bb1f7ede6e598647a34e4a4905`.
The product endpoint on `main` is `e3bf270`. The first public step is `bc229e8`
and the reviewed Accept content is `1cf3452`. The local evidence root below is
`.build/p0/` in the Accept clone. It is not in this repository.

### Discovery and checking

`Accept-table.md` inventories the functions, sources, constraints and checks
across the joined stages. The deletion tables below include the former entry
banks, veto, concrete alignment and loop proposals, row selection, operand
tables and layout search. Developer comparisons use supplied regression
inputs. The developer tool `borrow_witness` encodes the wrapped difference,
carry and borrow equations by hand for this operation pair. It takes lane
widths from the DAG and solves the equations with SAT. It does not derive
them from both DAGs. With saved evidence it replays the recorded witness.
Literal FP classification reduces the expression before checking its equality.

A DAG or path query relates definedness, bit vectors, guards, PHIs and
observations under the parsed contract. Integer choices and cyclic paths
use transfer diagrams. FP choices use guarded symbolic results, including
payload identity and the shared observations of a choice. The target may
choose a separating behavior only if every permitted source behavior fails
to match. A guarded split can prioritize a disjunct. The unrestricted
constraint remains available. The former FP class search and packed
address bound are gone. Scalar and bulk memory share one symbolic array
query. Diagrams handle shapes outside that encoding, including frames and
choices. All address bits remain symbolic. A finite-array query returning
`none` or `limit` leaves that strategy inconclusive. The single-encoding
rule precludes retrying the same shape with diagrams. This can miss a
witness available only to diagram transfer.

Both discovery and strict replay apply the Python `require_whole_lanes`
checks to target vector regrouping. The Lean theorem states refinement
under the model's poison rule. It does not include this extra restriction.
The memory check tracks copies and literals in one returning block and
declines unclassified joins. Explicit arithmetic packing follows the
integer rules.

Proof composition precedes the function query. An unconfirmed model, an
unchecked UNSAT result or a resource limit cannot prove refinement. A
rejected composition with contextual facts restores the original expansion
and cut state. The previously unbounded Lean subprocesses have a 3600 s
stall guard. A wall timeout reports `verifier-timeout`. Structural limits
retain `verifier-limit`. The planner keeps the existing `verifier-limit`
failure category and records the specific reason in the attempt detail.
Solver conflicts and diagram work have separate
deterministic budgets. The developer tool `integration/candidates.py`
retains its shorter 180 s limit.

### Historical compiler runs

The two runs used the same input and the original `amdgpu6.00` target.
Each `gmir pass` invocation produced its own before and after frames.
`verified/parent` and `verified/fix` contain `pass`, the separate
`diff --forward --no-cache` result, strict replay of both and the captured
compiler and log hashes. Each run accepted 15 indexed manifests in each
replay. The unchanged manifests have no function theorem.

| Compiler | PROVED | REFUTED | NO_GMIR_CHANGE | Pass / diff verification seconds |
|---|---:|---:|---:|---:|
| Parent `d2de796c607c7a765acd01ae60190267dd23a427` | 4 | 11 | 0 | 19.180 / 18.563 |
| Fix `1d35b66c0787bd424819a5f2bbb00eb9ab7d149a` | 1 | 0 | 14 | 4.733 / 4.314 |

| Functions | Parent result and cause | Fix |
|---|---|---|
| `ushlsat_and_1`, `ushlsat_and_2`, `ushlsat_and_3` | REFUTED. Masking between saturating shifts can discard a bit that triggers saturation in the combined shift. | Unchanged |
| `ushlsat_xor` | REFUTED. XOR changes the value tested for saturation. | Unchanged |
| `sshlsat_and_1`, `sshlsat_and_2`, `sshlsat_and_3` | REFUTED. Masking can change the signed range before clamping. | Unchanged |
| `sshlsat_or_1`, `sshlsat_or_2`, `sshlsat_or_3`, `sshlsat_xor` | REFUTED. Bitwise operations and signed clamping do not commute for these operands. | Unchanged |
| `ushlsat_or_1`, `ushlsat_or_2`, `ushlsat_or_3` | PROVED. OR supplies a lower bound that forces unsigned saturation. | Unchanged |
| `shl_and_positive_control` | PROVED. The ordinary shift distributes over the mask. | PROVED |

For `ushlsat_and_2`, the solver selected `$sgpr0 = 0x04fffffe`.
The first shift gives `0x9fffffc0`, the mask leaves `0x1fffffc0` and
the second shift gives `0xfffffe00`. Combining the shifts saturates first
and gives `0xffffff00` after masking. The evidence under
`verified/parent/diff/evidence/0009-ushlsat_and_2` has basis
`function-refutation`. Strict replay checks the original directional
statement and input. No test requires this particular model.
`GMIR.sat_high` and `GMIR.sat_or_high` apply at general widths.
`shift-axioms.log` lists only propext, Classical.choice and Quot.sound.

### Saved reports and losses

The comparison reads the Phase 2.8 D reports and hashed MIR snapshots and
the saved Phase 2.9 C program texts. The shift subset comprises the 15
pair names containing shift, shl or shr. It overlaps the first two rows.
Times sum each batch's verification wall time, so parallel work overlaps.
Strict counts here include accepted local and unchanged manifests.
The remaining 119 corpus functions have no evidence. Saved FP timing
and old replay times were unavailable.

| Set | Functions | PROVED | REFUTED | UNKNOWN | UNSUPPORTED | Local P / R | Unchanged | Timeout / failure | Strict | Verify / replay s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 81 pairs saved | 771 | 224 | 10 | 27 | 291 | 1 / 0 | 218 | 0 / 0 | 652 | 1044.553 / — |
| 81 pairs Accept | 771 | 229 | 13 | 22 | 292 | 1 / 1 | 213 | 0 / 0 | 652 | 1030.665 / 350.154 |
| Shifts saved | 123 | 61 | 10 | 11 | 8 | 0 / 0 | 33 | 0 / 0 | 121 | 764.175 / — |
| Shifts Accept | 123 | 64 | 11 | 7 | 8 | 0 / 0 | 33 | 0 / 0 | 121 | 535.819 / 97.843 |
| Flagged FP saved | 316 | 248 | 68 | 0 | 0 | 0 / 0 | 0 | 0 / 0 | 316 | — / — |
| Flagged FP Accept | 316 | 248 | 68 | 0 | 0 | 0 / 0 | 0 | 0 / 0 | 316 | 566.821 / 430.616 |

Timeout and failure count interrupted commands. UNKNOWN includes exhausted
proof budgets. In the 81 pairs, the old and new counts of Lean budget
exhaustion are two and three respectively. Each run has 14 unproved
memory blocks. Open bounded goals fell from 11 to five.

`Accept-result.json` contains the case-level comparison and times.
No saved function proof or refutation was lost. The 14 changed rows
include four improved shift results, two FP proofs, two FP refutations,
one local counterexample for `sext_inreg_v2i32_8_and_neg255` and five
unchanged-to-unsupported diagnostics in `combine-fdiv-sqrt-to-rsq`.
The five AFN rewrites carry side-specific opaque result identities. Their
identical text cannot identify the two choices. The local result does
not establish a reachable difference at function entry.

The two new FP refutations concern `combine-foldable-fneg`. At LLVM
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`, `llvm/docs/LangRef.md` line
4480 permits `nsz` to flip zero **inputs**. The combiner accepts the flag
on the inner arithmetic operation (`AMDGPUCombinerHelper.cpp` line 250).
Both witnesses use nonzero binary32 operands and preserve subnormals.
Exact cancellation produces +0. The original outer negation gives −0,
while the replacement gives +0. These claims depend on that pinned rule.

| Function | x (`$vgpr0`) | y (`$vgpr1`) | Old | New |
|---|---|---|---|---|
| `test_fadd` | `0x80000010` | `0x00000010` | `-(x + y)` | `(-y) - x` |
| `test_fsub` | `0x80000010` | `0x80000010` | `-(x - y)` | `y - x` |

### Legalizer workload changes

The 701-function Phase 2.8 workload run is separate. Both sides have 260
unchanged and 32 noncomparable functions. The old and new counts are 81
and 81 PROVED, zero and three REFUTED, 32 and 60 UNKNOWN, 292 and 265
UNSUPPORTED, four and zero local refutations. Strict replay accepted
81 and 84 function claims. Verification totaled 124.720 and 200.325 s.
There were no interrupted commands. The UNKNOWN for
`test_load_global_v32s1_align4` reached the structural `instructionsPerSide`
limit with 160 target operations. Replay duration was not recorded.

The check of the saved run `legalizer-final` passed.
It covers the frozen captures and counts, mandatory proofs, exact set of
refuted stores and strict replay. The following provisional classification
covers all changes in the four load workloads and `legalize-store`.

- The 31 loads formerly blocked by `memory-effect` (18) or `unowned-node`
  (13) now reach the memory composer. Its rules leave the block 0 proof
  open. Four local differences depend on a free port across a
  nondeterministic padding lane. They establish no reachable
  function difference. The loss ledger includes these four local changes.
- Phase 2.10 B withdraws these historical
  witnesses under `gmir-entry-v2`. The three store witnesses require a **partly poison vector**. Lane 0 is
  zero and lanes 1 through 3 are poison. The old vector store defines byte
  0. Packing with `G_AND`, `G_SHL` and `G_OR` poisons the entire new word.
  This says nothing about a miscompile on a fully defined input. The
  `bitcast-poison` restriction still blocks the ambiguous `v8s16` bitcast.
  Phase 2.10 C requires three new proofs under the defined
  physical entry and no-other-agent assumptions. The table below retains the P0 run.

| Function | Saved | Accept | Cause |
|---|---|---|---|
| `test_load_constant_s128_align1` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_constant_s128_align16` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_constant_s128_align4` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_constant_s256_align32` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_constant_v3s16_align8` | REGIONS_REFUTED | UNSUPPORTED | Implicit-def padding lane |
| `test_load_constant_v8s8_align8` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_constant_v8s16_align8` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_constant_v2s128_align32` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_constant_v4s128_align32` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_global_s128_align1` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_global_s128_align16` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_global_s128_align4` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_global_s256_align32` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_global_v16s8_align16` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_global_v3s16_align8` | REGIONS_REFUTED | UNSUPPORTED | Implicit-def padding lane |
| `test_load_global_v8s8_align8` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_global_v8s16_align16` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_global_v8s16_align8` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_global_v2s128_align32` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_local_s128_align1` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_local_s128_align16` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_local_s128_align2` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_local_s128_align4` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_local_s128_align8` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_local_v16s8_align16` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_local_v8s8_align8` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_local_v3s16_align8` | REGIONS_REFUTED | UNSUPPORTED | Implicit-def padding lane |
| `test_load_private_s128_align1` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_private_s128_align16` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_private_s128_align2` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_private_s128_align4` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_private_s128_align8` | UNSUPPORTED | UNKNOWN | `memory-effect` resolved, block 0 memory proof open |
| `test_load_private_v16s8_align16` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_private_v8s8_align8` | UNSUPPORTED | UNKNOWN | `unowned-node` resolved, block 0 memory proof open |
| `test_load_private_v3s16_align8` | REGIONS_REFUTED | UNSUPPORTED | Implicit-def padding lane |
| `test_store_global_v4s8_align1` | UNKNOWN | REFUTED | Scalar packing spreads poison |
| `test_store_global_v4s8_align2` | UNKNOWN | REFUTED | Scalar packing spreads poison |
| `test_store_global_v4s8_align4` | UNKNOWN | REFUTED | Scalar packing spreads poison |

### Other regression checks

- The separate `seventeen_live_ins` regression retains a local refutation
  in the first alignment round. Widening the two chains needs 17 inputs.
  The 16-input limit leaves UNKNOWN. The ledger includes this local change.
  Both variable `nusw` doubling cases now have replayable function proofs.
- The 1,243 distinct Search cases include all 83 and 30 additional keys.
  All were REFUTED with strict replay in `verified-union`. The 24 focused
  Refute selections in `refutations` also passed, including the 179
  restored refutations. These sets overlap the production suites.
- The seven production classes for joins, fused operations, arithmetic,
  floating-point operations, modes, min/max and arithmetic sites passed
  with all verdict assertions enabled. Including the choice, floating-point
  and combiner classes in `test_joins`, all 67 tests passed without skips.
  See `round2-float`. This run preceded the timeout diagnostic change.

The low-load serial checks in `measured.log` took 18.062 s and 6.390 s
for `combine-shift-of-shifted-logic-shlsat` and `combine-or-s64-s32`.
The saved verification times were 10.424 s and 5.922 s. Replay added
13.372 s and 4.345 s respectively. Both verification times increased.
`test_memory_kernel.Kernel` took 115.37 s with peak RSS 1,669,924 KiB.
`test_stores.Real` took 68.60 s with peak RSS 1,669,164 KiB.

### Scope and outstanding checks

- The CFG phase template recognizes a two-to-one step ratio. Its extra
  backward pass uses the phase budget. A failed template leaves an open
  goal. The discovery research model treats an old `free` as a universal
  input. That result cannot justify existential source-choice semantics.
  The discovery axiom parser rejects a wrapped list conservatively.
- Source-choice transfer stops above eight universal bits. This excludes
  some 9 through 16 bit cases and the 32-bit `implicit_def`. The unsigned
  carry lemma handles doubling. The shared-freeze byte assertion applies
  to `choice_split`, where the register and memory must agree on one pick.
- Gate digests cover exact statements. Timing and planner field names
  still cause false positives. A digest of a finite-domain caller alone
  cannot detect every edit to its helper. Static resolution of dynamic
  receiver aliases, Lean indirection and closed literal construction is
  incomplete. The gate has no runtime audit now: it observed the processes of the
  retired Python driver only. A gate
  pass alone cannot establish the provenance of all future search code.
- `test_cut`, symbolic, discovery and replay checks cover rejection,
  old caches, direction, path reachability, replay without search and
  normalized certificates across hash seeds, job counts and cold and
  warm caches. `verified/minimal` holds the XOR and weak guard checks.
  The pinned consumer is `a7472983dd51748e8c1a8669f1335991f7c5cd4b`.
  `arith/axioms.log` audits 93 external declarations. Five have the
  recorded native dependencies and remain outside the GMIR trust boundary.
  The two old arithmetic generators were excluded. The frozen inventory
  and 7,470 compiler captures were checked separately.
- The driver command is `bash .build/p0/check-Accept.sh` with the local
  stage archives, pinned toolchains and two historical compilers.
  The base matrix had 398/400 light and 146/146 heavy groups passing.
  The missing case-table registration and consumer-dependent history
  group passed focused reruns after correction. The existing RD04
  end-to-end test still skips because the aligner does not produce its sync
  and half-phase plan. Its relation tests ran separately.

### Final checks

- **Matrix.** On `1cf3452`, 398 of 399 light groups and all 146 heavy groups
  passed. The one failure, `test_replay_time_limit_splits`, was a defect: a
  replay group that passed the shared time guard was refused and not split.
  `e3bf270` corrects it. The five affected modules (pipeline, cut, phase26
  fixes, region replay and region chunks) passed again on `e3bf270`. The
  complete matrix did not run again on `e3bf270`.
- **Gate.** `tests/no_fuzzing.py` without arguments, with its runtime part, passed.
- **Release check.** The 57 suites that `integration/check.sh` names, its Lean files
  and each command after the suites passed. They ran in two parts, not in one
  call of the script. The suites of the instruction families did not run again
  there, because the matrix runs them. `test_recheck` still expected the message
  of the removed option `--lean-samples`. It now requires that the option does
  not exist.
- **Other segments.** Both historical compilers, the consumer groups, discovery,
  the float inventory and captures, the Phase 2.8 workloads, the saved results,
  the joined refutations and the timing run passed on `e3bf270`.
- **Not complete.** The CI workflow is not on `main`, so the release test that reads
  it fails in a checkout of `main`.

## Functions and regions

| File | Entry point | Old role | Disposition and source | Obligation and check |
|---|---|---|---|---|
| integration/regions.py | evaluate | Ran local statement search | Deleted | Local statements go to proof.prove_batch |
| integration/regions.py | Case.__init__ | Accepted external providers | Providers deleted | Bind the comparison, budget and capture |
| integration/regions.py | Case.sample | Generated states, banks and loop traces | Deleted | No entry execution for discovery |
| integration/regions.py | Case.prepare | Passed banks into alignment | Structural **f** | Project both CFGs, check dominance and pair coverage in binding.check_function |
| integration/regions.py | Case.assemble | Passed banks into discovery | Structural **f** | Six arguments to discover. Every required port needs a producer in the proof plan |
| integration/regions.py | Case.settle | Retried with four times the inputs | Structural **f** | Bind each statement and certificate in check_binding. Reopen def-use neighbors of open goals |
| integration/regions.py | Case.plan_choices | Could stop on a proposed witness | Structural **f**, proof rules **a** | Joint choice statements and shared uses checked by region_program.check |
| integration/regions.py | Case.propose_context | Could suppress context proofs | Facts **d**, rules **a** | Check each local premise and its origin in the contextual program theorem |
| integration/regions.py | Case.propose_memory_context | Could suppress context proofs | Facts **d**, rules **a** | Check each local premise and its origin in the contextual program theorem |
| integration/regions.py | Case.compose | Stopped on an unconfirmed candidate | Rules **a,e** | Continue composition after rejection. Preserve conflicting checked evidence under TOOL_ERROR |
| integration/regions.py | Case.compose_regions | Short-circuited on a proposed refutation | Proof rules **a,e** | Composition, frame, entry, transfer, exit and progress in region_program.check. Reject conflicting checked results as TOOL_ERROR and retain both documents |
| integration/region_facts.py | Available.equal_phis | Equal PHIs at a join | Structural **f** and induction **e** | Partition by block and width, split on unequal incoming terms and prove the COPY fact on every incoming edge in the contextual function theorem |
| integration/regions.py | Case.compose_context | Composed a contextual plan | Rules **a,e** | Check per-edge facts and all local goals in the program theorem |
| integration/regions.py | Case.compose_choices | Tried choice and floating-point inputs | Rules **a**, symbolic **b,c** | Case.proposals solves for a separating behavior. Check every source choice in the original programs |
| integration/regions.py | Case.compose_memory | Tried generated layouts and byte states | Rules **a**, symbolic **b,c** | Case.proposals solves for a memory witness. Check addresses, permissions, contents and endings |
| integration/regions.py | Case.prove_memory | Composed memory steps | Rules **a** | region_memory.check checks the sequential composition |
| integration/regions.py | Case.refute | Lifted executions | Symbolic **b,c** | Case.proposals asks independent solvers. Check the original programs with region_program.check_refutation or region_memory.check_refutation |
| integration/regions.py | Case.proposals | New function and path queries | Symbolic **b,c** | refute_path includes port views, prefix definitions, guards and PHI edges. No local result alone decides a function |
| integration/regions.py | Case.confirm | Wrote the accepted witness | Evidence only | Record the checked theorem, programs, graph and contract digests |
| integration/regions.py | Case.realign | Selected another alignment after local failure | Structural **f** | Rebind the changed goals under the original contract |
| integration/regions.py | Case.tied | Ranked alignment alternatives | Structural **f** | Compare remaining obligations |
| integration/regions.py | Batch.turn | Advanced alternate plans | Structural **f** | Submit changed statements and recheck composition |
| integration/regions.py | Batch.realign | Batched alignment retries | Structural **f** | Bind fresh and reused theorems |
| integration/regions.py | Case.report | Reported sampled inputs and differential time | Deleted fields | Report/v3 and Timing/v2 |
| integration/regions.py | Clock.row | Reported sampled inputs and differential time | Deleted fields | Report/v3 and Timing/v2 |
| integration/regions.py | Batch.totals | Reported sampled inputs and differential time | Deleted fields | Report/v3 and Timing/v2 |
| integration/region_program.py | decisive | Selected observations to try | Deleted | render_refutation binds all observations to the original programs |
| integration/region_pointer.py | place | Generated object addresses | Deleted | require_layout checks a supplied placement |
| integration/region_pointer.py | independent | Re-executed a witness with altered addresses | Deleted | require_each_place and the Lean refutesAbove theorem check independence where required |
| integration/region_pointer.py | correspond | Matched objects and lowered addresses | Structural **f**, rules **a** | Declared identities, types and address spaces bound by projection and program echo |
| integration/region_pointer.py | placement | Matched objects and lowered addresses | Structural **f**, rules **a** | Declared identities, types and address spaces bound by projection and program echo |
| integration/region_pointer.py | lower | Matched objects and lowered addresses | Structural **f**, rules **a** | Declared identities, types and address spaces bound by projection and program echo |
| integration/region_semantics.py | limit | Supplied operand bounds for trials | Deleted | function and traps remain explicit semantics |
| integration/region_semantics.py | Semantics.place | Supplied input generators | Deleted | function and traps remain explicit semantics |
| integration/region_semantics.py | Semantics.corners | Supplied input generators | Deleted | function and traps remain explicit semantics |
| integration/float_ops.py | boundary | Provided floating-point trial bit patterns | Deleted | No replacement input table |
| integration/float_ops.py | corners | Provided floating-point trial bit patterns | Deleted | No replacement input table |
| integration/family.py | Operation.samples | Stored evaluator test metadata | Deleted | None |
| integration/family.py | Operation.limit | Named an operand for input generation | Deleted | None |
| integration/families/shifts.py | shift | Marked the shift count for input generation | Metadata deleted | Keep typed operand checks and poison semantics |
| integration/region_schedule.py | depends | Ordered instructions | Structural **f**, rule **a** | Read/write dependencies, permutation and inverse pulls checked by Reorder in the composition |
| integration/region_schedule.py | propose | Ordered instructions | Structural **f**, rule **a** | Read/write dependencies, permutation and inverse pulls checked by Reorder in the composition |
| integration/region_schedule.py | codes | Ordered instructions | Structural **f**, rule **a** | Read/write dependencies, permutation and inverse pulls checked by Reorder in the composition |
| integration/region_ranges.py | Facts | Derived ranges | Abstract interpretation **d,e** | Transfer, joins and loop widening to closure, checked by rangesOK |
| integration/region_ranges.py | certificate | Derived ranges | Abstract interpretation **d,e** | Transfer, joins and loop widening to closure, checked by rangesOK |
| integration/region_joins.py | Joins.reason | Constructed join proofs | Rules **a,f** | Each predecessor must supply the edge fact used in the contextual theorem |
| integration/region_joins.py | Joins.block | Constructed join proofs | Rules **a,f** | Each predecessor must supply the edge fact used in the contextual theorem |
| integration/region_joins.py | Joins.finish | Completed a join proof | Rules **a,f** | Check every predecessor in the contextual theorem |

## Region core

| File | Entry point | Old role | Disposition and source | Obligation and check |
|---|---|---|---|---|
| core/exec/__init__.py | sample_rows | Generated assignments | Deleted | None |
| core/exec/__init__.py | boundary_rows | Tried boundary and neighboring values | Deleted | None |
| core/exec/__init__.py | limits | Collected operand bounds for trial rows | Deleted | None |
| core/exec/__init__.py | read_by | Traced entry locations for trial selection | Deleted | None |
| core/exec/__init__.py | related_inputs | Generated correlated bindings | Deleted | None |
| core/exec/__init__.py | straight | Selected the straight-line batch executor | Deleted | None |
| core/exec/__init__.py | sweep | Executed sets of states | Deleted | run accepts one explicit input |
| core/exec/__init__.py | differential | Built traces, banks and candidate differences | Deleted | Solver interface in Case.refute |
| core/exec/__init__.py | poison_witness | Mutated bindings to poison | Deleted | Poison is part of the semantic constraint |
| core/exec/__init__.py | difference | Compared observed rows | Deleted | Original refinement proposition checked in Lean |
| core/exec/__init__.py | refines | Compared observed rows | Deleted | Original refinement proposition checked in Lean |
| core/exec/__init__.py | check_statement | Searched local goals for a distinguishing input | Deleted | Region statements use proof.prove_batch |
| core/exec/__init__.py | ref_type | Resolved widths for trial execution | Deleted | None |
| core/exec/__init__.py | common | Joined data rows | Deleted | Discovery has no bank parameter |
| core/keys/__init__.py | Classes | Identified values and changes | Structural **f** | Full typed expression keys and def-use. The binding checker independently reconstructs all coverage |
| core/keys/__init__.py | number | Identified values and changes | Structural **f** | Full typed expression keys and def-use. The binding checker independently reconstructs all coverage |
| core/keys/__init__.py | locate_changes | Identified values and changes | Structural **f** | Full typed expression keys and def-use. The binding checker independently reconstructs all coverage |
| core/alignment/__init__.py | align | Accepted external data providers | Structural **f** | CFG routes, ports and cuts must pass graph.gate.check_plan and check_function |
| core/alignment/__init__.py | replan | Rebuilt a plan after a change | Structural **f** | Check released context, added joints and coverage |
| core/alignment/control.py | similarity | Scored blocks by instruction overlap | Deleted | No layout assumption |
| core/alignment/control.py | exchanged | Scored branch and layout guesses | Deleted | No layout assumption |
| core/alignment/control.py | Shape | Ordered branch pairings | Structural **f** | Successor signatures and both guard polarities. Each route must prove the guard relation and cover every outcome |
| core/alignment/control.py | lockstep | Ordered branch pairings | Structural **f** | Successor signatures and both guard polarities. Each route must prove the guard relation and cover every outcome |
| core/alignment/control.py | candidates | Ordered branch pairings | Structural **f** | Successor signatures and both guard polarities. Each route must prove the guard relation and cover every outcome |
| core/alignment/matching.py | Samples.agree | Ranked and vetoed ports | Deleted | No provider or data veto |
| core/alignment/matching.py | pair_phis | Selected PHI correspondences | Structural **f,e** | Incoming classes or typed aligned headers. Check every incoming transfer including backedges |
| core/alignment/matching.py | choose_phis | Selected PHI correspondences | Structural **f,e** | Incoming classes or typed aligned headers. Check every incoming transfer including backedges |
| core/alignment/matching.py | match | Synchronized consumers with data vetoes | Structural **f** | Typed operation, effects, ordered operands and def-use. A synchronized operand adds a producer obligation |
| core/alignment/matching.py | match.settle | Synchronized consumers with data vetoes | Structural **f** | Typed operation, effects, ordered operands and def-use. A synchronized operand adds a producer obligation |
| core/alignment/plan.py | positional | Paired positions | Structural **f** | Check typed pairs and matched control |
| core/alignment/plan.py | control_cuts | Formed control cuts | Structural **f** | Check entry and successor coverage |
| core/alignment/plan.py | arcs_of | Joined routes | Structural **f** | Check route endpoints and branch conditions |
| core/alignment/plan.py | dataflow_cuts | Formed def-use cuts | Structural **f** | Check live ports and dominance |
| core/alignment/plan.py | build | Constructed cuts and retained vetoes | Structural **f** | Dominance, context blocks, entry, arcs, excluded guard pairs and live ports checked by graph.gate and binding |
| core/alignment/plan.py | finish | Serialized the plan | Structural **f** | Recheck ownership and the contract digest |
| core/planner/__init__.py | Planner.__init__ | Accepted an evaluator and a witness | Arguments deleted | Keep the two graphs, contract, budget and plans |
| core/planner/__init__.py | Planner.log | Logged sample witnesses | Witness field deleted | AttemptLog/v2 records structural and symbolic diagnostics |
| core/planner/__init__.py | Planner.prepare | Used local trial differences during closure | Structural **f** | Start with the structurally closed plan |
| core/planner/__init__.py | Planner.measured | Evaluated local statements during closure | Structural **f** | Close under CFG and def-use, enforce statement limits, log failed obligations |
| core/planner/__init__.py | Planner.retry | Reran local evaluation after expansion | Structural **f** | Rebuild cuts and close under the statement limits |
| core/planner/__init__.py | Planner.measure | Recorded sampled local differences | Deleted | Open obligations drive replanning |
| core/planner/__init__.py | Planner.weak_region | Selected a region by trial failure | Deleted | Open obligations drive replanning |
| core/planner/__init__.py | Planner.repair | Kept growth on sample agreement | Deleted | Open obligations drive replanning |
| core/planner/__init__.py | Planner.holder | Located the region to resample | Deleted | Open obligations drive replanning |
| core/planner/__init__.py | Planner.fall_back | Retried plans until samples agreed | Deleted | Open obligations drive replanning |
| core/planner/__init__.py | visible | Formatted trial inputs and observations | Deleted | None |
| core/planner/__init__.py | Planner.divide | Proposed cut pairs | Structural **f** | Check joint types and aligned blocks. Retry another order after structural rejection |
| core/planner/__init__.py | Planner.cut | Evaluated a split plan | Structural **f** | Rebuild the plan and require all new statements |
| core/planner/__init__.py | Planner.settle | Expanded around observed differences | Structural **f** | Follow SSA producers and consumers. Recheck the wider obligation and keep local scope until composition |
| core/planner/__init__.py | Planner.readers | Found consumers to include | Structural **f** | Require a def-use edge from a region output |
| core/planner/__init__.py | Planner.writers | Found producers to include | Structural **f** | Follow input definitions back to the context |
| core/planner/__init__.py | Planner.chain | Computed a possible expansion | Structural **f** | Recheck the resulting statement and coverage |
| core/planner/__init__.py | Planner.wider | Collected neighboring pairs | Structural **f** | Release matching claims and close again |
| core/closure/__init__.py | close | Closed changed regions | Structural **f** | Def-use closure, control edges and ownership checked by binding.check_function and check_binding |
| core/closure/__init__.py | project | Projected a local DAG | Structural **f** | Check every reference and output in check_binding |
| core/closure/__init__.py | definition_path | Followed producer definitions | Structural **f** | Bind the complete local DAG |
| core/closure/__init__.py | live_roots | Marked observable roots | Structural **f** | Check every live return and control dependency |
| core/closure/__init__.py | own_nodes | Assigned changed instructions | Structural **f** | Check complete ownership and frame coverage |
| core/graph/model.py | check_dominance | Identified control and loop duties | Structural **f,e** | Check each edge transfer, initialization, preservation, progress, exit and frame in the bound program theorem |
| core/graph/relate.py | Correspondence | Identified control and loop duties | Structural **f,e** | Check each edge transfer, initialization, preservation, progress, exit and frame in the bound program theorem |
| core/graph/loopdoc.py | loop_records | Identified control and loop duties | Structural **f,e** | Check each edge transfer, initialization, preservation, progress, exit and frame in the bound program theorem |
| core/graph/loopdoc.py | obligations | Identified control and loop duties | Structural **f,e** | Check each edge transfer, initialization, preservation, progress, exit and frame in the bound program theorem |
| core/effects/__init__.py | backward | Calculated live effects | Structural **f**, transfer **d** | Backward write transfer and observed roots rechecked in binding and composition |
| core/effects/__init__.py | demand | Calculated live effects | Structural **f**, transfer **d** | Backward write transfer and observed roots rechecked in binding and composition |
| core/effects/__init__.py | observed_entries | Calculated live effects | Structural **f**, transfer **d** | Backward write transfer and observed roots rechecked in binding and composition |
| core/statement/__init__.py | build | Constructed local goals | Structural **f** | Reconstruct typed outputs and direction in check_binding, check rewrite.Valid in Lean |
| core/statement/__init__.py | complement | Constructed local goals | Structural **f** | Reconstruct typed outputs and direction in check_binding, check rewrite.Valid in Lean |
| core/statement/__init__.py | render | Constructed local goals | Structural **f** | Reconstruct typed outputs and direction in check_binding, check rewrite.Valid in Lean |
| core/discovery/__init__.py | discover | Consulted banks | Structural **f** | Relations remain open until their proofs succeed |
| core/discovery/__init__.py | veto | Rejected a relation on data disagreement | Deleted | None |

## Joined discovery and search

| File | Entry point | Old role | Disposition and source | Obligation and check |
|---|---|---|---|---|
| core/discovery/relfind.py | discover | Used executions to propose relations | Symbolic **b,d,e** | Prove initialization, transfer and exit for the proposed relation |
| core/discovery/autoalign.py | solve | Ranked alignments using traces | Structural **f** | Each route must close the corresponding relational obligations |
| integration/region_choice.py | entry_states | Enumerated entry values | Deleted | Use symbolic input variables |
| integration/region_choice.py | sampled | Generated choice assignments | Deleted | Quantify over all permitted source choices |
| integration/region_choice.py | find_refutation | Tried choice executions | region_cycle.refute_choices **b,c** | Check the selected target against every source behavior in the original choice programs |
| integration/region_plan.py | Logic.operation | Ran an interpreter on constant operands | Symbolic **b** | The program composition must prove the selected rule and all shared uses |
| integration/region_float_search.py | find_refutation | Tried FP bit patterns | refute_constants **b,c** | Check FP observations, flags and allowed source choices in the original programs |
| integration/region_cycle.py | find | Guessed a repeated state from a trace | refute **b,e** | Check a reachable cycle and its preservation. A timeout gives no behavior |
| integration/region_cycle.py | witness | Guessed a repeated state from a trace | refute **b,e** | Check a reachable cycle and its preservation. A timeout gives no behavior |
| integration/region_memory_search.py | entries | Generated register and memory states | Deleted | Solve register, address, permission and byte constraints jointly |
| integration/region_memory_search.py | refutation | Tried concrete memory witnesses | symbolic_memory.refute and refutation **b,c** | region_memory.check_refutation checks the complete memory witness and endings |
| integration/region_pointer.py | require_each_place.evaluate | Transferred abstract addresses | transfer **d** | Track possible dependence on placement. layout_constraints restricts proposals and Lean checks the original claim |

## Rewrites and worker

| File | Entry point | Old role | Disposition and source | Obligation and check |
|---|---|---|---|---|
| integration/proof.py | trials | Tried fixed values and guard neighbors | Deleted | None |
| integration/proof.py | sampled | Tried assignments including nine i1 pairs | Deleted | None |
| integration/proof.py | direct | Tested values before proof | Rules **a,g** | Registry membership, direct lemmas, closed reduction or complete Boolean and poison cases in proof_source |
| integration/proof.py | binary_boolean | Selected two-input i1 rules for trials | Complete split **g** | Lean checks all bit and poison cases |
| integration/proof.py | local_step | Matched rewrite rules | Rules **a,f** | Typed syntax selects lemmas whose instantiated premises and conclusion Lean checks |
| integration/proof.py | refine_expr | Matched rewrite rules | Rules **a,f** | Typed syntax selects lemmas whose instantiated premises and conclusion Lean checks |
| integration/proof.py | congruence_steps | Matched rewrite rules | Rules **a,f** | Typed syntax selects lemmas whose instantiated premises and conclusion Lean checks |
| integration/proof.py | bit_equality | Matched rewrite rules | Rules **a,f** | Typed syntax selects lemmas whose instantiated premises and conclusion Lean checks |
| integration/proof.py | specialized_step | Matched rewrite rules | Rules **a,f** | Typed syntax selects lemmas whose instantiated premises and conclusion Lean checks |
| integration/proof.py | known_and | Extracted guard consequences | Rules **a,d** | Check known bits, mask relations and guard implications against the original guard |
| integration/proof.py | guarded_xor | Extracted guard consequences | Rules **a,d** | Check known bits, mask relations and guard implications against the original guard |
| integration/proof.py | masked_input | Extracted guard consequences | Rules **a,d** | Check known bits, mask relations and guard implications against the original guard |
| integration/proof.py | transfer_step | Extracted guard consequences | Rules **a,d** | Check known bits, mask relations and guard implications against the original guard |
| integration/proof.py | consequences | Extracted guard consequences | Rules **a,d** | Check known bits, mask relations and guard implications against the original guard |
| integration/proof.py | search | Batched direct and specialized proofs | Rules **a** | Specialization must reproduce the registry theorem and discharge the original premises |
| integration/proof.py | specialization_query | Batched direct and specialized proofs | Rules **a** | Specialization must reproduce the registry theorem and discharge the original premises |
| integration/proof.py | specialize | Batched direct and specialized proofs | Rules **a** | Specialization must reproduce the registry theorem and discharge the original premises |
| integration/proof.py | candidates | Selected between proof and trial witness | Rules **a**, symbolic **b,c** | On model rejection continue with independent tactics |
| integration/proof.py | model_witness | Replaces the trial witness path | Symbolic **b,c** | observe checks the guard and outputs once. Lean checks Assignment.refute and the observation equality |
| integration/proof.py | tactics | Generated proof scripts | Rules **a,c,g** | WordSym soundness, family theorems, bit-vector decisions or exhaustive poison and value splits under rewrite.Valid |
| integration/proof.py | family_tactics | Generated proof scripts | Rules **a,c,g** | WordSym soundness, family theorems, bit-vector decisions or exhaustive poison and value splits under rewrite.Valid |
| integration/families/shifts.py | fold_candidate | Saturating chains and repeated funnel operands | Structural **f** | Inspect operand identities and literal counts in the typed graph |
| integration/families/shifts.py | fold_theorem | Scale and rotate identities | Rules **a** | Lean reduces each count check before combining scales and proves every output under rewrite.Valid |
| integration/bitwise.py | theorem | Include masks returned directly | Rules **a,f** | Rewrite each literal by reflexivity and prove the per-bit goals |
| integration/families/casts.py | low_masks | Contiguous low bits | Structural **f** | Identify literal masks of the form 2^k minus one |
| integration/families/casts.py | masked_candidate | Masked choice statements | Structural **f** | Check input count, guard and masks |
| integration/families/casts.py | masked_theorem | Width changes under a mask | Rules **a,g** | Lean checks poison cases, shift bounds, literal masks and truncation identities |
| integration/region_plan.py | Window.candidates | Narrow freeze of a wider choice | Structural **f**, symbolic **b** | Project one existing coin. Check all planned obligations including definedness |
| integration/region_plan.py | Window.extension_statement | Deterministic source with target extensions after diagram exhaustion | Symbolic **b** | Emit every source and target expression with the target choices universally quantified. A plan still needs a Lean proof |
| integration/proof.py | enumerate_theorem | Generated proof scripts | Rules **a,c,g** | WordSym soundness, family theorems, bit-vector decisions or exhaustive poison and value splits under rewrite.Valid |
| integration/proof.py | prove_batch | Accepted or rejected proof attempts | Kernel check | Rejected witnesses leave other tactics available. Audit theorem axioms before issuing evidence |
| integration/proof.py | certify | Accepted or rejected proof attempts | Kernel check | Rejected witnesses leave other tactics available. Audit theorem axioms before issuing evidence |
| integration/proof.py | nan_choice | Checked witness restrictions | conversion_inputs and observe check one witness | Check NaN ambiguity and scalable splat consistency. Replay recomputes observations |
| integration/proof.py | lane_witness | Projected a scalable witness | Explicit assignment only | Require splat consistency and recheck the scalar observation |
| integration/frozen.py | search | Derived freeze mappings and split witnesses | Rules **a,f** | Source sharing and live-in preservation checked by the Freeze theorems. Decoding uses only the structural predicate |
| integration/frozen.py | projectable | New decoder predicate | Replay only | Validate the freeze mapping without running search |
| integration/mir.py | sample | Encoded a binding | encode_inputs | Validate names, widths and masks without execution |
| integration/mir.py | evaluate | Submitted trial batches | Explicit assignment only | eval accepts one bound row per item |
| integration/mir.py | evaluate_inputs | Evaluated CLI bindings | Explicit assignment only | Encode lanes from the parsed input file |
| GMIR/Worker.lean | Sample | Represented one input | Binding | One explicit value and masks or poison |
| GMIR/Worker.lean | sample | Decoded an input | decodeBinding | Validate width and mask consistency |
| GMIR/Worker.lean | evalBatch | Evaluated lists of assignments | Deleted | eval requires a purpose and one row |
| GMIR/Worker.lean | resultOf | Searched inputs on a registry miss | Rule **a** | Exact theorem lookup or unknown. validate decodes only |
| GMIR/Worker.lean | verifyBatch | Searched inputs on a registry miss | Rule **a** | Exact theorem lookup or unknown. validate decodes only |
| GMIR/Worker.lean | query | Tried values for mask implications | Decision **c** | Exact cube inclusion. A missing required one fails in the least model, and any unconstrained required zero may be set. No rewrite verdict |
| GMIR/Worker.lean | checkWitness | Replaces the witness loop | Explicit regression witness only | Check the guard and failed refinement for one binding |
| GMIR/Worker.lean | replay | Checked the recorded witness | Replay only | Require the same DAG, witness and exact certificate |
| integration/worker.py | exchange | Sent batches of assignments | Explicit requests only | Protocol 2 rejects an unbound eval item |
| integration/worker.py | issue | Sent assignments to the registry | Registry or single witness | Separate verifyBatch and checkWitness requests |
| integration/worker.py | replay | Checked the recorded witness | Replay only | Require the same DAG, witness and exact certificate |
| integration/worker.py | check_refutations | Checked candidate output differences | Replay only | Lean checks the declared output for the given assignment |
| integration/region_replay.py | strict | Rebuilt evidence | Replay only | Reconstruct the original contract, direction and statement. Check recorded proofs and witnesses without solver calls |
| integration/region_replay.py | prepare_statement | Rebuilt evidence | Replay only | Reconstruct the original contract, direction and statement. Check recorded proofs and witnesses without solver calls |
| integration/proof.py | decode_certificate | Rebuilt evidence | Replay only | Reconstruct the original contract, direction and statement. Check recorded proofs and witnesses without solver calls |
| integration/proof.py | replay_many | Rebuilt evidence | Replay only | Reconstruct the original contract, direction and statement. Check recorded proofs and witnesses without solver calls |

## Entry points and version boundaries

| File | Entry point | Old role | Disposition and source | Obligation and check |
|---|---|---|---|---|
| integration/cli.py | dispatch | Ran eval on input files | Explicit assignment only | Bind the parsed file to user-eval |
| integration/mir.py | read_rewrite | Sent an empty evaluation for type checking | Structural **f** | validate only decodes the rule |
| core/exec/__init__.py | run | Executed each trial | Explicit assignment only | Require the canonical root input |
| core/exec/__init__.py | insert | Updated partial writes | Explicit execution only | Require the active executor scope |
| integration/region_partial.py | follow | Traced execution for the partial-operation check | Witness only | Check the entry against the active binding |
| integration/region_semantics.py | function | Built concrete instruction evaluators | Explicit execution only | Require a scope at application |
| integration/region_semantics.py | traps | Tested immediate undefined behavior | Explicit execution only | Require a scope at application |
| integration/family.py | Operation.run | Ran an operation on concrete operands | Explicit execution only | Require a scope before evaluating operands |
| core/evidence.py | budget | Set a differential input count | Field deleted | Validate Budget/v2 |
| core/check.py | prepare | Loaded the previous budget and refutation | Replay only | Require Budget/v2 and the recorded manifest binding |
| core/store/__init__.py | ProofCache | Indexed by checker dependencies | Replay only on hit | Add a v2 namespace and recheck the certificate |
| integration/dependencies.py | search_digest | Identified discovery sources | Version 3 | Digest the symbolic engines alongside other search sources |
| integration/library_cache.py | identity | Identified compiled library checks | Format 4 | Reuse a successful check of matching content |

Budget/v2, Timing/v2 and AttemptLog/v2 reject the former shapes. SampleBank/v1
is removed. Old reports remain historical data. Strict replay validates the
budget version and checker dependencies. ProofCache uses a v2 directory,
the library cache uses format 4 and the search digest includes version 3.
A cache hit still requires certificate replay.

## Evaluation and replay

Protocol 2 has separate validate, verifyBatch, eval and checkWitness requests.
The registry path does no evaluation on a miss. A closed statement has just
one empty assignment. Boolean proofs use Lean case analysis.

worker.evaluate_for binds canonical input bytes and emits gmir.evaluate.
A scope requires a parsed CLI input (user-eval), a model or the unique empty
assignment (check-model), or a decoded witness (replay-witness). Each eval item carries
its purpose and one row. Encoded lanes share the same original input.
Scope exit clears the binding even on rejection.

proof.decode_certificate reconstructs the statement and the recorded
observation. Adapter.recorded_refutation checks the manifest digest before
binding the recorded entry. Both replay paths check the original claim.
No replay invokes a solver. Independent proof paths remain open if a query
is unsupported, reaches a limit or returns no confirmed witness.

Composition runs first. A successful function proof ends the search.
`TOOL_ERROR` reports a conflict only when both checks ran and returned
incompatible evidence. Realignment can change a path query. It reuses
the full-function query for the same programs and contract.

## Properties without a complete check and restored domain proofs

The locations below refer to cc0fd0c. Paths are relative to tests/ unless
shown otherwise. Duplicate entries for different stages refer to the same
check. A Lean result concerns the indicated semantics. A proof about those
semantics does not establish agreement with a Python interpreter, a host
library or the MIR importer. A regression example cannot establish coverage.

Run `lake env lean tests/CompleteDomains.lean` for the named arithmetic
theorems and `python3.13 -B -m unittest discover -s tests -p test_generic.py`
for the generated kernel proofs. `complete_domain.complete` asks Lean to
prove membership in the actual list of tuples for every combination of
finite indices. A separate last index represents poison when requested.

| Former check | Complete result or remaining gap |
|---|---|
| test_region_convert.py 148, 151, 155, 158 | Complete for f16 and bf16 at integer widths 8 and 32. The Lean results cover all those inputs. The old importer and independent Python conversion comparison is no longer exhaustive. `conversion` and `classified_all` cover every f16 and widened bf16 input, both signednesses and every integer width. They characterize truncation, poison and saturation. `bfloatDecode` preserves the sign, class and magnitude under widening. |
| test_arith_sites.py 120, 123 and test_region_arith.py 79 | Complete for half sqrt and for the two 16-bit formats in the region test. The separate bfloat host test covered the positive half and four other patterns. Lost the exhaustive Python and host result comparison. `squareRoot` gives the invalid cases, signed zeros, infinities and the rounding argument for every 16-bit pattern. `rootProxy_order` proves comparison and equality at every rounding threshold by squaring. |
| test_arith_sites.py 142, 148 and test_float_inventory.py 308 | Complete for bfloat classification under widening and for all 16 predicates per selected pair. The pairs themselves were partial. Lost the exhaustive Python widening comparison and predicate sweep. `classBit_half` and `bfloatDecode` cover all input classes. |
| test_float_sites.py 81, 323 | Complete for the host value of every finite half and bfloat. Partial for canonicalization (three NaNs, selectors 0 through 15, two environments). Neither Python comparison is exhaustive now. |
| float_model.py 370, test_arith_sites.py 335 and test_float_inventory.py 266 | Partial for formats, masks, operands and mantissas. |
| test_divisions.py 52 | Complete at widths 1 through 5 including poison. Lost the three-way Python, executor and Lean comparison. `GenericIntegers.test_division` checks signed and unsigned quotient and remainder against integer arithmetic for every defined pair at widths 1 through 5 by kernel reduction. RegionDivisions.lean handles trapping and exactness rules. |
| test_bcore_semantics.py 141, 153, 166, 174, 194, 201 and test_fixed_point.py 102, 548 | Complete for floor and ceiling through width 5, condition and poison tables through width 4, and the five-bit fixed-point cases. Lost the independent Python tables including the four-bit wrong variants. `fixed`, `fixedZero` and `fixedRuns` cover every width, scale, operation and edge policy. They characterize the rounding choices by error below one unit, saturation, zero divisors and execution. `FixOp.value_left`, `value_right`, `value_choice` and `runs_one` handle poison. |
| test_fixed_point.py 454, 460 | Complete for the enumerated four- and five-bit forms, at every legal scale. Lost the iff comparison of the inferred bounds with every defined quotient of plain, masked, extended and constant operands. |
| test_bcore_semantics.py 222 and test_fields.py 140, 154 | Complete for register fields at value widths 1 through 4 and index widths 1 through 3 including poison, and the small forms through width 4. The wider cases and fixed data for invalid fields were partial. Lost the Python comparison, including every small insert and extract form. `registerField` proves the range condition and every selected or extended bit for arbitrary widths. `dynamicField_source`, `dynamicField_offset` and `dynamicField_size` cover poison. `fields` checks each byte and legal three-bit slice. |
| test_bits.py 86, 97 | Complete on the small shapes with every operand at most six bits and on unary byte shapes. Wider multi-input tables were partial. Lost the interpreter comparison for the remaining shapes including permutations, averages and saturating operations. `counts` and `truncations` cover all bytes for the six counts and three saturating truncations to four bits. |
| test_multi_result.py 230, 312 | Complete on defined inputs through width 4 and on the rendered projections including poison through width 3. Wider inputs were partial. Lost the exhaustive rendered-expression and executor comparisons. `overflowPairs`, `divisionPairs` and `GenericIntegers.test_carry` cover both projections on defined inputs through width 4, including both carries. `Overflow.poison` covers both operands at every width. |
| test_flags.py 303 and test_shifts.py 64 | Complete with poison for legal flag forms with output widths 1 through 3 and inputs through width 4. Mixed shifts covered value widths 1 through 4 and amount widths 1 through 3. Lost exhaustive agreement with the Python evaluator and renderer. `GMIR/Flags.lean` proves the integer conditions of all listed flags at arbitrary legal widths. `tests/RegionShifts.lean` proves all three shift values, both no-wrap conditions, both exactness conditions, poison propagation and out-of-range amounts for independent widths. `overflowPairs` checks the two arithmetic flags through width 4. |
| test_region_choice.py 207, 417 | Complete on the low-width entries. The extension to 32 bits was partial. `entries` uses the kernel-certified full product including poison. The structural truncation check does not prove importer equivalence at 32 bits. |
| test_choices.py 26–29 | Complete for all bytes and shared high bytes. ChoiceProbe.lean instantiates `sharedXor`, `sharedSwap` and `badFill` for all bytes and quantifies over the shared fill. |
| test_integer_flows.py 302, 307 and test_scalar_domains.py 175, 266, 267, 389 | Complete for all 256 source choices per specified flow and all tuples in the scalar complete profile (including four-bit binary, unary byte and 16-bit byte swap). Wider boundary profiles were partial. Lost the independent Python comparison of those outputs and shared choices. |
| test_scalar_pairs.py 330, 331 | Complete for all 256 high parts for each supplied low part. Lost the explicit Python sets. The reference now represents the same sets by free-bit masks. |
| test_history.py 72 | Partial for 64-bit data. The old transport checked the ordered sequence 0 through 255. The batch input interface was removed. |
| test_historical_loads.py 54, 57 and test_memory.py 157 | Complete for the historical byte and for a single free byte per given memory. Two picks and the heaps were partial. Lost exact Python set equality for every one-byte completion. |
| test_loads.py 146, 169 | Complete for the high-bit choices of each given load state. Partial for the states. Lost the independent set of results over all those choices. |
| byte_model.py 227, test_free.py 83, 223, test_memory.py 196, test_stores.py 196 and test_objects.py 52 | Partial for addresses, contents, frames and permissions. |
| test_fact_directions.py 82 and test_facts.py 52 | Complete for four-bit tuples including poison in both directions. The byte sweep used selected second operands. Lost the exhaustive comparison of the decoded refinement with the Python premise, trap and value rules. |
| test_fact_implication.py 43 | Complete for disjoint mask pairs at widths (2,2), (2,1), (1,2) on the listed predicates. `status_property` now checks vacuity, nonvacuous implication or its failure over these domains in Lean. The Python evaluator still checks refuting models but no longer enumerates every mask. |
| test_range_facts.py 289 and test_ranges.py 50, 62, 79, 169 | Complete for the 16 register offsets per fixed fixture and the three-bit operand pairs on each listed interval, branch predicate and fixed-point scale. The 160 generated cases were partial. Lost exhaustive comparison of inferred bounds and the decision to admit a box. |
| test_region_alignment.py 156 and region-core/tests/test_fuzz.py 21 | Partial for graphs and alignments. |
| region-core/tests/test_relfind.py 322 | Partial. The old test constrained one returned witness. |

### Phase 2.9 D

| Function | Source and check |
| --- | --- |
| `region_memory_search.address_dependencies` | (f) Reachability through register definitions, including every incoming PHI edge. Chooses variable order only. |
| `symbolic_memory.Entry.cell`, `Entry.byte`, `region_memory_search.World.initial`, `World.allocate`, `symbolic_memory.query` | (c) Constrain permission intervals by the LLVM one-past rule and load alignment. The memory checker validates the model. |
| `region_float.square_bound`, `FPProgram.refutation`, `symbolic_float.propose` | (a, f) A common SSA choice feeds the square and the sum in the same modes. The bound in `FPSquare.moded` excludes a range of negative finite f32 values. `FPSquare.refuted` checks the selected observation on the actual programs for every environment and source choice. |
| `Case.proposals`, `symbolic.refute`, `symbolic_program.query`, `symbolic_program.propose` | (a, b, c) After rejection of the bound, solve the original FP observation constraint. Both standalone and function queries check each proposal against the original pair. |
| `region_memory.frame_extents`, `region_cycle.Transfer.paths`, `region_memory_search.World.access`, `symbolic_memory.Memory.access`, `symbolic_float_memory.joint` | (b, c, f) Derive source permissions from the alignment, frame size and offset. Solve the joint path, register and byte constraints with a separate target extent. Frame offsets use the pointer difference from the frame base. |
| `region_memory.extent_lines`, `FPMemoryProgram.returnsWithin` | (a, b) With a partial tail removed, check every source choice by `allDoneB` or symbolic execution of the original source. `returnsWithin_sound` takes the quantifier over choices through the symbolic check. |
| `region_memory.shared_frame_padding`, `region_memory_search.refutation` | (a, b, c, f) Equal stated accesses admit a second returning-path obligation. Require a disjoint aligned layout and kernel checks of access equality, complete blocks and the same witness on both original and padded frames. No target trap may use this rule. |
| `float_env.unresolved`, `region_memory.premises`, `uses_flat_address` | (f) Read the effect and flags of each site, parameter attributes, and the transitive definitions of access addresses. These checks diagnose or refuse a claim. |
| `region_memory.read_blocks`, `readable_blocks`, `render_refutation` | (f) Derive obligations from source loads and reject incompatible witnesses, including casts without an aperture premise. |
| `proof.observation_dag` | (b) Project observation constraints with the original trap guards. |
| `symbolic_float_memory.SiteMemory.read` | (c) A conditional write can preserve a free byte on a miss. Constrain the model to that miss. A missing model proves nothing. The complete witness is checked by the memory refutation theorem. |
| `FloatUnary.audit` | (g) The Lean theorems `complete` and `unique` cover the exact finite operand domain. Counts are test output only. |

## Phase 2.10 B

| Function | Formal source |
| --- | --- |
| `region_pointer.fixed`, `symbolic_program.propose`, `region_program.render_refutation` | (a, b, c, f) Find hardware aperture reads from the graphs. Solve for separation at a partial entry. `Program.refutesAbove_sound` proves it for every completion. `entryRegs_append_above` and the entry check require a legal completion without choosing an aperture in the witness. |
| `integration/region_replay.entry_origins` | (f) Use the projected locations, entry block live-ins after lane mask normalization, liveness property, AMDGPU reservations and target storage units. Untracked dumps without a list use entry reads. Both generation and replay call `project`. For each used input, `region_core.contract.interface` rejects missing or conflicting origins and derives the defined slots. `region_program.check_entry` compares them with the Lean echo. |
| `region_core.contract.origin`, `interface`, `region_program.admissible`, `lean_entry` | Structural facts from both projected snapshots, location kinds, register types, uses and the resolved conclusion. Lean checks the required slots of a submitted entry. |
| `symbolic_program.initial`, `propose`, `symbolic_memory.query`, `symbolic_float_memory.joint` | Shared input variables and exact definedness constraints in symbolic execution. A solver model still requires kernel confirmation. |
| `symbolic_float.solve`, `propose`, `region_float_search.refute_constants` | The FP separation constraint uses the same required register keys. The square bound uses a theorem for closed programs. |
| `region_cycle.refute_choices`, `refute_integer`, `refute`, `regions.Case` and `region_memory_search.World.__init__`, `refutation` | Symbolic transfer constrains physical inputs before executing the two programs, including the vector-access fallback. |
| `regions.Batch.prove_requests` | (f) Partition by entry policy, semantic domain, checker and exact statement. `verify.verify_batch` sends certificates through `proof.checked_results`. |

## Phase 2.10 F

| Function | Formal source |
| --- | --- |
| `gisel.has_selected`, `profiles.representation`, `profiles.resolve` | (f) Read the mandatory stage flags on both sides. The requested direction must match. |
| `families._selected.physical`, `suffix`, `decode`, `project`, `prepare`, `registers` | (f) Derive the physical mapping and frame from unique definitions, COPYs, live-ins, return operands, target and entire instruction forms. |
| `families._selected.decide`, `check`, `witness`, `prepare_evidence` | (a, f) Compare resolved operands, flags and suffixes. GMIR lowering uses `Selected.lower`, `lowerSwap`, `lowerFlags`, `lowerFlagsSwap` or `retainFlags`. The latter requires identical flag sets and resolved operand mappings. Selected SSA renaming uses `renameResult` or `renameSwap`. A separating model must instantiate `wrongLowering` or `wrong` for these exact operations. Flagged sources have no refutation rule. Replay reconstructs the claim and runs only the checker. |
| `symbolic_selected.query`, its local `execute` | (b, c) Solve for the observed work-item, EXEC bit, SCC and shared register words on the two symbolic executions. No operation reads another work-item. Extend the model to a concrete wave, then check the separation and admissibility in Lean. No verdict follows from UNSAT or a rejected model. |

## Phase 2.10 E

| Function | Source | Constraint or check |
| --- | --- | --- |
| `region_compose.Composer.document`, `region_memory_search.search`, `_packing.document`, `region_edges.obligations`, `check` | f | Enumerate aligned jump outcomes, predecessor PHI bundles and natural loop roles using the projected CFG. Reconstruct all rows on replay. |
| `region_edges.jump` | a, f | Instantiate the Lean terminator rules on those outcomes and the actual final relation of the step chain. Kernel reduction checks every edge and guard. |
| `core/graph/loopdoc.discharge` | f | Index the checked edge records by header and role for the evidence digest. |
| `regions.local_premises`, `Batch.prove_requests`, `core/store.ProofCache.get`, `region_chunks.build` | f | Match the exact rewrite, premise record and cache key, or module text and imports. `proof.checked_results` replays each stored region certificate. |

The new tests use named MIR regressions and Lean proofs for parallel PHIs, overflow and partial EXEC.
## Phase 2.10 F

| Function | Formal source |
| --- | --- |
| `gisel.has_selected`, `profiles.representation`, `profiles.resolve` | (f) Read the mandatory stage flags on both sides. The requested direction must match. |
| `families._selected.physical`, `suffix`, `decode`, `project`, `prepare`, `registers` | (f) Derive the physical mapping and frame from unique definitions, COPYs, live-ins, return operands, target and entire instruction forms. |
| `families._selected.decide`, `check`, `witness`, `prepare_evidence` | (a, f) Apply `Selected.lower` or `preserve` to identical resolved operations. A separating model must instantiate `wrongLowering` or `wrong` for these exact operations. Replay reconstructs the claim and runs only the checker. |
| `symbolic_selected.query`, its local `execute` | (b, c) Solve for the observed work-item, EXEC bit, SCC and shared register words on the two symbolic executions. No operation reads another work-item. Extend the model to a concrete wave, then check the separation and admissibility in Lean. No verdict follows from UNSAT or a rejected model. |

## Phase 2.11 B

| Function | Source | Constraint or check |
| --- | --- | --- |
| `families.collect`, `extension`, `target_family`, `target_operation` | f | Match original opcodes by exact membership in the closed family declarations. Reject duplicate owners and namespaces. A prefix alone supplies no meaning. |
| `region_graph.resolve_extensions`, `Builder.operation` | f | Read the original instruction names, operand types and properties. Validate the machine and stage before projection. Generation and replay retain a blocking effect until there is a checked binding. |

## Phase 2.11 C

| Function | Source | Constraint or check |
| --- | --- | --- |
| `families.available_extensions`, `families.dependency` | f | Enumerate the reviewed declarations and their versioned model identities. |
| `region_graph.opcodes`, `derived` | f | Retain the original owner and opcode through both hook passes. Refuse a lost target instruction. |
| `profiles.base`, `resolve`, `statements`, `combine`, `dependencies`, `local_extensions` | f | Resolve validated representations and take canonical unions of declared operations from the original endpoints, covered nodes, read-only nodes and context. Check the same bindings on replay. |

## Phase 2.11 D

| Function | Source | Constraint or check |
| --- | --- | --- |
| `families.amdgpu_gmir.project`, `regions.Case.outcome` | f | Keep missing model reasons on the original instructions. Report the gap on a changed graph after the existing content and target checks. |
| `region_replay.project`, `families._expansion.checked` | f, a | Match the original instruction and model in the closed registry, check the capture and apply the declared theorem once per occurrence. |
| `families._expansion.instructions`, `obligation` | f, a | Follow the ordered read and temporary indices. The kernel checks the actual generic code against the target value on the original reads. |

The independent checks are general signed integer, poison and repeated-choice theorems and named MIR regressions.

## gfx1250 opcode batch C

| Function | Source | Constraint or check |
| --- | --- | --- |
| `families._amdgpu_integer.scan`, `families._expansion.instructions`, `obligation` | f, a | Instantiate the declared count, equality and select on the original read. Check the typed list, literals, private locations and opcode by `scan_steps`. |
| `families._amdgpu_integer.scan_candidate`, `scan_theorem` | f, a | Recognize count, equality and select nodes. Rewrite under the kernel with the scan, cap and directional poison theorems. |
| `region_plan.Logic.operation`, `families.counts.scan_bits.transfer` | b | Compute the first set bit with symbolic multiplexers in scan order. An all-zero word returns its width. The choice plan still needs a Lean certificate. |

Counterexamples use the existing exact symbolic separation constraint and
kernel confirmation. Universal scan and mirror theorems and named MIR
regressions replace sampling.

## gfx1250 opcode batch E

| Function | Source | Constraint or check |
| --- | --- | --- |
| `families._amdgpu_integer.median` | f, a | Instantiate the strict min/max network for the opcode's order. The existing expansion checker applies `median_steps` to the actual register slots. |
| `families._amdgpu_integer.median_candidate` | f | Inspect the scalar DAG for the min and max operations in one order. |
| `families._amdgpu_integer.median_theorem` | a | Fold the exact network, apply permutation equalities and require a kernel proof of the matching order on the MIR literals for either clamp. |

The existing symbolic solver and Lean checker handle refutations on the
expanded graph. All-input arithmetic proofs and named regressions replace
sampling. The test checks the reported witness without searching for one.

## gfx1250 opcode batch Ubyte

| Function | Source | Constraint or check |
| --- | --- | --- |
| `families._expansion.instructions`, `obligation` | f, a | Instantiate each declared shift and mask as result-width literals. Check the complete generic instruction list and unsigned binary32 conversion against `ubyte_steps`. |
| `families._amdgpu_ubyte.candidate`, `theorem` | f, a | Identify shift, mask and conversion nodes. Simplify the actual rule using checked shift, mask and guarded choice equalities. |
| `region_plan.Logic.from_integer`, `symbolic_ops.operation` | b, c | Existing exact symbolic integer conversion and separation constraint on the same expanded graph. The checker and Lean confirm witnesses. |
| `UByteBridge.encodings`, `lane`, `kernel`, `bindings` | g, a | Complete kernel decision over Fin 256, a general lane theorem and definitional checks of the ISA bindings. |

Universal bit and poison proofs, the finite encoding proof and named MIR
regressions replace sampling. No host floating point is involved.

## Pre-ISel verification F

| Function | Source | Constraint or check |
| --- | --- | --- |
| `families.logic.inverted_guard` | f, a | Match the target i1 constant, XOR operands and branch register. `EdgeContract.invert` checks the input relation and frame for both writes. |
| `region_edges.exchanged`, `obligations`, `region_memory_search.Planner.edges` | f | Match distinct successors by block identity and carry their complete PHI lists. Keep the condition of the source edge. |
| `region_memory_search.Planner.block` (proposals and closure) | a, f | At the end of both blocks, require the checked complement for an exchange. `memoryTerm_sound` discharges both outcomes using the source facts and the successor relations. |

The existing exact symbolic execution and Lean witness check cover negative
cases. Universal register transfer, exhaustive i1 reasoning in Lean and
named whole-function regressions replace sampling.
