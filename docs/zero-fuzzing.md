# Formal discovery in the production verifier

The verifier does not search with concrete inputs. A proposal carries no verdict.
A function claim requires a theorem about both original programs under the
recorded contract. A local counterexample alone cannot refute the function.

The letters in the tables name the source of an answer. **a** is a theorem or a
verified rewrite, **b** symbolic execution, **c** a decision procedure or a
solver, **d** sound abstract interpretation, **e** induction, **f** program
structure and **g** a complete split that Lean checks.

## C++ driver

A trial of input values must not find a counterexample, also if the kernel
accepts the witness.

`GMIR/Separate` has one query for all these claims. It executes both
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

| Function in `mir-infra/gmir` | Source | Constraint or check |
| --- | --- | --- |
| `leanSource` in `Proof.cpp` | b, c | `Separate.solveRewrite` states the guard and a mismatch of one output. For a target conversion or a source number choice it also has the operand premises of the theorem. `Assignment.refute` checks the original rule. |
| `programRefutation` in `ControlProof.cpp` | b, c | `Separate.solveProgram` joins the paths of each step and returns the entry with the lead and the period of a cycle. `Program.not_refines_of_refutes` and `Program.not_total_of_endings` check it. |
| `emitFixedProof` in `Effects.cpp` | b, c | `Separate.solveChoice` keeps each source choice free. `ChoiceProgram.not_refines_of_refutes` or `ChoiceProgram.not_refinesOn_of_returns` checks all source choices. |
| `emitReadProof`, `emitStoreWitness` in `Effects.cpp` | b, c | `Separate.solveMemory` solves for the registers, permissions, bytes and target choices. `MemoryProgram.not_refines_of_refutes` checks them. A volatile reply comes from the query for a program or for a program with choices. |
| `emitCanonicalization`, `emitFPControl` in `Canonicalize.cpp` | b, c | `Separate.solveFloating` encodes each `FPInst` with its rounding, denormal and NaN results. It gives up a constant where `FPProgram.refutes` does. That checker decides the claim for each environment. |
| `waveSource` in `Selected.cpp` | b, c | `Separate.selected` compares the cells of the two blocks. `wrong` and `wrongLowering` check the cell. |
| `laneQuery` in `Proof.cpp` | b, c | `Separate.lanes` encodes the comparison, the select and the maximum of each lane over one unknown input and the choice of the new side. `FPSelect.mismatch` checks the lane for each source choice. |
| `emitConditions` in `Conditions.cpp` | b, c | State the inequality of both complete blocks over the entry registers for the Lean bit vector solver. Take the least model. The kernel checks the model against `Program` with the original ordering, flags and condition codes. |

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
| `rotateTerm` in `ClosedRewrite.cpp` | a, f | The loops write one theorem for each registered width and direction. The mask literal is a part of the program template. They have no operand value. |
| `emitLanes` in `Lanes.cpp` | b, f | The query gives an assignment for the rule of one lane. `onLane` puts it on the inputs of a lane of the complete rule that uses this rule. The kernel checks it against the complete rule. `onLane` gives each input that the lane does not read the value 0. This is not a trial value: `Output.onLane_local` in `GMIR/LaneLift.lean` proves that the two results of the lane do not depend on these inputs, so no other value can change the difference that the query found. |
| `packedMaskTerm` in `ClosedRewrite.cpp` | a, f | The loops build one program template for each conversion format, destination selector and mask form. The two values are immediate operands of the template. The function names a theorem only if the complete DAG is equal to the template. No program is executed. |
| `emitSignBits` in `Proof.cpp` | a | Write one equation between the sign mask and `BitVec.intMin` for each lane width. Lean proves each equation. |
| `volatileHalfwords` in `Policies.cpp` | f | The list has the alignments of the three loads at the byte offsets 0, 2 and 4. The function compares the LLVM text with them. |
| `firstFPRWidth` in `RegisterBytes.cpp` | f | The lists have the byte sizes of the AArch64 register classes and of the instruction names. The function compares names. |
| `supportsReferenceLayout` in `RunOptions.cpp` | f | The list has the integer types whose alignment the data layout must limit. |
| `harmlessIntrinsic` in `IRFacts.cpp` | f | One case of a `switch` has the LLVM name of an intrinsic for profile data. The audit reads this name as a trial. No program is executed. |
| `Projection.h`, set of freezes | f | One bit of a set for each freeze that an output uses. |
| `inferIndexTarget` in `mir-infra/llvm/Tracking.h` | f | One bit of a set for each LLVM target that knows the register or the opcode name. |
| `leanSource`, `emitCanonicalization`, `emitAssignment`, `emitConditions`, `bindConditions`, `totalClaim` | f | These definitions put the answer of a query or the recorded certificate into the claim. The kernel checks them. |
| `emitFixedProof`, `emitReadProof` | f | `input` converts the answer of the query to registers. The address of a volatile request is the declared alignment, which is legal for the request, and the reply comes from the query. |
| `emitConversion` in `ConversionProof.cpp`, `emitDivision` in `DivisionProof.cpp` | f | `inputs` lists the width and the number of each entry register for the entry contract. It has no value. |
| `makePlan` in `Licence.cpp` | f | A fast-math flag permits a finite number of other forms of the new function. The loop compares the instructions of each form with the old function. It has no operand value. |
| `outputList` in `Licence.cpp` | f | The same for each part of a function with blocks, loads and stores. |
| `emitFloatFlow` in `Licence.cpp` | b, c | `solveFloatingMemory` gives the entry values, the choices of the new side and the addresses of the bytes to compare. `FPMemoryProgram.refutedOn_of_refutes` checks the witness for all choices of the old side. The report prints the bytes at these addresses. |
| `emitOrderedStores`, `emitJoinedLanes` and `emitReadProof` in `Effects.cpp` | f | `entries` lists the width and the number of each entry register for `dividedOK`. It has no value. |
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
results of Lean functions on fixed rows.

## Lean worker

`gmir worker` answers requests about rewrite rules. `GMIR/Worker.lean` has the
requests, and no request tries input values.

| Request | Source | Constraint or check |
| --- | --- | --- |
| `verifyBatch` | a | Find the exact canonical statement in `checkedRules`, the list of the registered theorems. A statement that is not in the list gives `unknown`, without an evaluation. |
| `implies`, `feasible` | c | Decide the inclusion of two sets of known bits from their masks. The answer is no verdict about a rewrite. |
| `wordSym`, `wordSymKind` | f | Select a proof form for a rule. The kernel reduces the check again in the certificate. |
| `proofChoice` | f | Try `wordSymKind` first, then look up the complete canonical statement in `checkedRules`. Return the proof form, the rule index or null. |
| `validate` | f | Decode the rule and evaluate nothing. |
| `eval` | b | Evaluate one row that the request supplies. The request must state its purpose: `user-eval`, `check-model` or `replay-witness`. |
| `checkWitness`, `replay` | b | Check one recorded witness, or compare a certificate with the rule. |
