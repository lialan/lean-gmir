# What lean-gmir supports

This page is for developers who work on LLVM GlobalISel. It states what each
answer of `gmir` means, what the answer depends on, and which inputs the tool
can read. If another page disagrees with this one, this page applies.

- See [Opcodes](#opcodes) for the support matrix and its limits.
- For the syntax of each command and input, see the [reference](reference.md).

## What the tool checks

`gmir` compares two pieces of generic machine IR: the **old** code and the
**new** code. It tries to prove a statement about both, or to find an input
that shows the statement is false. Lean 4 checks the proof or the counterexample.

### Refinement

**Refinement** is the default statement: the new code refines the old code.
It holds when each behavior of the new code is a behavior that the old code
permits.

- For each result that the old code defines, the new code gives the same bits.
- If an old result is poison, the new result can be any value or poison.
- If an old result is defined, the new result must not be poison.
- If the old code has immediate undefined behavior, the new code can do
  anything. Division by zero and a branch on poison are examples.
- If the old code has no undefined behavior, the new code must have none.
- If one function runs forever for an input, the other must also run forever.
- For functions, both sides must return in the same way and give their results
  in the same places. If the memory is in the statement, the final observed
  bytes must refine in the same way.

Refinement has a direction. The removal of a `nuw` flag is a refinement. The
addition of a `nuw` flag is not.

### Equivalence

**Equivalence** is refinement in both directions, under the same assumptions.
The report gives one verdict for each direction. The verdict for the pair is

- `REFUTED` if at least one direction is refuted
- `PROVED` if both directions are proved
- `UNKNOWN` in all other cases, or `UNSUPPORTED` for a rewrite file with a pattern
  that has only a forward proof

The commands do not all use the same default:

| Command | Default | Option |
| --- | --- | --- |
| `gmir prove`, `gmir verify FILE` | new refines old | `--equiv` checks both directions |
| `gmir verify --mir-checks`, `gmir verify --pr` | new refines old | `--equiv` checks both directions |
| `gmir verify --pr` with `--base-llc` and `--head-llc` | both directions | none |
| `gmir pass`, `gmir offline` | new refines old | none |
| `gmir diff` | both directions | `--forward` checks only "new refines old" |
| `gmir review`, `gmir validate` | both directions | none |

If the new file has selected target instructions, `gmir diff` checks only "new
refines old".

### Poison

Poison is a value that an instruction can produce. It is not undefined
behavior by itself. Most operations give poison if one operand is poison.
An arithmetic flag that does not hold gives poison. A shift by an amount that
is not less than the width gives poison.

Each lane of a fixed vector has its own poison state. If you pack two lanes
into one scalar, a poison lane makes the full scalar poison.

An input can be poison or not. This depends on the input form:

| Input | Can it be poison? |
| --- | --- |
| A physical live-in register of a generic MIR function, for example `$vgpr0` or `$x0` | No. Each lane has one arbitrary defined value, and both sides read the same value. |
| `inputs` of a rewrite file | Yes, if no fact says `defined` |
| `inputs` of a [virtual interface](reference.md#functions-with-a-virtual-interface) | Yes, if no fact says `defined` |
| A function argument in `gmir validate` | Yes, if the LLVM IR does not exclude it |

The rule for physical registers is the entry contract of a function. LLVM can
keep a poison value in a register, but the hardware register always has bits. The
contract applies only to the entry. An instruction in the function can still
produce poison, for example an `nuw` addition that overflows.

The field `entryPolicy` with the value `gmir-entry-v2` in the row of a function,
or in its `reverse` row, says that the result uses this contract. For a proof,
the statement in Lean has the contract as a premise. For a counterexample, Lean
checked that each live-in is defined and, if the row has the field `inputPremises`, that no
pointer in the live-ins is [null](#loads-and-the-objects-of-the-llvm-ir). A proof without the field also holds for
poison live-ins, with two exceptions:

- Some models have no poison, for example the models of selected instructions and
  of the bytes of an AArch64 register or store. Each input of such a model is defined.
- With `--total`, the field `admissible` has the list of the defined inputs. It has each
  input register with its full width. If an AArch64 function declares only `$w0` and
  reads `$x0`, the list has all 64 bits of `$x0`, and the proof assumes that they are
  defined.

If only a poison live-in can show a difference, the status of the function is never
`REFUTED`. It is `PROVED` or `UNKNOWN`. It is usually `UNKNOWN` if the function has a
`G_FREEZE`, a `G_IMPLICIT_DEF`, a `G_ANYEXT`, a memory access, a lane read or more
than one block, because most of those proofs cannot use the contract.

The contract does not cover these values:

- **The inputs of a region or of a value slice.** Other instructions can
  produce them. Thus a `REGION_REFUTED` result can depend on a poison input, or on an
  input that the LLVM IR excludes, for example a null pointer.
- **Bits of an AArch64 register that the list of live-ins does not declare.** If the
  list has `$w0` and the function reads `$x0`, no proof assumes that `$x0` is
  defined, except with `--total`. A counterexample still gives all 64 bits a defined value. A function
  without a list of live-ins declares each register that it reads.

For a rewrite file or a virtual interface, a `REFUTED` result can depend on a
poison input. Before you report such a result as a defect in LLVM, look at the
counterexample and make sure that the poison input can occur at that point in
the pipeline.

### `G_IMPLICIT_DEF`, `G_FREEZE` and `G_ANYEXT`

These operations permit more than one result. The new code must be correct for
each result that it can choose. For each of them, the old code must have a
choice that permits it.

| Operation | Result in the model |
| --- | --- |
| `G_IMPLICIT_DEF` | A register without a value. Each use reads one arbitrary defined value, and two uses can read different values. The value is not poison. |
| `G_FREEZE` | The operand, if it is defined. If the operand is poison, one arbitrary defined value that all uses share. |
| `G_ANYEXT` | The operand in the low bits and arbitrary high bits. Two uses can read [different high bits](#a-value-that-depends-on-an-undefined-value). Poison if the operand is poison. |

An `undef` "variable" of LLVM can change its value over its live range (LangRef, "Undefined Values"). These
rules follow:

- A use is one operand of one instruction. So `G_XOR %u, %u` can have each value, if `%u` is a `G_IMPLICIT_DEF`. In a loop, each
  execution of the use reads another value.
- `COPY` and `G_PHI` are not uses. Their result also has no value, and each use of the result reads its own value. If only
  some edges of a `G_PHI` bring a register without a value, this is true only for an execution through such an edge. A `G_PHI`
  of this type with a floating-point flag and more than one use is `UNSUPPORTED`.
- All uses of a `G_FREEZE` read one value.

#### A value that depends on an undefined value

LLVM uses two readings for the result of an instruction that has an undefined operand:

1. The result is one value for all its uses. The GlobalISel combine `same_val_zero` uses this reading: it replaces
   `G_XOR %a, %a` by 0 for each `%a`.
2. The result is also undefined, and each use can read another value. LangRef: "%A = add %X, undef ... Safe: %A = undef", and a
   load after `store undef` gives `undef`. The combine `propagate_undef_any_op` uses this reading.

The tool gives a verdict only if it is right in both readings:

| Verdict | Old side | New side |
| --- | --- | --- |
| `PROVED` | One value for all uses of a result | An arbitrary value for each use of a result |
| `REFUTED` | An arbitrary value for each use of a result | One value for all uses of a result |

If neither claim has a proof, the answer is `UNKNOWN`, and the reason names the register. The readings differ only for a result that depends on a
`G_IMPLICIT_DEF` or on the high bits of a `G_ANYEXT`, without a `G_FREEZE` between them, and only if one of these conditions is true:

- The result has more than one use, or its use can execute more than one time.
- The result comes from a load after a store of such a value. The tool does not compare the addresses.
- Another result of the same instruction also has a use. The results of `G_UNMERGE_VALUES` do not have this condition.
- The instruction copies one part of an undefined operand to more than one place, for example a `G_SHUFFLE_VECTOR` that repeats a lane
  without a value. The tool has a list of the opcodes that do not copy a part. Each other opcode counts as an instruction that copies.
  A lane read (`G_AMDGPU_READANYLANE`, `llvm.amdgcn.readfirstlane`, `llvm.amdgcn.readlane`) does not copy, because a claim is about one
  active lane. The lane number of `llvm.amdgcn.readlane` must have a value. A RISC-V slide does not copy if its offset, mask and length have
  values, and if the scalar of a slide by one element is not smaller than an element.
- LLVM replaces the operation by an undefined value, but the operation cannot give each value: `G_FPTOSI`, `G_FPTOUI`, a pointer cast to
  a larger type, and a shift or a `G_EXTRACT_VECTOR_ELT` whose undefined amount or index is always in range.
- The result is the condition of a branch or the address of an access. This is undefined behavior. So there is no proof if the new side
  has it, and no counterexample if the old side has it.

The tool uses this rule for each bit of a register:

- All bits of a `G_IMPLICIT_DEF` are undefined. Of a `G_ANYEXT`, and of a `G_LOAD` from a type that is smaller than its result, only the
  high bits are undefined.
- The tool finds the bits of each result that depend on an undefined bit. For example, `G_AND` with a constant removes bits, and `G_ADD`
  depends on each lower bit. The sum of a `G_AMDGPU_MAD_U64_U32` has the same rule, and its carry depends on all bits. A constant is a `G_CONSTANT`, also through `COPY`, `G_BUILD_VECTOR`, `G_ZEXT`, `G_SEXT` or `G_TRUNC` without
  flags. If the tool has no rule for an opcode, or the instruction has a flag such as `nuw`, all bits of the result depend.
- A use counts only if it reads a bit that depends. A `G_TRUNC` to the low bits of a `G_ANYEXT` does not count, because LLVM must keep these
  bits.
- The arbitrary value of a use has the other bits of the result. It is poison if the result is poison.

If the two functions are equal, each reading gives them the same results, so the answer can be `PROVED`. The Lean proof is then about
the first reading, and `undefinedUses.equalFunctions` is `true` in the report. The function `equalFunctions` in `mir-infra/gmir/Binding.cpp`
compares the two functions after it gives the registers new numbers. It is trusted code, and Lean does not check its answer.

These forms are `UNSUPPORTED` if a value that depends on an undefined value has more than one use, or if an instruction copies a part of it:

- The undefined value comes from an `IMPLICIT_DEF` or from an operand with the flag `undef`. For selected AArch64 register transfers, the tool
  counts the uses of each undefined byte, and not the uses of the register.
- A physical register holds the value, or the function is not in SSA form.
- The value is in a rewrite file, except in a rewrite with `G_FREEZE` and in the RISC-V slide lowering.
- An atomic access, a volatile load or a call can read a stored value of this type.

Two more forms with one choice for two lanes are `UNSUPPORTED`, also if the pair is correct. For one `G_FREEZE` in a `G_BUILD_VECTOR` with
equal operands, changed to a `G_SPLAT_VECTOR`, the reason is `unsupported vector profile`. For a `G_BUILD_VECTOR` or a `G_SHUFFLE_VECTOR` that
reads one `IMPLICIT_DEF` two times, the reason is `requires single-block effect-free SSA` or `requires integer LLT and modeled bank`.

For selected AArch64 register transfers, there is no counterexample that needs one undefined byte of the old side in two places. A rewrite file with
a `G_ANYEXT` matches only lowerings that use its result one time, or that replace its high bits.

## Verdicts and exit codes

### Verdicts

`gmir` prints JSON on standard output. Read `status`, or `summary.verdict` for
a report with more than one comparison. Diagnostics go to standard error.

| Verdict | Meaning | What you can rely on |
| --- | --- | --- |
| `PROVED` | Lean accepted a proof of the statement. | The statement holds for all inputs that satisfy the assumptions. See [the trusted base](#what-a-proved-result-depends-on) and [the assumptions](#assumptions-behind-a-proved-result). |
| `LICENSED` | Lean accepted a proof that uses a rewrite which a fast-math flag of the old side permits. The field `licence` names each flag. | The new side gives a result that the old side permits under these flags. Without the flags the change can be wrong. See [fast-math flags](#fast-math-flags). |
| `REFUTED` | Lean accepted a counterexample. | The statement is false in the model for the inputs in `witness`. The statement can be true if the real compiler has more facts than you gave. |
| `TIMEOUT` | A time limit ended before the tool had a proof or a counterexample. `reason` names the limit and the option that increases it. See [time limits](#time-limits). | Nothing. A larger limit can change the answer. |
| `UNKNOWN` | The tool read the input but found no proof and no counterexample, and no time limit was the cause. A limit that is a count, for example of solver conflicts or of paths, also gives this result. | Nothing. The change can be correct or wrong. |
| `UNSUPPORTED` | The tool has no complete model for the input, the target or the shape of the program. | Nothing. `reason` names the first limit that the tool found. |
| `PARTIAL` | Only in a summary: at least one comparison is `PROVED` or `LICENSED`, none is `REFUTED`, and at least one has a different result. An unchanged function in `verify --pr` or `review` also counts as a different result. | Only the comparisons that are `PROVED` or `LICENSED` themselves. |
| `EMPTY` | Only in a summary: there was nothing to prove. All functions are unchanged, or you used `--diff-only`. | No change in generic MIR was checked. |
| `EXPECTATION_REFUTED` | Only in a summary of `verify --pr`: each refuted comparison is between a test input and its expected output. | The expected output in the test does not refine the test input. This says nothing about the output of a compiler. |
| `INVALID_INPUT` | The input is not well formed, or LLVM did not accept it. See [Invalid and unsupported inputs](#invalid-and-unsupported-inputs). For a rewrite file, `reason` gives the line in the file if the tool can find it. | Nothing. |
| `TOOL_ERROR` | A tool failed, or one of the compilers of `gmir review` failed. In a comparison of two files, one function can have this status. See [an error in one function](#an-error-in-one-function). | Nothing. |

A summary of more than one comparison uses the first line that applies:
`TOOL_ERROR`, `INVALID_INPUT`, `REFUTED`, `PARTIAL`, `LICENSED`, `PROVED`, `TIMEOUT`, `UNKNOWN`,
`UNSUPPORTED`, `EMPTY`. A summary is `PROVED` only if no comparison is `LICENSED`. If a `REFUTED` or
`PARTIAL` summary contains a `TIMEOUT`, the field `summary.timeout` gives the number.

If one comparison has two directions, its status is the first of `REFUTED`, `TIMEOUT`, `UNKNOWN`,
`LICENSED` and `PROVED` that one direction has.

### An error in one function

`gmir diff`, `gmir pass` and the other comparisons of MIR functions make the model of each function in a separate process first, and check
each function in its own process. If the tool fails in one of these processes, the function has the status `TOOL_ERROR` and the other
functions keep their rows. These errors give such a row:

- The process stops, for example because the system stops it at a memory limit.
- An internal check fails when the tool reads the function and makes its model.
- The process that starts Lean stops, or the tool cannot write the claim.
- Data that the tool needs for the claim of this function is missing.

`reason` has the text of the error and the direction in which it occurred, or it says that the error is in the model of the function. If
the other direction ended before the error, `reason` also has its status word. This is only information: the row has no verdict, no claim and no witness, and the tool does not keep files of this
function. So a counterexample in one direction can be only in `reason`. The summary has the verdict `TOOL_ERROR`, its field `errors`
counts the function, and the exit code is 1, also without `--strict-ci` and also if a different function is `REFUTED`.

Each other error ends the command with exit code 2 and without a report. Examples are an input that LLVM does not accept, a failed check of
the Lean library, and a Lean installation that does not work.

A replay never makes such a row: each error rejects the evidence. Evidence with a `TOOL_ERROR` row is also rejected, because it has no answer
for this function. Make the evidence again.

The environment variable `GMIR_TEST_BIND_ERROR` is a switch for the tests of the tool. Its value is the name of a function, and the tool
then makes an error when it makes the model of this function. It cannot give a verdict. The tool writes a line to standard error if the
variable is set, and a replay does not accept it.

### Invalid and unsupported inputs

The result is `INVALID_INPUT` if the MIR parser or the verifier of LLVM rejects the input, or if the text is not well
formed in the rewrite form or in the JSON form of this tool. The result is `UNSUPPORTED` if LLVM accepts the input, and
the tool has no model of it or the input is over a limit of the tool.

These parts of a rewrite file are `INVALID_INPUT`:

- text that the tool or LLVM cannot parse, a name without a definition, or an unknown fact name;
- a definition without a use;
- a flag that occurs two times on one instruction, for example `nuw nuw G_ADD`;
- a wrong number of operands or results, but not for an intrinsic, because LLVM does not count its operands in MIR;
- an opcode that the LLVM of this tool has for no target, or a predicate word that LLVM does not have;
- a scalar width of 0, or of more than 65535 bits, which is the largest width of LLVM.

LLVM usually does not check if a flag agrees with its opcode, and its combiners write such MIR. For example, the fold of
`nuw nsw G_ADD` into a select of constants gives `nuw nsw G_SELECT`. But the verifier of LLVM rejects `noconvergent` on an
instruction that is not convergent, for example `noconvergent G_ADD`, so this is `INVALID_INPUT`. LLVM also accepts a
floating-point predicate on `G_ICMP` and an integer predicate on `G_FCMP`. An instruction that LLVM accepts is
`UNSUPPORTED` if the tool has no model of it. This is also the answer for:

- a 16-bit floating-point value with the type `s16`, because this type does not name a format. `G_FNEG`, `G_FABS` and
  `G_FCOPYSIGN` can have a verdict with `s16`, because they change only the sign bit, and each 16-bit format has it in the same place;
- `G_UMULL` or `G_SMULL` with types that the model does not read, for example `s16` operands and an `s32` result.

These are the known exceptions to the rule for a rewrite file:

| Input | LLVM | Answer of the tool |
| --- | --- | --- |
| The types `s0` and `i0`, and a width with a zero at the start, for example `i032` | Accepts them | `INVALID_INPUT` |
| A definition without a use | Accepts it | `INVALID_INPUT` |
| A tab between a flag and the next word | Accepts it | `INVALID_INPUT` |
| A vector type that LLVM does not have: `<0 x i8>`, `<1 x i8>` or `<70000 x i8>` | Rejects it | `UNSUPPORTED` |
| An address space that is too large, for example `p99999999` | Rejects it | `UNSUPPORTED` |
| A wrong number of operands in the JSON form, for an opcode without a model there, for example `G_FMA` with two operands | Does not read this form | `UNSUPPORTED` |

### Flags that can make a result poison

LLVM has ten flags that can make a result poison: `nuw`, `nsw`, `nusw`, `inbounds`, `exact`, `disjoint`, `nneg`, `nnan`,
`ninf` and `samesign`. LLVM can read such a flag on each opcode. For example, it can take from `nnan` on an integer `G_OR`
that the result is not a NaN. This table has each opcode and the flags that a model of the tool reads:

| Opcode | Flags with a model |
| --- | --- |
| `G_ADD`, `G_SUB`, `G_MUL`, `G_SHL`, `G_TRUNC`, `V_ADD_U32` | `nuw`, `nsw` |
| `G_LSHR`, `G_ASHR`, `G_SDIV`, `G_UDIV` | `exact` |
| `G_PTR_ADD` | `nuw`, `nusw`, `inbounds` |
| `G_OR` | `disjoint` |
| `G_ZEXT` | `nneg` |
| `G_UITOFP` | `nneg`, `nnan`, `ninf` |
| `G_ICMP` | `samesign` |
| `G_FCOPYSIGN`, `G_AMDGPU_FMED3`, `G_FMINNUM_IEEE`, `G_FMAXNUM_IEEE` | `nnan` |
| `G_FMINIMUM`, `G_FMAXIMUM`, `G_FMINIMUMNUM`, `G_FMAXIMUMNUM`, `G_FMINNUM`, `G_FMAXNUM` | `nnan`, also `ninf` with `nsz` |
| `G_FADD`, `G_FSUB`, `G_FMUL`, `G_FDIV`, `G_FREM`, `G_FMA`, `G_FSQRT`, `G_FABS`, `G_FNEG`, `G_FPEXT`, `G_FPTRUNC`, `G_FCANONICALIZE`, `G_SITOFP`, `G_FMODF`, the operations that round to an integer, `G_VECREDUCE_SEQ_FADD`, `G_VECREDUCE_SEQ_FMUL`, `G_FCMP`, `G_SELECT`, `G_PHI`, `G_INTRINSIC` | `nnan`, `ninf` |
| An operation in the [preservation tier](#operations-without-a-bit-exact-meaning) | Each flag. The two sides must have the same flags. |
| Each other opcode | None |

A model can refuse a function because of a flag, also on the old side. Then the function is `UNSUPPORTED`. This occurs for a
flag in the table that the model of this function does not read, and for most flags that are not in the table, for example
`nnan` on `G_ADD`, `ninf` on `G_AND` or `nsw` on `G_FADD`. Some models accept a function with a flag that they do not read.
Today these flags are `nnan` on `G_OR` and `exact` on `G_SELECT`. For such a flag these rules apply:

- **On the new side** of a direction there is no verdict. The reason names the flag and the opcode. The function is
  `UNSUPPORTED`. If only the old side has the flag, the direction from new to old is `UNKNOWN`.
- **On the old side** of a direction the tool ignores the flag, and the field `ignoredFlag` names it. The direction is
  `PROVED` or `UNKNOWN`. A proof is correct, because the flag only gives the old side more behaviors. There is no
  `REFUTED`, because the old result can be poison for the same inputs.
- **In a rewrite file** the answer is `UNSUPPORTED`, also if only the old side has the flag.

### Time limits

One claim can have more than one attempt. The answer is `PROVED`, `LICENSED` or `REFUTED` if one attempt
succeeds, also if a time limit ended a different attempt. If no attempt succeeds and a time limit ended one
of them, the answer is `TIMEOUT`, also if a different attempt failed for a different cause.

| Limit | Answer |
| --- | --- |
| 90 seconds for each Lean process, which includes the solver. `--lean-seconds` changes it. | `TIMEOUT` |
| 180 seconds to read a rewrite file, and 180 seconds to make the two functions of a rewrite. No option changes them. | `TIMEOUT` |
| The time of a compiler, of Git, of the analysis of an input or of the check of the Lean library | No verdict, because there is no answer for a claim yet. The command stops with exit code 2, and the reason names the program or the limit. If a compiler of `gmir review` or `gmir verify --pr` reaches its limit, the test has no comparison, as for each other failure of the compiler. |

### Other status values

| Status | Where | Meaning |
| --- | --- | --- |
| `NO_GMIR_CHANGE` | function comparisons | The two functions are the same after normalization. No proof was necessary. |
| `GMIR_CHANGE` | `--diff-only` | The functions differ. No proof was attempted. |
| `NO_COMPARABLE_GMIR` | `gmir validate` | One of the files has no matching function to compare. |
| `COMPILATION_FAILURE` | `gmir review` | One of the two compilers failed for this test. The summary counts it as an error. |
| `REGION_PROVED`, `REGION_REFUTED` | `regions` of a function | Lean checked one local value in the function. This is not a verdict for the function. |
| `CHECKED` | `gmir check` | The rewrite is well formed. No proof was attempted. |
| `EVALUATED` | `gmir eval` | The tool calculated both sides for the inputs that you gave. |
| `ANALYZED` | `gmir analyze` | The tool read the MIR. The facts in the output come from LLVM and are not proved. |
| `ACCEPTED` | `gmir replay --strict --evidence` | The replay accepted the evidence. Read the verdict in `summary`: accepted evidence can contain `REFUTED`, `TIMEOUT` or `UNKNOWN`. Also read [what it means](#what-accepted-evidence-means). |
| `REPLAY_REJECTED` | `gmir replay CERTIFICATE`, on standard error | The certificate does not agree with the input, the model or the tool. |
| `REPLAY_INCOMPLETE` | `gmir replay`, `gmir prove` and `gmir verify`, on standard error | A replay did not finish. A time limit ended a process, Lean stopped, or Lean could not read its library because another process was building it. This says nothing about the evidence. The reason names the cause. |
| `LEAN_LIBRARY` | each command that starts a new proof, on standard error | Lean could not load a file of the library. The reason names the file. The usual cause is a `lake build` in the same directory. The command stops with exit code 2 and gives no verdict, because this says nothing about the claim. |
| `LEAN_STOPPED` | each command that starts a new proof, on standard error | Something stopped Lean before it gave an answer, for example the system at a memory limit. The text has the exit status of Lean. A signal N gives the status 128 + N, so 137 is `SIGKILL`. If no other attempt gives an answer, the verdict is `UNKNOWN`, or `TIMEOUT` if a different attempt reached a time limit. The reason of an `UNKNOWN` row then has the same text. |
| `LEAN_START`, `SOLVER_START` | each command that starts a new proof, on standard error | Lean, or the solver `cadical`, is missing or is not executable. The reason names the program. The command stops with exit code 2 and gives no verdict, because this says nothing about the claim. |

A function can have the status `UNSUPPORTED` and also have a `valueSlice` with
the status `PROVED`. In that case the tool proved one value, but the function
has effects that are not in the proof.

### Exit codes

`--strict-ci` changes a verdict into an exit code:

| Exit code | Verdict |
| ---: | --- |
| 0 | `PROVED` |
| 1 | `TOOL_ERROR` |
| 2 | `INVALID_INPUT` |
| 3 | `UNSUPPORTED` |
| 4 | `REFUTED`, `EXPECTATION_REFUTED` |
| 5 | `UNKNOWN` |
| 6 | `PARTIAL` |
| 7 | `EMPTY` |
| 8 | `LICENSED` |
| 9 | `TIMEOUT` |
| 10 | Each verdict without a counterexample, if the facts of a result [contradict each other](reference.md#can-the-facts-be-true-together) |

**Without `--strict-ci`, exit code 0 does not mean `PROVED`.** Use
`--strict-ci` in each script, or read the JSON.

| Command | Without `--strict-ci` | With `--strict-ci` |
| --- | --- | --- |
| `gmir prove FILE` | 3 for `UNSUPPORTED`. 0 for `PROVED`, `LICENSED`, `REFUTED`, `TIMEOUT` and `UNKNOWN`. | The table above |
| `gmir verify FILE...` | 1 for `TOOL_ERROR`, 2 for `INVALID_INPUT`, 3 for `UNSUPPORTED`. 0 for all other verdicts, also for `REFUTED`. | The table above |
| `gmir diff`, `gmir pass`, `gmir offline` | 1 for `TOOL_ERROR`, 4 for `REFUTED`. 0 for all other verdicts. | The table above |
| `gmir verify --mir-checks`, `gmir verify --pr`, `gmir review` | 1 if a function has the status `TOOL_ERROR`, 4 for `REFUTED` and `EXPECTATION_REFUTED`. 0 for all other verdicts, also if a compiler failed. | The table above |
| `gmir validate` | 0 for all verdicts, also for `REFUTED`. A replay that is not `ACCEPTED` changes this, see below. | The table above |
| `gmir export-lean` | 0 if it printed a Lean file. The file can contain a proof or a counterexample. 9 for `TIMEOUT`, 5 for `UNKNOWN`, 3 for `UNSUPPORTED`. | No such option |
| `gmir replay CERTIFICATE` | 0 if the certificate is accepted, for each verdict. 1 if it is rejected. With `--strict`, a rejection gives 2. 9 if the replay did not finish. | No such option |
| `gmir replay --strict --evidence DIR` | 0 if the evidence is accepted, for each verdict. 2 if it is rejected. 9 if the replay did not finish. | Same |
| `gmir check`, `gmir eval` | 0 for `CHECKED` and `EVALUATED`. 2 for `INVALID_INPUT`, 3 for `UNSUPPORTED`. | No such option |
| `gmir analyze` | 0 for `ANALYZED`, 2 for `INVALID_INPUT`, 3 if a selected function is `UNSUPPORTED`. | No such option |

In all commands, an error that stops the command before it has a verdict gives
exit code 2. A time limit of a compiler, of Git or of the library check is such an error, and the
text names the step and the limit. Other examples are an incorrect option, a file that does not exist, a
command line in a test that the tool cannot read, and a Lean installation that
does not work. Exit code 1 also occurs if the C++ backend is not built.

`gmir prove`, `gmir verify` and `gmir validate` replay each certificate before they report it, and
`gmir review` does so for the rows in `validation`. The field `replay` of a result has the answer:

| `replay` | Meaning | Exit code |
| --- | --- | --- |
| `ACCEPTED` | The replay checked the certificate. Lean accepted the exact text of its claim, [possibly before this replay](reference.md#certificates-of-rewrite-files). | From the tables above |
| `NOT_FINISHED` | The replay stopped before it had an answer. The verdict stays, because Lean checked the claim before the replay. Run `gmir replay` on the certificate. | 9, or 4 for a counterexample with `--strict-ci` |
| `REJECTED` | The replay rejected the certificate. This is a defect of the tool. Do not use the verdict. | 2 |

The last two states have the cause in the field `replayReason`, and the field `replay` of the summary
counts them. The exit code is not 0, also without `--strict-ci`. `gmir verify` reports all files of
the batch, and `gmir validate` and `gmir review` report all functions. If the results have different states, the first line of this list that applies gives the exit code:

1. 2 for a rejected certificate.
2. 1 for `TOOL_ERROR`, then 2 for `INVALID_INPUT`.
3. 4 for `REFUTED` with `--strict-ci`, and in `gmir review` also without it.
4. 9 for a replay that did not finish.
5. 10 for facts that contradict each other, with `--strict-ci`.
6. The exit code of the verdict.

## What a `PROVED` result depends on

A `PROVED` result is correct only if these parts are correct.

1. **The Lean kernel and the Lean model.** Lean checks each generated claim in a
   new process. Each claim must depend only on the three standard axioms
   `propext`, `Classical.choice` and `Quot.sound`. Thus a claim cannot use
   `sorry` or `native_decide`. Before the tool reports a result, `leanchecker`
   checks the compiled lean-gmir libraries again, or the tool uses a stored
   success of this check for the same content. The field `storedChecks` of the
   output names each stored success. See
   [the check of the Lean library](reference.md#the-check-of-the-lean-library).
   The meaning of each opcode in
   the model is written by hand from the LLVM documents and sources. A mistake
   in that meaning is a mistake in the verdict.
2. **The translation from MIR to the Lean statement.** This is C++ code in
   `mir-infra/gmir`. No proof covers it. It selects the live-ins and the
   observed results, applies the flags, expands vector lanes and changes
   pointers into integers. A mistake in this code can give a proof of the wrong
   statement.
3. **LLVM and the capture.** The tool reads MIR with the MIR parser and the
   machine verifier of one LLVM revision,
   `37a1706d0eac1774701a0a44d9fb4fa542f56fde`. Patches add output of the parsed
   functions to that LLVM. `gmir pass` also trusts this LLVM to run the pass
   and to report the MIR before and after it.
4. **The installation.** The compiler that built the C++ code, `lake`, `python3`
   and your copy of the compiled Lean library. If the tool uses a stored
   success, also your cache directory: a program that can write there as your
   user can make a false success. Before it stores a success, the tool compares
   the content before and after the check. This does not show that the content
   was the same during the check, so a program of your user that changes a file
   and restores it in that time can also cause a false success.
   `--check-library` makes the real check.

The kernel of Lean protects you from a mistake in the proof search. It does not
protect you from a mistake in parts 2 and 3.

### What replay checks

`gmir prove`, `gmir verify FILE` and `gmir validate` replay their own evidence
before they report a result. You can also run `gmir replay` later.

Replay does these checks:

- It reads the saved MIR again and makes the statement again.
- It requires that the statement and the generated Lean text are the same as in
  the evidence.
- It requires that the model identity is the same as in the evidence. The identity has the SHA-256 digest of each of
  these files of `lean-gmir`:
  - each `.lean` file in `GMIR/` and in `region-core/lean/RegionCore/`
  - `GMIR.lean`, `AMDGCN.lean` and `region-core/lean/RegionCore.lean`
  - `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`
  - `mir-infra/lean_bridge.py`, which starts Lean, and `tests/Trust.lean`, which checks the axioms
- It gives the Lean text to Lean again. For a counterexample, Lean checks the
  recorded inputs.
- It makes the check of the Lean library, or it uses a success that is stored on
  this machine for the same content. The output shows this in `libraryChecks` and
  `storedChecks`. With `--check-library`, it always makes the check.
- For a directory, it requires that each report is the same and that there are
  no additional files.
- For evidence that contains capture files (`input.run`, `right.run`), it runs
  `mir-llc` again. `mir-llc` is the patched LLVM program that reads the MIR. Each
  capture file records the SHA-256 of `mir-llc`, the LLVM revision and a digest of
  the lean-gmir patch and its build script. Replay rejects the evidence if one of
  these values is different, also if the MIR is the same. Thus a new build of
  `mir-llc` can make old evidence invalid. `gmir diff`, `gmir pass`,
  `gmir offline`, `gmir verify --mir-checks`, `gmir verify --pr` and `gmir review`
  write capture files for each comparison that they import.

Replay does not do these checks:

- It does not check the translation in a different way. It runs the same C++ code,
  so it makes the same mistake again.
- It does not identify the build of the C++ driver. No evidence has a digest of
  `gmir-native`, `mir` or `mir-check`. A different build of the driver is
  rejected only if its output is different.
- For a rewrite file and for `gmir validate`, it also does not identify the LLVM
  build. This evidence has no digest of LLVM.
- It does not check that the compiled Lean library agrees with the Lean sources.
  Run `lake build` after you change a source file.
- It does not search again for a proof or a counterexample of a row without a verdict, for example `UNKNOWN` or
  `TIMEOUT`. See the next section.
- It does not check that the evidence answers your question. See the next section.
- It does not check that the MIR came from the compiler that you think it came
  from. `gmir diff` compares the two files that you give.

### What accepted evidence means

If `gmir replay --strict --evidence DIR` accepts evidence, Lean has checked each `PROVED`, `LICENSED` and `REFUTED`
result in it again, for the question that the evidence itself states. Exit code 0 means only that the evidence agrees
with itself and with the tool. It is also the exit code for evidence with `REFUTED` rows and with rows without a verdict.
`--strict-ci` is the same as `--strict` for a replay: it does not change the exit code.

Evidence has no signature, and its question and its input files are in the same directory. A person who can change this
directory can thus change the question, and can remove an answer. Replay accepts these changes of correct evidence:

- A `REFUTED` row becomes `UNKNOWN`, its claim is deleted, and the counts agree with the new row.
- A `REFUTED` row becomes `TIMEOUT` in the same way.
- A `TOOL_ERROR` row becomes `UNKNOWN`, with the model of the function from another run.
- The request of a comparison in both directions becomes a request for one direction, and the results of the other
  direction are deleted. A function that is `PROVED` from old to new and `REFUTED` from new to old is then `PROVED`.
- A run of `gmir pass` for one `RUN` line of a file becomes the complete evidence. The evidence is then the same as the one of
  `gmir pass` with `--run`. The same change is possible for several runs, if the list of runs gets the command of `--run`.
- An input file is removed with all its results. The evidence is then the same as the one of a command without this file.
- A saved input file is replaced by another file, and the evidence is made again with the tool from this file. Only the SHA-256
  digest in `inputs` of `question.runs` shows it.
- The names of two input files are exchanged. A name is only a label. The SHA-256 digest beside it identifies the file, and
  the content decides if the file is MIR or LLVM IR.

Replay does not accept these changes:

- An `UNSUPPORTED` row for a function that has a model, because replay makes the model again.
- A verdict without a claim that Lean accepts.
- A function that is removed from the results of its file.
- A run of `gmir pass`, `gmir review` or `gmir verify --mir-checks` that is deleted, copied or moved in the list of runs. Replay
  makes this list again from the `RUN` lines of the saved files. All runs of a list must also have the same options.
- A run of `gmir pass` in such a list that is replaced by a run with another pass. Each run has the pass of its `RUN` line. If a
  `RUN` line has no `-run-pass`, or an input is LLVM IR, all runs have the same pass, because `--pass` gives it.

So a replay does not prove these two things:

- **That the question is your question.** The field `question` of the output has the question of the evidence. Compare it with your
  request, see the list below.
- **That a row without a verdict has no counterexample and no error.** The field `notChecked` has the number of these
  rows and their names.

If you read the output of a replay, compare these values with your request and your files:

- `question.command`, and `direction`, `pass` and `targets` in `question.runs`, are those of your request.
- The SHA-256 digest of each of your input files is in `inputs` of an object of `question.runs`. Calculate the digest with
  `sha256sum`. If a digest is absent, the evidence has no result for that file.
- `question.runsNotInEvidence` is absent, if you did not use `--run`. It has the `RUN` lines that start with `llc` and that the
  evidence does not cover.
- `question.request.run` is absent, or it is the command that you gave to `--run`.
- `notChecked.total` is 0. If it is not 0, each function in `notChecked.names` is an open question.

`gmir pass` runs only the `RUN` lines that start with `llc`. It skips a line such as `not llc ...` or
`opt ... | llc ...`. A skipped line is not in `question.runsNotInEvidence`; `question.skippedRunLines` has the number of these lines.

For a release check, make the evidence yourself with `gmir diff --strict-ci`. Then a row without a verdict gives an
[exit code](#exit-codes) that is not 0. If you can only replay evidence from another person, compare the question, and read
each row in `notChecked` as an open question. The [reference](reference.md#the-output-of-a-replay) has the fields.

## Assumptions behind a `PROVED` result

- **`pre` facts are assumed.** The tool does not check that LLVM can prove a
  fact, or that LLVM applies the rewrite only when the fact holds. Facts that
  `gmir analyze` copies from LLVM are also assumptions.
- **`pre` facts that contradict each other give an empty proof.** If no
  input satisfies them, the statement is empty and the result is `PROVED`. For
  example, `pre defined(%x) && zero(%x) && nonzero(%x)` gives `PROVED` for a
  rewrite of `%x` to `%x + 1`. The verdict does not show this. Read the
  [field `premises`](reference.md#can-the-facts-be-true-together): `contradictory` means that no input
  with defined values satisfies the facts. With `--strict-ci` the exit code is then 10.
- **The physical live-in registers of a function are defined.** `gmir diff`,
  `gmir pass` and the other function commands do not check a poison live-in
  register. The section [Poison](#poison) has the rule and its exceptions.
- **A fact usually permits poison.** `zero(%y)` means "`%y` is zero or poison".
  Use `defined(%y)` if the value cannot be poison.
- **A verdict is for the types in the file.** A proof for `i32` says nothing
  about `i16`. A proof for one scalable vector type covers all values of
  `vscale`.
- **Flags and `G_ASSERT_*` instructions are promises.** The tool uses them as they
  are in the MIR. It does not check that the pass was permitted to add them.
- **Execution is sequential.** The model has one execution context, or one wave
  on AMDGPU. A result says nothing about other threads, other waves or
  concurrent changes to memory. For a function with a memory access, the claim is
  about one active lane. The other lanes of the wave count as other agents: they do
  not change the memory that this lane reads, and they do not observe an intermediate
  state.
- **A pointer is an integer address.** The rewrite form has no pointer
  provenance, no alias analysis and no memory. An address comparison can be
  correct for integers and still not permit a memory optimization.
- **Floating point uses the default environment.** Rounding is to nearest, ties to
  even. The model has no dynamic rounding mode and no observable exception flags. If the attributes of the LLVM IR function and the mode
  of the machine function contradict each other, the result is `UNSUPPORTED` with the reason `unsupported floating-point environment`, also
  for an operation that does not depend on the mode, for example `G_IS_FPCLASS`.
  An AMDGPU function with floating-point arithmetic and the denormal mode `positivezero` or `dynamic` gets the same result. For
  `positivezero`, the passes that read the attribute of the LLVM IR function use the value +0 for a denormal value, but the
  device keeps the denormal value. LLVM documents the behavior of the device as undefined in this mode
  (`llvm/docs/AMDGPUUsage.md`, line 8131 in the pinned source). So a proof or a counterexample in one of these two modes can be
  wrong in the other one. The models of `G_FLDEXP` and of `llvm.amdgcn.frexp.mant` and `llvm.amdgcn.frexp.exp` have the same
  condition. Without its model, `G_FLDEXP` is a function without a known meaning, and then the two sides need equal calls.
- **Equal operands give equal NaNs in two lanes of an AMDGPU wave.** If one instruction has equal operands in two lanes and its
  result is a NaN, the sign and the payload are equal in the two lanes. See [NaN results](#nan-results).
- **The result is for generic MIR and not for the final code.** Selection and
  register allocation are not included, except for the few selection patterns
  below.

## Input form 1: a rewrite file

Commands: `gmir verify FILE...`, `gmir prove`, `gmir check`, `gmir eval`,
`gmir export-lean`.

`gmir verify`, `gmir prove` and `gmir export-lean` try a second path if the rewrite path answers
`UNSUPPORTED` or `UNKNOWN`: the driver compares two functions with the same inputs, facts and
results. The table below has the limits of the rewrite path. The
[reference](reference.md#the-two-paths-of-a-rewrite) describes the second path and its fields.

A rewrite file has the old instructions, the line `=>` and the new
instructions. It is not a MIR file from `llc`: it has no YAML header, no
functions, no blocks and no physical registers. To check a real MIR file, use
[the second form](#input-form-2-real-llvm-mir).

| Property | Limit |
| --- | --- |
| Header lines | `target`, then `inputs`, then `pre`, all optional. A comment starts with `;`. |
| Scalar types | `iN` and `sN` with a width from 1 to 256 (1024 in a rewrite with `G_FREEZE`), `f16`, `bf16`, `f32`, `f64` |
| 16-bit floating point | Operations need `f16`. `s16` and `i16` do not name a format, so they are `UNSUPPORTED` there. Real LLVM MIR for AMDGPU has [one exception](#floating-point-operations-on-s16-of-amdgpu). `bf16` has the arithmetic operations, for example `G_FADD`, `G_FMUL` and `G_FMA`, and some conversions and copies. |
| `f128`, `x86_fp80`, `ppc_fp128` | Not supported |
| Fixed vectors | 2 to 8 lanes of the scalar types above or of `p0` |
| Scalable vectors | `<vscale x N x T>` with N from 1 to 64. All scalable types must have the same N, all results must be scalable, and each lane must be independent. There is no `target` line. One pattern for an element insertion into a scalable vector is also supported. |
| Pointers | `p0` as a 64-bit integer address, but not with the `gfx1100` target. `p8` only with the `gfx1100` target. Other address spaces are `UNSUPPORTED`. |
| Integer flags | `nuw`, `nsw`, `exact`, `nneg`, `disjoint` and `samesign` on the opcodes that have them in LLVM |
| Pointer flags | `nuw`, `nusw` and `inbounds` on `G_PTR_ADD`. `inbounds` needs a pointer from `inputs`. |
| Fast-math flags | `nnan` on `G_FNEG`, `G_FABS`, `G_FCOPYSIGN`, `G_FPEXT`, `G_FPTRUNC` and some minimum, maximum and clamp operations. `ninf` on `G_FNEG` and `G_FABS`. The second path has more flags, see [fast-math flags](#fast-math-flags). |
| Vector floating point | `G_FNEG` and `G_FABS`. Other operations need one of the closed patterns in the [reference](reference.md). |
| Division | If the divisor is not a constant, the rewrite path usually answers `UNSUPPORTED` with a reason that starts with `unsupported divisor`, and the second path can decide the file. A constant divisor must not be zero. A constant divisor in a vector division must also not be -1 for a signed division. |
| Correct rewrites without a verdict | The search for a proof is not complete. Examples are `G_ZEXT` changed to `G_SEXT` if a `pre` line says that the sign bit is zero, a new `nuw` on a `G_ADD` that a `pre` line makes true, and `G_UDIV %x, %y` changed to `%x` if a `pre` line says that `%y` is 0 or 1. The direction is `UNKNOWN` with the reason `neither proof nor counterexample checked`. |
| Memory, calls, control flow | Not supported. For an instruction with a memory operand, the reason starts with `unsupported rewrite effect` and the opcode. |
| Size | At most 16 inputs, 16 input lanes, 64 result lanes and 256 KiB of text. Usually at most 64 operations after the tool expands flags and vector lanes. A file over a limit is `UNSUPPORTED`, and the reason names the limit. If the second path describes the file with one rule, that rule also has at most 16 input lanes and 64 operations. |
| Dead instructions | Not permitted. The result of each instruction must be used. |

The `target` line permits operations that need a target. It accepts
`amdgcn-amd-amdhsa gfx1100 ieee-preserve` for the AMDGPU intrinsics in the
reference. It also accepts `aarch64-unknown-linux-gnu generic ieee-preserve`
for one conversion to `bf16`. Some closed selection patterns have their own
header. Without a `target` line, a verdict is for the generic operations and is
not for a specific target.

## Input form 2: real LLVM MIR

| Command | Old side | New side |
| --- | --- | --- |
| `gmir diff OLD.mir NEW.mir` | The first file | The second file |
| `gmir diff OLD.mir NEW.mir --interface FILE` | The first file, with [virtual inputs and results](reference.md#functions-with-a-virtual-interface) | The second file |
| `gmir pass TEST --pass NAME` | MIR before the pass | MIR after the pass. The pass runs in the LLVM that is built with lean-gmir, not in your LLVM. |
| `gmir verify --mir-checks TEST.mir` | The input functions of the test | The MIR in the `CHECK` lines. The pass does not run. |
| `gmir review TEST... --base-llc A --head-llc B` | Output of compiler A | Output of compiler B |
| `gmir verify --pr NUMBER` | Output of LLVM `main`, or the test input | Output of LLVM with the PR, or the expected MIR |
| `gmir validate SOURCE.ll TARGET.mir` | LLVM IR | Output of the IR translator |
| `gmir offline DIRECTORY` | Captured MIR before a pass | Captured MIR after a pass |

LLVM reads the file, so the syntax is not limited to a part of MIR. The limit is
the proof. Many real functions get `UNSUPPORTED`. A function gets a verdict only
if the full function is in one of these profiles:

| Target | Supported before instruction selection |
| --- | --- |
| AMDGPU with a `gfx` CPU | One block with integer and floating-point operations, some loads and stores, some fixed vectors, and a small number of intrinsics. More than one block with [floating-point operations](#floating-point-functions-with-blocks-loads-or-stores), or with [only integer operations and without a loop](#integer-functions-with-more-than-one-block). Other functions with more than one block only for `gfx1250` with Wave32, or for one supported branch pattern. |
| AArch64 | One block with integer operations, fixed vectors in NEON registers, floating-point comparisons, minimum and maximum, and stores. |
| RISC-V, 32-bit and 64-bit | One block with integer operations, some floating-point operations, and one pattern for scalable vector insertion. |
| X86, ARM, MIPS | The tool can read the MIR, but there is no profile. Each changed function is `UNSUPPORTED`, and the reason starts with `no semantic profile for the target triple`. |
| Other targets | Not in the LLVM build. The tool cannot read the MIR. |

A function is an AMDGPU function if LLVM reads its triple as AMDGPU, for example
`amdgcn`, `amdgpu11.00`, `amdgcn-mesa-mesa3d`, `amdgcn-amd-amdpal` or
`amdgcn-amd-amdhsa`. The meaning of the generic opcodes does not depend on the
operating system. The tool reads from the LLVM capture the facts that can depend
on it, and it does not assume the facts of `amdhsa`:

- `llvm.amdgcn.groupstaticsize` is a number for `amdhsa` and `amdpal` only. For
  the other systems it is a symbol that the linker replaces, so the function is
  `UNSUPPORTED` and the reason names the triple.
- The profiles after instruction selection are for `amdhsa` only.
- The `ieee` mode of a function comes from the LLVM parser. If the subtarget has this mode, the parser reads it only from the
  key `ieee` under `machineFunctionInfo` and `mode`, and a missing key means `true`, also for a shader such as `amdgpu_ps`. LLVM
  itself compiles a shader with `ieee: false` if the attribute `"amdgpu-ieee"` does not change it. So write `ieee: false` in a
  shader that you write by hand. For a subtarget without this mode, such as `gfx1250`, the parser ignores the key. A shader then
  has the value `false`, and each other function has the value `true`.
- The two sides must have the same text of the triple. For `amdgcn` against
  `amdgcn-amd-amdhsa` the function is `UNSUPPORTED` with the reason
  `target or SSA transition`.

These limits also apply:

- **LLVM revision.** The MIR must be valid for the pinned revision above. MIR from
  another revision can fail if the syntax or an opcode is different.
- **An invalid function stops the command.** LLVM reads the complete file. If it rejects one function, for example with
  `Bad machine code: Too few operands`, the command stops with the diagnostic `LLVM_CAPTURE` and exit code 2. There is no report,
  and the other functions of the file get no answer.
- **Size of a function.** The captured facts of one function can have at most 64 MiB, and the facts of a file at most 512 MiB. In a
  chain of integer operations, the limit for a function is at about 50,000 instructions. Over the limit, the command stops with
  the text `MIR capture size exceeded`, the diagnostic `LLVM_CAPTURE` and exit code 2.
- **Program state.** The functions must be in SSA form. Both sides must have the
  same triple, CPU, features and data layout. Both sides must be at compatible
  stages of the pipeline.
- **Data layout.** LLVM ignores the `target datalayout` of a file and uses the
  layout of the triple. If the two contradict each other, the function is
  `UNSUPPORTED`, and the reason names the triple and the part. The parts are the
  byte order and, for each address space that the function uses, the pointer
  width, the index width and the integral property. The spelling of the layout
  has no effect, and a file without a layout is permitted. `gmir validate` also
  compares the alignments of the types in a `getelementptr`.
- **Big-endian targets.** For `aarch64_be` only operations on scalar values in
  registers have a claim. A vector, a memory access, `G_BITCAST`, `G_EXTRACT` and
  `G_INSERT` need a little-endian layout, and the reason says so.
- **Observed result.** The function must return a value in a physical register, or
  have another end that the model can observe. A test that calculates a value
  and does not return it is `UNSUPPORTED` with the reason
  `no observable output`.
- **Operand ranges.** `G_UBFX` and `G_SBFX` with an offset or a size that is not a
  `G_CONSTANT` (also through `COPY`), and `G_SMULFIX` and `G_UMULFIX` with the scale 0,
  have a result only if the field fits in the value or the product fits in the type.
  LLVM does not define the other executions. Lean must prove that the operands of these
  operations on both sides are always in the range, for example because of a mask or a
  shift. The statement is then `beforeP.RefinesInRange afterP`. In a counterexample all
  operands of these operations are defined and in the range. If there is neither, the
  result is `UNKNOWN` and the reason names the operations. With `--total` these functions
  can only be `REFUTED`. A function that has such an operation together with a vector, a
  memory access, a choice or a division is `UNSUPPORTED`. For example, `G_IMPLICIT_DEF`
  is a choice, so a field with an undefined offset is `UNSUPPORTED` with the reason
  `dynamic bitfield range`. Together with a floating-point operation the reason names this operation, for
  example `unsupported G_FADD`. `G_SMULFIX` and `G_UMULFIX` with another scale are also
  `UNSUPPORTED`, because LLVM does not specify the rounding.
- **Frame.** No stack objects, no calls, no tail calls, no variable arguments. One
  exception is a local value proof, which does not give a verdict for the function.
- **Scalar width.** At most 2048 bits in an AMDGPU function, for example `s512` and
  `s1024`, and at most 256 bits for other targets. One access to memory has at most
  256 bits in each lane. A wide scalar is one value with one poison state. Lean can
  reach its time limit for a wide scalar with arithmetic on many parts, and the
  result is then `UNKNOWN` or `TIMEOUT`. In a rewrite file (`gmir verify FILE`), the limit
  is 256 bits for each target.
- **Failed passes.** If a pass cannot change a function completely, LLVM sets the property
  `FailedISel`, for example for `unable to legalize instruction`. Such a function is no
  result of the pass, and LLVM does not use it. So it is always `UNSUPPORTED`.
- **Fixed vectors.** 2 to 64 lanes for each register, at most 256 lanes in all
  live-in registers and at most 128 result lanes. The tool finds lanes that do
  the same calculation, proves that calculation one time, and Lean applies the
  proof to each of these lanes. Each lane keeps its own poison. A result lane
  can depend on at most 8 live-in lanes, and the result lanes can have at most 64
  different calculations. If no two lanes do the same calculation, the limits
  are 32 live-in lanes, 64 result lanes and 4 live-in lanes for each result lane.
  The last limit is 8 if each result lane of the old function is one
  `G_MERGE_VALUES`. In a function without vectors that has more than one result,
  a result that uses an operation with a carry input can depend on 5 live-in
  registers. A division has at most 16 live-in lanes. If
  the function contains `G_IMPLICIT_DEF` or `G_FREEZE`, or stores a vector, the
  limit is usually 16 live-in lanes. A `G_BITCAST` that changes the width of the
  lanes needs a little-endian data layout.
- **A division together with a choice.** A function with a division and a `G_ANYEXT`, `G_IMPLICIT_DEF` or `G_FREEZE` is
  `UNSUPPORTED` with the reason `mixed effects`. An exception is a function that also has a floating-point operation. There
  each side keeps its traps and its choices in the order of its instructions. A proof then needs a new side without a
  trap. If the new side has a division that can trap, the result is `UNKNOWN` or `REFUTED`.
- **Floating-point values in two registers.** AMDGPU passes an `f64` value in two
  32-bit registers. The function makes the value with `G_MERGE_VALUES` and
  splits the result with `G_UNMERGE_VALUES`. These two instructions and
  `G_BITCAST` have the same meaning as in an integer function: the first operand has the
  least significant bits, and one poison part makes the full value poison.
  Three changes of real `f64` functions still have no proof:
  - `G_FDIV` with `f64` after the legalizer is `UNKNOWN`. The legalizer uses `llvm.amdgcn.rcp`, `llvm.amdgcn.div.scale`,
    `llvm.amdgcn.div.fmas` and `llvm.amdgcn.div.fixup`, and the tool does not know the value of `llvm.amdgcn.rcp`.
  - `G_FSUB` changed to `G_FNEG` and `G_FADD`, or the opposite, is `UNKNOWN` without `nnan`. The set of the
    NaN results can depend on the operation. This applies to all floating-point types.
  - `G_FNEG` with `nnan` and a `G_FADD` with `nnan` changed to `G_FSUB` with `nnan` is `UNKNOWN`. The tool does not
    find the proof.
- **Pointers.** The width of a pointer and of its index comes from the data
  layout that LLVM has for the function. A pointer in each address space is
  supported if the address space is integral and the width is 32 or 64 bits.
  `G_PTR_ADD`, `G_PTRMASK` and pointer comparisons also need an index with the
  full width of the pointer. The only pointer comparisons are `eq` and `ne`,
  between pointers in one address space. `G_PTRMASK` has no vector form.
  `G_ADDRSPACE_CAST` is `UNSUPPORTED`, because its result depends on the target.
  For a non-integral address space, the reason is
  `non-integral pointer in address space` and the number. An integral pointer
  from a `G_IMPLICIT_DEF` has arbitrary bits, the same as an integer.
- **Fields of registers.** `G_EXTRACT` and `G_INSERT` have a model at each bit offset if the field is smaller than the
  register and does not go past its end. The register and the field can be scalars or fixed vectors with different lane
  widths. Bit 0 is the least significant bit of lane 0. Each result lane depends only on the lanes that give it bits, so a
  poison lane does not change the other lanes. An integral pointer gives and takes its bits in the same way as `G_PTRTOINT`
  and `G_INTTOPTR`, if the function has no memory access. If the register and the field are both pointers, the field must be
  one or more complete lanes of the same address space. If not, the reason is `pointer field in another pointer`.
- **Undefined values of another width.** If each side has one `G_IMPLICIT_DEF` with one use, the widths can be different. The
  value of the old side is then the low bits or the zero extension of the value of the new side, and Lean proves the complete
  function for this choice. With more than one undefined value, one of the old side can get the low bits of a wider one of the
  new side. If the matching one of the new side is narrower, the reason is `incompatible choice sites`. A `G_IMPLICIT_DEF` with
  two uses counts as two values, because each use can have its own value.
- **Flags of `G_PTR_ADD`.** `nuw` has its full meaning, the same as `nuw` on `G_ADD`: the result is poison if the
  unsigned sum of the address and the offset wraps. A function with floating-point operations refuses it. `nusw` and `inbounds` have a model for one pointer in a function
  with one block and without a memory access, a call, an undefined value or a virtual interface. `inbounds` also has a model for
  [split and merged accesses](#split-and-merged-accesses). In another function they are `UNSUPPORTED`.
  - `nusw`: the result is poison if the unsigned address plus the signed offset is not an address.
  - `inbounds`: `nusw`, and the base and the result are in one object. The tool has no bounds of an object, so this second
    condition is in the [preservation tier](#operations-without-a-bit-exact-meaning). The new side can drop `inbounds`, or
    keep it for an equal base and an equal offset. The Lean kernel compares the values of the base and the offset.
  - In a function without a memory access, if only the new side has `inbounds`, the answer is `UNKNOWN` with the reason
    `G_PTR_ADD: the new side adds inbounds, and the model has no object bounds`. A wrong change of such a function with
    `inbounds` is `UNKNOWN` and never `REFUTED`.
- **Address spaces in memory.** Loads and stores have a model for the AMDGPU
  address spaces 0, 1, 3, 4 (loads only) and 5, and for the AArch64 address space
  0. If a function has a load or a store, a pointer in a different address space
  gives `UNSUPPORTED`. A pointer that an AMDGPU function only stores is an exception: it needs no
  memory model for its address space. A load from address space 6 is a second exception, see the item below.
  On AMDGPU, the function can read the pointer from VGPRs or from SGPRs. A live-in
  has one defined value, so an overlap of two different views is `UNSUPPORTED`.
  This is also so for a flat pointer (address space 0), for example of
  [divided accesses](#split-and-merged-accesses) and of a last store.
- **Pointers as stored values.** An AMDGPU function can store an integral pointer or a vector
  of them if it comes from a VGPR, has no register bank and has no other use than `G_STORE`,
  `G_BITCAST` or `G_PTRTOINT`. The model stores the bits of the pointer and no provenance.
  The store must have all bits of the pointer. One virtual register cannot be
  a stored value and also an address. Two `COPY` instructions of the same entry register are
  permitted, one for the value and one for the address.
- **A loaded pointer.** In an AMDGPU function with one block, a pointer or a fixed vector of pointers from a `G_LOAD` can be a
  value: the bits that the data layout gives to its address space. Each address space with integral pointers of 32 or 64 bits
  is permitted for such a value. These conditions hold for the pointer and for each pointer that depends on it:
  - The memory operand has exactly the type of the pointer, and the load is not volatile and not atomic.
  - The only uses are `COPY`, `G_BITCAST`, `G_MERGE_VALUES`, `G_UNMERGE_VALUES`, `G_BUILD_VECTOR`, `G_CONCAT_VECTORS`,
    `G_EXTRACT_VECTOR_ELT`, the function result, and `G_INTTOPTR` or `G_PTRTOINT` without a change of the width.
  - No access and no `G_PTR_ADD` uses it. The model has no statement about the memory that a loaded pointer names. Such a
    function is `UNSUPPORTED`.
  - The two sides do not have pointers to different address spaces in one result.
- **Address space 6 (32-bit constant).** A load through such a pointer is a load from
  address space 4, as in the legalizer of LLVM. The pointer gives the low 32 bits of
  the address. The function gives the high 32 bits (`highBitsOf32BitAddress` under
  `machineFunctionInfo`). The MIR parser of LLVM takes a missing key as 0, also if the
  function has the attribute `"amdgpu-32bit-address-high-bits"`. A sum in address
  space 6 wraps at 32 bits. A load that goes around the end of address space 6 has
  undefined behavior. The function must have one block. The only other uses of the
  pointer are `COPY`, `G_PTRTOINT`, `G_INTTOPTR`, `G_PTR_ADD` without `nusw` and
  `inbounds`, and a `G_ADDRSPACE_CAST` to address space 4. Each other function with an
  access in address space 6 is `UNSUPPORTED`, for example with a store or a volatile load.
  After the bank selection, the address of the load can be in an SGPR or a VGPR, and the
  result must be in a VGPR. The bank rule refuses a `G_PTRTOINT` with an SGPR result, so the
  form that the legalizer makes is `UNSUPPORTED` if its address is in an SGPR.
  A function with such a load and a workitem number, an intrinsic that reads another lane,
  `G_IMPLICIT_DEF`, `G_FREEZE` or `G_ANYEXT` is also `UNSUPPORTED`. The reason names the
  operation and ends with `together with a load from address space 6`.
- **Flat memory with local or private memory.** A flat pointer (address space 0) can
  name the same byte as a local (3) or private (5) pointer. The model has no
  statement about such an alias. If the two functions together access address space
  0 and address space 3 or 5, the result is `UNSUPPORTED` and the reason names the
  two address spaces.
- **The address space of an AMDGPU access.** The type of the pointer and the memory operand each name an address space.
  The two must be equal, because the type decides which memory the instruction accesses. If they are different, the result is
  `UNSUPPORTED`. LLVM accepts such MIR for a plain access, but only tests that are written by hand usually have it. One form is an
  exception: both functions start with the same volatile load from the same unspecified address, and the claim is about each value that
  this load can give. The second exception is a load through the cast of a pointer in address space 6: the legalizer keeps the space 6 in
  the memory operand, and the pointer has the space 4. The model gives the space 4 to both. Also a pointer in space 4 with a memory
  operand in space 1, or the reverse, is `UNSUPPORTED`.
  The tool knows the address operand of each operation that a model of the memory accepts, and of `G_PREFETCH`, `G_VASTART` and
  `G_VAARG`. The limit is not for another operation that has a memory operand, for example a barrier. A claim can only say that the two
  sides have the same such operation with the same memory operand, and it has no address.
- **Memory.** Only some shapes with a small number of loads and stores. Unknown
  memory effects have no model. A function with floating-point operations has
  [separate limits](#floating-point-functions-with-blocks-loads-or-stores). [Atomic accesses](#atomic-accesses) have a model
  with one thread. A fence has only the
  [preservation tier](#operations-without-a-bit-exact-meaning), and not
  together with a load or a store. A function that has
  both memory and `G_IMPLICIT_DEF` or `G_FREEZE` is usually `UNSUPPORTED`. An exception is `G_IMPLICIT_DEF` with
  [split and merged accesses](#split-and-merged-accesses).
- **A load that becomes wider.** An AMDGPU pass can make a load wider if the alignment is at least the new size, because
  the complete aligned block is then readable. LangRef gives this only to a target that knows it. So the additional
  bytes are no counterexample on AMDGPU: the memory of a counterexample lets the new side read them, and Lean checks
  this (`blocksReadable` in the claim). The rule is about bytes and not about pairs of loads: the number, the sizes and
  the addresses of the new loads have no influence. So it also covers a wide load that a later pass divides. It covers
  only what LLVM needs. The new load has the same address space, and it is not volatile and not atomic. The block has
  the address of the old load. Its size is the next power of two, or 4 bytes for a load of 1 or 2 bytes from address
  space 1 or 4. A load of 12 bytes has a larger block only in address space 1 or 4. A store never has this permission.
  The rule takes all AMDGPU subtargets together. It does not test the CPU, if the address is uniform, or if LLVM calls
  the new access fast. The largest load of the address spaces 0, 3 and 5 counts as 16 bytes. So some pairs that one
  subtarget never makes are `UNKNOWN` and not `REFUTED`. A wrong value is `REFUTED`. If the value is right, the result
  is `UNKNOWN`, because the claim of a proof is for each memory. Outside such a block, and on other targets, a byte that
  only the new side reads can be a counterexample.
- **Bytes between two accesses of one pointer.** LangRef says that an allocated object cannot "have holes", does not cross
  the end of the address space, and has a size of at most the largest signed integer of the index type. So if the old side
  accesses two bytes of one object, it can also access each byte between them. A counterexample must agree with this, and
  Lean checks it (`spansPermitted` in the claim). Two accesses are in one object if they have the same address space and
  their pointers come from the same entry registers through `COPY`, `G_PTR_ADD`, `G_PTRMASK`, or a `G_MERGE_VALUES` of these
  registers in the same order. A pointer from `G_INTTOPTR`, a load, a `G_SELECT` or a `G_PHI` is not in this rule. A volatile
  or atomic access of the old side does not count.
  - **This is an assumption of the tool:** an entry pointer is based on one object. LangRef lets the result of an `inttoptr`
    be based on each pointer that contributes to its value, so a caller could pass a pointer that reaches two objects with a
    gap between them. The tool assumes that this does not occur for an entry register.
  - The new side can read each byte between two old accesses, with a load that is not volatile and not atomic.
  - The new side can write such a byte only if at least one store is among all old accesses through this pointer that the old
    side executes. This store can be at any place: loads at `%p` and `%p + 3` and a store at `%p + 8` permit a write at
    `%p + 1`. **This is an assumption of the tool and not a sentence of LangRef:** an allocated object is writable as a whole
    or not at all. So if the old side writes one byte of an object, a counterexample cannot depend on a missing write
    permission for another byte of it. The only read-only memory that LangRef defines is a global `constant`, and that is a
    complete variable. The attribute `writable` speaks only about the first bytes of a pointer argument.
  - A wrong value, a changed byte, and an access before the first or after the last old access are still `REFUTED`. If
    the value is right, the result is `UNKNOWN`, because the claim of a proof is for each memory.
  - A pointer of address space 6 has the object of its entry register, through `COPY` and `G_PTR_ADD`. Its index has 32
    bits. LangRef permits an object of at most half of the index range, so two accesses of the old side that are farther
    apart, for example because an address wraps at 32 bits, give no counterexample. This is also true if the accesses are
    adjacent, and if both sides return. A single access has no such limit: if its address is a sum that wraps, the same
    sum of the pointer in address space 4 is another address, and this is a counterexample.
  - The model of floating-point operations with memory or blocks does not know this limit. So it does not search for a
    counterexample if the old side has two or more accesses through one pointer of address space 6. A wrong new side is
    then `UNKNOWN` and not `REFUTED`. The proof does not need the limit, so `PROVED` is possible.
  - For a function with an access in address space 6, the search finds only executions in which the new side returns. The
    exception is a kernel or a shader that accesses the stack. So without this exception, a wrong new access outside the
    bytes of the old side is `UNKNOWN` if its value is not used.
  - **Known wrong answer (W68): the old side reads through a `G_ADDRSPACE_CAST` from address space 6.** The rule does not
    follow the cast, so an access through it is not in the group of the pointer. One such access of the old side is sufficient:
    a new read between it and another old access can still be `REFUTED`, although it is permitted. The limit of 32 bits
    is also not applied to this access. The same is true if the pointer goes through `G_PTRTOINT` and `G_INTTOPTR`.
- **A load on one side only.** A load has undefined behavior if its address has no
  permission or a wrong alignment. In a function with one block and without a store, a
  new version that adds an ordinary load is `REFUTED`, also if nothing uses the value.
  It can be `PROVED` if the old version loads the same bytes before. A new version that
  removes the load can be `PROVED`. There is no verdict if the load is volatile or
  `dereferenceable`, or if the function has more blocks.
- **A load on one side only, in a function with a store.** If one side has no load, the result is `UNSUPPORTED`. If the old
  version already loads from the same address, and the store is not the last operation before the end of the function, an
  additional load of the same bytes can be `REFUTED`, for example if the new version returns the value that the
  store wrote and the old version returns the value from before the store. A correct pair of this form is usually `UNKNOWN`. An
  additional load from a different address is `UNSUPPORTED`. This limit is not for a load that only
  becomes wider (see the item above).
- **A store on one side only.** A store to memory of the caller is an effect. In an AMDGPU function with one block and
  without a load, a change that removes, adds or moves an ordinary store to address space 1 is `REFUTED` if an exit register
  or a final byte can differ. In the counterexample, each access of both sides has its permission and its alignment. The
  values of the live-ins and the results must be in VGPRs. If the final bytes are always equal, for example because a later store
  overwrites the removed one, the result is `UNKNOWN`. An added store that is wrong only because its address can be
  invalid is also `UNKNOWN`. A function with a stack object is `UNSUPPORTED`.
- **Loops and branches.** Both sides must have blocks that agree. A pass that
  changes the control flow usually gets no verdict. A function with floating-point operations has
  [separate limits](#floating-point-functions-with-blocks-loads-or-stores).
- **Instruction selection.** AMDGPU and AArch64 have a small number of patterns that
  compare generic MIR with selected instructions. RISC-V has none. For AArch64, another function with selected instructions is
  `UNSUPPORTED` with the reason `unsupported AArch64 selection or physical register boundary`. An example is code for a CPU without the
  feature `fullfp16` that changes each lane of a `<4 x f16>` to `f32`, rounds it with `G_FRINT` and changes it back.
- **Register bank selection on AMDGPU.** The model of a function is about one active lane. A register with the bank `VGPR` or `VCC`
  has a value for each lane. A register with the bank `SGPR` has one value for the wave, so the tool must see that each lane calculates
  the same value. An instruction can have a result with the bank `SGPR` only if it obeys two conditions:
  - Its operation is in a closed list. The list has literals, `COPY`, conversions of the bits, `G_SELECT`, many integer operations, `G_FNEG`
    and `G_FABS`. The result of these operations has one value for the wave if each operand has one. Also in the list are `G_FPEXT`,
    `G_FCANONICALIZE`, `G_FSQRT`, `G_FCMP`, `G_FCEIL`, `G_FFLOOR`, `G_INTRINSIC_TRUNC`, `G_FMA`, `G_FMAD`, `G_FMINNUM_IEEE` and
    `G_FMAXNUM_IEEE`. They read the register `MODE`, which has one value for the wave, and the two functions must have the same denormal mode.
    Other floating-point operations, for example `G_FADD`, are not in the list. For another operation the reason is `SGPR result of an
    operation that is not known to be uniform`, with the name of the operation. An example is `llvm.amdgcn.workitem.id.x`, which has another
    value in each lane. Some right functions are refused too, because the list has only operations that real functions need, and near forms of
    them. Examples are `G_SMULH` and `llvm.amdgcn.groupstaticsize`, which has one value for all lanes.
  - Each register operand has the bank `SGPR`, or it has no bank and its one definition is `G_CONSTANT` or `G_FCONSTANT`. So a `COPY` from
    `VGPR` to `SGPR` is `UNSUPPORTED`. A `COPY` of a literal to a register without a bank is not a literal.

  The instructions that read one lane for the wave are `llvm.amdgcn.readfirstlane`, `llvm.amdgcn.readlane`, `G_AMDGPU_READANYLANE` and
  `G_AMDGPU_COPY_SCC_VCC`. They have their own conditions. Only the value that they read can be different in each lane. The number of the lane
  in `llvm.amdgcn.readlane` must be a `COPY` of a physical SGPR. The rule is about each instruction of the input. It also applies if the
  result has no use, and if the operand is undefined: an undefined `VGPR` value can be different in each lane. The rule does not depend on the
  property `RegBankSelected`. If one register of a function has a bank or a class, a register without them can be different in each lane.
  Selected functions have their own model, which has no `SGPR`.
  - **Physical SGPRs, also without banks.** A physical SGPR has one value for the wave, but the claim is about one lane. So a function is
    `UNSUPPORTED` if it writes a value that can be different in each lane to a physical SGPR, for example with `$sgpr0 = COPY %x`. Such a
    value comes from a register that is not an SGPR, for example `$vgpr0`, from an access to memory, from an intrinsic or a target instruction
    that is not in the list, from `G_IMPLICIT_DEF`, also after `G_FREEZE`, or from a `G_PHI` if a branch uses such a value. The tool follows
    the value through the other registers. An example of the reason is `the uniform register SGPR0 gets a value that can be different in each
    lane: it depends on G_LOAD at MI #2`. After a branch on such a value, a write of a physical SGPR in another block than the first is
    refused too. The outputs of `S_SETPC_B64` are not a condition of a branch.
    A load counts also if its address is uniform, because another agent can write between the accesses of two lanes. So some
    right functions are refused. The high bits of `G_ANYEXT` are not such a value. The IR translator makes `llvm.amdgcn.readfirstlane` before
    it writes a return value to an SGPR. This rule permits that form, but the function can still be `UNSUPPORTED` because of another limit.
    There is one difference to a function with banks. There, only the operations in the list above can write an SGPR. Here, each generic
    operation can do it if all its operands have one value for the wave, for example `G_ROTL`. `G_ADDRSPACE_CAST` and each operation with a
    memory access or a side effect in LLVM cannot.
  - **Pointers with a bank.** The bank rule is the same for a pointer. A pointer, or a vector of pointers, can have the bank `SGPR` or `VGPR`.
    The item **Pointers** above gives the address spaces and the widths. These operations have a model: `COPY`, `G_BITCAST` (also to
    another address space), `G_CONSTANT`, `G_INTTOPTR`, `G_PTRTOINT`, `G_PTR_ADD`, `G_PTRMASK`, `G_SELECT`, `G_ICMP` with `eq` or `ne`,
    `G_MERGE_VALUES`, `G_UNMERGE_VALUES`, `G_BUILD_VECTOR`, `G_CONCAT_VECTORS` and `G_EXTRACT_VECTOR_ELT`. The limits are:
    - `G_PTRTOINT` and `G_PTRMASK` are not in the closed list, so their result must have the bank `VGPR`.
    - `G_ICMP` with another predicate, `G_ADDRSPACE_CAST`, `G_ASSERT_ALIGN` and `G_INSERT_VECTOR_ELT` of a pointer are `UNSUPPORTED`. So are a
      `G_FREEZE` of a pointer and an undefined pointer.
    - A function with a load, a store or an atomic operation cannot have a vector of pointers. The reason is `unsupported pointer vector`.
  - Loads, stores and sequential atomic operations are supported in functions with one block. `PROVED` says: for each active lane, the
    new results and the new memory refine the old ones. The other lanes are other agents, see [the assumptions](#assumptions-behind-a-proved-result).
  - The address of a load with a `VGPR` result can have the bank `SGPR` or `VGPR`. With `SGPR`, each lane reads the same address.
    A 64-bit pointer can come from a `COPY` of two SGPRs, for example `$sgpr0_sgpr1`, or from a `G_MERGE_VALUES` of two words.
    A 32-bit pointer can come from one SGPR.
  - The address and the value of a store can have different banks. Each active lane does its own store with the values of this lane.
    The same is true for the address and the values of an atomic operation with a `VGPR` result.
  - A load or an atomic operation with an `SGPR` result is `UNSUPPORTED`, with the reason `SGPR result of a memory access`. It accesses the
    memory one time for the wave. The model has no statement that this is equal to the access of each lane. The rule includes each
    result of the instruction: the success bit of a compare-exchange operation, and the new address of an indexed load.
    It also refuses a right load from an address that is equal in all lanes.
  - Also `UNSUPPORTED`: an instruction that reads one lane (the four in the list above) in a function with a memory access, a workitem ID,
    and more than one block.
    An atomic operation together with `G_FREEZE`, `G_ANYEXT` or an intrinsic that reads another lane is also `UNSUPPORTED`. The reason
    names the two instructions. Exception: a `G_ANYEXT` is permitted if only atomic operations use it and they do not read its high bits.
  - An [operation without a given meaning](#operations-without-a-bit-exact-meaning), for example `G_FSIN`, is not in the closed list, so its result
    must have the bank `VGPR`. An operation that can have a side effect is `UNSUPPORTED` in a function with register banks.
  - One form can have a load with an `SGPR` result: the two functions start with the same loads and end with one store. The address space must
    be 1 or 4. The claim is then about each value that the loads can give, so it assumes nothing about another lane or thread. This form can
    also have a `G_FMUL` in an `SGPR`.
- **Register bank selection on AArch64.** The new side can have the property `RegBankSelected` that the old side does not have, if both
  sides are `Legalized`. A register bank says where the bits are, and the value keeps the width of its type. So a bank has no effect on the
  claim, and a `COPY` between two banks is a copy of the bits. The tool accepts `GPR` for one scalar or pointer of at most 64 bits, and `FPR`
  for a scalar, a pointer or a vector of at most 128 bits. For a vector in `GPR`, a larger value, the bank `CC` and a register class the
  reason is `requires integer LLT and modeled bank`. A type without a model has the same reason in each bank, for example the scalar `f128`.
  For each other difference of the properties the reason is `the two sides have different machine function properties`.
  - `PROVED` is about the values. It does not say that the instruction can have its operands in these banks. For example, an integer `G_ADD`
    with its result in `FPR` can be `PROVED`, and instruction selection can fail on it.
  - A function with one block and one load on each side has a model. If the function only returns the loaded value and only the banks change,
    the verdict is `PROVED`. A wrong change of the value is `REFUTED`. With an operation after the load, a right pair can be `UNKNOWN`,
    for example a `G_ADD` of the loaded value to itself.
  - Most functions with two loads, more than one block or floating-point arithmetic have no profile for AArch64, with or without banks. So
    they are `UNSUPPORTED` here too. The reason is often `requires single-block effect-free SSA`.
- **`RUN` lines.** `pass`, `--mir-checks`, `--pr` and `review` read the `RUN` line but
  do not start a shell. They accept a fixed list of `llc` options and at most
  256 jobs. A different `RUN` line is an error, or a skipped test in a PR.
- **`gmir validate`.** Only little-endian AArch64 with 64-bit integral `p0`.
- **`gmir verify --pr`.** Only changed `.ll` and `.mir` files below
  `llvm/test/CodeGen/`. If a PR changes only C++ code or TableGen files, there
  is nothing to compare and the result is `UNSUPPORTED`. The builds of LLVM
  need Linux and `bubblewrap`.
- **Time.** Lean has 90 seconds for each claim by default. The option
  [`--lean-seconds`](reference.md#limits-of-a-search) changes this limit. A vector function inside
  the limits can use this time two times, for a proof and for a counterexample,
  before the result is `TIMEOUT`. A function outside the limits gets `UNKNOWN`
  immediately, for example with the reason `rule interface limit` or
  `poison case split limit`. `GMIR_LEAN_SECONDS` can decrease the default of 90
  seconds but cannot increase it.

### Facts of the LLVM IR part

A MIR file can have an LLVM IR part. The IR function can state facts that the
MIR body does not show. The claims do not use these facts, with the exceptions
in this table:

| Fact | What the tool does |
| --- | --- |
| Target, CPU, features, data layout | LLVM reads them for the machine function. The claim depends on them. An AMDGPU function with both `+wavefrontsize32` and `+wavefrontsize64` is `UNSUPPORTED`, because LLVM selects no code for it. |
| Calling convention | The two sides must have the same one. If not, for example `amdgpu_kernel` and `amdgpu_cs`, or `fastcc` and no convention, the function is `UNSUPPORTED`, and the reason names both. This is also true with `--interface`. |
| `denormal_fpenv`, `"amdgpu-ieee"`, `"amdgpu-dx10-clamp"`, `strictfp` | The floating-point profiles read them and refuse an environment that they do not support. |
| `vscale_range` | The profile for a scalable vector refuses it. |
| An integer or floating-point result narrower than its return register, without `zeroext` or `signext` | A counterexample must show a difference in the bits of the IR type. If the old side has a choice, such as the high bits of `G_ANYEXT`, the kernel checks this for each choice. If the two sides return integers of different widths, the smaller width counts. For another narrow result, such as a structure, the fact is open. |
| Two result types that are different and not both integers | The function cannot be `REFUTED`. |

Each other fact is **open**, unless the tool has a reason why the fact cannot
make a counterexample wrong. An open fact has these effects:

- **The function cannot be `REFUTED`.** The input of the counterexample can
  violate the fact, or the caller cannot see the difference. The verdict is
  `UNKNOWN`, and the reason names the fact. Examples are `dead_on_return`,
  `range`, `nonnull`, `align`, `dereferenceable`, `noalias`, `noreturn`, an
  attribute that the tool does not know, and `!range` or `!noalias` on a memory
  access. The section [The body of the IR function](#the-body-of-the-ir-function) lists the open facts of the body.
  A load is also open, unless the caller can select the bytes (see
  [below](#loads-and-the-objects-of-the-llvm-ir)). `null_pointer_is_valid` is open if a side has a memory access.
  `"amdgpu-flat-work-group-size"` with a range smaller than 1 to 1024, and
  `"amdgpu-max-num-workgroups"`, are open if a side reads an input register
  that can have a workitem or workgroup number.
- **The function can be `PROVED`.** The proof is for each input and for each
  observation, so it uses no such fact. There are two exceptions, and in both
  the verdict is `UNKNOWN`. The same is true for `LICENSED`.
  - Only the new side has the fact. Then the two sides have different premises. This is also true for a fact that is harmless
    for a counterexample, such as `noundef`, `nounwind` or a flag of an IR instruction. Only these say nothing about the
    behavior: `inreg`, the denormal mode, the attributes that select the target, and the attributes that only control later passes,
    the frame or the code size.
  - The new side has a fact that the tool cannot compare with the facts of the
    old side, also if the text is the same. Metadata of a memory access, such as
    `!range !0`, is always such a fact: the number is not the meaning, and the
    text does not say which access has it. Function metadata, `llvm.assume`, a metadata kind of an instruction such as `!nonnull` and an attribute with a named type, such as `byval(%S)`, are such facts if the LLVM IR of the two sides is
    not the same text. For each other fact in the body, the tool compares the two bodies. The function can be `PROVED` if they
    are equal, also with other numbers of the metadata nodes. The comparison includes everything that the body refers to:
    types, global variables with their initial value, called functions with their attributes and their body, aliases, metadata and the data
    layout. Two bodies with different names of values or blocks are not equal.
- The field `irFacts` of the function in the report lists the facts of each side that change the verdict. An entry is open, with two
  exceptions, which a counterexample can state: a fact of the result, and `an access through a pointer that can be null` or a call of it
  for an argument of the function. If the claim has a place for the fact, a counterexample is possible. The field does not list the loads
  that only prevent a counterexample, or the facts that only prevent a proof.

#### The body of the IR function

The machine code is the program, and the claim is about it. The tool reads only these parts of the IR body:

| Part of the body | What the tool does |
| --- | --- |
| A call of an intrinsic | Open, for example `llvm.assume`, unless the tool has a reason. The harmless intrinsics are: integer, floating-point and vector operations that LLVM translates to one instruction with all operands, `llvm.memmove`, `llvm.memset`, `llvm.expect`, debug and profile data, `llvm.lifetime.start` and `llvm.lifetime.end` in [one form](#the-lifetime-of-an-alloca), `llvm.trap`, `llvm.ubsantrap`, `llvm.looptrap`, `llvm.debugtrap`, `llvm.amdgcn.endpgm`, `llvm.fake.use`, `llvm.sideeffect`, `llvm.donothing`, and the target intrinsics with a model |
| `llvm.memcpy` and `llvm.memcpy.inline` | Open. The two ranges must be equal or have no common byte, and the loads and stores of the machine code do not show this. |
| `llvm.abs`, `llvm.ctlz` or `llvm.cttz` with the flag for poison, `llvm.ushl.sat` or `llvm.sshl.sat` with an amount that is not a small constant, `llvm.vector.extract` and `llvm.vector.insert` | Open, because the result is poison for some inputs |
| A branch to a block that ends in `unreachable` | Open. The AMDGPU form is the call `llvm.amdgcn.unreachable`. |
| A branch or a `switch` | Open, unless the tool can show that the condition is defined for each input |
| `load`, `store`, `cmpxchg`, `atomicrmw`, and an intrinsic that accesses memory | Open, unless the tool can show that the pointer is defined and, in address space 0, that it is not null (see below). For an argument, a counterexample can state this. For `cmpxchg` and `atomicrmw` the other operands must also be defined. The size, the alignment and the object of the address are the subject of [the next section](#the-size-and-the-alignment-of-an-access). |
| `udiv` and `urem` | Open, unless the divisor is a constant that is not zero |
| `sdiv` and `srem` | Open, unless the divisor is a constant that is not zero and not -1 |
| `ret` in a function with a `noundef` result | Open, unless the tool can show that the value is defined |
| The length of `llvm.memset` and `llvm.memmove` | Open, unless it is a constant. A length of zero has no access. |
| A call through a pointer, or of a function with `extern_weak` linkage | Open, unless the tool can show that the pointer is defined and, in address space 0, that it is not null. An undefined weak function has the address zero. |
| A call of a function with a body in this file, or of an alias | Open. The body can have undefined behavior or no end, and the tool does not read it. |
| A call with another type or calling convention than the function, inline assembly, and an operand bundle that is not `deopt` or `convergencectrl` | Open |
| `alloca` with a variable size | Open |
| Arithmetic, comparisons, casts, `getelementptr`, `phi`, `select`, `freeze`, `fence` and the operations on vectors and aggregates | Harmless. If the result can be `poison` or `undef`, the instruction that needs a defined value is open. |
| Each other instruction, for example `indirectbr`, `invoke`, `callbr`, `va_arg` and the other terminators for exceptions | Open |
| Metadata of an instruction | Open, for example `!nonnull` or `!range`, with the exceptions in the list of harmless facts |
| `!amdgpu.no.fine.grained.memory` and `!amdgpu.no.remote.memory` | Harmless for a counterexample if the address is an argument in address space 0 or 1, also with a `getelementptr`, and the argument has no attribute such as `byref`. They prevent a proof if only the new side has them. Open for each other address. See [the kind of the memory](#the-kind-of-the-memory). |
| An attribute of an argument of a call, also in the declaration of the called function | Open, for example `nonnull`, `range`, `nofpclass`, `align` or `dereferenceable`. `noundef` is harmless if the tool can show that the value is defined for each input. The attributes that select the register or limit only the called function are harmless: `inreg`, `zeroext`, `signext`, `noext`, `elementtype`, `immarg`, `captures`, `noalias`, `nofree`, `readnone`, `readonly` and `writeonly`. |
| An attribute of the result of a call | Open, except `range` on `llvm.ctlz`, `llvm.cttz` and `llvm.ctpop`. `noundef` is harmless for a call of a function that has a name and no body in this file, and for an intrinsic if the tool can show that the result is defined for each input. So it is open for an indirect call. |
| A call in a function with `willreturn` | Open, if the called function has no `willreturn` or is not known. An execution that does not return, for example because of `llvm.trap`, has undefined behavior. |
| A loop in a function with `mustprogress` or `willreturn`, or with the option `llvm.loop.mustprogress` | Open, also if the machine code has a loop. The tool does not know if it is the same loop. |
| A body with only `unreachable` | Says nothing if the two sides have it, because many MIR files have such a body. It is open if only one side has it. |
| Flags such as `nuw`, `nsw`, `exact` and `inbounds`, fast-math flags, the other attributes of a call, `!noundef`, `!tbaa`, `!alias.scope`, `!noalias`, `!invariant.load`, `!llvm.access.group`, `!mmra`, `!amdgpu.uniform`, and an `!llvm.loop` with more than hints | Harmless for a counterexample. They prevent a proof if only the new side has them. |

These rules have two exceptions. A block that no branch goes to says nothing. After a call that does not return, such as `llvm.trap`, undefined
behavior and `unreachable` in the rest of the block say nothing.

The tool can show that a value is defined in these cases:

- It is an argument, a constant without `undef` and `poison`, the address of a global variable or of an `alloca`, or the result of `freeze`.
- It is a load through an argument, and no instruction that writes to memory can execute before it. Such an instruction is before the load in its block,
  or in a block from which the block of the load can be reached, also through the edge of a loop. A `fence` and a call that can write to memory are also
  such instructions. A volatile or ordered load does not count. The type is a scalar or a vector that fills its bytes. The local
  and private memory of a kernel or a shader does not count, because its first bytes are undefined.
- It is the result of an operation that cannot give `poison` for defined operands, and each operand is defined. A flag such as `nuw` or `inbounds`, a shift by
  an amount that is not a small constant, `fptosi`, `fptoui`, `addrspacecast`, and the result of a call of another function do not satisfy this.

If the tool can show that the value is defined, the instruction that needs it is no fact at all. So it does not prevent a proof either if only the new
side has it.

The tool can show that a pointer in address space 0 is not null in these cases:

- It is the address of an `alloca` or of a global variable or function. A symbol with `extern_weak` linkage or an absolute symbol can have the address
  zero, so it does not count, and neither does an alias.
- It is a `phi`, `select`, `freeze` or `bitcast`, and each pointer that it can select is one of these. For `freeze`, the tool must also show that
  the operand is defined.

Each other pointer can be null, for example a loaded pointer, or the result of `inttoptr`, `extractvalue` or an intrinsic. An access through it is open.
For an argument, and for `getelementptr` of an argument with a constant offset and without flags, the counterexample states that the argument and the
address are not null. LLVM says that the result of `getelementptr` is based on its operand, and that a null pointer has no object.
LLVM says that an access through a null pointer is undefined behavior only in address space 0, and not in a function with `null_pointer_is_valid`. In each
other address space, for example 1, 3 and 5 of AMDGPU, a pointer with the value zero is a permitted input.

If the IR body and the machine code do not agree, for example because the body has a call of `llvm.trap` that the machine code does not have, the
verdict is about the machine code.

An attribute about memory or calls, such as `readonly`, `memory(none)`, `noalias` or `nosync`, is a premise for the effects of the IR body too. So it is
open if the machine code or the IR body of that side has an effect that it limits. An access to an `alloca` of the function does not count for the body.
Some intrinsics access memory that the function cannot name (`inaccessiblemem` in LLVM). So `memory(none)` is open if the body calls, for example,
`llvm.trap` or `llvm.amdgcn.s.barrier`. The five calls that only select the lanes of a wave, such as `llvm.amdgcn.if`, do not count.

#### The kind of the memory

On AMDGPU, two metadata kinds say which memory an access does not reach (AMDGPUUsage). `!amdgpu.no.remote.memory` excludes host memory and the memory
of another device. `!amdgpu.no.fine.grained.memory` excludes fine-grained memory. The claim has addresses and bytes, and it has no kind of memory.

- A counterexample says that some execution is different. The caller selects the memory of its pointers. So it can use coarse-grained memory of the same
  device, with the same addresses and bytes, and the two facts are true in that execution.
- This reason does not apply to a global variable, because the loader selects its memory. It also does not apply to a `byref` argument, to a pointer that the
  function loads, or to another address space. There the facts are open.
- The facts are also open for a `select` or `phi` of two arguments, for a `freeze` of an argument and for a cast of an argument from one address space
  to another. The same reason applies to these forms, but the tool does not examine them.
- A proof says something about each execution. So the facts prevent a proof if only the new side has them.

#### The size and the alignment of an access

An access has undefined behavior if the address does not have its alignment, or if one object does not have all of its bytes. The machine code can show
nothing of it, because the compiler can remove the access. The tool uses the address of the access in the IR body:

| Address | What the tool does |
| --- | --- |
| A global variable or an `alloca` with a constant offset | Harmless, if the object has all bytes and the alignment, and the access is not a store to a `constant`. Else open. No machine code is necessary. |
| A `phi`, a `select` or a `freeze` of addresses | Each of them must follow this table. |
| A global variable or an `alloca` with a variable offset | Open, also if the machine code has the access. The claim has no object with a size. |
| An argument, a loaded pointer, or a constant or variable offset from one of them | The caller selects the object, so its size is no premise. One byte with the alignment 1 is harmless. For 2 to 16 bytes with the alignment 1 in address space 0, a counterexample states that no byte has the address zero, if the address is an argument with a constant offset. Each other access is open, unless the old side has an equal access in its machine code. |
| Each other address, for example a constant one such as `null`, or a scalable size | Open |

The machine code of the old side has an equal access if all of this is true:

- Its memory operands name the same IR value (`into %ir.p`), after the constant offsets, with the same address space and direction. Together they have all bytes
  of the access, and one of them shows the alignment. For `G_MEMCPY`, `G_MEMMOVE`, `G_MEMSET`, `G_BZERO` and the inline forms, the size is the length of the
  operation, because LLVM gives their memory operands the size of one byte. The length must be a constant that is not zero.
- They are in the first machine block and the address is an argument, or they are in the only machine block that comes from the IR block of the access
  (`bb.1 (%ir-block.3)`).
- The claim has the accesses of each instruction with these operands. This is possible for the sequential model of memory and for floating-point functions
  with loads or stores, but not for a claim with a volatile access.

Then the model excludes the same addresses, because in a counterexample each access of the claim that the old side executes has a permitted and aligned
address. The new side is not
sufficient: a counterexample can be an input for which only the new side has undefined behavior. If the two IR bodies are not equal, an access of the new body
also needs an equal access in the old machine code, and only an argument has the same meaning in the two.

For a proof, the target side needs the equal access in its own machine code. If it does not have it, the two bodies must be equal.

**The tool trusts the names.** It does not check that the address register of the machine access has the value that the memory operand names, that the machine
block does the work of the IR block that it names, or that the branches of the two are equal. If the old machine code contradicts its own IR body in one of
these, a `REFUTED` result can have an input that the IR excludes.

These frequent forms of the IR body prevent a counterexample, although the behavior of the function is defined:

- a variable index into a global variable or an `alloca`
- an access to an `alloca` through a cast to another address space, for example to a flat pointer of AMDGPU
- an `alloca` with `llvm.lifetime.start` and `llvm.lifetime.end`, if it does not have the form below
- a block operation with a variable length

#### The lifetime of an `alloca`

A store to an `alloca` outside of its lifetime has undefined behavior. The calls of `llvm.lifetime.start` and `llvm.lifetime.end` are harmless if all of
this is true for each `alloca` of the function:

- It has one start and one end, in the same block. The block is not on a cycle.
- Each load and store of it is in this block, after the start and before the end.
- Its address goes to nothing else. Only constant offsets are permitted. A call, a `phi`, a `select`, a cast or a store of the address is not.

In each other function with one of these calls, they are open.

#### Loads and the objects of the LLVM IR

A counterexample selects the bytes that a load reads. This is correct only if the caller can give them. The tool takes the IR
value of the memory operand (`from %ir.p`, `from @g` or a constant expression) and finds the object that it points into, through
`getelementptr` and casts.

| Object | A function with this load can be `REFUTED` |
| --- | --- |
| An argument of the function | Yes |
| A global variable that is not a constant and that other modules can write | Yes |
| An `alloca` | Only if a store to the same address register comes before the load, in a function with one block |
| A constant | No. The module has the bytes. If the two sides have different modules, the function can also not be `PROVED`. |
| A global variable with `internal` or `private` linkage | No. LLVM can find each value that the module stores in it. |
| Each other IR value: a loaded pointer, the result of a call, a `phi` or a `select` | No |
| The constant pool, a jump table or an object of the target | No |
| No IR value | No, if the IR function has an instruction that reads memory. If it has none, for example because its body is only `unreachable`, the IR says nothing about the load, and the answer is yes. |

A file without an IR part has no IR function with the name of the machine function. This is an open fact, so none of its
functions can be `REFUTED`.

A counterexample can **state** some facts of the old side. Then the kernel checks
that the old side keeps the facts for the inputs of the counterexample
(`Program.Keeps` in `GMIR/ResultFacts.lean`):

| Fact | What the old side must do in the counterexample |
| --- | --- |
| `range`, `nonnull` and `align` on a result in one register | Return a value that satisfies the fact, or poison |
| `noundef` on a result in more than one register | Return only defined registers |
| `willreturn` and `mustprogress`, if the control flow has a cycle | Return, or have undefined behavior |

A counterexample can also state a fact of its inputs (`EntryContract.NotNull` in `GMIR/EntryContract.lean`). If the body has an access through an
argument in address space 0, or a call of it, then no 64-bit pointer in the input registers is null. For an address with a constant offset, the pointer
plus the offset is also not zero. The claim does not know which registers have the argument, so the fact is about each place that the calling convention
permits:

- AArch64: each register that a side reads with 64 bits. This includes a D register, which cannot have the pointer. Only the C
  convention and `fastcc` have this place.
- AMDGPU: each two different registers of 32 bits, in the two orders. A read of 64 bits is a read of two registers, so its halves can be parts of two arguments.

The consequences are:

- A pair that differs only if these registers are zero is `UNKNOWN`, also if they do not have the pointer.
- If no side reads one half of the pointer, the caller can select it, and the fact says nothing about the other half.
- A `REFUTED` row has the field [`inputPremises`](reference.md) in the report if its counterexample states the fact. No other row has it.
- A proof does not use the fact. If only the new side has the access, or the two bodies are not equal, the function cannot be `PROVED`.
- The access stays open for each other calling convention, for example `coldcc` and `preserve_mostcc` on AArch64, for a kernel, for `byval` and similar arguments, for a function that reads an argument from the stack, for a target with pointers of
  another size, for each target but AArch64 and AMDGPU, for AMDGPU if a read of an input does not have 32 or 64 bits, for AArch64 if it has more than 64
  bits, and for each form of claim that has no place for the fact, for example with
  `--total`.

If each difference needs an old result that violates the fact, the verdict is
`UNKNOWN`, and the reason names the fact. The field `irFacts` also lists these
facts. This form of claim is available for the integer profiles without memory
access, without a choice of `G_ANYEXT` or `G_IMPLICIT_DEF` and without
`--total`. In each other profile the facts are open.

These facts are harmless, so a function with them can be `REFUTED`:

- `noundef` on an argument, because each physical live-in register is defined
- `noundef` on a result that is in one register, because a counterexample needs a
  defined old result. This is true only if the function has one block, no memory
  access, no call, no division, no intrinsic and no source of undefined bits
  (`G_IMPLICIT_DEF`, `G_ANYEXT`, an `undef` operand). In each other function the
  fact is open or stated.
- `zeroext` or `signext` on an argument that fills its register, and on a result
- a fact about memory, if no side has an access that it limits. An example is
  `memory(none)` or `noalias` for a function without a memory access.
- `willreturn` and `mustprogress`, if the machine code has no cycle and no call, and the body has no loop or call that
  the [table of the body](#the-body-of-the-ir-function) names as open
- `nounwind`, `nofree`, `norecurse` and `nosync`, if there is no call and no
  ordered access. For `nosync`, an ordered access is each of these: an atomic
  or volatile access, a volatile block operation, a fence, inline assembly, and a
  call of an intrinsic that LLVM does not define as `nosync`, for example
  `llvm.amdgcn.s.barrier`. The tool reads the machine code and the IR body.
  Five calls are an exception, because they only select the lanes of a wave:
  `llvm.amdgcn.if`, `llvm.amdgcn.else`, `llvm.amdgcn.if.break`,
  `llvm.amdgcn.loop` and `llvm.amdgcn.end.cf`
- in the body: the parts that the [table of the body](#the-body-of-the-ir-function) names as harmless
- attributes that only control later passes, the frame, the code size or the
  resources, for example `noinline`, `optnone` and `"frame-pointer"`

The private memory (address space 5) of a kernel or a shader ends with it. So
its final bytes are not an observation, and the claim of a counterexample states
this: the contract is `{frames := [], hidden := [5]}`. Loads from private
memory, undefined behavior of an access to it, the other address spaces and the
results stay observations. Two sides that differ only in the final private
memory get `UNKNOWN`. The claim of a proof still compares the private memory,
because a flat pointer can name the same bytes. In a profile without this form
of claim, for example one with volatile accesses, the fact is open. Each claim
about memory has the text of this contract, so evidence for memory from a version
without `hidden` does not replay. Make this evidence again.

The private memory of a kernel or a shader also begins with it, and its first
bytes are undefined. The claim gives them a value. So the function cannot be
`REFUTED` if a side loads private bytes that it did not write before. The tool
knows such a write only in a function with one block, with a `G_STORE` of at
least the same size to the same address register.

**Input registers without a fact.** The tool gives each physical input register
each value. The hardware or the ABI can give only some values, for example 10
bits for a workitem number, or an aligned pointer to the kernel arguments. If no
attribute of the function states the limit, the tool does not know it, and the
input of a counterexample can be a value that the hardware does not give. Read
the input of a counterexample if the body reads such a register.

A **module flag**, and an option in the recorded compiler commands of
`gmir offline`, can also change the machine:

| Fact | What the tool does |
| --- | --- |
| `amdgpu.xnack`, `amdgpu.sramecc`, `amdhsa_code_object_version`, `target-abi`, `float-abi`, `Code Model` and the limits for small and large data | They select the machine or its ABI. If the two sides have different values, or only one side has the flag, the two sides have different machines and each verdict is `UNKNOWN`. If the values are equal, the flag has no effect, because no generic opcode of the model depends on it. |
| Flags about debug data, linking, profiles, hardening of the return or the types of the source language, for example `wchar_size` and `PIC Level` | They have no effect. |
| Each other module flag | It is open. If the two sides have different values, each verdict is `UNKNOWN`. |
| The options `-amdgpu-xnack` and `-amdgpu-sramecc` | They have no effect if each recorded command has the same option, because one command makes both snapshots, so both sides have the same machine. Else each verdict is `UNKNOWN`. |
| Options that select or print the passes, and `-mcpu`, `-mattr` and `-mtriple` if the captured module has their value | They have no effect. |
| Each other recorded option, for example `-fp-contract=fast` | It is open. If only some of the commands have it, each verdict is `UNKNOWN`. |

No opcode of the model depends on the two target options:

- XNACK changes the reserved registers, the memory clauses and the hazards of
  selected code. The model has none of these.
- SRAMECC changes the unused half of the register of a D16 load. The model has
  no D16 load.

The field `machineFacts` of the function in the report lists the differences
between the two machines.

## Opcodes

Download the `opcode-matrix` artifact from a completed
[CI run](https://github.com/lialan/lean-gmir/actions/workflows/ci.yml)
or [generate the matrix locally](https://github.com/lialan/lean-gmir/blob/main/mir-infra/support/README.md#run-it).
Open `opcode-matrix.md` to see the results for each generic opcode and input form.
An opcode in the matrix can still give `UNSUPPORTED` if its type, its flags
or the other instructions are outside the limits on this page.

### Operations without a bit-exact meaning

There are two tiers of opcodes with a proof:

- **Full meaning.** The tool has a model of the result. It can prove a change
  of the operation itself, and it can find a counterexample.
- **Preservation only.** LLVM does not define the result bit for bit, or the
  result depends on a state that the tool does not model. The tool can prove
  that a change did not alter the operation, its operands or the use of its
  result. It knows nothing about the value.

In the preservation tier, a `PROVED` verdict holds for each possible meaning of
the operation. The report lists these operations in the field `opaque`, and
the theorem is `opaqueVerified`. This tier is available only for
[real LLVM MIR](#input-form-2-real-llvm-mir), and not for a rewrite file.

| Kind | Opcodes | What the tool can prove |
| --- | --- | --- |
| Function | `G_FSIN`, `G_FCOS`, `G_FTAN`, `G_FASIN`, `G_FACOS`, `G_FATAN`, `G_FATAN2`, `G_FSINH`, `G_FCOSH`, `G_FTANH`, `G_FSINCOS`, `G_FEXP`, `G_FEXP2`, `G_FEXP10`, `G_FLOG`, `G_FLOG2`, `G_FLOG10`, `G_FPOW`, `G_FPOWI` | The new code has the same application: equal opcode, type, flags and operand values. The change can remove an application without a use, move it, or replace two equal applications with one. |
| Approximate function | `G_FDIV`, `G_FREM` and `G_FSQRT` with the flag `afn` | The same as for a function. |
| Intrinsic of AMDGPU | `G_INTRINSIC` with `llvm.amdgcn.cos`, `exp2`, `fdiv.fast`, `fma.legacy`, `fmed3`, `log`, `rcp`, `rcp.legacy`, `rsq`, `rsq.clamp`, `sin` or `sqrt`, and a scalar type | The same as for a function. |
| Intrinsic of AMDGPU without its steps | `G_INTRINSIC` with `llvm.amdgcn.fract`, `fmul.legacy`, `div.scale`, `div.fmas` or `div.fixup`, and a scalar type | The same as for a function. These intrinsics have a [full meaning](#opcodes-of-amdgpu) with limits. This tier has them only if the function has no binding with the full meaning. |
| Operation outside the limits of its model | `G_FLDEXP` and `G_AMDGPU_RCP_IFLAG` | The same as for a function. This tier has them only if the function has no binding with their model, for example `G_FLDEXP` of a value that can be a NaN, or `G_AMDGPU_RCP_IFLAG` on the old side. `G_AMDGPU_RCP_IFLAG` must be scalar. |
| Condition on an object | `G_PTR_ADD` with the flag `inbounds` | The new code has no such condition, or a condition of the old code: equal pointer type, entry pointer, base and offset. See the pointers in the [list of the limits](#input-form-2-real-llvm-mir). |
| Reduction with a free order | `G_VECREDUCE_FADD`, `G_VECREDUCE_FMUL`, `G_VECREDUCE_FMAX`, `G_VECREDUCE_FMIN`, `G_VECREDUCE_FMAXIMUM`, `G_VECREDUCE_FMINIMUM`, `G_VECREDUCE_FMAXIMUMNUM`, `G_VECREDUCE_FMINIMUMNUM` | The same as for a function. For the `FMAX` and `FMIN` forms, see also [vector reductions](#floating-point-reductions-and-g_fmodf). |
| Ordered effect | `G_READ_REGISTER`, `G_WRITE_REGISTER`, `G_READCYCLECOUNTER`, `G_READSTEADYCOUNTER`, `G_VASTART`, `G_VAARG`, `G_DYN_STACKALLOC`, `G_STACKSAVE`, `G_STACKRESTORE`, `G_PREFETCH`, `G_FENCE`, `G_TRAP`, `G_UBSANTRAP`, `G_DEBUGTRAP`, `G_MEMCPY_INLINE` (see [block copies](#block-copies-and-fills)), `G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS` (barriers of AMDGPU), `G_GET_FPENV`, `G_SET_FPENV`, `G_RESET_FPENV`, `G_GET_FPMODE`, `G_SET_FPMODE`, `G_RESET_FPMODE`, `G_GET_ROUNDING`, `G_SET_ROUNDING` | Both sides have the same effects with equal attributes and operand values, in the same order. |

For these operations:

- **A wrong change is `UNKNOWN` and never `REFUTED`.** A counterexample would
  depend on a value that the tool does not know. The reason names the opcodes.
- **The functions have no side effect** and do not read the floating-point
  environment. This is an assumption. It follows the default floating-point
  environment of LLVM. The result can be poison for each operand and each flag.
- **An intrinsic of AMDGPU** has the CPU and the floating-point mode of the function in
  its name, because the result depends on them. Both sides have the same CPU and the
  same mode, and no instruction between them changes the mode. This is also sufficient for a bit of the mode register
  that the name does not have, for example `FP16_OVFL` for `div.fixup` with `f16`. Each intrinsic in the
  table has no memory access, has no side effect and is not convergent.
- **The two treatments of an intrinsic are not in one claim.** If one `fract`, `fmul.legacy`, `div.scale`, `div.fmas`
  or `div.fixup` of the two sides is outside the limits of its full meaning, this tier has all of them on both sides.
  The two results of `div.scale` belong to one application, and the immediate operand is in its name.
- **A lowering to another operation is `UNKNOWN`**, for example `G_FLOG2` to
  `llvm.amdgcn.log`. The tool does not know how the two values are related.
- **The claim is about each entry state**, also with poison in a live-in register. So
  the row has no field `entryPolicy`.
- **One application does not become two.** LLVM permits a different NaN for each
  application, so a new duplicate is `UNKNOWN`.
- **A changed flag is `UNKNOWN`**, also when the change removes the flag. The
  same is true for a changed `mmra` annotation, which selects the address spaces
  that a fence orders.
- **A trap is not undefined behavior.** The change must keep it at its place.
  `G_TRAP` and `G_UBSANTRAP` do not return, but the tool also compares the code
  after them. The function needs a return instruction and an observed register.
- **A verdict does not say that a fence or a barrier is sufficient.** It says that
  the change kept it. The model has one execution context.

The result is `UNSUPPORTED` with a reason if the function also has one of these:

- more than one block
- a load, a store or a call
- a division, also with a constant divisor
- `G_FREEZE`, `G_IMPLICIT_DEF`, or an operation that reads another lane
- floating-point arithmetic together with an operation that can change the
  floating-point mode. These are the `G_SET_*` and `G_RESET_*` opcodes,
  `G_WRITE_REGISTER`, `G_INTRINSIC_W_SIDE_EFFECTS`, `G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS`, and an instruction that defines `$mode`.
- a write of the execution mask, or an intrinsic that is not a barrier and not in the table
- a physical register that an effect can read or change between its definition
  and its use
- an instruction symbol, `pcsections`, a CFI type, or alias or range metadata on
  one of these operations. This includes the two accesses of `G_MEMCPY_INLINE`.
- a stack object, or a frame that has objects of variable size. LLVM normally
  marks the frame of a function with `G_DYN_STACKALLOC` in this way, so such
  a function from a complete pipeline does not reach this tier.

### Opcodes of AMDGPU

These opcodes have a full meaning. The three columns are the function path of
[real LLVM MIR](#input-form-2-real-llvm-mir), a pair with a
[virtual interface](reference.md#functions-with-a-virtual-interface), and a
[rewrite file](#input-form-1-a-rewrite-file).

| Opcode | Meaning | Function | Interface | Rewrite |
| --- | --- | --- | --- | --- |
| `G_AMDGPU_FFBH_U32`, `G_AMDGPU_FFBL_B32` | The number of leading or trailing zeros, and -1 for the input 0. The operand has 32 or 64 bits, and the result has 32 bits. | yes | yes | yes |
| `G_INTRINSIC` with `llvm.amdgcn.sffbh` | The number of equal bits at the top of a 32-bit value, and -1 for the inputs 0 and -1. The result has 32 bits. Another width is `UNSUPPORTED`. | yes | no | no |
| `G_INTRINSIC` with `llvm.amdgcn.workitem.id.x`, `.y` or `.z` | The field of the input register that the function information gives. A number above the limit of the launch is poison. | yes | no | no |
| `G_INTRINSIC` with `llvm.amdgcn.wavefrontsize` | The number of lanes of a wave, 32 or 64, from the subtarget of the function. | yes | no | no |
| `G_INTRINSIC` with `llvm.amdgcn.fract`, `fmul.legacy`, `div.scale`, `div.fmas` or `div.fixup` | The value of the instruction that LLVM selects. | with limits | no | no |
| `G_AMDGPU_CVT_F32_UBYTE0` to `UBYTE3` | The selected byte of a 32-bit value as an unsigned number, converted to `f32`. The conversion is exact. | yes | yes | yes |
| `G_AMDGPU_RCP_IFLAG` | An approximate reciprocal of an `f32` value, with an error of at most 1 ulp. It is exact if the rounded reciprocal is 1. | new side only | no | no |
| `G_AMDGPU_MAD_U64_U32` | The 65-bit sum of a 64-bit value and the product of two 32-bit values: 64 bits and the carry. | yes | no | no |
| `G_AMDGPU_SMIN3`, `G_AMDGPU_SMAX3`, `G_AMDGPU_UMIN3`, `G_AMDGPU_UMAX3` | The minimum or the maximum of three integers of 16 or 32 bits. | yes | yes | yes |
| `G_AMDGPU_SMED3`, `G_AMDGPU_UMED3` | The median of three integers of 16 or 32 bits. | yes | yes | yes |
| `G_AMDGPU_FMED3` | The median of three `f16` or `f32` values. | with limits | no | with limits |
| `G_AMDGPU_CLAMP` | The value, limited to the range from 0 to 1. A NaN gives 0. | `gfx1250` only | no | no |

- The operands and the result are scalar. The one exception is `G_AMDGPU_CLAMP` on `<2 x f16>`.
- An instruction flag on an integer opcode, a byte conversion or `G_AMDGPU_CLAMP` gives `UNSUPPORTED`.
- **`G_AMDGPU_RCP_IFLAG`.** LLVM gives a limit of the error but not the result of the device. So a proof must hold for each
  result in the limit, and two instructions with one operand can have different results. If the operand or its reciprocal
  can be denormal, or if the operand is negative, zero or not finite, each result is possible. The report has the field
  `approximate`. There is no counterexample, so a wrong lowering is `UNKNOWN`. With the opcode on the old side, or with an
  instruction flag, the function has no such model. It can still be in the
  [preservation tier](#operations-without-a-bit-exact-meaning).
- **The device result of `G_AMDGPU_RCP_IFLAG` on `gfx1100` and `gfx1201` is implemented, and it is off.** So each CPU has the
  limit of 1 ulp above. The constant `UseDeviceReciprocal` in `mir-infra/gmir/ScalarOps.cpp` turns it on. It is off because its
  only source is the rocjitsu model, and no hardware measurement of each operand is known. The rest of this item is the
  behavior with the constant on. If the operand is the result of an integer conversion, the result is the
  one of the device. This meaning rests on the rocjitsu model of `V_RCP_IFLAG_F32`. `GMIR/DeviceReciprocal.lean` has a copy of the
  function, and `tests/machine/ReciprocalBridge.lean` proves that each lane of the modeled instruction has this value for each
  operand that is not a NaN. No proof connects the model with the device. The source of the model says that it reproduces each
  normalized reciprocal that was captured on a physical gfx1100 and a physical gfx1201. It does not say that the capture has each
  operand. Each of these results is also in the limit of 1 ulp. The report has the field `deviceResult` in place of `approximate`.
  Another CPU keeps the limit. The search for a counterexample has no rule for this result, so a wrong lowering is `UNKNOWN` here too.
- **The lowering of a division** (`G_UDIV`, `G_UREM`, `G_SDIV`, `G_SREM`) through the reciprocal. The proof is for all operands
  that the old side permits. The inputs of the function have defined values, and the report has the field `entryPolicy`.
  - An operation of at most 24 bits, and an operation of 33 to 64 bits: `PROVED` for each result of the reciprocal in the limit
    of 1 ulp.
  - An operation of 25 to 32 bits: `UNKNOWN`, and the reason names the device model as the missing premise. With the limit of
    1 ulp the lowering is not right. For example, 4294967295 / 16777217 is 511 in place of 255 if the reciprocal of 2^24 is
    1 ulp too large. With `UseDeviceReciprocal` on, the result is `PROVED` on `gfx1100` and `gfx1201`, and it is `UNKNOWN` on the
    other CPUs.
  - All divisions of one function must have the same width. The old side can have only these operations, `COPY`, `G_TRUNC` of an
    input and an extension of a result. If not, the result is `UNKNOWN`. `G_SDIVREM` and `G_UDIVREM` have no proof.
  - The theorems are for instructions without a flag. With a flag such as `nsz` or `nnan` on the new side they do not apply.
- **`G_AMDGPU_MAD_U64_U32`.** The model is `G_UADDO` of the third operand and the product of the two extended operands. The
  operands are scalar. An instruction flag gives `UNSUPPORTED`.
- **The floating-point intrinsics.** These limits are for the full meaning. A function outside them can still be in the
  [preservation tier](#operations-without-a-bit-exact-meaning), and its result is then `PROVED` or `UNKNOWN`. If the function
  is also outside the limits of that tier, the result is `UNSUPPORTED` with the limit of the full meaning as the reason.
  They need IEEE mode and preserved denormals for the type. `fmul.legacy` has only `f32`,
  and the others have `f32` and `f64`. The type `f16` has no full meaning. The CPU must be `gfx1100` to `gfx1103`, `gfx1200`,
  `gfx1201`, `gfx1250`, `gfx942` or `gfx950`, and for `fract` it can also be `gfx908`.
  `fract` and `fmul.legacy` can have the flags `nnan`, `ninf` and `nsz`. The `div` intrinsics can have no flag.
  A NaN result has the set of values that LangRef permits for the operation, and not the one value of the hardware. For
  example, `fmul.legacy` with exchanged operands is `PROVED`, but the hardware can select another payload for two NaNs.
  `div.scale` gives a NaN if an operand is a zero, or if the operand that it selects is a NaN. The hardware gives one negative
  NaN for a zero. The tool permits the two signs, the payload of zeros and the payload of each operand that is a NaN.
  If the new side has a constant in place of this NaN, only the positive NaN with a payload of zeros has a proof. Another
  permitted NaN is `UNKNOWN`.
  `div.fixup` is the division of its third operand by its second operand if this division has a NaN result. So the payload of its first
  operand, the quotient, is not in the set.
  Two values of these instructions are not known, because the AMD manuals and the rocjitsu model give different ones, LLVM states none,
  and there is no evidence of the hardware. No `PROVED` or `REFUTED` depends on them:
  - The condition bit, the second result of `div.scale`, if an operand is a zero, or if the denominator is an infinity or a NaN. The
    manuals give 0. The model uses the exponents of the operands and can give 1.
  - The result of `div.fixup`, if the quotient is a NaN and the two other operands are numbers that are not zero. The manuals give a NaN.
    The model gives an infinity or a zero.

  The tool knows that an operand is not in these classes only if it is a constant, also through a `COPY`, a `G_ZEXT` or a `G_BITCAST`. If
  such a value is possible, the intrinsic has no full meaning in the function, and the [preservation
  tier](#operations-without-a-bit-exact-meaning) applies: an equal intrinsic on the two sides can be `PROVED`, and a change of it is
  `UNKNOWN`. The result is `UNSUPPORTED`, also for an equal intrinsic, if the two sides do not read the same inputs or if the two files
  have different LLVM IR modules. This tier compares the intrinsic only in one module, because its value can depend on the attributes there.
  A `div.scale` whose condition bit has no use keeps its full meaning. Each instruction that reads the bit is a use, also if nothing reads
  the result of that instruction. So a correct change of the first result is `UNKNOWN` if the function has, for example, an unused
  `G_ZEXT` of the bit.
  The limits of the exponents in `div.scale`, its factors and those of `div.fmas`, the zero of `div.fixup` for a quotient that is too
  small, and the limit of `fract` below 1 follow the rocjitsu model. The text of the manuals is different there. This includes the
  condition bit: for the numerator `0x0d000001` and the denominator 1.0, a bit of 1 is `PROVED`, but the text of the manuals gives 0.
  The payloads that the target adds are an assumption: those of an intrinsic are the payloads of the generic operation that gives the
  NaN in the model. This is `G_FSUB` for `fract`, `G_FMUL` for `fmul.legacy`, `G_FMA` for `div.fmas` with a false condition, `G_FDIV`
  for `div.fixup`, and `G_FADD` for `div.scale`.
  The search for a counterexample does not have the scaled sum of `div.fmas`. So a wrong change of it is `UNKNOWN`.
- **The number of a workitem.** The limit of the launch must be one less than a power of two. Without an input register in the
  function information, the result is `UNSUPPORTED`. A launch gives no number above its limit, and 0 in the other bits of a
  packed register. A difference for another word is not a counterexample, and the result is `UNKNOWN`.
- **`G_AMDGPU_FMED3`.** For `gfx1250`, a function can have any three operands, but no flag on the instruction.
  An exchange of the first two operands is `PROVED` if one of these two is a constant number. It is `REFUTED` if the three
  operands are inputs, also with a NaN constant in place of an input: three NaNs give the payload of the first operand. Other
  changes of the order have no proof, and the result is usually `UNKNOWN`. Examples are an exchange of the first two operands when
  only the third one is a constant number, and a change of the place of the third operand.
  For the other CPUs, and in a rewrite file, the second and the third operand must be positive normal
  constants, and the third is not smaller than the second. If not, the reason is
  `expected positive normal floating bounds`. In a rewrite file, the first operand must also not be a signaling NaN, for
  example because of the flag `nnan`.
- `G_AMDGPU_READANYLANE`, `G_AMDGPU_COPY_SCC_VCC` and `G_AMDGPU_COPY_VCC_SCC` have support only in some functions after
  register bank selection.

The tool has no rule for these opcodes, and a function with one of them is `UNSUPPORTED`:
`G_AMDGPU_FMIN3`, `G_AMDGPU_FMAX3`, `G_AMDGPU_CVT_PK_I16_I32`, `G_AMDGPU_MAD_I64_I32`,
`G_AMDGPU_S_MUL_U64_U32` and `G_AMDGPU_S_MUL_I64_I32`. The same is true in a function for each
`G_AMDGPU_` opcode that this page does not name. LLVM does not say which result `G_AMDGPU_FMIN3` and `G_AMDGPU_FMAX3` have for a NaN.

### Bit counts

The result type of `G_CTPOP`, `G_CTLZ`, `G_CTTZ`, `G_CTLS` and of the forms with `_ZERO_POISON` must be able to hold the
largest possible count. For `G_CTPOP`, `G_CTLZ` and `G_CTTZ` this is the width of the operand. For `G_CTLS` and the
`_ZERO_POISON` forms it is the width minus one. For example, `G_CTPOP` of an `i32` value needs at least 6 result bits, and
`G_CTLZ_ZERO_POISON` needs at least 5. If the type is too small, the reason is `count result too narrow`. The
status is `UNSUPPORTED`. In a rewrite file, a literal operand
is permitted if its count fits.

### Truth values of more than one bit

LLVM lets the target decide which value a register of more than one bit has for "true".

| Place | Value for "true" |
| --- | --- |
| AArch64, scalar result of `G_ICMP` with more than one bit | 1, and 0 for "false" |
| AArch64, lane of a vector result with more than one bit | all bits are ones |
| AMDGPU, `i32` result of `G_FCMP` or `G_IS_FPCLASS` | 1, and 0 for "false" |
| AMDGPU, `i32` result of `G_ICMP` in an SGPR after register bank selection | 1, and 0 for "false" |

The driver makes this choice when it binds the comparison (`mir-infra/gmir/Binding.cpp`, the comment "vector comparisons
produce all ones"). The claim has the one-bit result and its extension, but Lean does not check the choice of the target.
For all other AMDGPU functions a `G_ICMP` result with more than one bit is `UNSUPPORTED`. A `G_SELECT` with
such a condition also has support only in some functions after register bank selection.
A [virtual interface](reference.md#functions-with-a-virtual-interface) has no target, so there each condition must be `i1`.

### NaN results

A floating-point operation that returns a NaN can return each NaN of this set. The sign is always free.

1. The quiet NaN with a payload of zeros.
2. The payload of an operand that is a NaN, with the quiet bit set.
3. The payload and the quiet bit of an operand that is a NaN, without a change. So the result can be a signaling NaN.
4. A quiet NaN with a payload that the target adds. LLVM does not list these payloads for AMDGPU, so a claim is for each
   possible list. The list of a commutative operation does not depend on the order of its operands. This is an
   [assumption of the model](#fast-math-flags).

If the operation changes the format, the payload is the one in the format of the result. The new side is correct
only if the old side permits each of its results. `G_FNEG`, `G_FABS`, `G_FCOPYSIGN` and `G_BITCAST` are not in this group:
they are bit operations, and only the first three change the sign bit. The definition is `NaNAllowed` in
`GMIR/FPSemantics.lean`.

**Assumption for AMDGPU.** If one instruction has equal operands in two lanes and its result is a NaN, the tool assumes
that the sign and the payload of the NaN are equal in the two lanes. LLVM does not promise this, because it permits each
NaN of the set for each execution. It matters in a function with register banks. A result in an `SGPR` is one value for the
wave, and a result in a `VGPR` is one value for each lane. The claim is about one lane, so it does not compare the NaNs of two
lanes. This pair depends on the assumption:

```
old:  %r:sgpr(f32) = G_FSQRT %x:sgpr(f32)     %v:vgpr(f32) = COPY %r
new:  %c:vgpr(f32) = COPY %x                  %v:vgpr(f32) = G_FSQRT %c
```

On the old side `%v` has the same NaN in all lanes. On the new side each lane executes `G_FSQRT`. The pair can be `PROVED`. In the other
direction the new side has one NaN for all lanes. The old side permits it in each lane, so that pair does not need the assumption.

### Integer to floating-point conversion

`G_SITOFP` and `G_UITOFP` round one time, to nearest with ties to even. The result is never a NaN. A number that is too
large for the format gives an infinity, for example 65520 as `f16`. A poison operand gives poison. The definitions are
`fromInteger` and `convert` in `GMIR/Conversion.lean`.

In a function these limits apply:

- The operand has at most 64 bits. If not, the reason is `unsupported integer conversion operand`.
- The result is `f16`, `bf16`, `f32` or `f64`. For AMDGPU, a 32-bit result can also have the type `i32` or `s32`, and it is an
  `f32` value.
- The function keeps the denormal values of the result format. If not, the reason is
  `requires typed IEEE conversion with preserved denormals`.
- For `bf16`, an operand of more than 24 bits cannot have a flag on the instruction.
- A conversion from a floating-point value to an integer and a `bf16` operation also need preserved denormals. If not, the reason is
  `requires preserved denormals for floating-point operation`. This applies also if the result does not depend on the mode.
- With `nneg` on `G_UITOFP`, a negative operand gives poison.

On AMDGPU, a function with one of these conversions, with `G_FPTOSI` or with `G_FPTOUI` can also have the integer operations
of a lowered conversion or division: `G_UMIN`, `G_MUL`, `G_UMULH`, `G_ASHR`, `G_UADDO`, `G_UADDE`, `G_USUBO`, `G_USUBE`, the
funnel shifts, the rotates, `G_AMDGPU_FFBH_U32`, `G_AMDGPU_FFBL_B32`, `G_AMDGPU_MAD_U64_U32` and the intrinsic
`llvm.amdgcn.sffbh`. They have the same meaning as in an integer function. `G_FLDEXP` is permitted if it has no flag and its
first operand is the result of an integer conversion, because this value is not a NaN.

The AMDGPU lowerings of a conversion between an integer of 33 to 64 bits and a floating-point value are `PROVED` for each
input: `G_UITOFP` and `G_SITOFP` to `f16`, `f32` and `f64`, and `G_FPTOUI` and `G_FPTOSI` from `f32` and `f64`. The old side
can have only these operations, `COPY`, `G_TRUNC` of an input and `G_ANYEXT` of a result, and no instruction has a flag. If
not, the result is usually `UNKNOWN`. A wrong lowering is `REFUTED` or `UNKNOWN`. If the function has two conversions to
`f16`, the proof uses the [entry contract](#poison), because one register holds the two results.

A conversion in two steps can have no verdict. For example, `G_UITOFP` from `i32` to `f64` with a `G_FPTRUNC` to `f32` is
`UNKNOWN` in place of one `G_UITOFP` to `f32`.

### Floating-point operations on `s16` of AMDGPU

An operation on `s16` or on a vector of `s16` has the format `f16` in real LLVM MIR for AMDGPU. The LLVM function
`getFltSemanticForLLT` gives the IEEE format of the width to each type `sN`, and the AMDGPU target uses the type `bf16` for
bfloat. These limits apply:

- No register of the two functions has the type `bf16`. If not, a cast can hide the format, and the reason is
  `requires typed floating-point operation` or a similar one.
- A `G_FCONSTANT` must have a `half` operand. For a `bfloat` operand the reason is
  `missing or mismatched floating constant format`.
- The type `i16` still names no format. The rule does not apply to another target or to a rewrite file.

A function with a floating-point operation can have at most 128 instructions in the model, and 512 with an integer conversion.
For AMDGPU the limit is 256 if the function has at most 24 floating-point operations, where each lane is one operation. Above
the limit the reason is `floating-point lane limit`. The limit is for the time of a proof.

### Indexed loads and stores

`G_INDEXED_LOAD`, `G_INDEXED_SEXTLOAD`, `G_INDEXED_ZEXTLOAD` and `G_INDEXED_STORE`
have the full meaning for [real LLVM MIR](#input-form-2-real-llvm-mir). Each one
is a `G_PTR_ADD` without flags and an ordinary load or store, so the split form and
the indexed form refine each other. The last operand selects the address of the
access: the base (0) or the new address (1).

A function with one of these opcodes can have more loads and stores, and each
address can be a computed value. A proof needs the same order of the accesses on both
sides. The result is `UNSUPPORTED` with a reason if the function also has a
floating-point arithmetic operation, `G_ANYEXT`, `G_IMPLICIT_DEF`, `G_FREEZE`, a volatile or
atomic access, or a load that leaves high bits undefined.

### Split and merged accesses

The tool compares one load or store with smaller accesses of the same bytes, in both directions (a split and a merge). It
also compares two loads with other lanes or another size, for example `s96` and `<3 x s32>`. It selects this form if all of
these conditions hold:

- Both functions have one block.
- One side has one load or one store. The other side has two or more accesses of the same kind, and each one is smaller. Or
  each side has one load, and the new load reads only bytes of the old load. On AMDGPU the new load can read the complete
  [aligned block](#input-form-2-real-llvm-mir) of the old load. Or each side has one store of the same bytes, and the stored values have
  different numbers of lanes, for example `s64` and `<2 x s32>`. Or each side has one store of the same
  bytes, and the old function has a `G_IMPLICIT_DEF`.
- Each address of these accesses is one pointer plus constants (`G_PTR_ADD`, `G_CONSTANT`). In a split the constants differ.
  With one load on each side they are equal, unless the two addresses are constants, for example 0 and 12. A `COPY` of an
  address between virtual registers is `UNSUPPORTED`.
- The usual model gives `UNSUPPORTED`.

The Lean kernel checks the rest with `dividedOK` (`GMIR/MemorySplit.lean`): the old side permits each byte, the old accesses
give the alignment of each new access, and each bit of a stored or returned value is equal. The old access also shows
that a new `nuw G_PTR_ADD` does not wrap.

Both functions can have `G_IMPLICIT_DEF` (`tiedOK` in the same file). Each use of a `G_IMPLICIT_DEF` reads its own arbitrary value.
Each bit of an old arbitrary value is a constant or one bit of a new arbitrary value. An old instruction that reads an arbitrary
value gives one result to all uses of this result. So two uses of the result are not equal to two independent new values.

If a `G_PTR_ADD` of one side has the flag `inbounds`, the claim has one object for the pointer (`GMIR/MemoryObjects.lean`). The
pointer must be one register of the function entry. The object is a range of addresses, equal for both sides:

- An access of a side outside of the object is undefined behavior.
- The result of a flagged `G_PTR_ADD` is poison if the address before or after the sum is not in the object and not its end, or if
  the property `nusw` is false. An offset of 0 has no condition.

A proof is for each object, also for an object at the address 0. It needs the old accesses: if they access the bytes from `p + a` to
`p + b` without a hole, a new flag is correct for two addresses from `p + a` to `p + b`. Else the result is `UNKNOWN`, and the reason names the flag.

A counterexample states one object, in the field [`inputPremises`](reference.md). The Lean kernel checks these conditions:

- The object does not start at 0, its end does not wrap, and its size is less than one half of the address space. LLVM excludes the
  address 0 only in the address space 0. In the other address spaces the tool gives no counterexample with an object at 0.
- Each byte of the object permits a read.
- The old side has no undefined behavior.
- Each executed sum of the new side with a flag has a value, so a flag is never the reason for the difference.
- On AMDGPU, the object contains the aligned block of each old load.

Limits:

- The search accepts only an object with less than 16384 bytes, because the kernel looks at each byte. The object contains both
  ends of each sum with `inbounds`, so a far offset can need more. Then the result is `UNKNOWN`, and the reason has the two sizes.

- On AMDGPU, the new loads can read the complete [aligned block](#input-form-2-real-llvm-mir) of an old load. If the sides
  differ only in such bytes, the result is `UNKNOWN`. So a load of `s24` that becomes a load of `s32` is `UNKNOWN`.
- One poison byte in memory makes the complete loaded lane poison. So the result is `UNKNOWN` if a lane of the new load is
  wider than a lane of the result, for example a load of `<8 x s16>` that becomes a load of `<4 x s32>` and a `G_BITCAST`.
  Such a pair does not refine the old function for each memory: `tests/RegionPoison.lean` has a kernel proof for the two
  smallest pairs (packed lanes, and a wider load). It is not `REFUTED`, because the entry contract does not say if the
  memory of the caller can have poison.
- A store of lanes as larger words, for example `<8 x s16>` as `<4 x s32>`, needs the
  [entry contract](#poison), because one poison lane makes the word poison. It is `PROVED` with the contract if the lanes are
  live-in registers of one width, less than 64 bits, next to each other in the list of inputs (`GMIR/MemoryJoined.lean`). The
  tool joins only the longest such group. A lane that an instruction of the function makes has no such proof.
- A function with `G_ANYEXT`, or with a load that leaves high bits undefined, can be `PROVED` but not `REFUTED`. On the
  old side, this instruction must be the last one before the result, or the operand of a last `G_ZEXT`. Then the new side
  can make each of the high bits in any way, for example with two `G_ANYEXT` (`GMIR/MemoryOpened.lean`). The reason
  of an `UNKNOWN` then names `G_ANYEXT`.
- A function with `G_IMPLICIT_DEF` can be `PROVED` but not `REFUTED`. The reason of an `UNKNOWN` then names `G_IMPLICIT_DEF`.
  An address that is a `G_IMPLICIT_DEF` is `UNSUPPORTED`.
  Two old arbitrary values that the new side reads as one value have no proof.
- A volatile or atomic access, a store to constant memory, and `G_FREEZE` are `UNSUPPORTED`.

### Block copies and fills

`G_MEMCPY`, `G_MEMMOVE`, `G_MEMSET`, `G_MEMSET_INLINE` and `G_BZERO` have the full
meaning for [real LLVM MIR](#input-form-2-real-llvm-mir) if the length is a constant
from 0 to 128 bytes. The tool can prove that loads and stores are a correct lowering.

- **A copy with overlap is undefined behavior** for `G_MEMCPY`. The two ranges
  must be equal or have no common byte. So loads and stores are not a proof of a new
  `G_MEMCPY`, and `G_MEMMOVE` does not become `G_MEMCPY`. Both changes are `UNKNOWN`:
  the search for a counterexample accepts only a new side without undefined
  behavior.
- **An undefined byte makes the complete part undefined.** A copy moves its bytes
  in parts, for example of 4 bytes. The parts are the loads or stores of the other
  side. If one byte of a part is undefined in the memory, the proof takes the
  complete part as undefined. A lowering to wide loads and stores needs this
  assumption. The report has it in the field `copies`.
- **`G_MEMCPY_INLINE` has two rules in LLVM for equal ranges.** The tool can prove a
  lowering of it if only the old side has the opcode. The report then has the field
  `openRanges`. A wrong lowering is `UNKNOWN`. The opposite direction, with
  `G_MEMCPY_INLINE` only on the new side, is always `UNKNOWN`. If both sides have the
  opcode, it is in the [preservation tier](#operations-without-a-bit-exact-meaning).
- **The operand for a tail call has no effect** on the verdict.
- **Some lowerings of a library call are `UNKNOWN`.** If an argument of the call has an attribute such as `align 4` in the LLVM IR, the
  [facts of the LLVM IR part](#facts-of-the-llvm-ir-part) do not permit a counterexample, and the proof is not always found. The
  reason then names the attribute. A wrong lowering of a copy between two address spaces can be `UNKNOWN` with the reason
  `kernel did not discharge the complete claim`.
- **The time increases with the number of parts.** A copy of 64 bytes in 4 parts gets
  a proof. A copy of 128 bytes gets a proof in 2 parts, but in 8 parts it can reach
  the time limit and give `TIMEOUT`.

The result is `UNSUPPORTED` with a reason if the length is not a constant or is more
than 128 bytes, if an access is volatile, if `G_MEMCPY_INLINE` has alias or range
metadata, if a write comes before a copy with parts of more than one byte, or if a flat
pointer can name the bytes of a local or private pointer. The limits of [indexed
accesses](#indexed-loads-and-stores) also apply.

### Atomic accesses

`G_ATOMIC_CMPXCHG`, `G_ATOMIC_CMPXCHG_WITH_SUCCESS`, `G_AMDGPU_ATOMIC_CMPXCHG`, the
`G_ATOMICRMW_*` opcodes, and `G_LOAD` and `G_STORE` with an atomic ordering have a
sequential model for [real LLVM MIR](#input-form-2-real-llvm-mir).

**The model has one thread.** An atomic operation is a load, an operation and a
store. No other thread writes between them, or between two accesses of the
function. So a later load sees the value that this function stored. With more threads
it can see a different value. A verdict says nothing about other threads, and it does not say that
an ordering is sufficient. The report shows each verdict that depends on this
model: the field `atomics` has the model and the list of the accesses.

**Both sides must have the same accesses to memory**, in the same order. This
includes the accesses that are not atomic. The tool compares for each access:

- the kind, the size, the alignment and the address space
- the IR object of the memory operand, for example `%ir.a`, and the offset
- the orderings, the name of the synchronization scope and the `mmra` annotation
- the address, and the written value or the operands
- for a read-modify-write, the written value for each value that the memory can
  hold, and not only for the value that this thread stored

So the tool can prove a change of the operation that keeps the access. Examples
are `G_ATOMICRMW_SUB` to `G_ATOMICRMW_ADD` with the negated operand, a wider
operand with the same access, and `G_ATOMIC_CMPXCHG_WITH_SUCCESS` to
`G_ATOMIC_CMPXCHG` and a comparison. The result is `UNKNOWN`, with a reason, if the
change removes, adds, merges, splits or moves an access, or changes one of its
attributes. LLVM permits some of these changes, for example a new order of two
`unordered` accesses. The tool does not prove them.

The claim has the list of the accesses of each side, and the Lean kernel compares the two
lists. The driver is trusted to read each instruction into this list.

A change of a result, of a written value or of an address is `REFUTED` if the tool
finds an input for which one thread shows the difference.

Special cases:

- **`G_AMDGPU_ATOMIC_CMPXCHG`.** It is `G_ATOMIC_CMPXCHG` with one vector operand: the
  new value is in lane 0, and the compared value is in lane 1.
- **A block without a terminator.** If the last instruction is an atomic operation that
  writes, the final memory is the observed result.
- **Floating-point operations.** These are `FADD`, `FSUB`, `FMAX`, `FMIN`, `FMAXIMUM`,
  `FMINIMUM`, `FMAXIMUMNUM` and `FMINIMUMNUM`. LLVM permits more than one result, for
  example a different NaN. So the written value is not known, and both sides must have the
  same opcode, the same type of the operand register and the same operand. For example,
  `f16` and `bf16` are different types, although the memory type is `s16` for both. A wrong
  change is `UNKNOWN`. The field `atomics` lists these opcodes in `open`.
- **`weak`.** The MIR opcodes have no `weak` form. The instruction translator of LLVM
  drops the flag. So `G_ATOMIC_CMPXCHG` fails only if the values are different.
- **An undefined value in memory.** If a byte that `G_ATOMIC_CMPXCHG` compares is
  undefined, the tool takes the memory after the operation as undefined. The field
  `atomics` states this assumption in `cmpxchg`.
- **An access that is narrower than its register.** The high bits of the result have
  no meaning. Only `G_TRUNC`, `G_SEXT_INREG` and `G_AND` with a constant mask can use such a result.
  A `G_TRUNC` with the flag `nuw` or `nsw` is `UNSUPPORTED`, because the flag is a statement
  about the high bits.

The result is `UNSUPPORTED` with a reason if a function with an atomic access also has
more than one block, a volatile access, an atomic access to a vector or a pointer
value, a fence or a different operation of the
[preservation tier](#operations-without-a-bit-exact-meaning), or an indexed access or
block operation. The same is true if an access of the function, also a plain one, has
alias or range metadata, and if an atomic access has a flag such as `dereferenceable` or
`invariant`. So a lowering to a loop with
`G_ATOMIC_CMPXCHG` gets no verdict. The limits of
[indexed accesses](#indexed-loads-and-stores) also apply.

### Jump tables

`G_JUMP_TABLE` and `G_BRJT` are `UNSUPPORTED`. The model has only branches with two
targets.

### Floating-point functions with blocks, loads or stores

These rules are for [real LLVM MIR](#input-form-2-real-llvm-mir) for AMDGPU, with or without fast-math flags. A function with
floating-point operations can also have branches, loops, loads and stores. If no other profile accepts the function, these
limits apply:

- The two sides have the same blocks with the same branches, and the same number of loads and stores in each block.
  A pass that inverts a branch gets no verdict.
- The accesses are scalar loads and stores. A volatile or atomic access, a call, and an operation in the
  [preservation tier](#operations-without-a-bit-exact-meaning) give `UNSUPPORTED`.
- The function keeps denormal operands and results. A function with a different denormal mode gets no verdict.
- `G_FPEXTLOAD` and `G_FPTRUNCSTORE` have no model. The reason is, for example, `unsupported G_FPEXTLOAD: no model of this memory
  access`. So the tool cannot check a pass that puts a conversion into an access or takes it out.
- A function with an access or more than one block has no model if its only floating-point operations are `G_FPEXT` and `G_FPTRUNC`. The
  reason is usually `unsupported G_FPEXT` or `unsupported G_FPTRUNC`, but it can also be `incomplete coverage`, `unsupported mixed memory
  profile` or `computed address in a function without a store`.
- A register with a class or a bank gives `UNSUPPORTED`.
- The search for a counterexample runs at most as many blocks as the function has. A block that runs two times counts
  two times. So a wrong change that only a later iteration of a loop shows is usually `UNKNOWN`.
- The last block can end without a return. Then the function ends there, as for a function with one block. The claim
  compares the physical registers that the last block writes.
- `S_SETPC_B64` is an exit if its block has no successor. The claim is about the executions that leave the function at this
  instruction. It says nothing about the code at the target. It compares the target and each physical register that the
  block writes. An `undef` target is a free choice, and both sides must name the same register. If the block has a
  successor, or if the target is a physical register that the block does not write, the result is `UNSUPPORTED`.

### Integer functions with more than one block

These rules are for [real LLVM MIR](#input-form-2-real-llvm-mir) for AMDGPU. A function with only integer operations can have
branches and `G_PHI`. If no other profile accepts the function, these limits apply, and the limits of the section above for
blocks, registers and the denormal mode:

- The function has no loop, no load, no store, no call and no intrinsic. Each block is reachable.
- A pass can replace the operations of a block by other ones. The proof has one rule for each block. It uses only the
  values that the two sides have in common at the start of the block. A pass that splits a `G_PHI` into parts gets no proof,
  and the verdict is `UNKNOWN`.
- A `G_PHI` with two different entries for one predecessor gives `UNSUPPORTED`. Two equal entries are permitted. This limit
  also applies to the functions of the section above.
- If a block contains a `G_ANYEXT`, a `G_FREEZE` or a `G_IMPLICIT_DEF`, and a result needs its value, the rule for one block
  gives no proof. So a correct change of this block is `UNKNOWN`.
- These are the operations that the function can have, with `COPY`, `G_CONSTANT`, `G_PHI` and the branches:
  - `G_ADD`, `G_SUB`, `G_MUL`, `G_AND`, `G_OR`, `G_XOR`, `G_SHL`, `G_LSHR`, `G_ASHR`
  - `G_SMIN`, `G_SMAX`, `G_UMIN`, `G_UMAX`, `G_ICMP`, `G_SELECT`
  - `G_UADDO`, `G_UADDE`, `G_USUBO`, `G_USUBE`
  - `G_ZEXT`, `G_SEXT`, `G_ANYEXT`, `G_TRUNC`, `G_SEXT_INREG`, `G_FREEZE`, `G_IMPLICIT_DEF`
  - `G_BITCAST`, `G_MERGE_VALUES`, `G_UNMERGE_VALUES`, `G_EXTRACT`, `G_INSERT`, `G_CONCAT_VECTORS`, `G_BUILD_VECTOR`,
    `G_EXTRACT_VECTOR_ELT`
  - `G_PTR_ADD`, `G_PTRTOINT`, `G_INTTOPTR`

  With another operation, the result is `UNSUPPORTED`, and the reason is usually `requires single-block effect-free SSA`. For
  example, the legalizer makes a `G_UMULH` from a `G_MUL` with 64 bits.
- The condition of `G_BRCOND` has one bit.
- A `COPY` has one destination and one source. With an extra operand, for example `COPY %a, implicit $exec_lo`, the result is
  `UNSUPPORTED`. This limit also applies to the functions of the section above.
- The function ends with `S_ENDPGM`, `SI_RETURN` or `S_SETPC_B64`, or at the end of the last block.

### Fast-math flags

These rules are for [real LLVM MIR](#input-form-2-real-llvm-mir), and for a rewrite file that the
[second path](reference.md#the-two-paths-of-a-rewrite) decides. A flag permits more results for an
instruction. The new side must give only results that the old side permits.

| Flag | Model |
| --- | --- |
| `nnan`, `ninf` | Exact. The result is poison if an operand or the result is a NaN or an infinity. |
| `nsz` | A zero operand may have either sign. Minimum and maximum have a separate rule for two zeros (see below). |
| `contract` | A `G_FMUL` and a `G_FADD` or `G_FSUB` that uses its result can also be one `G_FMA`. Both instructions need the flag. |
| `arcp` | `G_FDIV x, y` can also be `x * (1 / y)`, and the opposite. All instructions of the expression need the flag. LLVM also permits `x / (y / z)` as `x * (z / y)`, and the opposite. The tool has no model of this rewrite, and the verdict is `UNKNOWN`. |
| `reassoc` | A chain of `G_FADD` and `G_FSUB`, or a chain of `G_FMUL`, can have each other grouping and each other order of the same operands. All instructions of the chain need the flag. A change that subtracts a sum also needs `nsz` (see below). LLVM permits more rewrites. For these the verdict is `UNKNOWN`. |
| `afn` | On `G_FDIV`, `G_FREM` and `G_FSQRT` the value is not known, so they are in the [preservation tier](#operations-without-a-bit-exact-meaning). On other operations the tool only checks that the flag is kept. |

For example, this change is `LICENSED` with `"licence": {"flags": ["contract"]}`:

```text
%m:_(f32) = contract G_FMUL %x, %y
%r:_(f32) = contract G_FADD %m, %z
=>
%r:_(f32) = contract G_FMA %x, %y, %z
```

This change is `LICENSED` with `"licence": {"flags": ["reassoc"]}`:

```text
%m:_(f32) = reassoc G_FADD %x, %y
%r:_(f32) = reassoc G_FADD %m, %z
=>
%m:_(f32) = reassoc G_FADD %y, %z
%r:_(f32) = reassoc G_FADD %x, %m
```

- **`LICENSED` is not `PROVED`.** The proof uses a rewrite that the flag permits. If the two sides
  have the same flags and the proof needs no such rewrite, the verdict is `PROVED`. A rewrite of a value
  that no result uses does not count.
- **A flag of the new side needs the same flag on the old side.** A new instruction with `contract`,
  `reassoc`, `arcp` or `afn` needs an old instruction with the same operation, equal operands and this flag.
  If the tool cannot show this, the verdict is `UNKNOWN`, and the reason names the instruction and
  its flags. If the values of the two sides are different, the verdict can be `REFUTED`. A pass can
  remove one of these flags, but not `afn` on an operation with an unknown value.
- **Lean checks each rewrite that a `LICENSED` answer uses.** The statement is about the two functions of the
  input and the list of flags. The proof adds the second expression of each rewrite to the old function. Lean reads the two
  expressions from the instructions and checks the operations, the operands, the format, the denormal modes, and the
  flags of each instruction. It also checks that the function without the added instructions is the old function, and
  that the list has each flag that a rewrite needs and no other flag. If one of the two expressions has a free sign of a
  zero that is not on the operand of an instruction with `nsz`, Lean rejects it. A rewrite that is wrong, or that is not
  in the checked list, gives no answer. The definition is `Licensed` in `GMIR/Permit.lean`.
- **`REFUTED` means that no permitted form of the old side gives the result.** Lean checks the
  witness against each form that the model has. If the new side also has a rewrite, Lean checks that its flags permit it.
- **The C++ driver makes these decisions, and Lean does not check them:**
  - the instructions and the flags of the two functions in Lean are the ones of the MIR input. This is the same for each verdict.
  - for `REFUTED`: the model has all permitted forms of the old side.
  - for a new side that keeps a flag: Lean compares the two sides with each `contract` form and with the `arcp` forms `x / y`
    and `x * (1 / y)`. For `reassoc` and for `x / (y / z)` there is no such form. There the protection is the rule above: an
    instruction with the flag needs an equal old instruction with the flag.
- **`reassoc` has a certificate and no counterexample.** The driver looks for the grouping of the new side. Lean
  checks that the two groupings have the same operands with the same signs, so that a sequence of associative and commutative
  steps goes from one to the other. If two or more constants of the chain are one constant on the new side, it must be their
  rounded sum or product. With `reassoc` on the old side a difference is never `REFUTED`. If there is no certificate, the verdict
  is `UNKNOWN`, and the reason names `reassoc`.
- **A change that subtracts a sum also needs `nsz`** on each old instruction of the chain, for example `x - (y + z)` as
  `(x - y) - z`, in the two directions. The two forms can give zeros with different signs. LLVM has the same condition. Without
  `nsz` the verdict is `UNKNOWN`. With it the field `licence` has the flags `reassoc` and `nsz`. The statement in Lean names only
  `reassoc`, and its definition has the condition for `nsz`. A chain that subtracts only single operands does not need `nsz`.
  `(x - 1) - 2` as `x - 3` is also a change that needs it.
- **`reassoc` has no model of these changes:** a factor that moves out of a sum (`x * z + y * z` as `(x + y) * z`), a
  repeated sum as a product (`x + x` as `2 * x`), a pair that cancels (`x + y - y` as `x`), and a chain that goes through
  `G_FNEG` or a reduction.
- **The new operations of a chain keep a flag only if all old operations have it.** This is the rule for `nsz` and for the
  rewrite flags. If `contract` is also on all instructions, a product in the chain can become a part of a `G_FMA`, and the
  field `licence` names the two flags. `nnan` and `ninf` on a new grouping give `UNKNOWN`: a new part of the sum can be
  infinite or a NaN when the old parts are finite. Without `nnan` and `ninf` on the new side, the change can be `LICENSED`.
- **The opposite of a contraction is not a contraction.** A change from `G_FMA` to `G_FMUL` and
  `G_FADD` is never `LICENSED`. It is `REFUTED` if the `G_FMA` has no rewrite flag, and `UNKNOWN` if it has one (see below).
- **Minimum and maximum with `nsz`.** For `G_FMINIMUM`, `G_FMAXIMUM`, `G_FMINIMUMNUM`, `G_FMAXIMUMNUM`, `G_FMINNUM` and
  `G_FMAXNUM`, only a pair of opposite zeros gains a choice. Each lane can return either operand, and all uses of that
  lane see the same result. Two zeros of the same sign keep their sign. A single zero and NaNs follow the ordinary
  rule of the operation. The model keeps both readings of unflagged `G_FMINNUM` and `G_FMAXNUM` for opposite zeros
  (see [FPExtreme.lean](../GMIR/FPExtreme.lean)). The two `_IEEE` opcodes do not support `nsz`.
- **`nsz` and the sign of a zero result on other operations.** LangRef permits a change of a zero operand's sign. LLVM
  also changes the sign of a zero result: it makes `G_FSUB z, x` from `G_FNEG` of `nsz G_FSUB x, z`. For `x = z` the
  first form is `+0` and the second one is `-0`. LLVM can also change one use and keep the other uses: it replaces `G_FNEG` of
  `nsz G_FSUB 0, x` by `x`, and the subtraction keeps its other uses. So this sign cannot make a counterexample. These values have a
  free sign if they are a zero:
  - the result of each old instruction with `nsz`
  - each floating-point value that an old instruction computes from a value with a free sign, for example a sum, a copy or a `G_PHI`
  - a loaded value, if the function stores a value with a free sign and the same width. With one block, the store must be before the load.

  Each read of such a value can have its own sign. A read is an operand, an output or a stored value. Only a read by `G_FCMP` has no such
  choice, because a comparison does not see the sign of a zero. This rule permits more than the flag: a pair can lose the answer
  `REFUTED` also if the result with `nsz` is not a zero, but a value that is computed from it is a zero. An example is a product
  with `nsz` that a `G_FSUB` without the flag reads. If the sign of such a zero is the only difference, the verdict is `UNKNOWN` or
  `TIMEOUT`, never `REFUTED`. The reason of `UNKNOWN` names the instruction with the flag if the search for a
  counterexample ended or stopped at a limit. The flag must be on an old instruction.
  `nsz` on only the new side permits nothing.
- **`ninf` on a new `G_FMA` can be wrong.** The fused result can be infinite when the two separate
  results are finite. With `ninf contract` on all instructions, the change of the example is `REFUTED`.
- **There is a counterexample only if the set of permitted forms is complete.** If not, the verdict is
  `UNKNOWN`, and the reason names the flag and the instruction. A compiler can use exact identities (`x * 1`, `x / 1`,
  `x + -0.0`, `-(-x)`) before and after each rewrite, so the set must also contain the forms that they give. The set is complete only
  if each instruction of the old side with a rewrite flag obeys all these rules:
  - It is a `G_FADD`, `G_FSUB` or `G_FMUL`, and `contract` is its only rewrite flag.
  - Its type is `f32` or `f64`. An `f16` or `bf16` operation is excluded, because LLVM can calculate it in `f32`, and `contract`
    permits it to remove a rounding between two such operations. A vector is excluded, because LLVM can give its lanes different
    forms.
  - Each operand is a **free value** (see below). A constant is not a free value: it can be the value of a product that a
    compiler folded. For a `G_FADD` or `G_FSUB`, one operand can also be a `G_FMUL` in the same block. The operands of this `G_FMUL` are then
    free values that do not have a common input.
  - If the sum and its product both have `contract`, both have `nsz` or none of them has it.
  - If the sum and its product both have `contract`, the sum has one use. LLVM does not say if two uses of one value can have
    different rewrites, and a pass can copy the instruction. A later value that depends on the sum also has one use. The words of
    one value that the function returns in two registers are one use. A use counts as two uses if it can run again before the
    instruction runs again, for example in a loop that does not contain the instruction. A stored value that a later load can
    read also has two uses.

  So the set is **never complete** for an instruction with `arcp`, `reassoc` or `afn`, and for each other operation with a rewrite flag:
  - `arcp`: `x / y` is `1 * (x / y)`, and LLVM permits `a * (c / b)` as `a / (b / c)`. The result is `1 / (y / x)`. These steps have
    no end.
  - `G_FMA`: `fma(x, 1, z)` is `x + z`, and then the constant `x` can be a product that a compiler folded.
  - An operation that selects, converts or negates a value: a rewrite through it can be permitted.

  Also an operand that is not a constant in the text can be one: `x / x` with `nnan` has only the result 1, and on the path where
  `x == 0.1` is true, a compiler can change `x + z` to `0.1 + z`. The free values are:
  - a register that is an input of the function,
  - a floating-point value that the first block loads before a store or a call, from an address that depends only on inputs and offsets,
  - a copy, a bit cast, a truncation, or a join of different free values.

  In addition, no comparison, condition or address and no operation outside a short list can read the value or a result that depends
  on it. An instruction with `nnan` or `ninf` can read it only if this is the rewritten sum or product itself, its operands have
  no common input, and no other instruction with these flags uses the same values.

  These rules have no effect on `PROVED` and `LICENSED`.
- **The order of the operands of a commutative operation needs no flag.** `x + y` changed to `y + x` is `PROVED`, also if the
  two instructions have flags. This is the rule for `G_FADD`, `G_FMUL`, `G_FMINNUM`, `G_FMAXNUM`, `G_FMINNUM_IEEE`,
  `G_FMAXNUM_IEEE`, `G_FMINIMUM`, `G_FMAXIMUM`, `G_FMINIMUMNUM`, `G_FMAXIMUMNUM`, and for the two factors of `G_FMA` and `G_FMAD`.
  The theorems are in `GMIR/Commute.lean`. With `contract`, a product can become a `G_FMA` with each order of its factors.

  This rule uses an **assumption of the model** (decision of 2026-12-31). The LLVM Language Reference permits additional NaN
  payloads that depend on the target: "The quiet bit is set and the payload is picked from a target-specific set of "extra" possible
  NaN payloads. The set can depend on the input operand values." The model assumes that this set does not depend on the order of the
  operands of these operations. LLVM itself describes them as commutative in `GenericOpcodes.td` or, for `llvm.fma`, in
  `IntrinsicInst::isCommutative`. The model reads `G_FMAD` as `G_FMUL` and `G_FADD`. There is no such assumption for other
  changes. For example, `x - y` changed to `x + (-y)` can have different payloads, and `G_FDIV` and `G_FREM` have no exchange
  of operands.
- **The other flags must agree.** A new `G_FMA` or `G_FDIV` in place of two instructions needs `nnan` and `nsz`
  exactly if both old instructions have them. For other combinations the result is usually `UNKNOWN`.
- **Functions with more than one block, a load or a store.** A rewrite must be in one part of a block: all instructions of its
  two expressions are in one block, and no access is between them. An operand can come from another block or from a load, and the
  result can go to another block, to a loop or to a store. A flag in one part permits nothing in another part. LLVM also
  permits a rewrite of instructions in different parts, or in different iterations of a loop. For these the verdict is
  `UNKNOWN`, and the reason names the instructions. The definition is `FlowLicensed` in `GMIR/PermitFlow.lean`.
  `G_FDIV`, `G_FREM` and `G_FSQRT` with `afn` give `UNSUPPORTED` in such a function. A flag on a branch, a load,
  a store or a constant also gives `UNSUPPORTED`, and the reason names the flag. The
  [other limits](#floating-point-functions-with-blocks-loads-or-stores) also apply.
- **`G_PHI` and `G_SELECT`.** `nnan`, `ninf` and `nsz` are about the value that the instruction selects. A NaN that it
  does not select has no effect. A rewrite flag on one of these instructions permits nothing alone, but LLVM permits a
  rewrite through the instruction. So a rewrite flag on it makes the set of permitted forms not complete.
  LLVM copies the flags of an IR `select` to the `G_SELECT`, but it does not copy the flags of an IR `phi`. So a `G_PHI` with
  flags occurs only in MIR that a person wrote.
- **Equal instructions with a rewrite flag can have no verdict.** The two sides have the same instruction with `contract` (`f16` and `bf16`),
  `arcp`, `reassoc` or `afn`, and the rest of the function has a correct change, for example two more `G_FNEG`. The verdict is then
  often `UNKNOWN`. The set of permitted forms is not complete, so there is no counterexample, and the reason names the flag.
- **Limits.** There is a limit of 4 rewrites on the new side and 24 on the old side of a function or part. Over this limit the verdict is
  `UNSUPPORTED` with the reason `too many rewrites under fast-math flags`. For a
  counterexample the limit on the old side is 6 for the function. The flags also have no support on `G_FCOPYSIGN`, and on `G_FCMP` only `reassoc` has
  an effect and is `UNSUPPORTED`.

### Floating-point reductions and `G_FMODF`

These rules are for [real LLVM MIR](#input-form-2-real-llvm-mir) only.

- **`G_VECREDUCE_SEQ_FADD` and `G_VECREDUCE_SEQ_FMUL` have the full meaning.**
  The steps go from the start value and the first lane to the last lane. The flag
  `ninf` without `nnan` is `UNSUPPORTED`.
- **`G_FMODF` has the full meaning.** The two results are the fraction and the
  integer. Both have the sign of the operand. An infinity gives a zero and the
  infinity. If the function keeps denormal operands but flushes denormal results,
  `G_FMODF` is `UNSUPPORTED`.
- **A flag of a reduction or of `G_FMODF` applies to each step**, as in the lowering
  of LLVM. So with `nsz`, a zero between two steps can also change its sign, and the
  two results of `G_FMODF` can change their signs independently.
- **The `FMAX` and `FMIN` reductions have a free order of the steps.** This
  includes the `MAXIMUM`, `MINIMUM`, `MAXIMUMNUM` and `MINIMUMNUM` forms. The tool
  can prove that a chain or a tree of the scalar operations is a permitted
  replacement. It cannot prove the change in the other direction, because one
  order does not give each permitted result. A wrong replacement is `UNKNOWN`,
  because one order cannot give a counterexample. The report lists the reductions
  in the field `freeOrder`.
- **`G_VECREDUCE_FADD` and `G_VECREDUCE_FMUL` are in the preservation tier only**,
  also with the flag `reassoc`. A different order gives a different number, so the
  tool does not select one.
