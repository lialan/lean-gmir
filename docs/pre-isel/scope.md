# Pre-ISel verification scope

## Unit and populations

A row is a source, pass boundary and MachineFunction under one population.
The primary gfx1250 Wave32 population is the union of `llvm` and `kernels`.
The unit includes the embedded IR module and exactly one original MIR document
on each side. Splitting never edits register names, live-ins, constants, flags,
terminators or machine memory operands. The same function at successive
boundaries represents distinct transformations.

The history and opcode cohorts remain separate, including overlapping upstream
files. Their results cannot raise the primary rate. The history uses the targets
actually supplied. The opcode controls preserve even the deliberate machine
mismatches and their original rejection levels.

[preisel.py](preisel.py) applies these rules in order.

1. A failed MachineVerifier invocation, including failure to parse a printed
   fixture, makes the pair **invalid**.
2. A missing instruction body, rejected pre-selection SSA representation,
   unexpected primary target or incompatible machines makes it **noncomparable**.
3. Identical printed body lines after stripping indentation, trailing whitespace
   and blank lines are **unchanged**. A change only to the stage flags is
   insufficient. Otherwise the pair is **changed**. Register-bank and other
   textual changes stay visible even if the product reports NO_GMIR_CHANGE.

These are structural groups fixed before running the checker. Tool rejection,
a timeout and a failure to compose never move a changed row to another group.
The table keeps the actual product verdict beside the structural classification.

## Frozen filters

The unfiltered denominator is every valid comparable changed function in the
population. Each filtered denominator intersects that set with one column below.
Columns overlap. The contents of both endpoints count, including unchanged
instructions. No row selection depends on what the prover can decide.

| Column | Structural membership |
| --- | --- |
| integer | Nonempty computation without a source FP operation or format, memory operand or pointer. Includes integer vector code and integer legalization using FP intermediates. |
| fixed-vector | A fixed vector type on either side. Includes vector/scalar casts, split and merged forms, FP and ordinary memory vectors, even above 128 bits. |
| exact-fp | Source FP types, operations, conversions or identified FP intrinsics in the exact task set. Includes cases with unresolved format, rounding, denormal, IEEE or fast-math obligations. |
| ordinary-memory-pointer | Machine memory operands or pointer types, including pointer-only transformations. Address spaces 0 flat, 1 global, 3 LDS, 4 constant and 5 scratch. |

The common exclusions in `scope` cover scalable or extended formats, ordered
effects, resource operations and other address spaces, and source approximate
math including transcendental and reciprocal estimates. The exact patterns are
in the generator and the reasons are stored per row. Exclusions stay in the
unfiltered set. Practical widths include i1, i8, i16, i32, i64, f16, bf16, f32,
f64 and fixed v2, v3, v4, v8 and v16. Preserve other integer widths and wide
packed vectors. A classification never supplies a missing type premise such as
f16 versus bf16 for an untyped s16.

## Claim boundary

Follow [verification scope](../verification-scope.md). Both sides must remain
pre-ISel SSA. Use ComparisonContract/v3, gmir-v1, gmir-entry-v2 and forward
`new_refines_old`. The resolved memory profile adds sequential-memory-v3.
Physical inputs share arbitrary defined bits until redefinition. Repeated reads
of the same undefined register by one MIR instruction share one choice.
Retain observable exits, events, poison, freeze, divergence and progress.
LLVM vector elements and hardware EXEC lanes are distinct.

One sequential execution context spans at most one AMDGPU wave. Each access
claim requires `memory-interference:no-other-agent`. No other agent changes
bytes read or observes intermediate states. Global and LDS memory need no
privacy premise. No implicit no-alias, alignment or dereferenceability premise
is allowed. Refuse volatile, atomic, fence, barrier and unknown memory effects
with a reason. No selected MIR, ISA or concurrency claim follows.
