# Floating-point witness constraints

This page describes a research module in Python. The `gmir` commands do not use it. For the
behavior of `gmir`, see [What lean-gmir supports](supported.md).

`symbolic_float.refute(graphs, contract, budget=50000)` returns a checked
candidate or a diagnostic. The lower-level `refute_constants` hook returns
the proposed entry and endings for the existing function checker. A model
must satisfy every DIMACS clause. Only the Lean check of the original two
programs can establish a refutation. An unsatisfiable constraint, a limit,
an unsupported transfer or a rejected model establishes no verdict.
Replay needs no solver.

## Numbers

The circuits use little-endian signed literals of `symbolic_bits.Circuit`.
The formats are f16, bf16, f32 and f64. The importer expands bf16
comparisons and narrow integer conversions through the upper half of
binary32. Other classification and comparison nodes use the existing
FPBits circuits. The parsed sites specify their denormal modes. The
arithmetic model admits nearest even, with truncation toward zero on the
way to integers. An unmodeled environment remains outside this search.

For a nonzero finite magnitude, the normalized significand has its top
bit set. Its signed exponent gives the power of two of that bit. Fourteen
bits cover the binary64 product exponents and alignment distances.
Addition retains three low positions and jams discarded bits into the
last one. If cancellation can require more than one left shift, the
exponents differ by at most one and alignment is exact. Multiplication
retains the full product. Division maintains a remainder below the
divisor. Each pair of square-root input bits extends a prefix equal to
`q*q + r` with `0 ≤ r ≤ 2*q`. Both remainders determine stickiness.
Subnormal alignment precedes the nearest-even increment. The cases for
NaNs, infinities, signed zeros and overflow follow FPArith and FPFused.

FMA aligns the exact product with the addend. Both bf16 readings are
required, including the f32 rounding. The importer represents FMAD by
separate multiply and add sites. A double-to-bfloat cast in a denormal
mode includes the direct operation and both viaSingle readings, with
independent intermediate and final flush bits. A conversion to integer
checks bounds after truncation. Saturation clamps and sends NaNs to zero.

## Choices

The constraint follows `FPProgram.refutes` in FPRefute. It asks for one
entry and one target coin matrix such that every guarded target reading
clashes with every guarded source result. All target readings must agree
on the recorded ending kind. Site numbers are dynamic row and instruction
positions. The importer shares an undef read within one instruction.
A register definition stores a single word or literal pattern for all
its uses. PHIs read the predecessor in parallel.

The source union includes arbitrary quiet payloads and signs, carried
signaling payloads, both zero signs where permitted, all applicable
flush readings, and the possible results of the minimum and maximum
rules. A target coin indexes the filtered NaN operands. Canonicalization
uses the quiet pattern of plainAlts on NaNs. A passive flag is interpreted
under FPEnv.Idle. The importer exposes contraction alternatives as
instructions with shared selectors. An active rewrite without a rule
gets its own unknown result, even when the ordinary value is poison.
A known selector can still select the ordinary or fused arm. An unknown
arm alone cannot establish a difference. In a return block, paths with
identical values for every remaining read share a continuation under
the disjunction of their guards. This preserves correlations between
observations and keeps literal patterns distinct from known words.

As in `SEnd.clash`, a known bit compared with a free literal imposes a
polarity on its identity. Opposite requirements contradict one another.
Two free literals impose no requirement in this checker. An unknown word
cannot establish a bit conflict. This encodes the witness checker's
conservative observation test. It is incomplete for general refinement.
The solver also declines cyclic FP control flow, unresolved branches on
patterns, some variable masks and shifts of patterns, and overlapping
entry storage. Paths, observation pairs, gates and conflicts are bounded.

## Checks

`test_symbolic_float` reifies AND gates as Lean definitions. The kernel
checks complete small-format arithmetic, conversion and mode properties,
the extreme rules, payload selection and shared reads. The four-bit FMA
check partitions the input on the addend. Lean checks each part and the
join. The viaSingle check quantifies bits that affect intermediate
subnormal rounding and flushing. A bf16 FMA network checks both readings
for symbolic signs and fraction bits at a rounding boundary. These checks
and the original-program witness checks do not establish a general compiler correctness theorem.

The Rewrite network checks the selector against FPInst.alts and symEval.
WholeMemory checks an overlapping store and load, including poison and a
separate permission for the last byte, against MemoryEffect.run and
MemoryInst.readsDefined.

`tests/symbolic_float_cases.py` uses the saved Search regression manifest,
six FP tables, fast-math and four memory tables. It records the original
and additional regressions, retained FP witnesses, deterministic
witnesses and positive controls separately.
Positive controls test absence of a candidate. They do not rerun proofs.
The memory bridge delegates ordinary acyclic programs to symbolic_memory. It
linearizes a loop only if the successor at every visit follows from a
constant Boolean literal even with unconstrained loads. For lowered
copies it retains the imported overlap check and loads the entire source
before storing. Wide accesses use the same symbolic bytes, permission
checks and address bounds. A failed access commits no bytes. One poison
byte poisons the complete load. The target must satisfy readsDefined.
The original MemoryProgram pair remains the Lean obligation.
