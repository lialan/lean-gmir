# Symbolic counterexamples

This page describes a research module in Python. The `gmir` commands do not use it. For the
behavior of `gmir`, see [What lean-gmir supports](supported.md).

`integration/symbolic.py` searches in the requested direction. For the other direction build the reversed statement and contract separately. Replay uses the existing certificate checkers and needs no solver.

## Function constraint

`refute(graphs, contract, budget=...)` uses the same `region_program.programs` projection as the Lean checker. For the acyclic fragment it asks

```text
∃ entry, target choices.
  admissible(entry) ∧
  ∀ source choices. source returns ∧
    (target undefined ∨ (target returns ∧ ¬Obs.refinesB(source, target)))
```

The formula also requires the operand ranges needed for the claim. Each entry location has one word of its full declared width and a poison bit. Defined-input premises force that bit off. Omission in the returned input map denotes poison. Overlapping register views, placement, events, unsupported premises and mismatched targets are refused.

* Each block runs once in topological order under a reach bit. A trap or poison branch sets undefined behavior and cuts off the remaining path. Dead instructions still trap. Transfers read all PHI operands from the predecessor state before writing. At a join the incoming path predicates select register values.
* Returns compare the tag and the ordered list of all live-outs, including widths and physical places. A defined source value requires a defined equal target. A poison source value imposes no value constraint. Source UB allows every target outcome.
* `G_IMPLICIT_DEF`, `G_FREEZE`, `G_ANYEXT` and undef uses follow the choice sites of the projected program. A site writes once and its uses read the same word. Freeze chooses only on poison, any-extension fills only the high bits, and an undef use follows its flag. Source bits are eliminated by conjoining both Boolean cofactors per bit. Entry and target variables stay shared throughout. The kernel checks every source execution against one target trace.
* `refute_path(graphs, contract, region, local, budget=...)` additionally requires a reached pair of local outputs that differ. It binds the reached input definitions to the local scalar witness, or equates paired inputs when no witness is supplied. Entry locations use `entry/…` and joins use `merge/…`. RegionCore resolves full physical writes to their source values. The Program projection rejects guarded and partial writes (`!0`). A plan with exchanged successors supplies its output-ID views in `local["views"]`. The local path may use one source choice. The whole-function mismatch must still hold for all source choices.

## Values

The bit-blaster uses little-endian vectors of signed literals plus a separate poison literal. Constants, copies and bitcasts preserve the represented bits. Strict operations propagate operand poison. SELECT requires a defined condition and reads the selected value. The existing family expansion makes flags into `requireBit` conditions, including `nuw`, `nsw`, `exact`, `disjoint` and `nneg`.

* AND, OR, XOR, ADD, SUB, MUL, overflow pairs and ICMP use Boolean gates, carry chains, partial products and signed or unsigned comparisons. Signed overflow compares signs or the sign extension of the low product. Division and remainder use restoring division, with signed magnitudes rounded toward zero for the quotient. Instruction traps follow `Expr.traps`, including a poison divisor and signed overflow.
* SHL, ASHR and LSHR use conditional shifts by powers of two. Counts at least the width give poison. USHLSAT and SSHLSAT compare a logical or arithmetic shift back with the original word. UADDSAT and SADDSAT use the carry or signed overflow. Saturation selects the unsigned maximum or the signed bound in the input direction.
* Truncation, zero/sign extension, sign extension in register, merge, unmerge, extract and insert select or replicate bits. A projected truth operand must be poison, zero or one on the path.
* Floating sign operations preserve payloads. For decoded binary16/32/64 tests, magnitude, sign, exponent and quiet bit determine the ten FP classes. FCMP uses unordered for either NaN, equality for both zeros and sign-adjusted order otherwise. The graph reader determines the format and mode. Arithmetic, rounding choices and unresolved target NaN behavior are unsupported.

`refute_dag(names, dag, layout=None, budget=...)` accepts a decoded rewrite or a RegionCore statement rendered by the usual syntax. It constrains `Facts.Contains`, `Guard.holds` and the disjunction of live-out failures. Guards cover definedness, known masks, ranges, signs, alignment, nonzero, powers of two, FP classes and division fits. Witness rows carry value or poison, known-zero and known-one bits. The caller removes `status` and checks the witness against the original rewrite with `proof.proof_source` and the kernel. Standalone freeze statements use the existing source-choice mapping and wrong-input or split-choice theorems.

## Memory

`symbolic_memory.refute` has a separate `memory` field for `region_memory.check_refutation`. It models deterministic scalar loads and stores of 1–16 bytes in the supported little-endian AMDGPU spaces. Each accessed entry byte has a defined payload and a permission level. Equal addresses in a shared store imply equal bytes and permissions. Constant reads require level one. Accesses check address poison, alignment, wrap and permission for every byte. A load selects the last enabled matching write per byte. Target reads must satisfy `readsDefined`. Probing all touched addresses suffices because the entry array is shared and all other bytes are unchanged. Frames, bulk copies, vector accesses, memory choices and extra premises are unsupported.

## Solver and evidence

Hash-consed AND gates with complemented edges have three Tseitin clauses each. One DIMACS query goes to the pinned toolchain's sequential CaDiCaL 3.0.1. Fixed options disable walk, warmup, lucky phases, randomized decisions, rephasing, shuffling and sweeping. The seed is untouched. The budget is a positive conflict count or a dictionary with `conflicts` (default 50000). Limits include 500000 Boolean variables including gates, separate 60 second timeouts for toolchain lookup and solving and 128 symbolic byte addresses. Widths are 1–128. Cycles, more than eight free source choice bits, scalable layouts, target vector joins with possible partial poison and unknown operations return `unsupported`.

Only a complete model satisfying every clause can supply a candidate. Function candidates require `region_program.check_refutation` or the memory checker, including the original program echo and axiom audit. A timeout or exhausted resource gives `limit`. A checker rejection provides no evidence. The API returns `unsupported` with a `checker rejection` or `encoding error` prefix to distinguish those failures from missing semantics. UNSAT gives `none` for this constraint and never certifies a theorem. Independent proof rules remain available. The ordinary-shift control uses a bitwise certificate and `region_program.check` to prove the complete block.

`tests/symbolic_encoding.py` renders actual gate networks as Lean expressions. Universally quantified small words and poison bits are checked with kernel reduction against GMIR operations, guards, choices, control flow and byte effects. FP tests factor through Boolean predicates linked to `FPBits` by two general lemmas. Additional tests quantify five-bit words embedded in binary16 for classification and guards and two three-bit words for comparison, with independent poison bits. The tests audit each theorem's axioms. These checks cover finite instances. They do not certify the Python translator at arbitrary widths.
