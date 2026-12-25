# Phase 2.10.5 · Register add on one gfx1250 wave

Stage F integrates the Machine proofs at trunk
`46559b6a3a8346329d2f376d517ccc43d2e6aedf`. The [ledger](ledger.json)
records the scope and the [production tests](../../tests/test_selected.py)
give the expected results. CI pending.

## Selected SSA function contract

`gmir diff` and `offline` use the ordinary function batch and run index.
`auto` selects `gmir-to-machine` for GMIR followed by selected MIR and
`machine` for two selected snapshots. Both check only new refines old.
The reverse cross-layer direction and incompatible explicit profiles are
unsupported. Each selected endpoint must be legalized, bank-selected,
selected and SSA, with no failed selection. The GMIR endpoint uses the
existing GMIR stage checks. Post-RA and assembly are outside this adapter.

The [arithmetic importer](../../integration/families/_selected.py) recognizes
one complete block with VGPR entry COPYs, the add, output COPYs and
`SI_RETURN`. It checks all typed definitions, operand order, physical
live-ins, implicit registers, register classes and the shared ordered
return locations. The output mapping has one sum and otherwise identity
COPYs. Temporary IDs are local to each snapshot. The machine may also
write one returned cell using a tied `V_WRITELANE_B32` or assign SCC with
`S_CMP_EQ_U32` before returning. Only inline scalar constants and a Wave32
lane index are supported. There are no operand expansions. Unknown effects,
memory instructions, unsupported flags, ambiguous mappings, undef operands, virtual
live-ins and any other instruction form yield `UNSUPPORTED` with the gap.

Both snapshots must specify little-endian amdgcn-amd-amdhsa and gfx1250.
Wave32 is the pinned GCNSubtarget default for this CPU. The only accepted
explicit feature is `+wavefrontsize32`. The contract checks equal machine
headers, layout and features. The model pin is separate from the capture
compiler, which can be unknown on supplied dumps. A conflicting compiler
revision is refused.

[Selected.lean](../../GMIR/Machine/Selected.lean) executes the normalized
GMIR instruction using `execInsts` on active work-items. The theorem
`sourceStep` identifies the `Program.step` return for every output list.
The bridge uses a fresh result and one shared input per whole physical
register. The incoming destination is part of the frame even when the
block reads it only through inactive preservation. A machine pair starts
from one concrete state and compares the complete returned state.
Selected MIR has no byte layout. Both sides map the single exit to the
continuation of the canonical four-byte add. No claim about code size or
PC offsets of a later layout follows.

| Production case | Expected function result |
| --- | --- |
| Legalizer to instruction selection | PROVED |
| Duplicate the first add operand | REFUTED on an active work-item |
| Write zero to lane 7 of the result | REFUTED with EXEC bit 7 clear |
| Extra equality comparison of zero with zero | REFUTED with incoming SCC clear |
| Exchange the SSA names of an input and the result | PROVED |
| Read the second operand twice in the renamed function | REFUTED at the returned sum |

`BoundaryBlock/v1` records every line and both COPY maps. Its resolved
code lists destination, lhs and rhs, optionally followed by the two
comparison constants or the write register, constant and lane.
Revision 2 binds the result temporary, its return COPY and both flag sets.
The flagged source executes the GMIR instruction. `flaggedSource_eq` relates
that execution to the expression used by `lowerFlags`. For a selected add
retaining flags, `retainFlags` additionally requires the same flags and
resolved operands. This case supports GMIR to selected SSA only.
The rename theorem relates distinct SSA definitions and their uses. Operand
exchange is justified by add commutativity. The GMIR source may carry
`nsw`, `nuw` or both. A defined flagged result equals the machine sum,
while an overflowing result permits the machine bits. A flagged source
without an applicable theorem returns `UNKNOWN`. An incoming destination
that supplies only inactive cells has origin `incomingFrame`.
The search uses these theorems or an exact bit-vector
separation constraint. A missing proof or an unconfirmed model leaves
`UNKNOWN`. The kernel checks the positive function proposition or its
negation at a legal witness. Strict replay reconstructs both blocks and
the contract from the capture, compares each bound file, checks the
library and re-renders the exact Lean theorem and program echoes.
A GMIR certificate with replacement digests cannot supply that theorem.

## Instruction identity

The [fixture](../../tests/machine/add.ll) returns both inputs and the sum so that the
two inputs stay live and the allocator puts the result in a third register.
The model source pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.
The [capture test](../../tests/test_machine_add.py) uses the Phase 2.8 real-pass
`llc` (LLVM 24.0.0git, SHA-256
`2c404c906bbdee1b01d51bd47396cf2019fd771e545d40458796f68a8a1de53f`).
It checks the complete block bodies after legalization and the final register rewrite,
runs MachineVerifier on both snapshots and checks the emitted word.
The expected correspondence is

| Stage | Instruction |
| --- | --- |
| Legalizer | `%10:_(i32) = G_ADD %0, %1` between input COPYs from v0 and v1 and a result COPY to v2 |
| Instruction selection | `%10:vgpr_32 = V_ADD_U32_e64 %0, %1, 0, implicit $exec` with zero clamp |
| Post-RA | `renamable $vgpr2 = V_ADD_U32_e32 $vgpr0, $vgpr1, implicit $exec` |
| gfx1250 VOP2 | `v_add_nc_u32_e32 v2, v0, v1`, bytes `00 03 04 4a`, class 597 in lean-rj-isa |

The plan's `v_add_u32` denotes the no-carry form. There is no implicit definition.
The ABI for this instruction is explicit in [Add.lean](../../tests/machine/Add.lean).
The LLVM capture tests the correspondence to that ABI. The root GMIR library imports the machine bridge. The isolated ISA test
proves `decoded` and `lowering` for every e32 VGPR register triple,
including aliases. The class table, instruction length, operand slots,
selector validation and absence of DPP are checked before `issueAgrees`.
`captured` specializes the encoding to the emitted word. The selected
function theorem uses the registered semantics for the unclamped SSA form.
It does not verify the allocator or the compiler.

## Contract

Each hardware lane has its own scalar GMIR register file. An ordinary physical live-in
has arbitrary defined bits shared by both sides, fixed until the next definition.
The input indices name the physical frame, including the two COPY results and old v2.
They are injective and disjoint from the new SSA result. Reading a register twice uses
the same bits. No condition freezes unrelated virtual inputs or intermediate poison.
The source uses `GMIR.add`. The theorem `gAdd_expr` identifies its active result with
the existing `Expr.bin .add` evaluator. Each inactive work-item keeps its old destination.

[GMIRToMachine](../../GMIR/Bridge/GMIRToMachine.lean) proves entry satisfiability,
coverage of the defined source domain and coverage of every concrete state.
`BehaviorRefines` quantifies over all related pairs, including every allowed realization
of poison bytes. The existence witness never chooses the inputs of the refinement.
The target must return normally with an empty event log, the mapped result and
the same frame. Logical outputs use `Concretizes` for each register and byte.
The concrete memory must also equal its entry value, including all permissions.
Neither instruction accesses memory. The sequential context assumes no external
writes or observations of intermediate states. No address space is assumed private.

The [ISA bridge](../../tests/machine/IsaBridge.lean) uses the prebuilt Lean 4.37.0
libraries of lean-rj-isa `df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5`
and its pinned lean-rj-arith `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`.
It decodes the word, checks the locked body with `mirrorB_add` and proves agreement
with the actual ALU issue on the full projection. The ISA condition is `Ready`
with the full gfx1250 allocation, bank zero, EXEC covered by the write mask, an issuable
wave and no pending memory trap. Every Wave32 EXEC has such a state.
The projection includes v0–v255, s0–s101, Wave32 EXEC and VCC, STATUS.SCC, byte PC
and MODE including the FP controls. The integer add has no FP operation or FP mode
assumption beyond the bank restriction. Only active destination cells change.
Both sides fall through to PC + 4. Memory accompanies the register-only ALU step
as an unchanged external frame. No memory instruction is modeled.

The [rename](../../GMIR/Machine/Renaming.lean) computes a sum in a temporary and
adds the first operand again using that temporary. Only the two dead scratch registers
may differ on exit. The tests rename v3 to v4 and negate the same contract for a
wrong second add. The other three negations use one defined entry with EXEC = 1,
v1 = 1 and the other registers zero. They respectively duplicate v0, overwrite inactive
lane 1 and set SCC. These are fixed logical witnesses checked by Lean.
No discovery function, input search or sampling is involved.

## Reproduction

Run from the root with the pinned tools and prebuilt external libraries.
Only the last command needs the other checkouts. It verifies their identities and
uses a process-local Lean path. Lake has no new package dependency.
The first pair below is the production lowering. The separate ISA bridge
uses the emitted word. The last command expects RJ_ROOT to contain both pins.

```bash
lake build
args=(-mcpu=gfx1250 -global-isel -global-isel-abort=1 -verify-machineinstrs)
"$LLC" "${args[@]}" -stop-after=legalizer tests/machine/add.ll -o generic.mir
"$LLC" "${args[@]}" -stop-after=instruction-select tests/machine/add.ll -o selected.mir
gmir diff generic.mir selected.mir --semantic-profile gmir-to-machine --output lower
gmir replay --strict --evidence lower
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest -v test_machine_add test_selected
python3.13 -B -S -u -m unittest -v tests.machine.isa
```
