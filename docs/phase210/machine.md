# Phase 2.10.5 · Register add on one gfx1250 wave

The Machine stage checks one unflagged GMIR add and one temporary rename in Lean.
It adds no importer, command, certificate, replay mode or product verdict.
The stage base is `5edee96e850e054964a4fd222a1f4f6e7f57a612`.
The [ledger](ledger.json) identifies requirements by line of the original plan.
A prepared row leaves product integration to the corresponding formal stage.
Pending rows have no evidence in this isolated checkout.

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
| Post-RA | `renamable $vgpr2 = V_ADD_U32_e32 $vgpr0, $vgpr1, implicit $exec` |
| gfx1250 VOP2 | `v_add_nc_u32_e32 v2, v0, v1`, bytes `00 03 04 4a`, class 597 in lean-rj-isa |

The plan's `v_add_u32` denotes the no-carry form. There is no implicit definition.
The ABI for this instruction is explicit in [Add.lean](../../tests/machine/Add.lean).
The LLVM capture tests the correspondence to that ABI. The Lean claim covers the
add at this boundary, excluding the surrounding function, allocator and compiler.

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
The new modules are separate build targets because the product does not import them.

```bash
lake build GMIR.Bridge.GMIRToMachine GMIR.Machine.Renaming
lake env lean tests/machine/Add.lean
LLC=/home/nod/llvm-project/build/bin/llc python3.13 -B -S -m unittest -v tests.test_machine_add
RJ_ROOT=/home/nod/lean-migration-4.37.0 python3.13 -B -S -u -m unittest -v tests.machine.isa
```
