# Summary of the memory effects of a region

A region is a list of instructions that runs from its start to its end: a block, or a part
of a block. This document defines its summary (Phase 2.8, C4). The definitions and the
theorems are in [MemorySummary.lean](../../GMIR/MemorySummary.lean), and the tests are
[test_summary.py](../../tests/test_summary.py) and
[RegionResize.lean](../../tests/RegionResize.lean).

## Contents

`accesses` computes the summary from the instructions. It has one entry for each access,
in the order of the program.

| Item of the assignment | Where it is |
| --- | --- |
| Read footprint, write footprint | `range` of each access: address space, root register at the entry of the region, offset and size. `write` says which kind it is. |
| Memory inputs and outputs | The accesses that read and those that write. `outputs` has each register that the region writes. |
| Conditional effects | `edges` of each region: target, condition register and value. An access runs only if its region runs. |
| Address and value dependencies | `needs`: the earlier loads of the region that the address or the stored value needs |
| Alias dependencies, order | `after`: the earlier accesses that must stay before this one. One of the two writes, and nothing shows that the ranges are apart. |
| Dependencies between regions | `outputs`: the root of each written register at the entry of the region, or the loads that it needs. `moves` of an edge: the PHIs. |
| Escaping objects | A function with an escaped frame object has no program and no summary (`escaped-object`) |
| Observable effects | `observed` of each access: false for a frame object that nobody reads after the return. `contract.json` has the address spaces. |
| The access itself | `at`: the place in the region. `origin`: the instruction of the MIR text. `size` and `align`: also known if the range is not. |
| Unknown and unsupported effects | The function has no program, no summary and no verdict. The answer names the effect. |

A store of a vector to memory with a smaller alignment, and each vector access of a frame object, has one more entry: a read
of the complete range with the `origin` of the store. The program of the model has this load, because it checks the alignment of the
complete range ([stores.md](stores.md)). MIR has no such load. So the read footprint can be larger than the one of MIR, and it is
never smaller.

If an address is not a root plus a constant, for example because it comes from a load in
the region, the range is `null`. The access then stands for the **complete** store. It is
never dropped.

## What is proved

The summary is computed by a Lean function, so no Python code decides what it contains.

| Theorem | Statement |
| --- | --- |
| `accesses_shown` | An execution does exactly the accesses of the summary, in this order, and each one inside its range. |
| `region_roots` | The root of a register in `outputs` gives its value at the end of the region. |
| `region_frame` | A byte outside each written range keeps its value. So does each register outside `outputs`, and each permission. |
| `region_reads` | The registers after the region depend on the memory only through the ranges that it reads. |
| `reads_matter` | They do depend on them: the same registers and two memories can give two results. |
| `order_sound` | Two accesses without the relation `before` both read, or they have no common byte. |
| `MemorySim.region` | The rule of the function theorem. |

## Use in a proof

The rule `region` lets the old side run a complete region alone. Its effect on the relation
of the memories comes only from the summary: each written range becomes different, an
unknown range makes the complete store different, and each fact about a range that no
write can use stays. The search uses it if the new side has no instruction for the region.
If the search finds no proof with this rule, it tries again without it.

No rule compares two summaries. Equal sets of ranges do not show that two regions are
equivalent: the values and the order can be different. A relation between two loads needs
the same bytes in both memories, and never only the same address register.

`memory.json` has the summary of both functions, as Lean prints it. Strict replay demands
it, computes it again and refuses a different one.

## Order for later work

The summary keeps each access, its position, its condition, its dependencies and its
order. So the operations of a region can be found again one by one. A region is not one
atomic step, and the summary does not say that it is.

This is a statement about the representation. There is no semantics for a second wave or
another agent here, and no proof in this repository is a statement about one.

## Ledger

P is proved, R is refuted, T is a theorem or an example in `RegionResize.lean`, S is a check
of the structure in `test_summary.py`. The names are pairs of `summary_cases.py`. The
expected results were written before the first run.

| Item | Evidence |
| --- | --- |
| 28C14 no access is missing | `accesses_shown` T, `region_writes`, `region_covered_part`, `region_unknown` R, `test_a_smaller_summary_is_rejected` |
| 28C14 frame condition | `region_frame` T, `region_keeps`, `region_frame`, `region_covered` P, `region_changes` R |
| 28C14 guard | `guard_kept` P, `guard_removed`, `guard_added` R, a changed edge is rejected |
| 28C14 address from another region | `region_roots` T, `address_forward` P, `address_stale` R, S, a removed `needs` is rejected |
| 28C14 two states of the memory | `reads_matter` T, `state_same` P, `state_new` R |
| 28C14 no evidence for ranges | `alias_unknown` R, `Kernel` tests |
| 28C15 read then write | S, `order_read_write` P, `order_read_write_swapped` R |
| 28C15 write then read | S, `order_write_read`, `order_apart_swapped` P, `order_write_read_swapped` R |
| 28C15 access in a branch | S, `order_branch` P, `order_branch_moved` R |
| 28C15 accesses in a loop | S, `order_loop` P, `order_loop_moved` R. [Bulk operations](bulk.md) and [general loops](composition.md) have their own tests. |
| 28C15 two regions with one object | S, `order_shared` P, `order_shared_moved` R |

An interpreter of the MIR text that shares no code with the pipeline checks each P and R. `Verifier` gives both sides of
each pair to the machine verifier of LLVM.

## Commands

```sh
lake build
lake env lean tests/RegionResize.lean
python3 tests/test_summary.py
```
