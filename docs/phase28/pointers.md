# Pointers: addresses, objects, casts and alignment

This document gives the meaning of AMDGPU pointers in the theorem about a whole
function. [Pointer.lean](../../GMIR/Pointer.lean) has the proofs.
[region_pointer.py](../../integration/region_pointer.py) is the trusted reader.
All entry points use it, because they share one graph builder.

## What a verdict states

The reader replaces a supported pointer operation by integer operations on the
address. Then the existing function theorem applies. A verdict compares address
bits and poison. It does not state that a pointer can be dereferenced or which
object it can access. Two pointers with equal bits can have different
permissions (`address_is_not_permission`). [memory.md](memory.md) gives the meaning
of a memory access, and [architecture.md](architecture.md) defines the memory model.

## Address spaces

| Space | Pointer and index width | Null |
| --- | --- | --- |
| 0 flat, 1 global, 4 constant | 64 | 0 |
| 3 local, 5 private | 32 | -1 |

The data layout of the module must state these widths. A space that the layout
omits, changes or lists as non-integral has no model. Other spaces and other
architectures have no model.

No supported space has an index that is narrower than the pointer. The theorem
`ptrAdd_chain` covers that case, and `full_width_add_is_wrong` shows the error
of a full-width addition. This evidence is abstract. There is no production
support for such a space.

## Operations

| MIR | Meaning | No verdict |
| --- | --- | --- |
| `G_PTR_ADD` | Addition modulo the width. `nuw` gives poison if the unsigned addition wraps. `nusw` gives poison if the unsigned address plus the signed offset is no address. | `inbounds` |
| `G_PTRMASK` | Bitwise AND | Mask of another width |
| `G_PTRTOINT`, `G_INTTOPTR` | The same bits. A narrower result is a truncation and a wider one is a zero extension. | A non-integral space |
| `G_ADDRSPACE_CAST` between 0, 1 and 4, and `G_BITCAST` between them | The same bits | |
| `G_ADDRSPACE_CAST` 0 to 3 | The low half. Null 0 becomes -1. | |
| `G_ADDRSPACE_CAST` 3 to 0 | The aperture and the address. Null -1 becomes 0. | |
| Other `G_ADDRSPACE_CAST` | None | All |
| `G_CONSTANT` with a pointer type | The bits | Another width |
| `G_MERGE_VALUES` with a pointer result | The integer parts, low part first | Pointer parts |
| `COPY`, `G_SELECT`, `G_ICMP`, PHI, return | The address | |
| `G_FRAME_INDEX`, `G_GLOBAL_VALUE` | The address of an object | See below |
| `G_ASSERT_ALIGN` | The operand, or poison if it is not a multiple | |
| `G_CONSTANT_POOL` | None. The AMDGPU legalizer of the model pin has no rule for it. | All |

To form an address outside an object is defined. Only an access needs the object
(`form_outside_object`).

A cast with `nonnull` gives poison for null (LangRef, `addrspacecast`). Null is the
null of the source space. The reader writes the pointer minus 1 plus 1 with `nuw`,
which wraps for null only (`nonnull_rows`, `nonnull_local_rows`).

`nusw` with a constant offset is one operation: `nuw G_ADD` for a positive offset
(`nusw_nonneg_rows`) and `nuw G_SUB` for a negative one (`nusw_neg_rows`). The offset 0
adds no condition. `nuw nusw` with a negative constant is poison at each address
(`nusw_nuw_neg`). Another offset needs a comparison (`nusw_rows`).

### Aperture

The aperture is the high half of the local address window. The hardware fixes it
and the module does not state it. A subtarget with aperture registers reads it from
`$src_shared_base`. An older subtarget, for example gfx803, loads it from memory. The
model uses the name `$src_shared_base` for both. It is an input of the function, so a
proof covers each aperture. A refutation cannot select one. The entry state of a refutation
omits the register, and the kernel checks the difference for each value (`Program.refutesAbove_sound` in
[Above.lean](../../GMIR/Above.lean)). A pair whose difference needs one aperture is not `REFUTED`. The round trip from local to flat to local needs an aperture
that is not zero (`local_round_trip`). The tool has no such premise, so it gives
no verdict for this round trip. The round trip from flat to local to flat is not
the identity (`flat_round_trip_is_wrong`).

## Objects

The address of a frame object or a global is an unknown input. Its name in the
evidence holds what places the object:

```text
$object.frame.0.<digest of the stack table>.size16.align16.strong
$object.global.a.<digest of the declaration>.size64.align16.strong
```

### Correspondence of two captures

Two captures share an input only if `region_pointer.correspond` confirms that it is
one address. It decides one time for the pair, before a graph contains an address.
The proof, the refutation and the strict replay use this result. The strict replay
calculates it again from the two stored MIR texts.

- Frame objects. The address follows from the complete stack table and the index of
  the object. The two tables must be equal at each index: the size, the alignment, the
  type, the stack ID and each other field, the fixed objects and `frameInfo`. Only the
  names and the debug information can be different.
- The name of an alloca is only a check. A compiler can rename an alloca, and an object
  without a name is permitted. But if one name is at two indexes in the two captures,
  the order of the objects changed, and no frame object has a partner.
- Globals. The name and the declaration must be equal. The digest covers each type,
  attribute group and metadata node that the declaration refers to. The numbers of the
  nodes and the debug location are not part of it.
- A compiler can rename an `internal` or `private` global. Such a global also needs one
  IR text of the function in both captures, and this text must name the global.
  Metadata, debug locations and attribute groups are not part of the text.
  `@llvm.amdgcn.module.lds` is the exception, because LLVM reserves the name.
- Local memory also needs `!absolute_symbol` with one address. The AMDGPU pass that
  lowers local memory writes it. The legalizer places each other variable at its first
  use, and the order of the uses can be different in two captures. Such a variable has
  no partner, also if its declaration is equal (`llc_local`).

An object without a partner has the gap `unmatched-object`, and the function gets no
verdict. The instruction then holds a digest of its own capture. The input names and
these digests are in the graphs, so they are in the evidence and in the semantic key.

The rule can refuse a correct pair, for example if a compiler adds an alloca.

### Other rules

- The address is a multiple of the declared alignment. A proof uses nothing else.
  Thus it holds if two names have one address.
- A refutation needs a possible place of the objects. `require_layout` checks the
  alignment, the size, the overlap and the range. The strict replay repeats the check.
- A refutation needs a difference at each place. See the next section.
- `weak` marks an object that can share its address: a weak or external symbol, or
  a constant that can merge. A refutation cannot compare it with another object.
- `fixed` marks an object whose address the compiler can select, for example local
  memory. A refutation can use one such object if the difference exists at each place. It
  cannot use it together with another object.
- Local memory has an address only in a module entry function: a kernel, a shader,
  `amdgpu_gfx` or `amdgpu_cs_chain`. In another function the legalizer writes a trap,
  so the use has no model. `@llvm.amdgcn.module.lds` is the exception.

These forms have no model: a fixed or dead frame object, an object on another
stack, an alias, a thread-local variable, a symbol with an offset and dynamic local
memory (a variable of size 0 in space 3, or an external one of unknown size).

### Named assumptions

The captures do not state where a frame object or a symbol is. A claim that reads such
an address depends on an assumption. The part `placement` of the contract names it.
So the name is in the digest of the contract, in the report (`assumptions`) and in the
answer of the strict replay, and the strict replay makes the list again from the MIR.

| Name | Meaning | In a claim |
| --- | --- | --- |
| `frame-index-has-one-address` | Both functions run with one address for each index of the stack table. The claim holds for each such address. | Each claim with a frame address |
| `symbol-has-one-address` | Both functions run with one address for each symbol with one declaration. | Each claim with the address of a global |
| `symbol-can-have-each-aligned-address` | A linker can select the place that the refutation shows. | Only a refutation, and only for a symbol that the compiler does not place. Each aligned address above 0 counts as a possible place, also one below 64 KiB: `ptrtoint @a < 65536` to 0 is REFUTED with `@a` at 4096 under this name |

The first assumption is necessary. An equal stack table does not give equal frames.
`PEI::calculateFrameObjectOffsets` (PrologEpilogInserter.cpp:908-945 at the model pin) places the
slots of the callee-saved registers and an early scavenging slot before the other objects,
and these slots are not in the table before register allocation.
`test_placement.Pressure` compiles two functions with one table and another register
pressure. llc places the object `a` at the offset 4 in one function and at 0 in the other. The
result for this pair is `UNKNOWN`, because its sides differ in the order of independent
instructions. The row shows the assumption also without a claim, and each `PROVED` or
`REFUTED` that reads a frame address shows it.

A claim with a memory access also names `memory-interference:no-other-agent` and
`memory-bytes:defined-or-poison`.

### Refutation and the place of the objects

A counterexample uses one place of the objects. The compiler and the linker select
another one, and the captures do not state it. For example, two allocas of 16 bytes
have a distance of 16 in the frame of `llc_distance`. A counterexample with a gap
between them is a state that the program never has
(`distance_depends_on_the_place`).

Thus `region_pointer.require_each_place` accepts a counterexample only if the
difference exists at each place. It follows each address through the two Lean
programs of the refutation. An address is an object and a constant offset.

| Use of an address | Result |
| --- | --- |
| Copy, PHI, `G_SELECT` operand, add or subtract a constant | An address |
| Mask that the alignment of the object makes exact | An address (`aligned_add_mask`) |
| Subtraction of two addresses of one object | A constant |
| Branch, comparison, flag, or another operation | No refutation |

The path through the function, the poison and the undefined behavior do not depend
on an address then. The results decide:

| Results of the two functions | Refutation |
| --- | --- |
| Two offsets from one object | Permitted (`offsets_differ_at_each_place`) |
| Two addresses inside two `strong` objects of one class | Permitted (`Object.Apart.addresses_differ`) |
| Two values without an address | Permitted |
| An address and another value, or an address outside its object and another object | None |

The check applies if the function pair uses a frame object or more than one object.
One global alone can have each aligned address, because a linker places it. The
claim names this assumption. The strict replay repeats the check.

The rule can refuse a correct refutation. For example, `frame_mask_weak` clears four
bits of an object with an alignment of 4. In the frame of this test the object is at
the offset 16, so the mask changes nothing and there is no verdict.

## Registers that share storage

`$vgpr2_vgpr3` in one function and `$vgpr2` in the other function are two inputs of
the claim. A proof holds for each pair of values, thus also for the possible ones. A
refutation can select values that no machine state gives. Therefore
`render_refutation` rejects two inputs that share storage or that have an unknown
register name. The search and the strict replay use this function. The lanes of one
vector shape are separate storage. Two other views of one register, also its two
halves (`_lo16` and `_hi16`), get no function claim: `register-overlap`
(`region_core/contract.py`). If one of the views has vector lanes, `check_views`
(`region_vector.py`) stops the pair before the search: `register-view`. Such a pair
has no contract, so strict replay reports `NO_EVIDENCE` for it.

One function can also read `$vgpr0_vgpr1` and write `$vgpr0`. [loads.md](loads.md)
gives the condition.

## Alignment

The alignment of an object comes from its declaration. `G_ASSERT_ALIGN` gives it to
its result only. Another use of the operand, or a use on another path, gets no
alignment. `p + 4` does not keep an alignment of 16 (`mask_after_add`).

## Cases

| Item | Cases | Theorems |
| --- | --- | --- |
| 28A01 | `chain_*`, `frame_chain`, `global_chain` | `ptrAdd_chain`, `read_chain`, `read_adjacent_differs` |
| 28A02 | `zero_*`, `negative_*`, `wraps_*`, `frame_largest`, `nuw_*`, `nusw_*` | `ptrAdd_back`, `form_outside_object`, `frame_access_inside`, `frame_access_below`, `nusw_rows` |
| 28A03 | Abstract only | `ptrAdd_chain`, `full_width_add_is_wrong` |
| 28A04 | `frame_*`, `global_*`, `llc_*` | `Object.offsets_differ`, `Object.Apart.addresses_differ`, `offsets_differ_at_each_place`, `distance_depends_on_the_place` |
| 28A05 | `round_trip_*`, `narrow_cast_*`, `wide_cast_*` | `narrow_round_trip`, `address_is_not_permission` |
| 28A06 | `buffer_*`, `cast_5_0_state`, `bitcast_3_5`, `test_non_integral_and_reserved_spaces`, `test_non_integral_casts_keep_a_gap` | |
| 28A07 | `cast_*`, `legalized_*`, `null_*`, `local_*`, `flat_local_flat` | `flatToLocal_rows`, `localToFlat_rows`, `local_null`, `nonnull_rows`, `flatToLocal_nonnull_rows`, `localToFlat_nonnull` |
| 28A08 | `mask_*`, `frame_mask*`, `global_mask*`, `assert_*` | `mask_aligned`, `mask_after_add`, `aligned_add_mask`, `assertAlign_shifts` |

The pairs are in [pointer_cases.py](../../tests/pointer_cases.py) and
[object_cases.py](../../tests/object_cases.py). Each pair goes through `gmir diff`
and strict replay. An interpreter of the MIR text that shares no code with the
pipeline checks each verdict. The difference of the bytes at `p + 12` and `p + 11`
is a theorem (`read_adjacent_differs`). The function pair `chain_*_wrong` compares
the addresses.

## Limits

These correct pairs get no function verdict. No wrong verdict follows from them.

- `inbounds`, because it needs the object. The gap is `unmodeled-pointer-flag`.
- `nusw` with an offset that the function calculates from the same pointer. The search ends
  with `UNKNOWN`, or the composition gives `REGIONS_PROVED`.
- Local to flat to local, because the aperture has no premise.
- Vectors of pointers. No mandatory row of the inventory has them.

```sh
lake build
python3 tests/test_pointers.py
python3 tests/test_objects.py
python3 tests/test_placement.py
```

## Sources

The model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`. The head of
`region_pointer.py` lists the files and lines. The register-pressure test uses the llc
that `docs/phase26/coverage.json` names as `historical`, because no binary of the pin
exists on the machine.

The LLVM text on `G_PTR_ADD` does not define `nuw`. The rule here is the one of
`getelementptr` in LangRef.
