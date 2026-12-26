"""Functions with sequential memory: import, contract, proof text and refutation text. Trusted part.

`effects` turns each memory instruction of a graph into one `GMIR.MemoryEffect`, or names its gap. No other
code gives a memory instruction a meaning, and no effect is dropped: a function with an effect outside this
model gets no verdict. `MemoryProgram` is the program that GMIR/MemoryProgram.lean defines. `contract` states what
the two functions of a pair must agree on. `render` and `render_refutation` write the Lean text from a proposal of
region_memory_search.py. Lean checks each step in the kernel and prints both programs and the contract back.

Execution scope. One execution context with sequential memory. No other agent changes the memory while the
function runs, and no other agent sees an intermediate state. The contract states this as `interference`, and it
is no claim about concurrent execution. A volatile, atomic, fence or unknown effect has a gap here.

Observation. Each byte of each address space is observed at each return, with the registers of the same execution.
A frame object is not observed, because its lifetime ends at the return. This needs that its address stays in the
function (`frame_values`). Each other use of the address is the gap `escaped-object`. The two graphs and this rule
give the contract. No document of a search and no instruction of one side can make it smaller.

The memory part of the comparison contract (28G06). docs/phase28/architecture.md defines each value of `MODEL`. The part
is in the contract, thus in its digest, in the semantic key and in each evidence manifest, and strict replay calculates it
again from the stored MIR. Each pair with a memory effect or a pointer has it, and `accesses` says which. Only a pair whose
effects all have a model has the observation (`observed`, `spaces`, `premises`, `frames`). Without the observation a pair with
an effect gets no function verdict (`region_core.contract.memory_gaps`). A pair without the part has no instruction that this
reader knows as a memory access. That is no statement about an unknown instruction, which has a gap of its own.

Sources. The line numbers are those of the LLVM checkout dad0d102e174. The model pin 37a1706d0eac1774701a0a44d9fb4fa542f56fde
has the same text. The directories: llvm/lib/CodeGen has Machine*.cpp, llvm/lib/CodeGen/GlobalISel has LegalizerHelper.cpp,
llvm/lib/Target/AMDGPU has AMDGPU.h, AMDGPUAliasAnalysis.cpp and AMDGPULegalizerInfo.cpp, llvm/include/llvm/Target has
GenericOpcodes.td, llvm/docs has LangRef.md and AMDGPUUsage.md, and llvm/docs/GlobalISel has GenericOpcode.md.
docs/phase26/coverage.json has the quotes for `stores` and `constants`, and tests/test_memory_registry.py compares them.

* llvm/lib/TargetParser/TargetDataLayout.cpp:249-253: the widths, and the non-integral spaces 7, 8 and 9.
* llvm/include/llvm/Support/AMDGPUAddrSpace.h:198-209, getNullPointerValue: -1 for private, local, region and VGPR, and 0 for each other space.
* AMDGPU.h:672-706, addrspacesMayAlias: the spaces whose pointers can name one byte. The table says `false` for two
  constant pointers, because nothing writes through them. They can name one byte, so MAY_ALIAS has the pair (4, 4).
  The spaces 3 and 5 share no byte with 1 and 4. They share bytes with 0, and `memory_contract` refuses that mixture.
* AMDGPUUsage.md:1841-1850: the spaces 1 and 4 use the same addresses, and the data of space 4 does not change while the
  kernel runs. AMDGPUAliasAnalysis.cpp:97-112, getModRefInfoMask, uses this: no instruction modifies such a location.
* MachineOperand.cpp:1241-1403, MachineMemOperand::print, and MIRParser/MIParser.cpp:3732-3759:
  the default base alignment rounds the byte count up. The pointer-info offset can lower the alignment.
* MachineVerifier.cpp:1258-1321: one memory operand, and a pointer as the address.
* GenericOpcode.md:843, G_LOAD, G_SEXTLOAD, G_ZEXTLOAD: if the result is larger than the memory type, the high bits
  are undefined, sign-extended or zero-extended. LegalizerHelper.cpp:1738 replaces such a G_LOAD with a load of the
  memory type and a G_ANYEXT. So the high bits have the rule of G_ANYEXT in region_choice.py: one arbitrary value
  for each execution of the load.
* MachineVerifier.cpp:1277-1287: an extending load reads fewer bits than its result, and a G_LOAD not more.
* AMDGPULegalizerInfo.cpp:571-603, shouldWidenLoad: "A load is known dereferenceable up to the alignment". See also
  AMDGPURegBankLegalizeHelper.cpp:452 for s8 and s16. Restrict refutation witnesses to this target assumption.
* GenericOpcode.md:884-885, G_STORE: "If the stored value size is greater than the memory size, the high bits are
  implicitly truncated". MachineVerifier.cpp:1301-1304: a G_STORE does not write more bytes than its value has.
* GenericOpcode.md:869-871 and 905, G_INDEXED_LOAD and G_INDEXED_STORE: the new address is the base plus the offset. The
  access is at the base if the last operand is 0 (post-indexed), and at the new address if it is 1 (pre-indexed).
  GenericOpcodes.td:1446-1449 gives the order of the operands: value, base, offset, mode.
* LangRef, load and store: an access with a wrong alignment is undefined. The bytes of an integer are in
  the order of the data layout, which is little-endian for AMDGPU.
* LangRef.md:4953-4965, vector type: the elements have the layout of an array if they are byte sized, and there is no padding.
  "For little endian element zero is put in the least significant bits of the integer", so it is at the lowest address.
  The alignment and the range of the access are those of the complete vector. LangRef does not say what one poison element
  does to the bytes of the others. As in an array, each element has its own bytes here, and only these become poison.
* LangRef, alloca: the memory is not initialized, and it is released when the function returns.

A byte of a frame object that is not initialized is `undef` in LangRef and poison in GMIR/MemoryProgram.lean. Poison
permits more. So a proof needs that the old side never reads such a byte (`uninitialized`), and a refutation
needs that the new side never reads one (`MemoryProgram.readsDefined`).
"""
import copy
import json
import math
import re

import proof
import region_pointer   # It puts region-core on the path, so it comes before the other modules.
import region_bulk
import region_edges
import region_partial
import region_reads
import region_unread
from families.logic import inverted_guard
from region_context import guarded
from region_choice import UNDEF, ChoiceProgram, is_site, lean_site, source, undefined_values
from region_core import evidence, schema
from region_core.canon import canonical, digest, require
from region_core.contract import REFINES
from region_core.storage import clashing
from region_float import floating, is_fp
from region_program import (AXIOMS, PLACES, SEQUENTIAL, Rejected, Unsupported, brief, certificate_source, echo_inst, echo_term, lean_inst,
                            check_entry, lean_entry, lean_list, lean_term, location, run_lean, target, triples, width)
from target import COPY_ABI, byte_order

ACCESS = re.compile(
    r"(G_LOAD|G_ZEXTLOAD|G_SEXTLOAD|G_STORE|G_INDEXED_STORE [01]) :: \((load|store) \(([spi])(0|[1-9][0-9]*)\)"
    r"(?: (from|into) (?:%ir\.(?:[-\w$.]+|\"[^\"]*\")|@(?:[-\w$.]+|\"[^\"]*\")|%stack\.(?P<stack>[0-9]+)(?:\.[-\w$.]+)?|unknown-address|`[^`]*`)"
    r"(?: [+-] (?P<offset>[0-9]+))?)?(?:, align (?P<align>[1-9][0-9]*))?"
    r"(?:, basealign (?P<basealign>[1-9][0-9]*))?(?:, addrspace (?P<space>[1-9][0-9]*))?\)"
    r" \[(?P<defs>[^\[\]]*) <- (?P<reads>[^\[\]]*)\]")
# A load or a store of a vector. region_vector.py leaves it as one instruction with an operand or a result for each lane.
VECTOR = re.compile(r"(?P<head>G_LOAD|G_STORE) :: \((?P<kind>load|store) \(<(?P<n>[1-9][0-9]*) x [si](?P<w>[1-9][0-9]*)>\)(?P<rest>.*) "
                    r"\[(?P<types>[^\[\]]*)\] \[(?P<now>[^\[\]]*)\]")
ATTRIBUTE = re.compile(r"\((?:[^()]*\b(?:non-temporal|dereferenceable|invariant)\b|\"[^\"]*\" )|, (?:basealign|![a-z])")
ATOMIC = re.compile(r"\b(?:syncscope|unordered|monotonic|acquire|release|acq_rel|seq_cst)\b")
# The rule for the high bits of a register that is wider than the memory type.
LOADS = {"G_LOAD": "any", "G_ZEXTLOAD": "zero", "G_SEXTLOAD": "sign"}
STORES = ("G_STORE", "G_INDEXED_STORE")
# Seconds for the Lean check of one function theorem or of one counterexample. A slow check on a busy machine is no
# rejection, so both have the same large limit. GMIR_LEAN_SECONDS lowers it (region_program.run_lean).
LEAN_LIMIT = 900
# These pointers can name the same bytes as a flat pointer, but at another number.
WINDOWS = frozenset((3, 5))
# The identity of the memory model. Each entry changes what a claim about memory means, so each entry is in the comparison
# contract, and the contract is in every key and in every evidence file. Raise `modelVersion` for each new entry and for each
# change of the meaning of a value below, with another revision of ComparisonContract.v1.json, which lists the only values that a reader accepts. Old
# evidence is then stale. A model for more than one execution context must have another `model`, `scope` and `interference`.
# Then no evidence of this model has its contract.
MODEL = dict(
    model="sequential", modelVersion=3,
    # Execution scope. The complete function runs in one execution context.
    scope="one-execution-context",
    # Interference. While the function runs, no other agent changes a byte that it reads or sees an intermediate state. This is a
    # condition of the claim. It is no fact about global or local memory.
    interference="no-other-agent",
    # Observation policy. `OBSERVED` names the bytes.
    observation="returns-and-final-memory",
    # Alias assumptions. The premises of the caller, such as `noalias`, are in `premises`, and no proof uses them.
    alias="unknown-without-proof",
    aliases="ranges can overlap unless their addresses show the opposite; only a frame object without an escape is separate",
    # Object validity. A refutation needs an entry state that has these permissions.
    validity="checked-at-each-access",
    objects="both sides start with equal permissions; an access without a permission or with a wrong alignment is undefined",
    bytes="defined-or-poison",
    # Address-space interpretation (`Place.store` of GMIR/MemoryEffect.lean).
    stores="spaces 0, 1 and 4 are one memory with equal addresses; 3 and 5 are each their own; a frame object is its own",
    # `MemoryContract.Entry.constant` of GMIR/MemoryProgram.lean.
    constants="a byte that space 4 can read is not writable through space 0 or 1 while the function runs",
    # region_bulk.py.
    copies="a copy with a partly undefined source makes its complete destination undefined; "
           "no claim depends on equal ranges of an inline copy")
# The name of the model in the semantic profile. The profile is in each region pair and in each statement key.
PROFILE = f"+{MODEL['model']}-memory-v{MODEL['modelVersion']}"
OBSERVED = "each byte of each address space at a return"
LAYOUT = "little-endian"
BIG = "big-endian"
ORDERS = {LAYOUT: False, BIG: True}
# Address space: the widths of the pointer and of the index, and the null value.
SPACES = {0: (64, 64, 0), 1: (64, 64, 0), 3: (32, 32, -1), 4: (64, 64, 0), 5: (32, 32, -1)}
MAY_ALIAS = {0: (0, 1, 3, 4, 5), 1: (0, 1, 4), 3: (0, 3), 4: (0, 1, 4), 5: (0, 5)}
ARCHITECTURES = ("amdgcn", "amdgpu")


def is_access(ins):
    return bool(ins["effects"] and ins["effects"]["events"])


def present(graphs):
    """Some instruction of the pair has a memory effect. `graphs` holds graph documents."""
    return any(is_access(ins) for g in graphs for ins in g["instrs"])


def frame_object(read):
    """The name of the frame object whose raw address this operand is, or None."""
    found = region_pointer.described(read["loc"]) if "loc" in read else None
    return read["loc"] if found and found[0] == "frame" else None


def frame_values(graph):
    """Values that are the address of a frame object: definition -> (object input, definition of its base, offset).

    An object input is an unknown number. Its address is this number with the low bits cleared to the alignment, so
    `region_pointer.address` writes a copy (`raw`) and a mask. An offset is None if it is not a constant. Raises Unsupported
    if a raw number has a use that is not its mask, or if an address has a use that is not in this list: a copy, the
    first operand of an addition, or the address of a load or a store.
    """
    constants = {ins["id"] + "#0": int(ins["reads"][0]["imm"], 16) for ins in graph["instrs"] if ins["opKey"] == "const"}
    rows, raw, changed = {}, {}, True

    def step(ins):
        """The new row of an instruction, as (table, value), or None. `check` decides if the use is permitted."""
        reads = ins["reads"]
        first = reads[0] if reads else {}
        if ins["opKey"] == "COPY" and frame_object(first):
            name = frame_object(first)
            # With an alignment of 1 the copy is the address. Otherwise the mask gives the address.
            return (rows, (name, ins["id"] + "#0", 0)) if region_pointer.described(name)[3] == 1 else (raw, name)
        if ins["opKey"] == "G_AND" and first.get("def") in raw and len(reads) == 2:
            name = raw[first["def"]]
            if constants.get(reads[1].get("def")) == -region_pointer.described(name)[3] % (1 << width(ins["defs"][0])):
                return rows, (name, ins["id"] + "#0", 0)
        if ins["opKey"] == "COPY" and first.get("def") in rows:
            return rows, rows[first["def"]]
        if ins["opKey"] == "G_ADD" and first.get("def") in rows:
            name, base, offset = rows[first["def"]]
            more = constants.get(reads[1].get("def"))
            exact = None not in (offset, more) and not ins["flags"]
            return rows, (name, base, (offset + more) % (1 << width(ins["defs"][0])) if exact else None)
        return None
    # Within SSA form an address has its definition in an earlier row, or it goes through a PHI, which is an escape.
    while changed:
        changed = False
        for ins in graph["instrs"]:
            name = ins["id"] + "#0"
            if len(ins["defs"]) == 1 and name not in rows and name not in raw and (found := step(ins)):
                found[0][name], changed = found[1], True

    def tracked(read):
        return read.get("def") in rows or read.get("def") in raw or bool(frame_object(read))

    def escaped(at):
        raise Unsupported("escaped-object: " + str(at))
    for ins in graph["instrs"]:
        name, uses = ins["id"] + "#0", [k for k, r in enumerate(ins["reads"]) if tracked(r)]
        if any(tracked(w["value"]) for w in ins["writes"]):
            escaped(ins["id"])
        if not uses:
            continue
        if is_access(ins):
            # Only the last operand is the address. A raw number is no address. An indexed access gives the address to a new
            # register, which no row has.
            good = uses == [len(ins["reads"]) - 1] and ins["reads"][-1].get("def") in rows and not ins["opKey"].startswith("G_INDEXED_")
        else:
            # `step` accepted the first operand. No other operand can be an address or a raw number.
            good = uses == [0] and (name in rows or name in raw) and not (ins["opKey"] != "G_ADD" and ins["flags"])
        if not good:
            escaped(ins["id"])
    for edge in graph["edges"]:
        if any(tracked(t["value"]) for t in edge["transfer"]) or edge["condition"] and tracked(edge["condition"]["read"]):
            escaped(edge["id"])
    for leave in graph["exits"]:
        if any(tracked(o["read"]) for o in leave["observes"]):
            escaped(leave["block"])
    return rows


def undefined(graph):
    """Values that depend on a choice which each use can make again: `undef` and IMPLICIT_DEF, before a freeze."""
    always, sometimes = undefined_values(graph)
    found = set(always) | set(sometimes)
    for ins in graph["instrs"]:
        key, *extra = ins["opKey"].split(" ")
        if key == "G_IMPLICIT_DEF" or any(map(UNDEF.fullmatch, extra)):
            found |= {f"{ins['id']}#{k}" for k in range(len(ins["defs"]))}
    moves = [(t["def"], [t["value"]]) for e in graph["edges"] for t in e["transfer"]]
    for ins in graph["instrs"]:
        if ins["defs"] and ins["opKey"].split(" ")[0] != "G_FREEZE" and not is_access(ins):
            moves += [(f"{ins['id']}#{k}", ins["reads"]) for k in range(len(ins["defs"]))]
        moves += [(w["location"], [w["value"]]) for w in ins["writes"]]
    size = -1
    while size != len(found):
        size = len(found)
        found |= {to for to, reads in moves if any(source(r) in found for r in reads)}
    return found


def access(ins, frames, choices):
    """The effect of one memory instruction. Raises Unsupported with the name of its gap.

    The registers are still the operands of the graph: `address` and `value`. `place` is ("space", n), or
    ("frame", object input, definition of the base).
    """
    key = ins["opKey"]

    def gap(name):
        raise Unsupported(f"{name}: {ins['id']}")
    if any(e.get("volatile") for e in ins["effects"]["events"]):
        gap("volatile-effect")
    vector = VECTOR.fullmatch(key)
    if vector:
        n, w = int(vector["n"]), int(vector["w"])
        form, load = f"<{n} x i{w}>", vector["head"] == "G_LOAD"
        values = [dict({"def": f"{ins['id']}#{k}"}, type=t) for k, t in enumerate(ins["defs"])] if load else ins["reads"][:-1]
        # An older compiler prints the element type `s32` for `i32`.
        types = re.sub(r"<([0-9]+) x s([0-9]+)>", r"<\1 x i\2>", vector["types"])
        # region_load.py makes the lanes before region_pointer.py, so region_vector.py wrote these types: reads -> results.
        reads, _, result = types.partition(" -> ")
        pointer = reads.split(", ")[-1]
        if (reads, result) != ((pointer, form) if load else (f"{form}, {pointer}", "")):
            gap("unmodeled-memory-operand")
        if w % 8:
            gap("unmodeled-memory-width")
        if n < 2 or [v["type"] for v in values] != [f"i{w}"] * n:
            gap("unmodeled-memory-operand")
        # One access to the complete range. `MemoryProgram` divides it into its lanes.
        bits = n * w
        key = (f"{vector['head']} :: ({vector['kind']} (s{bits}){vector['rest']} [" +
               (f"i{bits} <- {pointer}]" if load else f" <- i{bits}, {pointer}]"))
        complete = dict({"def": ins["id"] + "!vector"}, type=f"i{bits}")
        out = access(dict(ins, opKey=key, defs=[f"i{bits}"] if load else [],
                          reads=[ins["reads"][0]] if load else [complete, ins["reads"][-1]]), frames, ())
        if any("def" not in v for v in values):
            gap("unmodeled-memory-operand")
        if any(source(x) in choices for x in ins["reads"]):
            gap("ambiguous-undefined-value")
        return dict(out, value=complete, lanes=values)
    m = ACCESS.fullmatch(key)
    if not m:
        op = key.partition(" ")[0]
        gap("unmodeled-bulk-operation" if op in region_bulk.OPERATIONS else
            "unmodeled-memory-opcode" if op not in LOADS and op not in STORES else
            "missing-memory-operand" if " :: " not in key else
            # No order of the operands has a meaning, so the first one is not better than the others.
            "multiple-memory-operands" if re.search(r"\), \((?:[^()]* )?(?:load|store) ", key) else
            "atomic-effect" if ATOMIC.search(key) else
            "unmodeled-memory-attribute" if ATTRIBUTE.search(key) else "unmodeled-memory-operand")
    load, indexed = m[1] in LOADS, m[1].startswith("G_INDEXED_")
    if (m[2] == "load") != load or m[5] and (m[5] == "from") != load:
        gap("contradictory-memory-operand")
    if ins["flags"] or ins["writes"] or ins["effects"]["unknowns"] or \
            len(ins["defs"]) != (load or indexed) or len(ins["reads"]) != 2 - load + indexed:
        gap("unmodeled-memory-operand")
    pointer = m["reads"].split(", ")[-2 if indexed else -1]
    space, address = int(m["space"] or 0), ins["reads"][-2 if indexed else -1]
    if region_pointer.space_of(pointer) != space:
        gap("contradictory-memory-operand" if region_pointer.space_of(pointer) is not None else "unmodeled-type")
    if space not in region_pointer.SPACES or address["type"] != f"i{region_pointer.SPACES[space][0]}":
        gap("unmodeled-address-space")
    if indexed and (ins["defs"][0] != address["type"] or ins["reads"][2]["type"] != address["type"]):
        gap("unmodeled-type")
    value = dict({"def": ins["id"] + "#0"}, type=ins["defs"][0]) if load else ins["reads"][0]
    if not re.fullmatch(r"i[1-9][0-9]*", value["type"]):
        gap("unmodeled-type")
    w = width(value["type"])
    stored = region_pointer.SPACES.get(int(m[4]), (0,))[0] if m[3] == "p" else int(m[4])
    if load and (stored > w or stored == w and m[1] != "G_LOAD"):
        gap("contradictory-memory-operand")
    if not stored or stored % 8 or stored > w or stored != w and m[3] == "p":
        gap("unmodeled-memory-width")
    extend = LOADS[m[1]] if load and stored != w else "none"
    # The effect stores a register with the bytes that change. `MemoryProgram` adds the truncation.
    full = None if load or stored == w else value
    if extend != "none":
        # The effect reads the memory type into a register of its own. `MemoryProgram` adds the extension.
        value = dict({"def": ins["id"] + "!bytes"}, type=f"i{stored}")
    # Only the alignment rounds up. The range still has exactly stored / 8 bytes.
    # The offset describes the MMO, so it does not change the address register.
    base = int(m["basealign"] or m["align"] or 1 << (stored // 8 - 1).bit_length())
    align = math.gcd(base, int(m["offset"] or 0))
    if base & (base - 1) or m["align"] and int(m["align"]) != align:
        gap("contradictory-memory-operand")
    place = frames.get(address.get("def"))
    if place and region_pointer.described(place[0])[2] > 1 << region_pointer.SPACES[5][0]:
        # `MemoryContract.Entry.room` of GMIR/MemoryVector.lean needs this. No layout has a place for the object.
        gap("oversized-object")
    if m["stack"] is not None and (not place or region_pointer.described(place[0])[1] != m["stack"]):
        gap("contradictory-memory-operand")
    if not load and space == 4:
        gap("store-to-constant-memory")
    if any(source(r) in choices for r in ins["reads"]):
        # A later load of the byte could make the choice again.
        gap("ambiguous-undefined-value")
    if "def" not in address or not load and "def" not in value or indexed and "def" not in ins["reads"][2]:
        gap("unmodeled-memory-operand")
    if full:
        value = dict({"def": ins["id"] + "!bytes"}, type=f"i{stored}")
    out = dict(kind="load" if load else "store", place=("frame", *place) if place else ("space", space),
               address=address, value=value, size=stored // 8, align=align, extend=extend)
    if m[3] == "p":
        out["payloadSpace"] = int(m[4])
    if full:
        out["truncate"] = full
    if indexed:
        out["update"] = dict(base=address, offset=ins["reads"][2])
        if m[1].endswith("1"):
            out["address"] = dict({"def": ins["id"] + "#0"}, type=address["type"])
    return out


def effects(graph):
    """Each memory instruction with its effect: instruction name -> effect."""
    frames, choices = frame_values(graph), undefined(graph)
    return {ins["id"]: access(ins, frames, choices) for ins in graph["instrs"] if is_access(ins)}


# What a caller promises about a pointer argument, in the IR header of a function. The model does not have these
# premises. A proof covers more entry states. A refutation could use a state that the caller never makes.
PREMISES = re.compile(r"\b(?:noalias|dereferenceable_or_null|dereferenceable|align|nonnull|range|byval|byref|sret|"
                      r"inalloca|preallocated|initializes)\b")
POINTER_ACCESS = {"dead_on_return", "readonly", "writeonly", "readnone"}


def premises(profiles):
    headers = (re.sub(r'"[^"]*"', "", p["provenance"]["machine"]["function"]) for p in profiles)
    found = set()
    for h in headers:
        found.update(PREMISES.findall(h))
        # target.header erases names and expands function attributes after the
        # parameter list. Only access attributes of a pointer parameter bind it.
        params = re.split(r"@[^ (]*\s*\(", h, maxsplit=1)
        if len(params) != 2:
            continue
        depth, pointer = 0, False
        # Treat a vector of pointers like a scalar pointer here. Keep
        # nested types in aggregates and attribute arguments out of scope.
        arguments = re.sub(r"<\s*(?:vscale\s+x\s+)?\d+\s+x\s+ptr\b(?:\s*addrspace\s*\(\s*\d+\s*\))?\s*>",
                           "ptr", params[1])
        for word in re.findall(r"[%@]?[\w.]+|[^\s]", arguments):
            if depth == 0:
                if word == ")":
                    break
                if word in (",", "ptr"):
                    pointer = word == "ptr"
                if pointer and word in POINTER_ACCESS:
                    found.add(word)
            depth += (word in "([{<") - (word in ")]}>")
    return sorted(found)


def pointers(layout):
    """Address space -> (pointer width, index width) for each integral space that the data layout states."""
    found, excluded = {}, set()
    for part in layout.split("-"):
        if m := re.fullmatch(r"p(\d*):(\d+)(?::(\d+))?(?::(\d+))?(?::(\d+))?", part):
            found[int(m[1] or 0)] = int(m[2]), int(m[5] or m[2])
        elif part.startswith("ni:"):
            excluded |= {int(x) for x in part.split(":")[1:]}
    return {k: v for k, v in found.items() if k not in excluded}


def interpretation(layout, triple):
    """The address spaces with an accepted interpretation. A space that the layout omits or changes has none."""
    arch = triple.partition("-")[0]
    if arch in ("aarch64_be", "arm64eb"):
        stated = region_pointer.spaces(arch, layout)
    elif arch.rstrip("0123456789.") in ARCHITECTURES:
        stated = pointers(layout)
    else:
        return []
    known = [n for n, (pointer, index, _) in SPACES.items() if stated.get(n) == (pointer, index)]
    return [dict(space=n, pointer=SPACES[n][0], index=SPACES[n][1], null=str(SPACES[n][2]),
                 mayAlias=[k for k in MAY_ALIAS[n] if k in known]) for n in known]


# Opcodes that can access or order memory and that have no memory event, because the reader gives them another gap.
# Add an opcode here before a stage removes its gap.
EFFECTS = re.compile(r"G_BZERO|G_PREFETCH|G_TRAP|G_DEBUGTRAP|G_UBSANTRAP|G_VASTART|G_VAARG|G_INTRINSIC(_CONVERGENT)?_W_SIDE_EFFECTS|"
                     r"INLINEASM(_BR)?|G_INVOKE_REGION_START|G_SI_CALL\w*|S(I)?_(CALL|BARRIER|WAITCNT|TCRETURN)\w*|\w*(LOAD|STORE|ATOMIC|FENCE|MEM(CPY|MOVE|SET))\w*")
POINTER = re.compile(r"(?:<[^<>]*\b)?p\d+>?")


def untracked(ins):
    """The instruction can access or order memory, and it has no memory event."""
    return not is_access(ins) and bool(EFFECTS.fullmatch(ins["opKey"].partition(" ")[0]))


def has_effect(graph):
    """One instruction can access or order memory: it has an event of any kind, or its opcode is in `EFFECTS`."""
    return any(is_access(ins) or untracked(ins) for ins in graph["instrs"])


def has_pointer(graph):
    """The text of one instruction has a pointer type. The graph itself can have the integer type of the same width."""
    return any(POINTER.fullmatch(t) for ins in graph["instrs"] for t in ins.get("origin", {}).get("types", ()))


def described(profiles):
    """The part of the contract that the model and the target give. Each pair with a memory effect or a pointer has it.

    Neither one side nor a search result selects a value. If the two layouts are different, no space has an
    interpretation, and the contract has the gap `target-mismatch`. The same holds for the byte order.
    """
    machines = {(m["datalayout"], m["triple"]) for m in (p["provenance"]["machine"] for p in profiles)}
    layout, triple = machines.pop() if len(machines) == 1 else ("", "")
    order = {True: "little-endian", False: "big-endian", None: "unknown"}[byte_order(layout)]
    return dict(MODEL, layout=order, addressSpaces=interpretation(layout, triple))


def contract(old, new, profiles):
    """What the claim about a pair fixes about memory, or None if there is no memory effect and no pointer.

    `old` and `new` are graph documents. A pair with pointers and without an access has the part too, because the widths and
    the null values are in it. `accesses` then says `none`. Without a sure observation of an access the part has only the
    model and the target, and no function claim is possible. A function that returns no register needs the memory
    observation. There the gap is raised, and the pair has no contract.
    """
    access = has_effect(old) or has_effect(new)
    if not (access or has_pointer(old) or has_pointer(new)):
        return None
    part = dict(described(profiles), accesses="unmodeled" if access else "none")
    if not present([old, new]):
        return part
    try:
        return dict(part, **memory_contract([old, new], profiles))
    except Unsupported:
        if not any(x["observes"] for g in (old, new) for x in g["exits"]):
            raise
        return part


def gap(old, new, profiles):
    """The reason why a pair with a memory effect has no memory observation, or None."""
    try:
        memory_contract([old, new], profiles)
    except Unsupported as exc:
        return str(exc)
    return None


def memory_contract(graphs, profiles):
    """The model and the observation, or None if there is no memory effect. Raises Unsupported with the gap.

    The result does not depend on the order of the graphs. `profiles` is empty if the caller compares the result with a
    contract that binds the profiles already.
    """
    if not present(graphs):
        return None
    rows = [list(effects(g).values()) for g in graphs]
    places = [e["place"] for part in rows for e in part]
    # A frame object is in no space here: its address does not leave the function, so no other pointer names its bytes.
    spaces = sorted({p[1] for p in places if p[0] == "space"})
    if 0 in spaces and WINDOWS & set(spaces):
        raise Unsupported("mixed-address-spaces: a flat pointer can name local or private memory")
    if profiles:
        target = described(profiles)
        if target["layout"] not in ORDERS:
            raise Unsupported("unmodeled-byte-order: " + target["layout"])
        # A pointer payload also needs its declared width, even for an integer register.
        payloads = {e["payloadSpace"] for part in rows for e in part if "payloadSpace" in e}
        if not (set(spaces) | payloads) <= {x["space"] for x in target["addressSpaces"]}:
            raise Unsupported("unmodeled-address-space: the target does not state each space")
    # The rule `constants` of the model is a condition of a claim about a pair that can read space 4 and write space 0 or 1.
    constant = 4 in spaces and any(e["kind"] == "store" and e["place"] in (("space", 0), ("space", 1)) for part in rows for e in part)
    # The rule `copies` of the model is a condition of each claim about a copy, so the contract says that the pair has one.
    copied = any(i.endswith(tuple(region_bulk.SOURCE.values())) and e["size"] > 1 for g in graphs for i, e in effects(g).items())
    names = sorted({p[1] for p in places if p[0] == "frame"}, key=lambda x: (int(region_pointer.described(x)[1]), x))
    # An instruction in `EFFECTS` without an event has no model. The pair keeps the observation, and no claim is possible.
    accesses = "unmodeled" if any(untracked(ins) for g in graphs for ins in g["instrs"]) else "modeled"
    extent = any(e["kind"] == "load" and e["align"] > e["size"] for part in rows for e in part)
    return dict(MODEL, accesses=accesses, observed=OBSERVED, spaces=spaces,
                pointers=[region_pointer.SPACES[n][0] for n in spaces], premises=premises(profiles), frames=[
        dict(object=x, size=region_pointer.described(x)[2], observed=False) for x in names], **(dict(copied=True) if copied else {}),
                **(dict(constantRead=True) if constant else {}),
                **(dict(readExtent="source-load-readable-through-alignment") if extent else {}))


def uninitialized(graph, found):
    """The first load that can read a frame byte before a store writes it, or None. `found` is `effects(graph)`."""
    into, blocks = {}, {b["id"]: b for b in graph["blocks"]}
    for e in graph["edges"]:
        into.setdefault(e["to"], []).append(e["from"])
    everything = {(e["place"][1], (e["place"][3] or 0) + i) for e in found.values() if e["place"][0] == "frame"
                  for i in range(e["size"])}
    done = {b: set() if b == graph["entry"] else set(everything) for b in blocks}

    def run(b):
        state = set(done[b])
        for name in blocks[b]["instrs"]:
            e = found.get(name)
            if not e or e["place"][0] != "frame":
                continue
            if e["place"][3] is None:
                if e["kind"] == "load":
                    return state, name
                continue
            touched = {(e["place"][1], e["place"][3] + i) for i in range(e["size"])}
            if e["kind"] == "store":
                state |= touched
            elif not touched <= state:
                return state, name
        return state, None
    changed = True
    while changed:
        changed = False
        for b in blocks:
            arrive = [run(p)[0] for p in into.get(b, ())] + ([set()] if b == graph["entry"] else [])
            now = set.intersection(*arrive) if arrive else set(everything)
            if now != done[b]:
                done[b], changed = now, True
    return next((bad for b in blocks if (bad := run(b)[1])), None)


class MemoryProgram(ChoiceProgram):
    """One side as `GMIR.MemoryProgram`. An access is the instruction ("access", effect).

    `whole` adds the load of the complete range to each vector access. It does not change the meaning if the alignment
    is large enough (`MemoryEffect.vectorOK` in GMIR/MemoryVector.lean). The old side always has it, so that a vector access of
    the new side with a smaller alignment has a partner. A vector access to a frame object has it on both sides.
    """

    def __init__(self, graph, memory, whole=False):
        self.whole = whole
        if memory.get("layout") not in ORDERS:
            raise Unsupported("unmodeled-byte-order")
        self.big = ORDERS[memory["layout"]]
        self.graph, self.found = graph, effects(graph)
        self.objects = [f["object"] for f in memory["frames"]]
        super().__init__(graph)
        self.require_supported()

    def several(self, ins):
        return "lanes" in self.found.get(ins["id"], ()) or super().several(ins)

    def register(self, read):
        atom = self.atom(read)
        if atom[0] != "in":
            raise Unsupported("unmodeled-memory-operand")
        return atom[2], atom[1]

    def placed(self, e):
        """The place with the number of the object and the register of its base."""
        place = e["place"]
        return ("frame", self.objects.index(place[1]), self.names[place[2]]) if place[0] == "frame" else place

    def lanes(self, name):
        """The lanes and the complete range of a vector access: [(effect, offset of the lane or None)]."""
        def own(key, w):
            return self.names[key] if key in self.names else self.fresh(key, w)
        e = self.found[name]
        (aw, addr), count, origin, place = self.register(e["address"]), len(e["lanes"]), self.index[name], self.placed(e)
        size, rows = e["size"] // count, []
        for k, value in enumerate(e["lanes"]):
            w, reg = self.register(value)
            rows.append((dict(kind=e["kind"], big=self.big, place=place, aw=aw, addr=own(f"{name}!a{k}", aw), size=size,
                              align=math.gcd(e["align"], k * size), w=w, reg=reg, origin=origin), k * size))
        if self.whole or place[0] == "frame" or e["align"] < e["size"] or 2 ** aw % e["align"]:
            w = 8 * e["size"]
            rows.append((dict(kind="load", big=self.big, place=place, aw=aw, addr=addr, size=e["size"], align=e["align"], w=w,
                              reg=own(name + "!vector", w), origin=origin, vectorParts=count), None))
        return addr, rows

    def instructions(self, ins):
        if not is_access(ins):
            return super().instructions(ins)
        e, first, more = self.found[ins["id"]], [], []
        if "lanes" in e:
            # `MemoryEffect.vector` in GMIR/MemoryVector.lean
            addr, rows = self.lanes(ins["id"])
            for lane, at in rows:
                if at is not None:
                    w = lane["aw"]
                    first.append((w, lane["addr"], ("op", "G_ADD", w, [("in", addr, w), ("lit", w, format(at, f"0{(w + 3) // 4}x"))])))
                first.append(("access", lane))
            return first
        if "truncate" in e:
            # `MemoryEffect.truncate` in GMIR/MemoryStore.lean: the low bits, then a store of these bytes.
            (w, reg), v = self.register(e["truncate"]), width(e["value"]["type"])
            first.append((v, self.fresh(e["value"]["def"], v), ("op", "G_TRUNC", v, [("in", reg, w)])))
        if "update" in e:
            # `MemoryEffect.indexed`: the new address, then the store at the old or at the new address.
            (w, base), (_, offset) = self.register(e["update"]["base"]), self.register(e["update"]["offset"])
            first.append((w, self.names[ins["id"] + "#0"], ("op", "G_ADD", w, [("in", base, w), ("in", offset, w)])))
        if e["extend"] != "none":
            # `MemoryEffect.expand` in GMIR/MemoryLoad.lean: a load of the bytes, then their extension.
            v, w, dst = width(e["value"]["type"]), width(ins["defs"][0]), self.names[ins["id"] + "#0"]
            t = self.fresh(e["value"]["def"], v)
            more = [("anyext", v, w, dst, t) if e["extend"] == "any" else
                    (w, dst, ("op", "G_SEXT" if e["extend"] == "sign" else "G_ZEXT", w, [("in", t, v)]))]
        (aw, addr), (w, reg), place = self.register(e["address"]), self.register(e["value"]), self.placed(e)
        return [*first, ("access", dict(kind=e["kind"], big=self.big, place=place, aw=aw, addr=addr, size=e["size"], align=e["align"],
                                w=w, reg=reg, origin=self.index[ins["id"]])), *more]

    def stated(self):
        """The accesses of each block as MIR states them: (effect, register of the loaded bytes or None).

        This comes from the memory instructions and not from `blocks`. Lean compares it with the program
        (`MemoryProgram.states` in GMIR/MemoryLoad.lean), so an extending load in the program is `MemoryEffect.expand`.
        """
        out = []
        for block in self.graph["blocks"]:
            rows = []
            for name in block["instrs"]:
                if name not in self.found:
                    continue
                e, bytes_ = self.found[name], None
                if "lanes" in e:
                    rows += [(dict(lane, extend="none"), None) for lane, _ in self.lanes(name)[1]]
                    continue
                (aw, addr), place = self.register(e["address"]), self.placed(e)
                w, reg = self.register(e["value"])
                if e["extend"] != "none":
                    bytes_, w, reg = reg, self.types[name + "#0"], self.names[name + "#0"]
                rows.append((dict(kind=e["kind"], big=self.big, place=place, aw=aw, addr=addr, size=e["size"], align=e["align"], w=w,
                                  reg=reg, extend=e["extend"], origin=self.index[name]), bytes_))
            out.append(rows)
        return out

    def echo(self):
        """The value that `MemoryProgram.json` prints."""
        def row(i):
            return dict(access=echo_effect(i[1])) if i[0] == "access" else list(i) if is_site(i) else echo_inst(i)
        return dict(schema="LeanMemoryProgram/v1", blocks=[
            dict(insts=[row(i) for i in insts], term=echo_term(term)) for insts, term in self.blocks])


def echo_effect(e):
    return dict(kind=e["kind"], place=list(e["place"]), address=[e["aw"], e["addr"]], size=e["size"], align=e["align"],
                value=[e["w"], e["reg"]], bigEndian=e["big"], lanes=1, extend=e.get("extend", "none"), order="plain", guard=None, update=None,
                source=None, origin=e["origin"])


def lean_effect(e):
    place = " ".join(map(str, e["place"]))
    return (f"{{ kind := .{e['kind']}, place := .{place}, aw := {e['aw']}, addr := {e['addr']}, size := {e['size']}, "
            f"align := {e['align']}, w := {e['w']}, reg := {e['reg']}, big := {str(e['big']).lower()}, "
            + (f"extend := .{e['extend']}, " if e.get("extend", "none") != "none" else "") + f"origin := {e['origin']} }}")


def lean_contract(memory):
    return "⟨" + lean_list(f"⟨{f['size']}, {str(f['observed']).lower()}⟩" for f in memory["frames"]) + "⟩"


def echo_contract(memory):
    return [[f["size"], f["observed"]] for f in memory["frames"]]


def subaccesses(old, new):
    """Discharge a constant inbounds offset only within a mandatory old access.

    Both bases must copy the same entry pointer, before any location writes.
    The old access must execute on every defined path. Replay regenerates the
    object and unsigned-add obligations from the original graphs.
    """
    adds = [i for i in new["instrs"] if i["opKey"].startswith("G_PTR_ADD ") and "inbounds" in i["flags"]]
    if not adds or any(len(g["blocks"]) != 1 or g["edges"] for g in (old.graph, new)):
        return new, []

    def bases(graph):
        result = {}
        for i in graph["instrs"]:
            if i["writes"]:
                break
            if i["opKey"] == "COPY" and not i["effects"] and len(i["reads"]) == 1 and "loc" in i["reads"][0]:
                result[i["id"] + "#0"] = i["reads"][0]["loc"], i.get("origin", {}).get("types")
        return result

    left, right = bases(old.graph), bases(new)
    constants = {i["id"] + "#0": int(i["reads"][0]["imm"], 16) for i in new["instrs"]
                 if i["opKey"] == "const" and not i["effects"] and "imm" in i["reads"][0]}
    found, bounds = effects(new), []
    for ins in adds:
        if len(ins["reads"]) != 2 or ins["effects"] != dict(events=[], guardedWrites=[], mayRead=[], mayWrite=[],
                                                           mustWrite=[], unknowns=["unmodeled-pointer-flag"]):
            raise Unsupported("inbounds: unmodeled pointer effects")
        ptr, off = ins["reads"]
        base, k = right.get(ptr.get("def")), constants.get(off.get("def"))
        users = [e for e in found.values() if e["address"].get("def") == ins["id"] + "#0"]
        if base is None or k is None or not users or set(ins["flags"]) - {"nuw", "inbounds"} or ins["writes"]:
            raise Unsupported("inbounds: missing entry pointer or constant subaccess")
        for e in users:
            space = e["place"][1]
            source = next((name for name, g in old.found.items() if g["place"] == e["place"] and
                           left.get(g["address"].get("def")) == base and g["kind"] == e["kind"] and
                           "update" not in g and k + e["size"] <= g["size"]), None)
            aw, index = region_pointer.SPACES.get(space, (0, 0))
            if not aw or aw != index or base[1] != [f"p{space}"] or e["place"][0] != "space" or source is None or \
                    k >= 1 << (aw - 1) or ins["opKey"] != f"G_PTR_ADD [p{space} <- p{space}, i{index}]":
                raise Unsupported("inbounds: no containing source access in this address space")
            # An old vector also has one mandatory check of the complete range.
            # Its first lane alone does not justify offsets into later lanes.
            at = next(j for j, x in enumerate(old.blocks[0][0]) if x[0] == "access" and
                      x[1]["origin"] == old.index[source] and x[1]["size"] == old.found[source]["size"])
            bounds.append((at, k, e["size"], space))
    graph = copy.deepcopy(new)
    for i in graph["instrs"]:
        if i in adds:
            i.update(opKey="G_ADD", flags=[], effects=None, valueIdentity="structural")
    return graph, bounds


def programs(graphs, request, refute=False):
    """Both programs of a claim. `request` is the comparison contract, and its memory part must be the one of the graphs.

    `refute` is for the claim that the refinement is false. It selects the reading of an inline copy (`region_bulk.reading`)."""
    if request["conclusion"] != REFINES:
        raise Unsupported("memory-termination: the total conclusion has no memory rule")
    # The premises, the byte order and the address spaces come from the profiles, which the contract binds. Everything
    # else is here again from the graphs.
    memory, given = memory_contract([graphs["old"], graphs["new"]], ()), request.get("memory")
    require(memory and given and given.get("layout") in ORDERS and "addressSpaces" in given, "contract.memory")
    layout = given["layout"]
    # Strict replay also regenerates both profiles from raw MIR. A mutated
    # memory section alone must never switch the order of either program.
    require(all(request.get("machines", {}).get(s, {}).get("abi") == COPY_ABI[not ORDERS[layout]]
                for s in ("old", "new")), "contract.memory byte order")
    memory["layout"] = layout
    require(dict(given, premises=[]) == dict(memory, addressSpaces=given["addressSpaces"]), "contract.memory")
    kind = MemoryProgram
    if any(floating(graphs[s]) for s in ("old", "new")):
        from region_float_memory import FPMemoryProgram as kind
    old = kind(region_bulk.reading(graphs["old"], not refute), memory, whole=True)
    new, old.bounds = subaccesses(old, region_bulk.reading(graphs["new"], refute))
    return dict(old=old, new=kind(new, memory)), memory


def written(inst):
    """The register `(width, number)` of an instruction. A store writes none, and `MemoryInst.after` also forgets its value."""
    return (inst[1]["w"], inst[1]["reg"]) if inst[0] == "access" else target(inst)


def range_lines(sides):
    """The theorems that no execution of a side leaves the range of an operation, or no lines if no operation has one."""
    if not region_partial.needs_check(*sides.values()):
        return []
    if sides["old"].FLOATS:
        import region_float_memory
        region_float_memory.require_total(sides)
    out = []
    for s in ("old", "new"):
        try:
            registers, bounds = region_partial.range_proof(sides[s], written)
        except LookupError as exc:
            raise Unsupported(region_partial.REASON + str(exc)) from exc
        out.append(f"theorem range_{s} : {s}.InRange := MemoryProgram.inRange_of_rangesOK (T := {registers}) (Γ := {bounds}) {DECIDE}")
    return out


def in_each_reading(rule, body, lists, template):
    """`EachMemory` (GMIR/MemoryReading.lean) from `body`, the proof of `MemorySim` for one step.

    `lists` has the instructions of each side, and `template` the arguments of `EachMemory.pair`.
    """
    pure = {s: [i for i in x if i[0] != "access"] for s, x in lists.items()}
    if region_partial.settled(pure):
        return f".plain ({body}) {DECIDE}"
    if rule != "pair":
        raise Unsupported(region_partial.REASON + f"the memory step {rule} has an operation without a result for some operands")
    return f".pair {template} {DECIDE}"


# The Lean text of a proof


RULES = {
    # rule: (number of old instructions, number of new instructions). None stands for each number.
    "certified": (0, None),
    "invert": (0, 2),
    "oldOnly": (1, 0), "newOnly": (0, 1), "again": (0, 1), "sums": (0, None), "pair": (1, 1), "site": (1, 1),
    "load": (1, 1), "oldLoad": (1, 0), "newLoad": (0, 1), "store": (1, 1), "oldStore": (1, 0), "newStore": (0, 1),
    # GMIR/MemoryAlias.lean
    "learn": (0, 0),
    # GMIR/MemoryVector.lean
    "poison": (0, 0), "fade": (0, 0), "forgetChoice": (1, 0),
    # GMIR/MemoryLoad.lean
    "known": (0, None), "narrow": (0, None), "choose": (1, None), "forgetSite": (1, 0),
    # GMIR/MemoryMerge.lean
    "merge": (0, 0),
    # GMIR/MemoryResize.lean
    "weave": (0, None), "weaveChoose": (1, None), "split": (0, 0),
    # GMIR/MemorySummary.lean
    "region": (None, 0),
    # GMIR/MemorySites.lean
    "newSite": (0, 1),
    # GMIR/MemoryBulk.lean
    "passed": (1, 0), "safe": (0, 1), "distant": (0, 0), "rewrite": (1, 0), "between": (1, None),
    # GMIR/MemoryChoice.lean
    "dead": (0, 0), "fadeBytes": (0, 0), "fill": (1, 0),
    # GMIR/FPMemory.lean. region_float_memory.py has its fields, and region_float.py tests the numbers of instructions.
    "fp": (None, None)}
DECIDE = "(by decide +kernel)"


def names(value, what):
    require(type(value) is int and value >= 0, what)
    return value


def lean_span(row):
    require(type(row) is dict and row.keys() == {"store", "root", "off", "size"}, "memory span")
    root = "none" if row["root"] is None else "(some ({}, {}))".format(*(names(x, "span root") for x in row["root"]))
    return f"⟨{names(row['store'], 'span')}, {root}, {names(row['off'], 'span')}, {names(row['size'], 'span')}⟩"


def lean_fact(row):
    """A `Fact` of a row: the root register, and one word for each bit."""
    words = row["bits"].split(" ")
    require(all(re.fullmatch(r"[01?]|b(?:0|[1-9][0-9]*)", x) for x in words), "memory bits")
    root = "none" if row["root"] is None else "some ({}, {})".format(*(names(x, "bits root") for x in row["root"]))
    fixed = {"0": ".zero", "1": ".one", "?": ".any"}
    return f"⟨{root}, {lean_list(fixed.get(x) or '.src ' + x[1:] for x in words)}⟩"


def lean_conditions(rows):
    """The branch conditions of a relation or of a context, as pairs of a register and its value."""
    require(type(rows) is list and all(type(r) is dict and r.keys() == {"register", "value"} and type(r["value"]) is bool
                                       for r in rows), "memory conditions")
    return [(names(r["register"], "memory conditions"), str(r["value"]).lower()) for r in rows]


def lean_memory(row, instruction, fact, big, tails, name):
    """A `MemRel`. `instruction` gives the name of an instruction of the old side, and `fact` the name of a `Fact`."""
    require(type(row) is dict and row.keys() == {"facts", "held", "dirty", "lost", "done", "defs", "bits", "conds", "parts", "aparts"},
            "memory relation")
    bits = [f"⟨{names(r['w'], 'bits')}, {names(r['q'], 'bits')}, {fact(lean_fact(r))}⟩" for r in row["bits"]]
    facts = ["⟨{}, {}, {}, {}⟩".format(names(w, "fact"), names(q, "fact"), "none" if p is None else
                                      f"some {names(p, 'fact')}", names(k, "fact")) for w, q, p, k in row["facts"]]
    held = []
    for h in row["held"]:
        require(h.keys() == {"span", "w", "v", "exact"} and type(h["exact"]) is bool, "memory held")
        held.append(f"⟨{lean_span(h['span'])}, {big}, {names(h['w'], 'held')}, {names(h['v'], 'held')}, "
                    f"{str(h['exact']).lower()}⟩")
    parts, aparts = [], []
    for p in row["parts"]:
        require(p.keys() == {"span", "w", "v", "keep"}, "memory part")
        parts.append(f"⟨{lean_span(p['span'])}, {big}, {names(p['w'], 'part')}, {names(p['v'], 'part')}, "
                     f"{lean_list(str(names(x, 'part')) for x in p['keep'])}⟩")
    for a in row["aparts"]:
        require(a.keys() == {"l", "la", "d", "da"}, "memory alias fact")
        aparts.append(f"⟨{lean_span(a['l'])}, {names(a['la'], 'alias')}, {lean_span(a['d'])}, {names(a['da'], 'alias')}⟩")

    # Share literal lists across successive relations. A reference names the
    # entire field of an earlier definition, never a merely similar prefix.
    def field(key, values):
        values = tuple(values)
        if values:
            previous = tails.setdefault((key, values), f"{name}.{key}")
            if previous != f"{name}.{key}":
                return previous
            tail = tails.get((key, values[1:]))
            if tail:
                return f"{values[0]} :: {tail}"
        return lean_list(values)

    fields = dict(facts=facts, held=held, dirty=map(lean_span, row["dirty"]), lost=(str(names(x, "lost")) for x in row["lost"]),
                  done=(instruction(x, "access") for x in row["done"]), defs=equations(row, instruction), bits=bits,
                  parts=parts, aparts=aparts)
    return "{ " + ", ".join(f"{k} := {field(k, v)}" for k, v in fields.items()) + " }"



def lean_test(row):
    """A `CopyTest`."""
    fields = ("w", "n", "d", "s", "t", "u", "a", "e", "k", "c", "m")
    require(type(row) is dict and row.keys() == set(fields), "memory copy test")
    return "⟨" + ", ".join(str(names(row[k], "copy test")) for k in fields) + "⟩"


def lean_kinds(rows):
    """`MemoryInst` terms of named instructions: (name, kind). A floating-point site needs the environment `env`."""
    return [{"access": f".access {n}", "site": f".pure {n}", "pure": f".pure (.det {n})", "fp": f".pure ({n}.compile env)"}[kind]
            for n, kind in rows]


def kind_of(inst):
    return "access" if inst[0] == "access" else "fp" if is_fp(inst) else "site" if is_site(inst) else "pure"


def equations(row, instruction):
    """The equations of old instructions, and those of branch conditions (`MemRel.taken`)."""
    return [*(f"(Inst.edge {c} {v})" for c, v in lean_conditions(row["conds"])), *(instruction(x, "pure") for x in row["defs"])]


def template(inst):
    """`Inst.fill` gives the instruction back from this one and the registers of its operands."""
    w, dst, e = inst
    if e[0] == "in":
        return w, 0, ("in", 0, e[2])
    if e[0] == "lit":
        return w, 0, e
    count = iter(range(len(e[3])))
    return w, 0, (*e[:3], [("in", next(count), a[2]) if a[0] == "in" else a for a in e[3]])


def lean_step(rule, step, old, new, at, big):
    """The proof term of one step. `old` and `new` are the names of the instructions. `at` names the relations."""
    before, memory, target, after = at

    known = f"(J := {memory}) (J' := {after})"
    sides = "".join(f" ({k} := {x[0]})" for k, x in (("eo", old), ("en", new)) if x)

    def pure(term, a, b):
        return f"MemorySim.pure (D := {before}) {known} (A := {lean_list(a)}) (B := {lean_list(b)}) ({term}) {DECIDE}"

    def det(term, a, b):
        return pure(f"ChoicesSim.det (A := {lean_list(a)}) (B := {lean_list(b)}) ({term})",
                    [f".det {x}" for x in a], [f".det {x}" for x in b])

    def same(a, b, to):
        left, right = (lean_list(str(names(x, "operand")) for x in step[k]) for k in ("left", "right"))
        return f"InstsSim.congr (D := {before}) (D' := {to}) (a := {a}) (b := {b}) {step['template']} {left} {right} {DECIDE}"
    if rule == "invert":
        c, r, k, d = step["guard"]
        return det(f"EdgeContract.invert (D := {before}) (D' := {target}) {c} {r} {k} {d} {DECIDE}", old, new)
    if rule == "learn":
        require(before == target, "memory step relation")
        return f"MemorySim.learn (D := {before}) {known} {DECIDE}"
    if rule == "fade":
        require(before == target, "memory step relation")
        require(len(step["same"]) == 1 and len(step["same"][0]) == 2, "memory held")
        (w, v), = step["same"]
        return (f"MemorySim.fade (D := {before}) {known} ⟨{lean_span(step['span'])}, {big}, {names(w, 'held')}, {names(v, 'held')}, "
                f"true⟩ {DECIDE}")
    if rule == "poison":
        return f"MemorySim.poison (D := {before}) (D' := {target}) {known} {triples(step['outs'], 3, 'outs')} {DECIDE}"
    if rule in ("oldOnly", "newOnly"):
        return det(f"InstsSim.{rule} {DECIDE}", old, new)
    if rule == "pair":
        return det(same(old[0], new[0], target), old, new)
    if rule == "site":
        return pure(f"ChoicesSim.same {DECIDE}", old, new)
    if rule == "newSite":
        return pure(f"ChoicesSim.newSite {DECIDE}", old, new)
    if rule in ("passed", "safe"):
        z, o, k = step["division"]
        more = f" {names(step['value'], 'value')}" if rule == "safe" else ""
        return f"MemorySim.{rule} (D := {before}) (D' := {target}) {known} {z} {o} {k}{more} {DECIDE}"
    if rule == "distant":
        require(before == target, "memory step relation")
        return f"MemorySim.distant (D := {before}) {known} {lean_test(step['test'])} {DECIDE}"
    if rule == "between":
        return (f"MemorySim.between (D := {before}) (D' := {target}) {known} (eo := {old[0]}) (B₁ := {step['insts'][0]}) "
                f"(B₂ := {step['insts'][1]}) {names(step['value'], 'value')} {triples(step['outs'], 3, 'outs')} {DECIDE}")
    if rule == "dead":
        return (f"MemorySim.dead (D := {before}) (D' := {target}) {known} {names(step['value'], 'value')} "
                f"{triples(step['outs'], 3, 'outs')} {DECIDE}")
    if rule == "fadeBytes":
        require(before == target, "memory step relation")
        return f"MemorySim.fadeBytes (D := {before}) {known} {names(step['value'], 'value')} {lean_span(step['span'])} {DECIDE}"
    if rule == "fill":
        # The high bits: 0, 1, or the bit `value` - 2 of the root.
        high = names(step["value"], "value")
        high = (".zero", ".one")[high] if high < 2 else f"(.src {high - 2})"
        return f"MemorySim.fill (D := {before}) (D' := {target}) {known} {step['site']} {high} {DECIDE}"
    if rule == "forgetChoice":
        return f"MemorySim.forgetChoice (D := {before}) (D' := {target}) {known} (i := {old[0]}) {DECIDE}"
    # These rules end with J.implies J'. When the relation is unchanged,
    # use reflexivity and ask the kernel to decide only the other conjunct.
    keep = (f"(Bool.and_eq_true_iff.mpr ⟨{DECIDE}, MemRel.implies_refl {memory}⟩)"
            if memory == after else DECIDE)
    if rule == "again":
        a, outs = step["of"], triples(step["outs"], 3, "outs")
        return (f"MemorySim.again {known} (D := {before}) (D' := {target}) (a := {a}) (b := {new[0]}) (D₁ := ⟨K, {outs}, [], [], []⟩) "
                f"({same(a, new[0], f'⟨K, {outs}, [], [], []⟩')}) {keep}")
    if rule == "merge":
        return f"MemorySim.merge (D := {before}) {known} (i := {step['of']}) {DECIDE}"
    if rule == "sums":
        return f"MemorySim.sums (D := {before}) (D' := {target}) {known} (B := {lean_list(new)}) {triples(step['outs'], 4, 'outs')} {keep}"
    if rule == "oldLoad":
        return f"MemorySim.oldLoad (D := {before}) (D' := {target}) {known}{sides} {triples(step['same'], 2, 'same')} {DECIDE}"
    if rule == "weaveChoose":
        return (f"MemorySim.weaveChoose (D := {before}) (D' := {target}) {known} {step['site']} "
                f"(B := {step['insts']}) {names(step['first'], 'first')} {names(step['value'], 'value')} {DECIDE}")
    if rule == "weave":
        return (f"MemorySim.weave (D := {before}) (D' := {target}) {known} (B := {step['insts']}) {names(step['value'], 'value')} "
                f"{triples(step['outs'], 3, 'outs')} {DECIDE}")
    if rule == "region":
        return f"MemorySim.region (D := {before}) (D' := {target}) {known} (A := {step['insts']}) {DECIDE}"
    if rule == "split":
        require(before == target, "memory step relation")
        return f"MemorySim.split (D := {before}) {known} {lean_span(step['span'])} {DECIDE}"
    if rule in ("known", "narrow", "choose", "forgetSite"):
        relations = f"(D := {before}) (D' := {target}) {known}"
        if rule == "forgetSite":
            return f"MemorySim.forgetSite {relations} {step['site']} {DECIDE}"
        outs = triples(step["outs"], 3, "outs")
        if rule == "known":
            return f"MemorySim.known {relations} (B := {step['insts']}) {outs} {keep}"
        if rule == "choose":
            return (f"MemorySim.choose {relations} {step['site']} (B := {step['insts']}) {names(step['value'], 'value')} {outs} "
                    f"{DECIDE}")
        return (f"MemorySim.narrow {relations} (en := {new[0]}) (g := {step['of']}) (v := {names(step['value'], 'value')}) "
                f"(B := {step['insts']}) {outs} {DECIDE}")
    if rule in ("newLoad", "newStore"):
        relations = f"(D := {before})" + (f" (D' := {target})" if rule == "newLoad" else "")
        return f"MemorySim.{rule} {relations} {known}{sides} (g := {step['of']}) (v := {names(step['value'], 'value')}) {DECIDE}"
    relations = f"(D := {before})" + (f" (D' := {target})" if rule == "load" else "")
    return f"MemorySim.{rule} {relations} {known}{sides} {DECIDE}"


HEAD = ["import GMIR", "open GMIR", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", PLACES]
TRAILER = '''
theorem composed : {statement} := Memory.top
open Lean in
#eval IO.println (Json.mkObj [("old", Memory.old.json), ("new", Memory.new.json), ("contract", Memory.contract.json),
  ("stated", Json.mkObj [("old", statedJson Memory.oldStated), ("new", statedJson Memory.newStated)])]).compress
open Lean in
run_cmd do
  let axs ← collectAxioms ``composed
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
  IO.println (Json.mkObj [("composed", toJson (axs.map Name.toString))]).compress
'''


# The summary of the memory effects of each region. Lean computes it from the two programs of the theorem.
SUMMARY = '''
open Lean in
#eval IO.println (Json.mkObj [("summary", Json.mkObj [("old", Memory.old.summary Memory.contract),
  ("new", Memory.new.summary Memory.contract)])]).compress
'''


def lean_certified(name, step, old, new, at, case):
    """The lines of a changed calculation with a local certificate, and the proof term of the step.

    `old` names instructions that ran before, and `new` the next instructions of the new side. The certificate `case` is
    a theorem about one rewrite. `rfl` shows that this rewrite is the one of these instructions. If two outputs have
    equal expressions, `slots` gives the output of the certificate for each one.
    """
    before, memory, target, after = at
    ins, outs, constants = (triples(step[k], 3, k) for k in ("ins", "outs", "constants"))
    head = f"regionRule {lean_list(old)} {lean_list(new)} {ins} [] {constants}"
    slots, count = step.get("slots"), len(step["outs"])
    require(slots is None or len(slots) == count and slots == sorted(slots) and
            sorted(set(slots)) == list(range(len(set(slots)))) and len(set(slots)) < count, "memory step slots")
    first = step["outs"] if slots is None else [step["outs"][slots.index(n)] for n in sorted(set(slots))]
    local = f"{head} {triples(first, 3, 'outs')}"
    lines = [f"theorem r_{name} : {local} = {case}.rewrite := rfl",
             f"theorem w_{name} : ({local}).Valid := r_{name} ▸ {case}.verified"]
    if slots is not None:
        lines.append(f"theorem v_{name} : ({head} {outs}).Valid := .at {lean_list(map(str, slots))} w_{name} rfl rfl")
    middle = f"⟨K, {outs}, [], [], []⟩"
    proof_term = (f"InstsSim.region (D := {before}) (D' := {middle}) (A := {lean_list(old)}) (B := {lean_list(new)}) (ins := {ins}) "
                  f"(ca := []) (cb := {constants}) (outs := {outs}) {'w' if slots is None else 'v'}_{name} {DECIDE}")
    return lines, (f"MemorySim.certified (D := {before}) (D' := {target}) (J := {memory}) (J' := {after}) (D₁ := {middle}) "
                   f"(A := {lean_list(old)}) (B := {lean_list(new)}) {outs} ({proof_term}) {DECIDE}")


def lean_contextual(name, step, old, new, at, case, guard):
    """As `lean_certified`, for a certificate under facts. `old` names old equations that hold at this point.

    The branch conditions of `context` are premises of the certificate (`Context.given`). `MemorySim.contextual` needs each
    equation and each condition in the memory relation. `guard` says if the certificate has premises.
    """
    before, memory, target, after = at
    context = step["context"]
    ins, outs, constants = (triples(step[k], 3, k) for k in ("ins", "outs", "constants"))
    require("slots" not in step and context.keys() == {"conds", "base"}, "memory step context")
    conds = lean_conditions(context["conds"])
    require(guard or not conds, "memory step context premises")
    x, terms = f"X_{name}", lean_list(new)
    marked = lean_list(f"(false, {', '.join(map(str, o))})" for o in step["outs"])
    cs, ct = f"({x}.given [] ++ pick ({x}.oldConds [] []) [])", f"(pick ({x}.newConds {terms} {ins} [] {constants}) [])"
    rule = f"({x}.rule [] {terms} {ins} [] {constants} {marked})"
    middle = f"⟨K, {outs}, [], [], []⟩"
    proved = f"b_{name} ▸ {case}.verified"
    lines = [
        f"def {x} : Context := ⟨{lean_list(old)}, {lean_list(f'({c}, {v})' for c, v in conds)}, {triples(context['base'], 2, 'base')}⟩",
        f"theorem b_{name} : {f'guardRule {cs} {ct} {rule}' if guard else rule} = {case}.rewrite := rfl",
        f"theorem v_{name} : TrapValid {cs} {ct} {rule} := " + (f"guardRule_valid.1 ({proved})" if guard else f".plain ({proved})"),
        f"theorem u_{name} : InstsSimUnder {x}.facts {before} [] {terms} {middle} := "
        f".context (qs := {lean_list(map(str, range(len(old) + len(conds))))}) (us := []) (ks := []) rfl v_{name} rfl {DECIDE}"]
    return lines, (f"MemorySim.contextual (D := {before}) (D' := {target}) (J := {memory}) (J' := {after}) (D₁ := {middle}) "
                   f"(fs := {x}.facts) (B := {terms}) {outs} u_{name} {DECIDE}")


def lean_programs(sides, memory, stated=True):
    """Definitions of the contract, of each instruction and of both programs. An instruction has a name of its own.

    Without `stated`, the text does not say which accesses of MIR the programs have."""
    out, floats = [f"def contract : MemoryContract := {lean_contract(memory)}"], sides["old"].FLOATS
    if floats:
        import region_float_memory
    for s in ("old", "new"):
        blocks = []
        for b, (insts, term) in enumerate(sides[s].blocks):
            rows = []
            for k, inst in enumerate(insts):
                name = f"{s[0]}_{b}_{k}"
                if inst[0] == "access":
                    out.append(f"def {name} : MemoryEffect := {lean_effect(inst[1])}")
                    rows.append(f".access {name}")
                elif floats:
                    text, row = region_float_memory.definition(name, inst)
                    out.append(text)
                    rows.append(row)
                elif is_site(inst):
                    out.append(f"def {name} : ChoiceInst := {lean_site(inst)}")
                    rows.append(f".pure {name}")
                else:
                    out.append(f"def {name} : Inst := {lean_inst(inst)}")
                    rows.append(f".pure (.det {name})")
            blocks.append((rows, term))
        texts = [f"⟨{lean_list(rows)}, {lean_term(term)}⟩" for rows, term in blocks]
        out.append(f"def {s} : {program_type(sides)} := ⟨{lean_list(texts)}, by decide +kernel, by decide +kernel⟩")
        if s == "old":
            for at, offset, size, space in getattr(sides[s], "bounds", ()):
                out.append(f"example : o_0_{at}.Subaccess {offset} {size} := "
                           f"MemoryEffect.subaccess _ _ _ (by decide +kernel) ⟨{space}, rfl⟩")
        if not stated:
            continue
        rows = [lean_list(f"({lean_effect(e)}, {t or 0})" for e, t in block) for block in sides[s].stated()]
        out += [f"def {s}Stated : List (List (MemoryEffect × Nat)) := {lean_list(rows)}",
                f"theorem {s}_states : {s}.states {s}Stated = true := {DECIDE}"]
    return out


def program_type(sides):
    return "FPMemoryProgram" if sides["old"].FLOATS else "MemoryProgram"


def statement(memory, claim="Refines", kind="MemoryProgram"):
    return f"GMIR.{kind}.{claim}On {lean_contract(memory)} Memory.old Memory.new (GMIR.EntryContract.Holds Memory.inputs)"


def require_proof_scope(graphs, sides):
    """Raise Unsupported if the old side has a form for which no proof is permitted. `render` is the trusted caller.

    The search calls it too, before its first step. So the answer names the form, and not a missing proof.
    """
    bad = uninitialized(graphs["old"], sides["old"].found)
    if bad:
        raise Unsupported("uninitialized-memory: " + bad)
    bad = region_bulk.partly_undefined(graphs["old"], sides["old"].found)
    if bad:
        raise Unsupported("partly-undefined-copy: " + bad)


def render(doc, graphs, request, certificates=None):
    """Lean source of a function theorem from a `MemoryComposition/v1` document. Lean checks each step of it.

    `certificates` maps the name of a local certificate to (data, rewrite). Lean checks the used ones again in this text.
    """
    require(doc.get("model") == digest(request.get("memory")), "memory composition model")
    require(doc["graphs"] == {s: digest(graphs[s]) for s in ("old", "new")}, "memory composition graphs")
    sides, memory = programs(graphs, request)
    require_proof_scope(graphs, sides)
    ranges = range_lines(sides)
    # With an operation that has a range, the claim holds in each reading of a poison operand.
    name, kind = "RefinesInRange" if ranges else "Refines", program_type(sides)
    claim = statement(memory, name, kind)
    require(isinstance(doc.get("blocks"), list) and all(
        isinstance(block, dict) and isinstance(block.get("steps"), list) and
        all(isinstance(step, dict) and step.get("rule") for step in block["steps"]) for block in doc["blocks"]),
        "memory composition steps")
    if any(step["rule"] == "packBytes" for block in doc["blocks"] for step in block["steps"]):
        from families.loads import packing
        require(not ranges, "packed store with partial operations")
        head = [*HEAD, SEQUENTIAL]
        out = ["namespace Memory", *lean_programs(sides, memory), *lean_entry(request),
               *packing.render(doc, graphs, sides, request), "end Memory"]
    else:
        require(not (ranges and sides["old"].FLOATS), "FP memory composition with partial operations")
        head, out = proof_lines(doc, sides, memory, "Memory", certificates, bool(ranges), ranges)
        out += ["namespace Memory", *lean_entry(request),
                f"theorem restricted : old.{name}On contract new (EntryContract.Holds inputs) := {kind}.{name}.restrict top",
                "end Memory"]
    out = [*head, *out, TRAILER.format(statement="_root_." + claim).replace("Memory.top", "Memory.restricted"), SUMMARY]
    return "\n".join(out) + "\n", sides, memory, claim


def proof_lines(doc, sides, memory, space, certificates=None, each=False, ranges=()):
    """The lines before the namespace `space`, and this namespace: both programs and the theorem `top` about them.

    With `each`, `top` is about each reading of a poison operand (`RefinesInEach`, GMIR/MemoryReading.lean). With the theorems
    `ranges` of `range_lines`, it also says that no execution leaves the range of an operation (`RefinesInRange`).
    """
    count = len(sides["old"].blocks)
    require(all(len(x) == count for x in (sides["new"].blocks, doc["blocks"], doc["gamma"], doc["entry"])),
            "memory composition block count")
    region_edges.check(doc, sides)
    kinds = {s: [list(map(kind_of, insts)) for insts, _ in sides[s].blocks] for s in ("old", "new")}
    # With a floating-point site, each theorem about a block holds for each environment `env`.
    floats = sides["old"].FLOATS
    given, applied = (" (env : FPEnv)", " env") if floats else ("", "")
    if floats:
        import region_float_memory
        require(not each, "memory composition for each reading with a floating-point site")

    def instruction(at, kind):
        b, k = at
        require(type(b) is int and type(k) is int and 0 <= b < count and 0 <= k < len(kinds["old"][b])
                and kinds["old"][b][k] == kind, "memory composition instruction")
        return f"o_{b}_{k}"
    highest = max([n for p in sides.values() for n in p.names.values()], default=0) + 1
    if highest >= 1 << 16:
        raise Unsupported("verifier-limit: registers")
    used = sorted({s["certificate"] for block in doc["blocks"] for _, s in evidence.steps(block, []) if s["rule"] == "certified"})
    cases, local = {}, []
    for k, name in enumerate(used):
        require(name in (certificates or {}), "memory composition certificate " + str(name))
        cases[name] = f"Case{k}"
        local.append(proof.namespaced(k, certificate_source(*certificates[name]), "").replace(proof.AUDIT, ""))
    head = [*HEAD[:2], proof.bitwise.BIT_TACTICS, *HEAD[2:], *local] if used else HEAD
    if not used and not floats and not each and space == "Memory":
        # Scalar memory compositions with no embedded rewrite use only
        # the memory library. Keep the same kernel checks and axiom audit.
        imports = ["import Lean.Elab.Command", "import GMIR.EntryContract", "import GMIR.EdgeContract",
                   "import GMIR.PackedStore", "import GMIR.LoadFacts"]
        imports += ["import GMIR.Memory" + name for name in (
            "Reading", "Resize", "Choice", "Summary", "BulkSpec", "Forms", "Vector",
            "Context", "Flow", "Sites", "Overlap", "Projection", "Merge", "Store", "Model")]
        head = [*imports, *head[1:]]
    head = [*head, SEQUENTIAL]
    out = [f"namespace {space}", *lean_programs(sides, memory, space == "Memory"),
           # Each register that MIR defines makes a claim only if a pair lists it.
           f"def K : Nat := {hex((1 << highest) - 1)}"]
    require(len(doc["constants"]) == len(doc["relations"]), "memory composition constants")
    for k, (pairs, constants) in enumerate(zip(doc["relations"], doc["constants"])):
        out.append(f"def R{k} : Rel := ⟨K, {triples(pairs, 3, 'pairs')}, [], {triples(constants, 3, 'constants')}, []⟩")
    facts, tails = {}, {}
    big = str(sides["old"].big).lower()
    relations = [lean_memory(row, instruction, lambda x: facts.setdefault(x, f"F{len(facts)}"), big, tails, f"J{k}")
                 for k, row in enumerate(doc["memories"])]
    out += [f"def {name} : Fact := {x}" for x, name in facts.items()]
    out += [f"def J{k} : MemRel := {x}" for k, x in enumerate(relations)]

    def named(letter, table, k):
        require(type(k) is int and 0 <= k < len(table), "memory composition relation index")
        return f"{letter}{k}"
    rows = [named("R", doc["relations"], k) for k in doc["gamma"]], [named("J", doc["memories"], k) for k in doc["entry"]]
    out.append(f"def G : Nat → Rel := {region_reads.by_block(rows[0], '⟨K, [], [], [], []⟩')}")
    out.append(f"def L : Nat → MemRel := {region_reads.by_block(rows[1], '{}')}")
    def chain(b, block, at, now, name):
        """Write the theorem `name` about the rest of the block `b` from the positions `at`. Return its two lists of instructions."""
        start, at, done, terms, facts = now, dict(at), [], dict(old=[], new=[]), "[]"
        for k, step in enumerate(block["steps"]):
            rule = step["rule"]
            require(rule in RULES, "memory step rule")
            want, take = RULES[rule], dict(old=step["old"], new=step["new"])
            require(all(type(n) is int and (n == w or w is None and n >= 0) for n, w in zip(take.values(), want)),
                    "memory step size")
            lists = {}
            for s in ("old", "new"):
                span = range(at[s], at[s] + take[s])
                require(span.stop <= len(kinds[s][b]), "memory step range")
                lists[s] = [(f"{s[0]}_{b}_{i}", kinds[s][b][i]) for i in span]
                at[s] = span.stop
            require(rule == "fp" and floats or all(kind != "fp" for x in lists.values() for _, kind in x),
                    "memory step with a floating-point site")
            require(("fp" in step) == (rule == "fp"), "memory step site")
            row = dict(step)
            if rule in ("pair", "again"):
                # The operation of the old instruction, with the numbers 0, 1, ... as its operands.
                b0, k0 = (b, at["old"] - 1) if rule == "pair" else step["of"]
                instruction((b0, k0), "pure")
                row["template"] = "(" + lean_inst(template(sides["old"].blocks[b0][0][k0])) + ")"
            if rule in ("choose", "forgetSite", "fill", "weaveChoose"):
                site = sides["old"].blocks[b][0][at["old"] - 1]
                require(site[0] == "anyext", "memory step site")
                row["site"] = "(v := {}) (w := {}) (d := {}) (a := {})".format(*site[1:])
            if rule in ("known", "narrow", "choose"):
                first = rule == "narrow"
                require(len(lists["new"]) >= first and all((kind == "access") == (first and i == 0)
                                                           for i, (_, kind) in enumerate(lists["new"])), "memory step kind")
                row["insts"] = lean_list(n if kind == "site" else f".det {n}" for n, kind in lists["new"][first:])
            if "of" in step:
                row["of"] = instruction(step["of"], "pure" if rule in ("again", "merge") else "access")
            if rule in ("weave", "weaveChoose", "region"):
                row["insts"] = lean_list(lean_kinds(lists["new" if rule != "region" else "old"]))
            if rule == "between":
                first, rows = names(step["first"], "first"), lean_kinds(lists["new"])
                require(first <= len(rows), "memory step first")
                row["insts"] = lean_list(rows[:first]), lean_list(rows[first:])
            if rule in ("passed", "safe"):
                side = "old" if rule == "passed" else "new"
                found = sides[side].blocks[b][0][at[side] - 1]
                require(kinds[side][b][at[side] - 1] == "pure" and found[0] == 1 and found[2][:2] == ("op", "G_UDIV")
                        and all(a[0] == "in" for a in found[2][3]), "memory step division")
                row["division"] = found[1], *(a[1] for a in found[2][3])
            to = named("R", doc["relations"], step["to"]), named("J", doc["memories"], step["memory"])
            if rule == "invert":
                # Rebuild this local fact from the two programs. It expires at the jump.
                before, after = (sides[s].blocks[b][1] for s in ("old", "new"))
                require(region_edges.exchanged(before, after) and k + 1 == len(block["steps"])
                        and all(at[s] == len(kinds[s][b]) for s in lists), "memory inversion position")
                suffix = sides["new"].blocks[b][0][-2:]
                r = inverted_guard(suffix, after[1])
                require(r is not None, "memory inversion operands")
                row["guard"] = before[1], r, suffix[0][1], after[1]
                flipped = f"I_{name}_{k}"
                out.append(f"def {flipped} : Rel := {{ {to[0]} with flips := [({before[1]}, {after[1]})] }}")
                to = flipped, to[1]
            written = {s: lean_list(lean_kinds(lists[s])) for s in lists}
            if rule == "certified":
                require(all(kind == "pure" for _, kind in lists["new"]), "memory composition certified step")
                parts = (f"{name}_{k}", row, [instruction(x, "pure") for x in step["from"]],
                         [n for n, _ in lists["new"]], (*now, *to), cases[step["certificate"]])
                lines, body = lean_contextual(*parts, guarded(certificates[step["certificate"]][1])) if "context" in step \
                    else lean_certified(*parts)
                out.extend(lines)
            elif rule == "fp":
                insts = {s: sides[s].blocks[b][0][at[s] - take[s]:at[s]] for s in lists}
                body, then = region_float_memory.site_step(row, insts, lists, facts, (*now, *to))
            else:
                body = lean_step(rule, row, [n for n, _ in lists["old"]], [n for n, _ in lists["new"]], (*now, *to), big)
            if each:
                span = {s: sides[s].blocks[b][0][at[s] - take[s]:at[s]] for s in lists}
                body = in_each_reading(rule, body, span, " ".join([row.get("template", ""), *(
                    lean_list(str(names(x, "operand")) for x in row[n]) for n in ("left", "right") if n in row)]))
            if floats:
                if rule != "fp":
                    body, then = f"FPMemoryStep.memory ({body})", f"keepMemory {written['old']} {facts}"
                out.extend([
                    f"def F_{name}_{k} : List OldFact := {then}",
                    f"theorem s_{name}_{k}{given} : FPMemoryStep env {now[0]} {facts} {now[1]} {written['old']} {written['new']} "
                    f"{to[0]} F_{name}_{k} {to[1]} :=\n  {body}"])
                facts = f"F_{name}_{k}"
            else:
                out.append(f"theorem s_{name}_{k} : {'EachMemory' if each else 'MemorySim'} {now[0]} {now[1]} {written['old']} {written['new']} {to[0]} {to[1]} :=\n"
                           f"  {body}")
            done.append(f"s_{name}_{k}{applied}")
            for s in lists:
                terms[s].append(written[s])
            now = to
        whole = "(.nil _ _ _ _)" if floats else "(.nil _ _)"
        for step in reversed(done):
            whole = f"(({step}).append {whole})" if floats else f"({step}.append {whole})"
        if floats:
            whole = f"(FPMemoryStep.plain {whole})"
        # `List.append` and not `++`: Lean needs much more time for the types of a long chain of `++`.
        lists = {s: f"{''.join(f'(List.append {x} ' for x in terms[s])}[]{')' * len(terms[s])}" for s in ("old", "new")}

        def claim(start, lists):
            ends = " ".join(f"⟨{lists[s]}, {lean_term(sides[s].blocks[b][1])}⟩" for s in ("old", "new"))
            return f"{'EachMemoryBlock' if each else 'MemoryBlockSim'} contract G L {start[0]} {start[1]} {ends}"
        if "overlap" in block:
            # The test of a copy is false for each address. The old side is undefined there, so the rest needs no proof.
            require("cases" not in block and at["old"] < len(kinds["old"][b]) and kinds["old"][b][at["old"]] == "pure",
                    "memory step division")
            found = sides["old"].blocks[b][0][at["old"]]
            require(found[0] == 1 and found[2][:2] == ("op", "G_UDIV") and all(a[0] == "in" for a in found[2][3]),
                    "memory step division")
            rest = {s: lean_list(lean_kinds([(f"{s[0]}_{b}_{i}", kinds[s][b][i]) for i in range(at[s], len(kinds[s][b]))]))
                    for s in ("old", "new")}
            out.append(f"theorem {name}c{given} : {claim(now, rest)} :=\n  .overlap {lean_test(block['overlap'])} {found[1]} "
                       f"{found[2][3][0][1]} {DECIDE}")
            lists = {s: f"(List.append {lists[s]} {rest[s]})" for s in lists}
            out.append(f"theorem {name}{given} : {claim(start, lists)} :=\n  .after (D' := {now[0]}) (J' := {now[1]}) {whole} ({name}c{applied})")
            return lists
        if "cases" not in block:
            for s in ("old", "new"):
                require(at[s] == len(kinds[s][b]), "memory steps do not cover the block")
            end = region_edges.jump(out, doc, sides, b, name, *now)
            out.append(f"theorem {name}{given} : {claim(start, lists)} :=\n  .mk (D' := {now[0]}) (J := {now[1]}) {whole} {end}")
            return lists
        rests = []
        for tag, part in zip("sa", (block["cases"][k] for k in ("same", "apart"))):
            begin = now[0], named("J", doc["memories"], part["memory"])
            rests.append((begin, chain(b, part["chain"], at, begin, name + tag)))
        # Both cases have the same instructions. Their lists can have different parts.
        rest = rests[0][1]
        out.append(f"theorem {name}c{given} : {claim(now, rest)} :=\n  .cases (J₁ := {rests[0][0][1]}) (J₂ := {rests[1][0][1]}) "
                   f"{lean_test(block['cases']['test'])} {DECIDE} ({name}s{applied}) ({name}a{applied})")
        lists = {s: f"(List.append {lists[s]} {rest[s]})" for s in lists}
        out.append(f"theorem {name}{given} : {claim(start, lists)} :=\n  .after (D' := {now[0]}) (J' := {now[1]}) {whole} ({name}c{applied})")
        return lists
    for b, block in enumerate(doc["blocks"]):
        # The relations at the entry of the block are the values of `G` and `L`.
        begin = named("R", doc["relations"], doc["gamma"][b]), named("J", doc["memories"], doc["entry"][b])
        chain(b, block, dict(old=0, new=0), begin, f"blk_{b}")
    spine = "(.nil _)"
    for b in reversed(range(count)):
        spine = f"(.cons (blk_{b}{applied}) {spine})"
    kind = "InEach" if each else ""
    one = "fun env => MemoryProgram.refines_of_blocks (old := old.at env) (new := new.at env)" if floats \
        else f"MemoryProgram.refines{kind}_of_blocks"
    proved = f"old.Refines{kind} contract new := {one} G L {DECIDE} {spine}"
    if ranges:
        out += ["theorem each : " + proved, *ranges, "theorem top : old.RefinesInRange contract new := ⟨each, range_old, range_new⟩"]
    else:
        out.append("theorem top : " + proved)
    out.append(f"end {space}")
    return head, out


def between(through, graphs, sides, memory, request, each):
    """The programs of `MemoryProgram.not_refines_through`, and the lines with the proof that the source refines the first one.

    `through` has the positions of the choices that get one result, and a composition. Both of its sides are the source.
    With `each`, the proof is about each reading of a poison operand.
    """
    require(type(through) is dict and through.keys() == {"sites", "proof"}, "memory witness")
    blocks, sites, doc = sides["old"].blocks, through["sites"], schema.check(through["proof"], "MemoryComposition/v1")
    require(sites and all(type(x) is list and len(x) == 2 and all(type(n) is int for n in x) and 0 <= x[0] < len(blocks)
                          and 0 <= x[1] < len(blocks[x[0]][0]) and region_unread.fixed(blocks[x[0]][0][x[1]]) for x in sites)
            and len({tuple(x) for x in sites}) == len(sites), "memory witness sites")
    require(doc["model"] == digest(request["memory"]) and set(doc["graphs"].values()) == {digest(graphs["old"])}
            and not any("certificate" in s for b in doc["blocks"] for _, s in evidence.steps(b, [])), "memory witness proof")
    mid = copy.copy(sides["old"])
    mid.blocks = region_unread.lowered(blocks, sites)
    return mid, proof_lines(doc, dict(old=mid, new=sides["old"]), memory, "Through", each=each)[1]


# The Lean text of a refutation


FUEL = 10000
# `region_memory_search.refutation` stops after 20000 steps, so it never proposes to enumerate a choice with more bits.
CHOICE_BITS = 14


def rows_of(value, size, what):
    require(type(value) is list and all(type(r) is list and len(r) == size for r in value), what)
    return lean_list("(" + ", ".join(str(names(x, what)) for x in r) + ")" for r in value)


def read_blocks(source):
    """Sufficient witness restriction for AMDGPU load widening, including extended loads.

    Require closure under the largest over-alignment in each backing store.
    This can miss witnesses when only an unrelated address needs padding.
    Proofs still quantify over the unrestricted permissions.
    """
    blocks = {}
    for e in source.found.values():
        if e["kind"] == "load" and e["align"] > e["size"] and e["place"][0] != "frame":
            store = region_bulk.store_of(e["place"][1])
            blocks[store] = max(blocks.get(store, 1), e["align"])
    return blocks


def frame_extents(source, frames):
    """Sufficient source permissions for an additional check of all source returns.

    The frame base is aligned to each access. Every aligned load therefore
    fits a whole block, except possibly in the final partial block. Exclude
    that tail from the extra check when the offset does not rule it out.
    """
    sizes = {f["object"]: f["size"] for f in frames}
    for e in source.found.values():
        if e["kind"] == "load" and e["align"] > e["size"] and e["place"][0] == "frame":
            _, name, _, offset = e["place"]
            if offset is None or offset + e["align"] > sizes[name]:
                sizes[name] -= sizes[name] % e["align"]
    return [dict(f, size=sizes[f["object"]]) for f in frames]


def shared_frame_padding(sides, frames):
    """A second contract for a returning witness with unchanged stated accesses.

    Reserve the padding implied by each frame alignment. The real claim still uses
    the exact object sizes, so neither execution may rely on a padding byte.
    """
    if sides["old"].stated() != sides["new"].stated():
        return None
    padded = []
    for frame in frames:
        align = region_pointer.described(frame["object"])[3]
        padded.append(dict(frame, size=-(-frame["size"] // align) * align))
    return padded


def extent_lines(sides, memory, inputs, witness, traps):
    """Extra kernel obligations, never a substitute for refuting the original pair."""
    frames = frame_extents(sides["old"], memory["frames"])
    if frames == memory["frames"]:
        return []
    padded = shared_frame_padding(sides, memory["frames"]) if traps == "false" else None
    out = []
    if padded:
        # A padding byte must be available, not another object or a private allocation.
        spans = []
        for f in padded:
            base = inputs[f["object"]] & -region_pointer.described(f["object"])[3]
            end = base + f["size"]
            if (end > region_pointer.LIMIT or any(base < b and a < end for a, b in spans)
                    or any(s == 5 and base < a + n and a < end for s, a, n, _ in witness["rows"])):
                padded = None
                break
            spans.append((base, end))
    blocks = sides["old"].blocks
    if (not padded and not sides["old"].FLOATS and "through" not in witness
            and not region_unread.unread(blocks) and not region_unread.large(blocks, CHOICE_BITS)):
        restricted = lean_contract(dict(memory, frames=frames))
        return [f"theorem extent : old.allDoneB (fun _ => true) witness.fuel "
                f"(MemoryProgram.init (witness.entry {restricted})) = true := {DECIDE}"]

    # The symbolic memory checker covers large choices without enumeration.
    # Compile the integer embedding back to the very same Lean program.
    def program(name):
        if sides[name].FLOATS:
            return name
        from region_float_memory import FPMemoryProgram
        text = FPMemoryProgram.lean(sides[name])
        out.extend([f"def {name}FP : FPMemoryProgram := {text}",
                    f"theorem {name}_same : {name}FP.at .none = {name} := rfl"])
        return name + "FP"

    old = program("old")
    if padded:
        new = program("new")
        out.extend(["theorem sameAccesses : oldStated = newStated := rfl",
                    f"def padded : MemoryContract := {lean_contract(dict(memory, frames=padded))}",
                    "theorem fullBlocks : (oldStated.flatten.all fun row => match row.1.place with"
                    " | .space _ => true | .frame k _ => match padded.frames[k]? with"
                    " | none => false | some f => f.size % row.1.align == 0) = true := " + DECIDE,
                    f"theorem extent : {old}.RefutedIdleOn padded {new} (EntryContract.Holds inputs) := "
                    f"FPMemoryProgram.refutedOn_of_refutes (w := witness) (trap := false) legal {DECIDE}"])
    else:
        out.extend([f"def restricted : MemoryContract := {lean_contract(dict(memory, frames=frames))}",
                    f"theorem extent : {old}.returnsWithin restricted witness = true := {DECIDE}"])
    return out


def readable_blocks(rows, blocks):
    """Each connected readable interval starts and ends on a block boundary."""
    for store, size in blocks.items():
        end = level = 0
        for s, base, count, permission in sorted(rows):
            if s != store or not count:
                continue
            # Constant loads also require a read-only extent. Do not
            # allow a change in permission level inside a block.
            if base < end or ((base > end or level != permission) and (end % size or base % size)):
                return False
            end, level = base + count, permission
        if end % size:
            return False
    return True


def wraps(rows):
    """LLVM LangRef, allocated objects. Even the one-past pointer must fit."""
    return any(s not in region_pointer.SPACES or first + size >= 1 << region_pointer.SPACES[s][0]
               for s, first, size, _ in rows)


def require_frames(graphs, inputs, rows):
    """Reject an entry state in which a frame object has no possible place, or shares a byte with other private memory.

    The place cancels out of each access. So the difference holds at each place, but one possible place must exist:
    an address that the alignment permits, above null, with each byte below `region_pointer.LIMIT` and thus in the
    address space, and apart from each other object (`region_pointer.require_layout`).
    """
    for name in region_pointer.require_layout(graphs, inputs):
        _, _, size, align, _ = region_pointer.described(name)
        base = inputs[name] & -align
        require(base + size < 1 << region_pointer.SPACES[5][0], "refutation: the frame object goes around the address space")
        require(all(s != 5 or first + count <= base or base + size <= first for s, first, count, _ in rows),
                "refutation: other private memory is in the frame object " + name)


def require_whole_lanes(program, types, inputs):
    """Exclude AMB.BITCAST_PARTIAL_POISON on the target, including during replay.

    Track definedness through copies only. The ordinary lane checker cannot
    step memory instructions. Refuse joins whose operands we cannot classify.
    """
    places = region_partial.joined_lanes(program, program.graph)
    if not places:
        return
    if len(program.blocks) != 1 or program.blocks[0][1][0] != "ret":
        raise Unsupported("bitcast-poison: cannot establish whole lanes across memory blocks")
    defined = {(width(t), location(n)): n in inputs for n, t in types.items()}

    def known(expr):
        if expr[0] == "in":
            return defined.get((expr[2], expr[1]))
        if expr[0] == "lit":
            return True
        return None

    for k, inst in enumerate(program.blocks[0][0]):
        if (0, k) in places:
            flags = {known(arg) for arg in inst[2][3]}
            if None in flags or len(flags) != 1:
                raise Unsupported("bitcast-poison: cannot exclude joining poison and defined lanes")
            defined[written(inst)] = flags.pop()
        else:
            defined[written(inst)] = known(inst[2]) if type(inst[0]) is int else None


def lean_witness(entry, permitted, coins, witness):
    return (f"def witness : MemoryWitness := {{ regs := {rows_of(entry, 3, 'inputs')}, rows := {permitted}, "
            f"cells := {rows_of(witness['cells'], 3, 'cells')}, fuel := {witness['fuel']}, coins := {coins}, "
            f"probes := {rows_of(witness['probes'], 2, 'probes')} }}")


def uses_flat_address(side):
    """Follow each address back through definitions and all incoming PHI edges."""
    casts = {i["id"] + "#0" for i in side.graph["instrs"]
             if i["opKey"] == "G_TRUNC" and i.get("origin", {}).get("types") == ["p3"]}
    if not casts:
        return False
    links, loads, stores = {}, set(), set()
    for ins in side.graph["instrs"]:
        reads = {source(r) for r in ins["reads"]}
        effect = side.found.get(ins["id"], {})
        if effect.get("kind") == "store":
            stores.update(reads)
        for k in range(len(ins["defs"])):
            name = ins["id"] + f"#{k}"
            links[name] = reads
            if effect.get("kind") == "load":
                loads.add(name)
        for w in ins["writes"]:
            links.setdefault(w["location"], set()).add(source(w["value"]))
    for edge in side.graph["edges"]:
        for t in edge["transfer"]:
            links.setdefault(t["def"], set()).add(source(t["value"]))
    # A reload can carry a cast through memory. Include every store if an
    # address depends on a load, without assuming disjoint objects.
    pending = [source(e["address"]) for e in side.found.values()]
    seen = set()
    while pending:
        name = pending.pop()
        if name in casts:
            return True
        if name not in seen:
            seen.add(name)
            pending.extend(links.get(name, ()))
            if name in loads:
                pending.extend(stores)
                stores.clear()
    return False


def render_refutation(graphs, inputs, ends, witness, request):
    """Lean text that refutes the claim on one entry state. `witness` has the memory and the executions.

    The kernel runs the new side once and the old side with each choice (`MemoryProgram.refutes`). The registers and
    the bytes of one execution are compared together.
    """
    sides, memory = programs(graphs, request, refute=True)
    if request["memory"]["premises"]:
        raise Unsupported("unmodeled-premise: " + ", ".join(request["memory"]["premises"]))
    # A flat-to-local cast expands to a truncation with a p3 origin.
    # Without an aperture premise its low bits do not establish that a
    # dereference is valid (LangRef, addrspacecast). Decline the witness.
    if 3 in memory["spaces"] and any(map(uses_flat_address, sides.values())):
        raise Unsupported("unmodeled-premise: flat-to-local aperture")
    require(ends in [dict(old=dict(kind="returns"), new=dict(kind=k)) for k in ("returns", "undefined")],
            "refutation ends")
    require(type(witness) is dict and witness.keys() - {"through"} == {"rows", "cells", "coins", "probes", "fuel"}, "memory witness")
    types = {x["location"]: x["type"] for x in request["entry"]["inputs"]}
    require(type(inputs) is dict and inputs.keys() <= types.keys(), "refutation inputs")
    # The lanes of one register in one shape are independent. Two views of one storage are not, so no state selects both.
    shared = clashing([x for x in types if not region_pointer.described(x)])
    require(not shared, "a refutation cannot select registers that share storage: " + ", ".join(shared or ()))
    aligns = {f["object"]: region_pointer.described(f["object"])[3] for f in memory["frames"]}
    for name in types:
        # The place of a frame object cancels out of each access, except in the test of the alignment.
        require(not name.startswith(region_pointer.FIXED) and (not region_pointer.described(name) or name in aligns),
                "a refutation cannot select the address " + name)
    for side in sides.values():
        for e in side.found.values():
            require(e["place"][0] != "frame" or aligns[e["place"][1]] % e["align"] == 0,
                    "a refutation cannot select the alignment of a frame object")
    entry = []
    for name, value in sorted(inputs.items()):
        w = width(types[name])
        require(type(value) is int and 0 <= value < 1 << w, "refutation input value")
        entry.append([w, location(name), value])
    require_whole_lanes(sides["new"], types, inputs)
    require(type(witness["fuel"]) is int and 0 < witness["fuel"] <= FUEL, "refutation fuel")
    require(type(witness["coins"]) is list and 0 < len(witness["coins"]) <= FUEL, "refutation coins")
    permitted = rows_of(witness["rows"], 4, "rows")
    # In space 0 the address 0 is null, and no object is there (llvm::NullPointerIsDefined). Space 5 has its null at -1, and `wraps` is about it.
    require(all(r[3] in (1, 2) and (r[0] or r[1]) for r in witness["rows"]) and not wraps(witness["rows"]),
            "refutation permissions")
    require(readable_blocks(witness["rows"], read_blocks(sides["old"])), "source load alignment permissions")
    require_frames(graphs, inputs, witness["rows"])
    ranges, traps = range_lines(sides), str(ends["new"]["kind"] == "undefined").lower()
    extent = extent_lines(sides, memory, inputs, witness, traps)
    claim = statement(memory, "RefutedInRange") if ranges else "¬ " + statement(memory)
    coins = lean_list(lean_list(str(names(n, "coins")) for n in row) for row in witness["coins"])
    binding = lean_entry(request, "witness.regs")
    if sides["old"].FLOATS:
        # The kernel runs both sides with symbolic bits (GMIR/FPMemoryRefute.lean), so no choice needs one result first.
        import region_float_memory
        require("through" not in witness, "memory witness")
        claim = statement(memory, "RefutedIdle", "FPMemoryProgram")
        return "\n".join([*HEAD, "namespace Memory", *lean_programs(sides, memory), lean_witness(entry, permitted, coins, witness),
                          *binding, *extent, region_float_memory.refutation(traps), "end Memory",
                          TRAILER.format(statement="_root_." + claim)]) + "\n", sides, memory, claim
    from families.loads import packing
    if not ranges and traps == "false" and "through" not in witness and (proposal := packing.reverse_plan(sides, request)):
        out = [*HEAD, "namespace Memory", *lean_programs(sides, memory), lean_witness(entry, permitted, coins, witness),
               *binding, *extent, *packing.refutation(sides, proposal),
               f"theorem ends : MemoryProgram.traps contract new witness = false := {DECIDE}",
               "end Memory", TRAILER.format(statement=claim.replace("GMIR.", "_root_.GMIR.", 1))]
        return "\n".join(out) + "\n", sides, memory, claim
    # A choice that nobody reads can have too many results for the enumeration (GMIR/MemoryUnread.lean).
    source, more = between(witness["through"], graphs, sides, memory, request, bool(ranges)) if "through" in witness \
        else (sides["old"], [])
    # The kernel runs the old side with each result of each choice. The search stops far below this number.
    require(not region_unread.certain(source.blocks, CHOICE_BITS),
            f"a refutation cannot enumerate a choice with more than {CHOICE_BITS} free bits")
    idle = region_unread.unread(source.blocks)
    kill = f" (killSet {idle})" if idle else ""
    domain = "(EntryContract.Holds inputs)"
    some = "InSome" if ranges else ""
    rule = f"MemoryProgram.not_refines{some}On"
    check = f"{rule}{'_without' if idle else '_of_refutes'}{kill} (w := witness) legal {DECIDE}"
    top = []
    if more:
        top.append(f"theorem lower : ¬ Through.old.Refines{some}On contract new {domain} := {check}")
        check = f"{rule}_through Through.top lower"
    if ranges:
        top.append(f"theorem top : old.RefutedInRangeOn contract new {domain} := ⟨{check}, range_old, range_new⟩")
    else:
        top.append(f"theorem top : ¬ old.RefinesOn contract new {domain} := {check}")
    out = [*HEAD, *more, "namespace Memory", *lean_programs(sides, memory), lean_witness(entry, permitted, coins, witness),
           *binding, *extent, *ranges, *top,
           f"theorem ends : MemoryProgram.traps contract new witness = {traps} := " + DECIDE,
           "end Memory", TRAILER.format(statement=claim.replace("GMIR.", "_root_.GMIR.", 1))]
    return "\n".join(out) + "\n", sides, memory, claim


def checked(rendered, message, timeout, request=None):
    """Run Lean. Compare the printed programs, the printed contract and the axioms."""
    text, sides, memory, theorem = rendered
    run, elapsed = run_lean(text, timeout)
    if run.returncode:
        raise Rejected(message + brief(run.stdout))
    lines = [json.loads(x) for x in run.stdout.splitlines() if x.startswith("{")]
    check_entry(lines, request)
    echo = [x for x in lines if x.keys() == {"old", "new", "contract", "stated"}]
    audit = [x for x in lines if x.keys() == {"composed"}]
    if len(echo) != 1 or len(audit) != 1:
        raise Rejected("missing kernel report")
    for s in ("old", "new"):
        if canonical(echo[0][s]) != canonical(sides[s].echo()):
            raise Rejected(f"Lean read a different {s} program")
        if canonical(echo[0]["stated"][s]) != canonical([[echo_effect(e) for e, _ in rows] for rows in sides[s].stated()]):
            raise Rejected(f"Lean read different accesses of the {s} program")
    if canonical(echo[0]["contract"]) != canonical(echo_contract(memory)):
        raise Rejected("Lean read a different memory contract")
    if not set(audit[0]["composed"]) <= set(AXIOMS):
        raise Rejected("unexpected axiom")
    more = {k: v for x in lines if x.keys() == {"summary"} for k, v in x.items()}
    return dict(theorem=theorem, axioms=sorted(audit[0]["composed"]), lean=digest(text), leanMs=elapsed,
                programs={s: digest(sides[s].echo()) for s in ("old", "new")}, **more)


def check(doc, graphs, request, certificates=None, *, timeout=LEAN_LIMIT):
    """The answer has the summary of the memory effects that Lean computes. A document with a summary must have this one."""
    found = checked(render(doc, graphs, request, certificates), "Lean rejected the memory composition: ", timeout, request)
    if "summary" not in found or canonical(doc.get("summary", found["summary"])) != canonical(found["summary"]):
        raise Rejected("Lean computes a different summary of the memory effects")
    return found


def check_refutation(graphs, inputs, ends, witness, request, *, timeout=LEAN_LIMIT):
    return checked(render_refutation(graphs, inputs, ends, witness, request),
                   "Lean did not confirm the counterexample: ", timeout, request)
