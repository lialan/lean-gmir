"""Pointer operations of AMDGPU as address operations of FlowGraph/v1. Trusted part.

`lower` gives a pointer of a supported address space the integer type of its
width, and replaces each pointer operation that has an exact address meaning by
integer operations. The function theorem then covers it without a second
semantics. Everything else stays an opaque instruction with a named gap, so the
function gets no verdict. GMIR/Pointer.lean proves what the replacements mean.

What a claim about a lowered function states: the address bits. It does not
state that a pointer can be dereferenced, which object it belongs to, or that
two pointers with equal bits can replace each other in a memory access. Memory
instructions keep their effect, so no function with one gets a verdict here.

Objects. The address of a frame object or a global is an unknown input of the
function, `$object.CLASS.NAME.DIGEST.sizeN.alignN.KIND`. The address is the input
with its low bits cleared to the declared alignment, and nothing else is known. Thus
a proof holds for each place of each object, and two names never count as two
addresses. A refutation holds for one place only. So `require_layout` needs a possible
place, and `require_each_place` needs a difference that no other place removes.

Two captures share an input only if `correspond` confirms that it is one address.
This is the only decision about the objects of a pair. The proof, the refutation and
the strict replay use it, because each graph of a pair is lowered with its result.
An object without a confirmed partner has the gap `unmatched-object`, and the
function gets no verdict.

* Frame objects. The address follows from the complete stack table and the index. So
  the two tables, with the fixed objects and the frame information, must be equal at
  each index. NAME is the index and DIGEST is the one of the table. The name of an
  alloca is only a check: a compiler can rename an alloca, but one name at two indexes
  shows another order, and then no object of the frame has a partner.
* Globals. The linkage name and the declaration must be equal, with each type,
  attribute group and metadata node that the declaration refers to. A compiler can
  rename an internal or private global. Its name counts only if both captures have one
  IR text of the function that names it, with equal declarations in this text.
* Local memory. `!absolute_symbol` with one address must place the variable. The compiler
  places each other variable at its first use in the legalizer. The order of the uses can
  be different in two captures, so such a variable has no partner.

Local memory has an address only in a module entry function. The legalizer writes
a trap for a use in another function, so such a use has no model.

The captures do not state the offset of a frame object from the stack base: slots for callee-saved
registers and scavenging slots come before it, and a kernel has a constant base. So two functions with one stack
table can get two addresses for one index. The claim thus compares both functions at the same place, for
each possible place. This is an assumption and no fact. `placement` gives its name, and that of the
assumption about a linker. The names are in the contract, so the evidence, the report and strict replay have them.

`G_ASSERT_ALIGN` gives poison if the promise is false. It says nothing about its
operand, so another use of the operand on another path gets no alignment.

Sources at the model pin 37a1706d0eac1774701a0a44d9fb4fa542f56fde:

* TargetDataLayout.cpp:249-253: the widths, the index widths and `ni:7:8:9`.
* MachineVerifier.cpp:1366-1441: the operand rules. The offset of G_PTR_ADD has the
  index width, and G_ADDRSPACE_CAST changes the address space.
* AMDGPUTargetMachine.cpp:1003: casts between the spaces 0, 1 and 4 keep the bits.
* AMDGPULegalizerInfo.cpp:2628-2734: the casts between 0 and 3. From flat to local, the low half stays and
  null 0 becomes -1. From local to flat, the high half is the aperture and null -1 becomes 0. The aperture is
  the high half of $src_shared_base, which is an input here. A subtarget without this register loads the
  aperture from memory (2497-2568). The input is then only the name of an unknown aperture: a proof holds for
  each value, and a refutation must hold for each value (`Program.refutesAbove_sound` in GMIR/Above.lean).
* AMDGPULegalizerInfo.cpp:2628-2763: each other cast reads the scratch base, the lane number or function
  information, or has no defined result.
* AMDGPULegalizerInfo.cpp:3410-3427: local memory in a function that is not a module entry.
* AMDGPUBaseInfo.h:1419-1466: the calling conventions of a module entry.
* AMDGPUMachineFunctionInfo.cpp:88-145, 196-213: `!absolute_symbol` with one element gives the address of
  local memory. Each other variable gets the next free address at its first use.
* PrologEpilogInserter.cpp:716-742, 862-1121: the offsets of the frame objects. The slots of the callee-saved
  registers (908-922) and an early scavenging slot (935-945) come before the other objects.
* MIRPrinter.cpp:470-495: the number and the alloca name of a frame object.
* legalize-addrspacecast.mir: the legalizer writes the casts that keep the bits as G_BITCAST.
* GISelValueTracking.cpp:61-68, 422-427, 849-858: the immediate of G_ASSERT_ALIGN is the alignment in
  bytes, and a frame index has the alignment of its object.
* SIISelLowering.cpp:20605-20613: a frame address is below the scratch limit of one lane.
"""
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "region-core/python") not in sys.path:
    sys.path.insert(0, str(ROOT / "region-core/python"))

from mir import Invalid  # noqa: E402
from region_core.canon import RegionError  # noqa: E402
import target  # noqa: E402

# Pointer width and index width of the integral spaces that this model accepts.
SPACES = {0: (64, 64), 1: (64, 64), 3: (32, 32), 4: (64, 64), 5: (32, 32)}
# A cast between two of these spaces keeps each bit, so it also keeps null (0 in each of them).
SAME_BITS = frozenset((0, 1, 4))
ARCHITECTURES = ("amdgcn", "amdgpu")
# State of the machine that the hardware fixes. A proof covers each value. A refutation cannot select one: its entry
# state omits the register, and the kernel shows the difference for each value.
APERTURE = "$src_shared_base"
FIXED = (APERTURE, "$src_private_base", "$src_flat_scratch_base", "$src_shared_limit", "$src_private_limit")
POINTER = re.compile(r"p(0|[1-9][0-9]*)")
OPERATIONS = ("G_PTR_ADD", "G_PTRMASK", "G_PTRTOINT", "G_INTTOPTR", "G_ADDRSPACE_CAST", "G_BITCAST")
# These operations read a pointer as its address, or pass it on.
RETYPED = re.compile(r"COPY|G_SELECT|G_ICMP:(eq|ne|ugt|uge|ult|ule|sgt|sge|slt|sle)")
NAMED = re.compile(r"(G_FRAME_INDEX|G_GLOBAL_VALUE|G_ASSERT_ALIGN|G_CONSTANT [is][1-9][0-9]*) (\S+)")
# The opcode table has the integer form of G_ASSERT_ALIGN. So a legal immediate is in the key, and only the type is a gap.
PROMISE = re.compile(r"(G_ASSERT_ALIGN):(\S+)")
# The gaps that a pointer type alone causes. Any other gap of an instruction stays.
CAUSED = (["unmodeled-type"], ["unmodeled-opcode"], ["unmodeled-flag"])

FRAME = re.compile(r"%stack\.(0|[1-9][0-9]*)(?:\.([-\w$.]+))?")
ALLOCA = re.compile(r"  %([-\w$.]+) = alloca (.*)")
TYPE = re.compile(r'(%(?:"[^"]*"|[-\w$.]+)) = type (.*)')
# What a declaration refers to: a debug location, a string, a metadata node, an attribute group or a type.
REFERENCE = re.compile(r', !dbg !\d+|%"[^"]*"|"[^"]*"|(?<![\w$.])[!#]\d+\b|%[-\w$.]+')
# The calling conventions of a module entry function (isModuleEntryFunctionCC).
ENTRY = {"amdgpu_kernel", "spir_kernel", "amdgpu_vs", "amdgpu_gs", "amdgpu_ps", "amdgpu_cs", "amdgpu_es", "amdgpu_hs",
         "amdgpu_ls", "amdgpu_gfx", "amdgpu_cs_chain"}
# The only local memory that another function can use.
MODULE_LDS = "@llvm.amdgcn.module.lds"
OBJECT = re.compile(r"\$object\.(frame|global)\.([-\w$.]+)\.size([0-9]+)\.align([0-9]+)\.(strong|weak|fixed)")
# What does not name an object in the body of a function: a debug location, a metadata node, an attribute group.
SILENT = re.compile(r'("[^"]*")|,? ![-\w$.]+ !\d+|(?<![\w$.])[!#]\d+\b')
GLOBAL = re.compile(r"(@[-\w$.]+) = ((?:[a-z_]+(?:\([^()]*\))? )*?)(global|constant) (.*)")
# The witness of a refutation places each object below this address. It is less than the scratch limit of a lane
# of each subtarget (GCNSubtarget.h:185-202), so the high bits that LLVM knows to be zero are zero.
LIMIT = 1 << 16
# The largest number of values that `require_each_place` follows for one register.
FORMS = 32
# With one of these words, the definition is the one of this module.
OWN = {"internal", "private", "dso_local", "hidden", "protected"}


def spaces(arch, layout):
    """The address spaces that the data layout states as this model needs them: space -> (width, index width).

    A space that the layout omits, changes or lists as non-integral is not supported. No other
    architecture beyond AMDGPU and the explicit big-endian AArch64 AS0 subset has a model.
    """
    # Non-AMDGPU verification here is limited to integral, explicitly
    # declared 64-bit AS0. No target-specific address spaces are imported.
    flat_only = arch in ("aarch64_be", "arm64eb")
    if flat_only:
        from target import byte_order
        if byte_order(layout) is not False:
            return {}
    elif not (arch or "").startswith(ARCHITECTURES):
        return {}
    stated, opaque = {}, set()
    for part in (layout or "").split("-"):
        if m := re.fullmatch(r"p([0-9]*):([0-9]+):([0-9]+)(?::([0-9]+)(?::([0-9]+))?)?", part):
            space = int(m[1] or 0)
            row = int(m[2]), int(m[5] or m[2])
            if stated.setdefault(space, row) != row:
                opaque.add(space)
        elif part.startswith("p") or part.startswith("ni"):
            numbers = part.split(":")[1:] if part.startswith("ni:") else None
            if not numbers or not all(x.isdecimal() for x in numbers):
                return {}
            opaque.update(map(int, numbers))
    return {k: v for k, v in SPACES.items() if stated.get(k) == v and k not in opaque and (not flat_only or k == 0)}


def size_of(ty):
    """(bytes, rest of the text) of the first type of a text. The size is None for a type that is not listed."""
    if m := re.match(r"\[(\d+) x ", ty):
        size, rest = size_of(ty[m.end():])
        return (0 if int(m[1]) == 0 else None if size is None else int(m[1]) * size), rest.removeprefix("]")
    if m := re.match(r"i(8|16|32|64)\b", ty):
        return int(m[1]) // 8, ty[m.end():]
    if m := re.match(r"(half|bfloat|float|double)\b", ty):
        return dict(half=2, bfloat=2, float=4, double=8)[m[1]], ty[m.end():]
    return None, ty


def placed(module, rest):
    """True if `!absolute_symbol` gives one address of 32 bits (get32BitAbsoluteAddress)."""
    refs = re.findall(r"!absolute_symbol (!\d+)\b", rest)
    m = re.search(r"\{i\d+ (\d+), i\d+ (\d+)\}", module.expand(refs[0])) if len(refs) == 1 else None
    return bool(m) and int(m[2]) == int(m[1]) + 1 <= 1 << 32


def declaration(module, types, text):
    """The digest of one declaration with everything that it refers to, except the debug location.

    The numbers of metadata nodes and attribute groups belong to one printed module, and the content of a node can
    decide the address (`!absolute_symbol`). Raises target.Unknown if a reference has no readable content.
    """
    used = {}

    def content(m):
        ref = m[0]
        if ref.startswith(", !dbg"):
            return ""
        if ref[0] == "!":
            return "(" + module.expand(ref) + ")"
        if ref[0] == "#":
            if ref[1:] not in module.groups:
                raise target.Unknown("attribute group " + ref)
            return "{" + module.groups[ref[1:]] + "}"
        if ref in types:
            used.setdefault(ref)
        return ref
    parts, done = [REFERENCE.sub(content, text)], 0
    while done < len(used):
        name = list(used)[done]
        parts.append(name + " = " + REFERENCE.sub(content, types[name]))
        done += 1
    return hashlib.sha256("\n".join(parts).encode()).hexdigest()[:12]


@lru_cache(maxsize=16)
def declarations(text):
    """What the printed module of a snapshot declares: (globals, allocas, module entry functions,
    correspondences).

    `@name` -> space, size, align, kind and digest. (function, name of the alloca) -> digest. An alias, a quoted
    name, a thread-local variable and a declaration that refers to something unreadable have no row.
    The correspondence of a function is (digest, objects): its IR text with the declaration of each object that the
    text names. Two captures with one digest use these names for the same objects.
    """
    try:
        found = set(target.modules(text))
        printed = target.canonical(found.pop()) if len(found) == 1 else ""
        module = target.Module(printed)
    except target.Unknown:
        return {}, {}, frozenset(), {}
    lines = printed.split("\n")
    types = {m[1]: m[2] for m in map(TYPE.fullmatch, lines) if m}
    # The words before the name of a function hold its calling convention.
    entries = frozenset(n for n, f in module.functions.items() if ENTRY & set(f["header"].partition(" @ ")[0].split()))
    rows, allocas, names, function, bodies = {}, {}, iter(module.functions), None, {}
    for line in lines:
        if line.startswith("define "):
            function = next(names)
        elif line == "}":
            function = None
        if function is not None and not line.lstrip().startswith("#dbg_"):
            bodies.setdefault(function, []).append(SILENT.sub(lambda m: m[1] or "", line))
        a, m = ALLOCA.fullmatch(line), GLOBAL.fullmatch(line)
        if not (a and function is not None) and (not m or "thread_local" in m[2]):
            continue
        try:
            bound = declaration(module, types, a[2] if a else line)
        except target.Unknown:
            continue
        if a:
            allocas[function, a[1]] = bound
            continue
        words, rest = m[2].split(), re.sub(r'"[^"]*"', '""', m[4])
        space = next((int(w[10:-1]) for w in words if re.fullmatch(r"addrspace\(\d+\)", w)), 0)
        others = {w for w in words if not w.startswith("addrspace(")}
        aligns = re.findall(r", align (\d+)(?=,| |$)", rest)
        # Another module can define a weak or external symbol, and constants without a significant address can merge.
        kind = "strong" if others & OWN and others <= OWN | {"externally_initialized"} else "weak"
        if "absolute_symbol" in rest:
            kind = "fixed"
        rows[m[1]] = dict(space=space, size=size_of(rest)[0], align=int(aligns[0]) if len(aligns) == 1 else None,
                          kind=kind, digest=bound, local=bool(others & {"internal", "private"}),
                          placed=placed(module, rest))
    same = {}
    for name, body in bodies.items():
        body = "\n".join(body)
        found = {x: rows[x]["digest"] for x in sorted(set(re.findall(r"@[-\w$.]+", body))) if x in rows}
        found.update(("%" + x, bound) for (f, x), bound in sorted(allocas.items()) if f == name)
        stated = "\n".join([body, *(f"{x} {bound}" for x, bound in found.items())])
        same[name] = hashlib.sha256(stated.encode()).hexdigest(), frozenset(found)
    return rows, allocas, entries, same


def short(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()[:12]


def frame_table(function):
    """What places the frame objects of one function: (layout, name -> index), or None if the table is not readable.

    The layout has each field of each row, in order, except the name and the debug information.
    """
    stated = function.get("properties")
    # Only the YAML form comes with the IR module that states the machine.
    if not isinstance(stated, dict):
        return None
    layout, names = [stated.get("frameInfo")], {}
    for part in ("fixedStack", "stack"):
        rows = stated.get(part) or []
        if not isinstance(rows, list) or not all(isinstance(x, dict) and "id" in x for x in rows) or \
                len({x["id"] for x in rows}) != len(rows):
            return None
        layout.append([{k: v for k, v in x.items() if k != "name" and not k.startswith("debug-info-")} for x in rows])
        for x in rows:
            name = str(x.get("name", "")).strip("'\"")
            if name and names.setdefault(name, x["id"]) != x["id"]:
                return None
    return layout, names


def correspond(one, two):
    """The objects that have one address in two captures: (digest of the frame or None, name -> row of a global).

    The result is the same for both orders. Each graph of a pair must use it (`Machine.pair`).
    """
    frame, tables = None, [frame_table(m.function) for m in (one, two)]
    if None not in tables:
        (layout, names), (other, others) = tables
        # A renamed object keeps its index. One name at two indexes shows another order of the objects.
        if layout == other and all(others.get(k, v) == v for k, v in names.items()):
            frame = short(layout)
    (rows, _, _, ties), (again, _, _, others) = (declarations(m.text) for m in (one, two))
    tie, objects = ties.get(one.name, (None, ()))
    same = tie is not None and tie == others.get(two.name, (None,))[0]
    shared = {x: row for x, row in rows.items() if again.get(x) == row and (row["space"] != 3 or row["placed"])
              and (not row["local"] or x == MODULE_LDS or same and x in objects)}
    return frame, shared


class Machine:
    """What one capture says about the pointers of the function `name`: the supported spaces and the objects.

    `pair` is the result of `correspond` for this capture and the other one. Without it no object has an address.
    """

    def __init__(self, arch, layout, text, name, function):
        self.spaces, self.text, self.name, self.function = spaces(arch, layout), text, name, function
        self.pair = None, {}

    def frame(self, operand, space):
        """(input name, None) of a frame object, or (None, gap). A fixed object can overlap another one: no model."""
        m, table = FRAME.fullmatch(operand), frame_table(self.function)
        if not m or space != 5 or not table:
            return None, "unmodeled-object"
        found = [x for x in self.function["properties"].get("stack") or () if x["id"] == m[1]]
        if len(found) != 1 or str(found[0].get("name", "")).strip("'\"") != (m[2] or "") or \
                found[0].get("type", "default") != "default" or found[0].get("stack-id", "default") != "default":
            return None, "unmodeled-object"
        size, align = (str(found[0].get(k, "")) for k in ("size", "alignment"))
        if not all(re.fullmatch("[1-9][0-9]{0,9}", x) for x in (size, align)) or int(align) & (int(align) - 1):
            return None, "unmodeled-object"
        if not self.pair[0]:
            return None, "unmatched-object"
        return f"$object.frame.{m[1]}.{self.pair[0]}.size{size}.align{align}.strong", None

    def symbol(self, operand, space):
        """(input name, None) of a global variable, or (None, gap). An offset in the operand has no model."""
        rows, _, entries, _ = declarations(self.text)
        row = rows.get(operand)
        if not row or row["space"] != space:
            return None, "unmodeled-object"
        if space == 3 and self.name not in entries and operand != MODULE_LDS:
            return None, "unmodeled-object"
        # Dynamic local memory: all such variables have one address (AMDGPULegalizerInfo.cpp:3439-3453). An external
        # variable of a type without a known size can be one of them.
        if space == 3 and (row["size"] == 0 or row["size"] is None and not row["local"]):
            return None, "unmodeled-object"
        if operand not in self.pair[1]:
            return None, "unmatched-object"
        # The compiler knows the address of local memory and can use it as a constant.
        kind = "fixed" if space == 3 or not row["align"] or not row["size"] else row["kind"]
        plain = re.sub(r"[^-\w$]", "_", operand[1:])
        return f"$object.global.{plain}.{row['digest']}.size{row['size'] or 0}.align{row['align'] or 1}.{kind}", None

    def own(self, operand):
        """What this capture alone says about an object without a partner. It keeps two such captures apart."""
        if operand.startswith("%"):
            return short(frame_table(self.function))
        rows, _, _, ties = declarations(self.text)
        return short([rows[operand], ties.get(self.name, (None,))[0]])


def placement(old, new):
    """The names of the assumptions about the addresses of the objects that two graphs read, or None without an object.

    * `frame-index-has-one-address`: both functions run with one address for each index of the stack table. The
      claim holds for each such address. The later passes can give the two functions different frames.
    * `symbol-has-one-address`: both functions run with one address for each symbol with one declaration.
    * `symbol-can-have-each-aligned-address`: a refutation shows one place of a symbol. A linker can select this place.
      No refutation needs this for a symbol that the compiler places.
    """
    found = [d for g in (old, new) for i in g.doc["instrs"] for r in i["reads"] if (d := described(r.get("loc", "")))]
    symbols = [d for d in found if d[0] == "global"]
    names = (["frame-index-has-one-address"] if len(symbols) < len(found) else []) + (
        ["symbol-has-one-address"] if symbols else []) + (
        ["symbol-can-have-each-aligned-address"] if any(d[4] != "fixed" for d in symbols) else [])
    return names or None


def described(name):
    """(class, name in MIR, size, align, kind) of an object input, or None for another location."""
    m = OBJECT.fullmatch(name)
    if not m:
        return None
    # The digest of the declaration follows the name.
    return m[1], m[2].rpartition(".")[0], int(m[3]), int(m[4]), m[5]


def fixed(graphs):
    """The registers of `FIXED` that one function reads or observes."""
    reads = [r for g in graphs.values() for i in g["instrs"] for r in i["reads"]]
    reads += [o["read"] for g in graphs.values() for x in g["exits"] for o in x["observes"]]
    return {r["loc"] for r in reads if r.get("loc", "").startswith(FIXED)}


def layout_constraints(c, entry, graphs):
    """A nonzero, aligned, disjoint allocation in the address range of require_layout."""
    from symbolic_bits import bits, resize
    spans, conditions = [], []
    fixed_inputs = fixed(graphs)
    for name, (_, (word, poison)) in entry.items():
        if name in fixed_inputs:
            conditions.append(poison)  # Only the lower bound for universal separation can omit hardware bits.
        if obj := described(name):
            cls, _, size, align, _ = obj
            w = len(word)
            conditions.extend((-poison, c.any(word), -c.any(word[:align.bit_length() - 1]),
                               c.less(word, bits(w, LIMIT - size + 1))))
            end = c.add(word, bits(w, size))[0]
            for space, lo, hi in spans:
                if cls == space:
                    conditions.append(c.either(-c.less(word, hi), -c.less(lo, end)))
            spans.append((cls, word, end))
    for name, (_, (word, poison)) in entry.items():
        if not described(name):
            for _, lo, hi in spans:
                w = max(len(word), len(lo))
                value = resize(word, w)
                conditions.append(c.any((poison, c.less(value, resize(lo, w)), c.less(resize(hi, w), value))))
    return c.all(conditions)


def require_layout(graphs, inputs):
    """Reject a counterexample that needs a place of the objects which the declarations do not permit.

    A proof covers each place. A refutation shows one place, so this place must be possible. `correspond` has decided
    which objects of the two captures are the same: an object without a partner is no input.
    Returns the names of the objects.
    """
    def demand(condition, message):
        if not condition:
            raise RegionError("object layout: " + message)
    names = {r["loc"] for g in graphs.values() for i in g["instrs"] for r in i["reads"] if "loc" in r}
    demand(not any(x.startswith(FIXED) for x in inputs), "a refutation cannot select an aperture")
    spans, objects = [], sorted(filter(described, names))
    for x in objects:
        cls, name, size, align, kind = described(x)
        label = f"{cls} object {name}"
        # The compiler can know this address. Two offsets from it are different at each address, and nothing else is
        # (`require_each_place`).
        demand(kind != "fixed" or len(objects) == 1, f"the compiler can know the address of {label}")
        raw = inputs.get(x)
        demand(type(raw) is int, f"no address for {label}")
        base = raw & -align
        demand(0 < base and base + size <= LIMIT, f"address of {label}")
        for other, known, low, high, strong in spans:
            if other != cls:
                continue
            demand(known != name, f"two declarations of {label}")
            demand(kind == strong == "strong", f"{label} and {known} can have one address")
            demand(high <= base or base + size <= low, f"{label} and {known} overlap")
        spans.append((cls, name, base, base + size, kind))
    for x, value in inputs.items():
        demand(described(x) or not any(low <= value <= high for _, _, low, high, _ in spans),
               f"the input {x} is an address of an object")
    return objects


def require_each_place(old, new, objects):
    """Reject a counterexample whose difference can depend on the place of the objects.

    `old` and `new` are the blocks of the two `region_program.Program`. `objects` gives the name of the object input
    at each location. The compiler fixes the place, and the captures do not state it. So the difference at the place
    of the witness must exist at each place. This function follows each address through both programs:

    * An address is the base of one object and a constant offset. Only a copy, a selection, the addition of a constant
      and a mask that the alignment makes exact (`aligned_add_mask`) can use it. No branch and no other operation can.
      So the path, the poison and the undefined behavior are the same at each place.
    * Two results from one object differ at each place or at none (`offsets_differ_at_each_place`).
    * Results inside two objects that are apart differ at each place (`Object.Apart.addresses_differ`).
    * An address against another value, or outside its object against another object, is rejected. The distance of two
      objects depends on the place (`distance_depends_on_the_place`).

    A function pair with one global and no frame object is not checked: a linker can put the global at each aligned
    address. The contract names this assumption (`symbol-can-have-each-aligned-address`). The compiler places a `fixed`
    global, so this exception does not hold for it.
    """
    rows = {k: described(x) for k, x in objects.items()}
    if len(rows) < 2 and all(r[0] == "global" and r[4] != "fixed" for r in rows.values()):
        return

    def demand(condition, message):
        if not condition:
            raise RegionError("object layout: the difference can depend on the place of the objects: " + message)
    # A value is (None, constant), (None, None) for each other value without an address, or (location of an object,
    # offset). The offset of the unknown input itself is None, because only its aligned form is an address.
    other = None, None
    unknown = frozenset([other])

    def read(state, atom):
        if atom[0] == "lit":
            return frozenset([(None, int(atom[2], 16))])
        if atom[1] in rows:
            return frozenset([(atom[1], 0 if rows[atom[1]][3] == 1 else None)])
        return state.get((atom[2], atom[1]), unknown)

    def combine(op, w, x, y):
        if x[0] is None and y[0] is None:
            return other
        if x[0] is None and op != "G_SUB":
            x, y = y, x
        (name, offset), (second, value) = x, y
        demand(name is not None and value is not None, op)
        if op == "G_AND":
            clear, align = (1 << w) - value, rows[name][3]
            demand(second is None and clear & (clear - 1) == 0 and (clear == align if offset is None else clear <= align), op)
            return name, 0 if offset is None else offset - offset % clear
        demand(offset is not None, op)
        if op == "G_SUB" and second == name:
            return None, (offset - value) % (1 << w)
        demand(second is None, op)
        return name, (offset + value if op == "G_ADD" else offset - value) % (1 << w)

    def transfer(state, inst):
        w, _, expr = inst
        if expr[0] != "op":
            return read(state, expr)
        op, args = expr[1], [read(state, a) for a in expr[3]]
        if all(name is None for a in args for name, _ in a):
            return unknown
        if op == "G_SELECT":
            demand(all(name is None for name, _ in args[0]), op)
            return args[1] | args[2]
        demand(op in ("G_ADD", "G_SUB", "G_AND"), op)
        return frozenset(combine(op, w, x, y) for x in args[0] for y in args[1])

    def results(blocks):
        """The possible values of the observed registers for each block that returns."""
        entry, waiting, found = {0: {}}, [0], {}
        while waiting:
            b = waiting.pop()
            state, (insts, term) = dict(entry[b]), blocks[b]
            for inst in insts:
                if inst[0] == "pick":
                    # A choice reads no address and supplies no known offset.
                    state[inst[1], inst[2]] = unknown
                else:
                    state[inst[0], inst[1]] = transfer(state, inst)
            if term[0] == "ret":
                found[b] = [read(state, ("in", r, w)) for w, r in term[2]]
                continue
            edges = [term[1:3]]
            if term[0] == "brcond":
                demand(all(name is None for name, _ in read(state, ("in", term[1], 1))), "branch")
                edges = [term[2:4], term[4:6]]
            for target, moves in edges:
                after = {**state, **{(m[0], m[1]): transfer(state, m) for m in moves}}
                known = entry.get(target, after)
                joined = {k: known.get(k, unknown) | after.get(k, unknown) for k in {*known, *after}}
                demand(all(len(v) <= FORMS for v in joined.values()), "loop")
                if joined != entry.get(target):
                    entry[target] = joined
                    waiting.append(target)
        return found.values()

    def settled(x, y):
        if x[0] is None or y[0] is None:
            return x[0] == y[0]
        if x[1] is None or y[1] is None:
            return False
        a, b = rows[x[0]], rows[y[0]]
        return x[0] == y[0] or a[0] == b[0] and a[4] == b[4] == "strong" and x[1] < a[2] and y[1] < b[2]
    ends = [results(blocks) for blocks in (old, new)]
    demand(all(settled(x, y) for one in ends[0] for two in ends[1] for a, b in zip(one, two) for x in a for y in b),
           "result")


def space_of(ty):
    m = POINTER.fullmatch(ty)
    return int(m[1]) if m else None


def bits(ty):
    return int(ty[1:]) if re.fullmatch(r"i[1-9][0-9]*", ty) else None


def meaning(op, flags, defs, reads, known):
    """(integer operation, flags) of one pointer operation, or the name of its gap.

    `defs` and `reads` are the types of the MIR. Raises Invalid for a form that the machine verifier rejects.
    """
    if len(defs) != 1 or len(reads) != (2 if op in ("G_PTR_ADD", "G_PTRMASK") else 1):
        raise Invalid(f"{op} operand count")
    out, given = space_of(defs[0]), [space_of(t) for t in reads]
    if op == "G_PTRTOINT":
        good = given[0] is not None and out is None
    elif op == "G_INTTOPTR":
        good = given[0] is None and out is not None
    elif op in ("G_ADDRSPACE_CAST", "G_BITCAST"):
        good = None not in (out, given[0]) and out != given[0]
    else:
        good = out is not None and defs[0] == reads[0] and given[1] is None
    if not good:
        raise Invalid(f"{op} operand types {', '.join([*defs, *reads])}")
    if any(s is not None and s not in known for s in (out, *given)):
        return "unmodeled-address-space"
    if any(s is None and bits(t) is None for s, t in zip((out, *given), (*defs, *reads))):
        return "unmodeled-type"
    if op in ("G_ADDRSPACE_CAST", "G_BITCAST"):
        nonnull = op == "G_ADDRSPACE_CAST" and list(flags) == ["nonnull"]
        if op == "G_ADDRSPACE_CAST" and {out, given[0]} == {0, 3} and (nonnull or not flags):
            return "local-cast"
        if {out, given[0]} <= SAME_BITS and nonnull:
            return "nonnull-cast"
        return ("COPY", []) if {out, given[0]} <= SAME_BITS and not flags else "unmodeled-address-space-cast"
    if op in ("G_PTRTOINT", "G_INTTOPTR"):
        # Another width is a truncation or a zero extension (LangRef, ptrtoint and inttoptr).
        w, v = (bits(t) if s is None else known[s][0] for s, t in ((out, defs[0]), (given[0], reads[0])))
        return ("COPY" if w == v else "G_TRUNC" if w < v else "G_ZEXT", []) if not flags else "unmodeled-pointer-flag"
    width, index = known[out]
    if bits(reads[1]) != index:
        if op == "G_PTR_ADD":
            raise Invalid(f"G_PTR_ADD offset {reads[1]} is not the {index}-bit index of {defs[0]}")
        if index == width:
            return "resize-mask" if not flags else "unmodeled-pointer-flag"
        return "unmodeled-pointer-width"
    if index != width:
        return "unmodeled-pointer-width"
    if op == "G_PTRMASK":
        return ("G_AND", []) if not flags else "unmodeled-pointer-flag"
    # `inbounds` needs the object. It is a gap and is never dropped.
    if not set(flags) <= {"nuw", "nusw"}:
        return "unmodeled-pointer-flag"
    return "signed-offset" if "nusw" in flags else ("G_ADD", list(flags))


def constant(value, ty):
    w = int(ty[1:])
    return "const", [], [dict(imm=format(value % (1 << w), f"0{(w + 3) // 4}x"), type=ty)]


def address(name, ty):
    """The address of an object: an unknown value with the low bits cleared (`object_address_exact`)."""
    align, read = described(name)[3], dict(loc=name, type=ty)
    if align == 1:
        return [("COPY", [], [read])]
    return [("COPY", [], [read]), constant(-align, ty), ("G_AND", [], [0, 1])]


def assertion(imm, read, ty):
    """The operand if it is a multiple of the immediate, or else poison (`assertAlign_shifts`). None is a gap."""
    if not re.fullmatch(r"[1-9][0-9]{0,18}", imm) or int(imm) & (int(imm) - 1):
        raise Invalid("G_ASSERT_ALIGN alignment " + imm)
    k = int(imm).bit_length() - 1
    if k == 0:
        return [("COPY", [], [read])]
    return None if k >= int(ty[1:]) else [constant(k, ty), ("G_LSHR", ["exact"], [read, 0]), ("G_SHL", [], [1, 0])]


def nonnull(read):
    """The rows of a pointer that is poison if it is null (LangRef, addrspacecast), as `nonnull_rows` proves.

    Null is 0 in a space of 64 bits and -1 in space 3. The first operation wraps for null only, and the second one
    gives the pointer again.
    """
    down, up = ("G_SUB", "G_ADD") if read["type"] == "i64" else ("G_ADD", "G_SUB")
    return [constant(1, read["type"]), (down, ["nuw"], [read, 0], read["type"]), (up, [], [1, 0], read["type"])]


def signed_offset(pointer, offset, value, unsigned):
    """The rows of `nusw G_PTR_ADD`: poison if the unsigned address plus the signed offset is no address.

    `value` is the constant offset, or None. A constant gives one operation (`nusw_nonneg_rows`, `nusw_neg_rows`), and
    0 gives no condition (`nusw_zero_rows`). A negative constant with `nuw` gives poison at each address
    (`nusw_nuw_neg`, `poison_rows`).
    Otherwise the sum is less than the address exactly if the offset is negative (`nusw_rows`).
    """
    ty, w = pointer["type"], int(pointer["type"][1:])
    if value == 0:
        return [("G_ADD", [], [pointer, offset])]
    if value is not None and value < 1 << (w - 1):
        return [("G_ADD", ["nuw"], [pointer, offset])]      # `nuw` has the same condition then.
    if value is not None and not unsigned:
        return [constant(-value, ty), ("G_SUB", ["nuw"], [pointer, 0])]
    if value is not None:
        return [constant(1, ty), ("G_LSHR", ["exact"], [0, 0])]
    # `nuw G_ADD` of a bit and itself is poison if the bit is 1, and otherwise 0.
    return [("G_ADD", ["nuw"] if unsigned else [], [pointer, offset]), ("G_ICMP:slt", [], [offset, constant(0, ty)[2][0]], "i1"),
            ("G_ICMP:ult", [], [0, pointer], "i1"), ("G_XOR", [], [1, 2], "i1"), ("G_ADD", ["nuw"], [3, 3], "i1"),
            ("G_ZEXT", [], [4]), ("G_OR", [], [0, 5])]


def local_cast(read, known=False):
    """The rows of a cast between the spaces 0 and 3 (`flatToLocal_rows`, `localToFlat_rows`).

    With `nonnull` (`known`) the pointer is poison or not null, so no row selects a null (`flatToLocal_nonnull_rows`,
    `localToFlat_nonnull`). The legalizer omits the selection too.
    """
    if known:
        rows = nonnull(read)
        if read["type"] == "i64":
            return [*rows, ("G_TRUNC", [], [2], "i32")]
        # The check of the pointer comes last. It then stands beside the use, as in the legalized form.
        moved = [(op, flags, [x + 4 if type(x) is int else x for x in reads], *own) for op, flags, reads, *own in rows]
        return [("COPY", [], [dict(loc=APERTURE, type="i64")], "i64"), constant(32, "i64"), ("G_LSHR", [], [0, 1], "i64"),
                ("G_TRUNC", [], [2], "i32"), *moved, ("G_MERGE_VALUES", [], [6, 3], "i64")]
    if read["type"] == "i64":
        return [("G_TRUNC", [], [read], "i32"), constant(0, "i64"), ("G_ICMP:ne", [], [read, 1], "i1"),
                constant(-1, "i32"), ("G_SELECT", [], [2, 0, 3], "i32")]
    return [("COPY", [], [dict(loc=APERTURE, type="i64")], "i64"), constant(32, "i64"), ("G_LSHR", [], [0, 1], "i64"),
            ("G_TRUNC", [], [2], "i32"), ("G_MERGE_VALUES", [], [read, 3], "i64"), constant(-1, "i32"),
            ("G_ICMP:ne", [], [read, 5], "i1"), constant(0, "i64"), ("G_SELECT", [], [6, 4, 7], "i64")]


def expand(ins, ty, rows):
    """Turn `ins` into the last row and return the instructions before it.

    A row is (operation, flags, reads) and its type, which is `ty` by default. A number as a read is the result
    of that row.
    """
    made = []
    for k, (op, flags, reads, *own) in enumerate(rows):
        reads = [dict({"def": f"{made[r]['id']}#0"}, type=made[r]["defs"][0]) if type(r) is int else dict(r)
                 for r in reads]
        own = own or ([reads[0]["type"]] if op == "const" else [ty])
        made.append(dict(ins, id=f"{ins['id']}.{k}", opKey=op, flags=flags, valueIdentity="structural", defs=own,
                         writes=[], effects=None, reads=reads))
    ins.update(made.pop(), id=ins["id"])
    return made


def lower(doc, machine):
    """Rewrite one graph document in place and return it. `machine` is None if the snapshot has none."""
    known = machine.spaces if machine else {}
    if not known:
        return doc

    def plain(ty):
        s = space_of(ty)
        return f"i{known[s][0]}" if s in known else ty

    def retype(read):
        read["type"] = plain(read["type"])
    settled, before = set(), {}
    numbers = {f"{i['id']}#0": int(i["reads"][0]["imm"], 16) for i in doc["instrs"] if i["opKey"] == "const"}
    for ins in doc["instrs"]:
        defs, reads = list(ins["defs"]), [r["type"] for r in ins["reads"]]
        carried = [w["value"]["type"] for w in ins["writes"]]
        used = [t for t in (*defs, *reads, *carried) if space_of(t) is not None]
        if not used:
            continue
        supported = all(space_of(t) in known for t in used)
        op, effects = ins["opKey"], ins["effects"]
        gap = effects["unknowns"] if effects and not effects["events"] and not effects.get("mayTrap") else None
        done = None
        if op in OPERATIONS and gap in CAUSED:
            try:
                done = meaning(op, ins["flags"], defs, reads, known)
            except Invalid as exc:
                raise Invalid(f"{exc} at {ins['id']}") from exc
            if done == "resize-mask":
                # LegalizerHelper.cpp, narrowScalar and widenScalar for G_PTRMASK.
                # Each original operand is read once. The pointer and mask have distinct types.
                ty = plain(defs[0])
                pointer, mask = ins["reads"]
                resize = "G_ZEXT" if bits(reads[1]) < bits(ty) else "G_TRUNC"
                rows = [(resize, [], [mask]), ("G_AND", [], [dict(pointer, type=ty), 0])]
                before[ins["id"]] = expand(ins, ty, rows)
                settled.add(ins["id"])
                continue
            if done == "signed-offset":
                pointer, offset = (dict(r, type=plain(t)) for r, t in zip(ins["reads"], reads, strict=True))
                value = int(offset["imm"], 16) if "imm" in offset else numbers.get(offset.get("def"))
                before[ins["id"]] = expand(ins, plain(defs[0]), signed_offset(pointer, offset, value, "nuw" in ins["flags"]))
                settled.add(ins["id"])
                continue
            if done in ("local-cast", "nonnull-cast"):
                read = dict(ins["reads"][0], type=plain(reads[0]))
                rows = local_cast(read, bool(ins["flags"])) if done == "local-cast" else nonnull(read)
                before[ins["id"]] = expand(ins, plain(defs[0]), rows)
                settled.add(ins["id"])
                continue
            if type(done) is str:
                effects["unknowns"] = [done]
        elif supported and len(defs) == 1 and not ins["flags"] and (
                m := NAMED.fullmatch(op) if gap == ["unmodeled-opcode"] else
                PROMISE.fullmatch(op) if gap == ["unmodeled-type"] else None):
            ty, space = plain(defs[0]), space_of(defs[0])
            if m[1] == "G_ASSERT_ALIGN":
                if reads != defs:
                    raise Invalid(f"G_ASSERT_ALIGN operand types {', '.join([*defs, *reads])} at {ins['id']}")
                rows, missing = assertion(m[2], dict(ins["reads"][0], type=ty), ty), "unmodeled-alignment"
            elif m[1].startswith("G_CONSTANT"):
                # A null or another fixed address. The bits of null depend on the space, and the operand states them.
                w, missing = int(ty[1:]), "unmodeled-pointer-width"
                fits = re.fullmatch(r"-?[0-9]+", m[2]) and -(1 << (w - 1)) <= int(m[2]) < 1 << w
                rows = [constant(int(m[2]), ty)] if fits and int(m[1][12:]) == w else None
            else:
                if space is None or reads:
                    raise Invalid(f"{m[1]} operand types {', '.join([*defs, *reads])} at {ins['id']}")
                name, missing = (machine.frame if m[1] == "G_FRAME_INDEX" else machine.symbol)(m[2], space)
                rows = name and address(name, ty)
                if missing == "unmatched-object":
                    op = f"{op} {machine.own(m[2])}"
            if rows:
                before[ins["id"]] = expand(ins, ty, rows)
                settled.add(ins["id"])
                continue
            effects["unknowns"] = [missing]
        elif RETYPED.fullmatch(op) and gap == ["unmodeled-type"] and supported and not ins["flags"]:
            # One type on both sides of a comparison, a copy and a select: the reader has not checked it.
            same = [*defs, *reads] if op == "COPY" else reads if op.startswith("G_ICMP") else [*defs, *reads[1:]]
            count = 1 if op == "COPY" else 3 if op == "G_SELECT" else 2
            result = {"COPY": None, "G_SELECT": None}.get(op, "i1")
            condition = op != "G_SELECT" or reads[:1] == ["i1"]
            if len(defs) != 1 or len(reads) != count or len(set(same)) != 1 or not condition or \
                    result and defs != [result]:
                raise Invalid(f"{op} operand types {', '.join([*defs, *reads])} at {ins['id']}")
            done = op, []
        elif (supported and gap == ["unmodeled-type"] and not ins["flags"] and not ins["writes"]
              and (op == "G_UNMERGE_VALUES" or re.fullmatch(r"G_(?:EXTRACT|INSERT):[0-9]+", op))):
            # GenericOpcode.md:200-238. Integral pointers are scalar address
            # bits here. Check the original type ties before erasing spaces,
            # then apply the same width and offset rules as the fields family.
            from region_graph import check_operands, integer
            if (len(set(defs)) == 1 and (not op.startswith("G_INSERT:") or defs == reads[:1])
                    and all(integer(plain(t)) for t in (*defs, *reads))):
                check_operands(op, list(map(plain, defs)), list(map(plain, reads)))
                done = op, []
        elif op == "G_MERGE_VALUES" and gap == ["unmodeled-type"] and supported and not ins["flags"] and len(defs) == 1 \
                and all(bits(t) for t in reads):
            # An address from integer parts, as the legalizer writes it.
            if len(reads) < 2 or len(set(reads)) != 1 or sum(map(bits, reads)) != int(plain(defs[0])[1:]):
                raise Invalid(f"G_MERGE_VALUES operand types {', '.join([*defs, *reads])} at {ins['id']}")
            done = op, []
        if type(done) is tuple:
            ins.update(opKey=done[0], flags=sorted(done[1]), effects=None, valueIdentity="structural")
        elif effects:
            # The integer types no longer show the address spaces, so the key of an opaque instruction does.
            ins["opKey"] = f"{op} [{', '.join(defs)} <- {', '.join(reads)}]"
        # An instruction without a meaning here keeps the gap of its type. An access has its own reader (region_memory.py).
        if supported and (ins["effects"] is None or ins["effects"]["events"]):
            settled.add(ins["id"])
        ins["defs"] = [plain(t) for t in defs]
        for read in (*ins["reads"], *(w["value"] for w in ins["writes"])):
            retype(read)
    for edge in doc["edges"]:
        for t in edge["transfer"]:
            retype(t["value"])
        if edge["condition"]:
            retype(edge["condition"]["read"])
    for leave in doc["exits"]:
        for o in leave["observes"]:
            o["type"] = plain(o["type"])
            retype(o["read"])
    if before:
        doc["instrs"] = [x for ins in doc["instrs"] for x in (*before.get(ins["id"], ()), ins)]
        for b in doc["blocks"]:
            b["instrs"] = [x for i in b["instrs"] for x in (*(y["id"] for y in before.get(i, ())), i)]
    # A location with a pointer of one space and a pointer of another space, or an integer, holds the same bits
    # if each use has one type now. Another difference between two uses stays a gap.
    views = {}
    for ins in doc["instrs"]:
        for r in ins["reads"]:
            if "loc" in r:
                views.setdefault(r["loc"], set()).add(r["type"])
        for w in ins["writes"]:
            views.setdefault(w["location"], set()).add(w["value"]["type"])
    doc["unknowns"] = [u for u in doc["unknowns"]
                       if not (u["kind"] == "unmodeled-type" and u["at"] in settled)
                       and not (u["kind"] == "register-view" and len(views.get(u["detail"], ())) == 1)]
    return doc
