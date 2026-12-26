"""Project matched machine traces to typed, pure SSA obligations."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "region-core/python") not in sys.path:
    sys.path.insert(0, str(ROOT / "region-core/python"))

from region_core.storage import shared_inputs  # noqa: E402
import float_format  # noqa: E402
from mir import (ASSERTIONS, CONVERSIONS, DIVFIX, COPIES, MINMAX3, OPS, POINTER_OPS, REGISTER,
                 TYPE, Unsupported, bindings, check_vector_index)  # noqa: E402

PURE = ASSERTIONS | OPS | DIVFIX | set(MINMAX3) | COPIES | POINTER_OPS | CONVERSIONS | set("""
G_CONSTANT G_ICMP G_FCMP G_FMAXIMUM G_BUILD_VECTOR G_BUILD_VECTOR_TRUNC G_CONCAT_VECTORS
G_EXTRACT_VECTOR_ELT G_INSERT_VECTOR_ELT G_SPLAT_VECTOR G_SHUFFLE_VECTOR
G_EXTRACT_SUBVECTOR G_INSERT_SUBVECTOR G_UMULL G_SMULL G_EXTRACT G_INSERT
G_SEXT_INREG G_IS_FPCLASS G_ANYEXT G_FREEZE
""".split())
OUTPUT = re.compile(rf"(\$\w+) = COPY ({REGISTER})\({TYPE}\)")
USE = re.compile(rf"({REGISTER})(?:\({TYPE}\))?")
RETURN = r"(RET_ReallyLR|PseudoRET|RetRA|SI_RETURN|SI_RETURN_TO_EPILOG)( implicit \$\w+(, implicit \$\w+)*)?"


def check(ok, reason):
    if not ok:
        raise Unsupported(reason)


def check_p0_layout(layout):
    """Check the effective integral 64-bit p0 and index, returning its alignments in bits."""
    check(layout, "missing DataLayout for p0")
    # DataLayout::setPointerSpec replaces all fields for the same address space.
    p0 = ("", 64, 64, 64, 64)
    names = set()
    for part in layout.split("-"):
        if part.startswith("ni:"):
            check(not any(re.fullmatch("0+", n) for n in part.split(":")), "non-integral p0")
        if not part.startswith("p"):
            continue
        m = re.fullmatch(r"p([euzo]*)0*([0-9]{0,8})(?:\(([^:]+)\))?:0*([0-9]{1,8}):0*([0-9]{1,5})"
                         r"(?::0*([0-9]{1,5})(?::0*([0-9]{1,8}))?)?", part)
        check(m, "invalid pointer specification for p0 layout " + part)
        flags, space, name = m[1], int(m[2] or 0), m[3]
        check(space < 1 << 24 and flags.count("z") + flags.count("o") <= 1, "invalid pointer specification")
        check(space or not set(flags) & {"e", "u"}, "non-integral p0")
        if name:
            check(name not in ("P", "G", "A") and name not in names, "invalid address space name")
            names.add(name)
        size, abi = int(m[4]), int(m[5])
        pref, index = int(m[6] or abi), int(m[7] or size)
        check(0 < index <= size < 1 << 24, "invalid pointer or index size")
        check(8 <= abi <= pref < 1 << 16 and not (abi & (abi - 1) or pref & (pref - 1)),
              "invalid pointer alignment")
        if not space:
            p0 = flags, size, abi, pref, index
    flags, size, abi, pref, index = p0
    check(not flags and size == index == 64, "unsupported p0 layout")
    return abi, pref


def memory_change(left, right):
    """Report changes to MMOs without claiming any fact about their validity."""
    if len(left) != len(right):
        return None
    changes = []
    for i, (a, b) in enumerate(zip(left, right)):
        if a == b:
            continue
        op, sep, old = a.partition(" :: ")
        other, _, new = b.partition(" :: ")
        if op != other or not sep or not new or not re.search(r"\bG_((?:[SZ]EXT)?LOAD|STORE) ", op):
            return None
        changes.append(dict(line=i+1, base=old, head=new))
    if changes:
        return dict(status="MEMORY_OPERAND_CHANGE", changes=changes)


def fresh_prefix(lines, prefix):
    while any(prefix in line for line in lines):
        prefix += "_"
    return prefix


def expand_accesses(lines):
    """Expose the memory width while preserving the original memory operand."""
    prefix = fresh_prefix(lines, "%loaded")
    for i, line in enumerate(lines):
        store = re.fullmatch(rf"G_STORE ({REGISTER})\(([is]\d+)\), ({REGISTER}\(p0\))"
                             r" :: (\(store \(([is]\d+)\).*)", line)
        if store and int(store[2][1:]) > int(store[5][1:]):
            reg, ty, addr, mmo, narrow = store.groups()
            yield f"{prefix}{i}:_({narrow}) = G_TRUNC {reg}({ty})"
            yield f"G_STORE {prefix}{i}({narrow}), {addr} :: {mmo}"
            continue
        m = re.fullmatch(rf"({REGISTER}):_\(([is][1-9]\d{{0,2}})\) = (G_[SZ]EXT)LOAD "
                         rf"({REGISTER}\(p\d+\)) :: (\(load \(([is][1-9]\d{{0,2}})\).*)", line)
        if not m:
            yield line
            continue
        reg, ty, op, addr, mmo, narrow = m.groups()
        check(int(narrow[1:]) < int(ty[1:]), "expected extending scalar load")
        yield f"{prefix}{i}:_({narrow}) = G_LOAD {addr} :: {mmo}"
        yield f"{reg}:_({ty}) = {op} {prefix}{i}({narrow})"


def trace(lines, fixture, ids, *, original=True):
    check(lines and re.fullmatch(r"bb\.[^:]+:", lines[0]), "expected one block")
    ret = None if fixture and OUTPUT.fullmatch(lines[-1]) else lines[-1]
    live, outputs, types, ids_by_reg = {}, {}, {}, {}
    code, effects, stores = [], [], []

    def define(reg, ty, key):
        check(reg not in types, "duplicate definition " + reg)
        types[reg] = ty
        # Intern across the pair, including flags, operand order and result slot.
        ids_by_reg[reg] = ids.setdefault((ty, key), len(ids))

    def value(reg, ty):
        check(reg in types and (not ty or types[reg] == ty), "unknown or mistyped " + reg)
        return ids_by_reg[reg]

    prologue, previous_copy = True, None
    for line in expand_accesses(lines[1:] if ret is None else lines[1:-1]):
        if line.startswith("liveins:") and not types:
            continue
        if out := OUTPUT.fullmatch(line):
            check(out[1] not in outputs, "duplicate output")
            value(out[2], out[3])
            outputs[out[1]] = out[2]
            continue
        check(not outputs or "$" not in line, "physical use after output copy")
        if src := re.fullmatch(rf"({REGISTER}):_\({TYPE}\) = COPY (\$\w+)", line):
            reg, ty, physical = src.groups()
            if physical in live:
                # Adjacent prologue reads of exactly the same register are
                # one input. Keep the second SSA definition for its users.
                first = live[physical]
                check(original and prologue and previous_copy == physical and types[first] == ty,
                      "duplicate live-in")
                code.append(([reg], [first], f"{reg}:_({ty}) = COPY {first}({ty})"))
            else:
                live[physical] = reg
            define(reg, ty, physical)
            previous_copy = physical
            continue
        prologue = False
        stmt, sep, mmo = line.partition(" :: ")
        lhs, eq, rhs = stmt.partition(" = ")
        if sep:
            load = re.fullmatch(rf"G_LOAD ({REGISTER})\((p\d+)\)", rhs)
            store = re.fullmatch(rf"G_STORE ({REGISTER})\({TYPE}\), ({REGISTER})\((p\d+)\)", stmt)
            check(load or store, "unmodeled memory instruction " + line)
            check(not re.search(r"\)\s*,\s*\(", mmo), "expected one memory operand")
            check(not re.search(r"\b(atomic|unordered|monotonic|acquire|release|seq_cst)\b", mmo),
                  "ordered memory access")
            if load:
                result = re.fullmatch(rf"({REGISTER}):_\({TYPE}\)", lhs)
                check(result, "invalid load result")
                reg, ty = result.groups()
                addr, ptr = load.groups()
                kind = "volatile load" if mmo.startswith("(volatile load ") else "load"
            else:
                reg, ty, addr, ptr = store.groups()
                value(reg, ty)
                stores.append(reg)
                kind = "store"
            check(re.fullmatch(r'\((?:(?:invariant|dereferenceable|"amdgpu-noclobber") )*'
                               + kind + r' \(' + re.escape(ty) + r'\)(?:[ ,].*)?\)', mmo),
                  "expected full-width " + kind)
            effects.append((kind, ty, value(addr, ptr), mmo))
            if load:
                key = f"load{len(effects)}"
                define(reg, ty, key)
                live[key] = reg
            continue
        if eq and rhs == "G_IMPLICIT_DEF":
            defs = bindings(lhs)
            check(len(defs) == 1, "expected one implicit result")
            reg, ty = defs[0]
            # Do not intern independent nondeterministic choices across traces.
            define(reg, ty, object())
            code.append(([reg], [], line))
            continue
        op = re.match(r"(?:[a-z]+ )*(G_\w+|COPY) ", rhs)
        checked = line
        if op and op[1] == "G_SHUFFLE_VECTOR":
            checked = re.sub(r"shufflemask\((?:[0-9]+|undef)(?:, *(?:[0-9]+|undef))*\)$", "", line)
        check(eq and op and op[1] in PURE and not re.search(r"\$|;|(?<!%)\b(implicit|undef)\b", checked),
              "unmodeled instruction " + line)
        if op[1] == "G_FREEZE":
            check(original and rhs.startswith("G_FREEZE ") and USE.fullmatch(rhs[len("G_FREEZE "):]),
                  "expected unflagged freeze of a register")
        defs = bindings(lhs)
        uses = [m[1] for m in USE.finditer(rhs)]
        key = USE.sub(lambda m: "#" + str(value(*m.groups())), rhs)
        # Equal inputs do not force independent choices to agree. Reuses of
        # one result still share its SSA identity.
        if op[1] in ("G_ANYEXT", "G_FREEZE"):
            key = object()
        for slot, (reg, ty) in enumerate(defs):
            define(reg, ty, (key, slot, tuple(t for _, t in defs)))
        code.append(([x for x, _ in defs], uses, line))

    check(outputs or stores, "missing observable output")
    if ret is not None:
        check((re.fullmatch(RETURN, ret) and set(re.findall(r"\$\w+", ret)) in (set(), set(outputs)))
              or (ret == "S_ENDPGM 0" and not outputs), "unmodeled return boundary")
    roots = stores + [outputs[p] for p in sorted(outputs)]
    needed, body = set(roots), []
    for defs, uses, line in reversed(code):
        if needed.intersection(defs):
            body.append(line)
            needed.update(uses)
        else:
            check(not re.search(r"\bG_(?:S|U)(?:DIV|REM)", line), "dead division may trap")
    body.reverse()
    body.append("ret " + ", ".join(roots))
    boundary = (ret, effects, [(p, types[x]) for p,x in sorted(outputs.items())])
    inputs = {p: (x, types[x]) for p,x in live.items() if x in needed}
    return boundary, inputs, "\n".join(body)+"\n", [ids_by_reg[r] for r in roots]


def byte_accesses(lines, live, body, little, store):
    """Compare disjoint accesses through shared input or output bytes."""
    pointers, constants, footprint = {}, {}, {}
    prefix = fresh_prefix(lines, "%byte")
    code = []
    serial = 0
    if store:
        body, roots = body.rsplit("ret ", 1)
        roots = roots.strip().split(", ")
        written = {}
    for line in expand_accesses(lines[1:-1]):
        if m := re.fullmatch(rf"({REGISTER}):_\(p0\) = COPY (\$\w+)", line):
            pointers[m[1]] = (m[2], 0)
        elif m := re.fullmatch(rf"({REGISTER}):_\([is]64\) = G_CONSTANT i64 ([0-9]{{1,3}})", line):
            constants[m[1]] = int(m[2])
        elif m := re.fullmatch(rf"({REGISTER}):_\(p0\) = (?:nuw inbounds )?G_PTR_ADD "
                               rf"({REGISTER})(?:\(p0\))?, ({REGISTER})(?:\([is]64\))?", line):
            if m[2] in pointers and m[3] in constants:
                base, delta = pointers[m[2]]
                pointers[m[1]] = base, delta + constants[m[3]]
        elif " :: " in line:
            ty = r"([is])([1-9][0-9]{0,2})"
            op = (rf"G_STORE ({REGISTER})\({ty}\), " if store else
                  rf"({REGISTER}):_\({ty}\) = G_LOAD ")
            kind = "store" if store else "load"
            direction = "into" if store else "from"
            access = re.fullmatch(op + rf"({REGISTER})\(p0\) :: \({kind} "
                                  rf"\(\2\3\)(?: {direction} unknown-address \+ ([0-9]+))?"
                                  r", align (1|2|4|8|16|32|64)\)", line)
            check(access and access[4] in pointers, "expected aligned ordinary scalar " + kind)
            reg, kind, bits, ptr, offset_hint, align = access.groups()
            check(int(bits) <= 160 and int(bits) % 8 == 0, "unsupported split access width")
            serial += 1
            base, start = pointers[ptr]
            check(offset_hint is None or offset_hint == str(start), "inconsistent memory offset")
            offsets = list(range(start, start + int(bits)//8))
            for offset in offsets:
                check(offset not in footprint, "overlapping accesses")
                # Each byte inherits the alignment implied by its access.
                delta = offset - start
                footprint[offset] = (base, min(int(align), delta & -delta) if delta else int(align))
            if store:
                check(reg == roots[serial-1], "store root mismatch")
            elif live.pop(f"load{serial}", None) is None:
                continue
            if not little:
                offsets.reverse()
            for i, offset in enumerate(offsets):
                name = prefix + str(offset)
                if store:
                    if bits != "8":
                        code.append(f"{name}:_(i8) = G_EXTRACT {reg}, {8*i}")
                    written[offset] = reg if bits == "8" else name
                    continue
                live[f"byte{offset}"] = name, "i8"
                if bits == "8":
                    code.append(f"{reg}:_({kind}8) = COPY {name}(i8)")
                    continue
                part = name + "ext"
                code.append(f"{part}:_(i{bits}) = G_ZEXT {name}")
                if i == 0:
                    acc = part
                else:
                    shifted = name + "sh"
                    code.append(f"{shifted}:_(i{bits}) = G_SHL {part}, i{bits} {8*i}")
                    out = reg if i+1 == len(offsets) else name + "or"
                    code.append(f"{out}:_({kind}{bits}) = G_OR {acc}, {shifted}")
                    acc = out
    check(footprint and set(footprint) == set(range(len(footprint)))
          and len({p for p, _ in footprint.values()}) == 1, "expected contiguous byte range")
    if store:
        outputs = [written[i] for i in range(len(written))] + roots[serial:]
        body += "\n".join([*code, "ret " + ", ".join(outputs)]) + "\n"
    else:
        body = "\n".join([*code, body])
    # Every access uses the same base. The alignment at offset zero also
    # constrains later bytes, even across a split at an odd multiple of 2.
    base, alignment = footprint[0]
    for offset, (_, local) in footprint.items():
        implied = min(alignment, offset & -offset) if offset else alignment
        footprint[offset] = base, max(implied, local)
    return sorted(footprint.items()), body


def integer_output(lines):
    """Require a single computed scalar integer output, before dead-code removal."""
    computed = set()
    for line in lines[1:]:
        if line.startswith("liveins:") or re.fullmatch(RETURN, line):
            continue
        if out := OUTPUT.fullmatch(line):
            if out[2] not in computed:
                return False
            continue
        lhs, _, rhs = line.partition(" = ")
        defs = bindings(lhs)
        if not all(re.fullmatch(r"[is][1-9]\d*", ty) for _, ty in defs):
            return False
        if re.fullmatch(r"COPY \$\w+", rhs):
            continue
        op, _, args = rhs.partition(" ")
        if op == "G_CONSTANT":
            if not re.fullmatch(r"i[1-9]\d* (?:-?\d+|0x[\da-fA-F]+)", args):
                return False
        elif op not in {"G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_EXTRACT", "G_AND", "G_MUL",
                        "G_UBFX", "G_SBFX"}:
            return False
        computed.update(reg for reg, _ in defs)
    return True


def project(left, right, fixture, *, little=None, original=True):
    """Only original blocks preserve prologue adjacency and pre-lowering type evidence."""
    ids = {}
    a, x, src, old = trace(left, fixture, ids, original=original)
    b, y, dst, new = trace(right, fixture, ids, original=original)
    memory = a[1]
    if a[1] != b[1]:
        check(all(op != "volatile load" for op, *_ in a[1] + b[1]),
              "different volatile events (order, address, width or metadata)")
        check(min(len(a[1]), len(b[1])) == 1 and len(a[1]) != len(b[1]),
              "different memory order, address, type or metadata")
        check(little is not None, "memory split needs an explicit byte order")
        check(len({op for op, *_ in a[1] + b[1]}) == 1, "mixed loads and stores")
        store = a[1][0][0] == "store"
        first, src = byte_accesses(left, x, src, little, store)
        second, dst = byte_accesses(right, y, dst, little, store)
        check(first == second, "different byte footprint or alignment")
        memory = dict(bytes=first, endian="little" if little else "big",
                      base=a[1], head=b[1],
                      assumption="valid byte range and defined pointer additions on both sides")
    check(a[0] == b[0], "different physical boundaries")
    if a[2] != b[2]:
        check(original and not memory and len(a[2]) == len(b[2]) == 1,
              "different physical boundaries")
        (reg, old_type), = a[2]
        (other, new_type), = b[2]
        check(reg == other and {old_type, new_type} in ({"s32", "i32"}, {"s64", "i64"})
              and integer_output(left) and integer_output(right), "different physical boundaries")
    inputs = sorted(x.keys() | y.keys())
    check(not shared_inputs(*({p for p in live if p.startswith("$")} for live in (x, y))), "overlapping live-in registers")
    types = []
    for p in inputs:
        ty = (x.get(p) or y[p])[1]
        check(p not in x or p not in y or y[p][1] == ty, "different live-in types")
        types.append(ty)
    decl = ", ".join(f"%in{i}:_({t})" for i,t in enumerate(types))

    def rename(live, text):
        names = {live[p][0]: f"%in{i}" for i,p in enumerate(inputs) if p in live}
        return re.sub(REGISTER, lambda m: names.get(m[0], "%v"+m[0][1:]), text)

    info = dict(inputs=inputs, outputs=[p for p,_ in a[2]], memory=memory)
    if a[2] != b[2]:
        info["integerOutput"] = dict(register=reg, source=old_type, target=new_type)
    if a[1] == b[1] and old == new:
        info["unchanged"] = True
    return ("inputs "+decl+"\n" if decl else ""), rename(x, src), rename(y, dst), info


def check_vector_indices(lines, triple):
    # Check original types before projection can discard the index or its definition.
    if not triple or not any("_VECTOR_ELT" in line for line in lines):
        return
    types = dict(re.findall(rf"({REGISTER}):_\({TYPE}\)", "\n".join(lines)))
    for line in lines:
        if re.search(r"\bG_(?:INSERT|EXTRACT)_VECTOR_ELT\s", line):
            index = line.rpartition(",")[2].strip()
            reg = USE.fullmatch(index)
            ty = types.get(reg[1], "") if reg else index.partition(" ")[0]
            check_vector_index(triple, ty)


def is_amdgpu(arch):
    return re.fullmatch(r"amdgcn|amdgpu(?:9\.0a|[0-9]+(?:\.[0-9]+)?)?", arch) is not None


def lower_instructions(lines, triple):
    """Expand target instructions only when the dump identifies the target."""
    check_vector_indices(lines, triple)
    prefix = fresh_prefix(lines, "%lower")
    code, expanded = [], []
    arch = triple.partition("-")[0]
    for line in lines:
        tmp = prefix + str(len(code))
        if arch in ("aarch64", "arm64") and re.fullmatch(
                rf"{REGISTER}:gpr\((?:[si](?:1|8|16|32|64)|p0)\) = (?:COPY|G_\w+) .+", line):
            line = line.replace(":gpr(", ":_(", 1)
            expanded.append("typed general-purpose register")
        if arch in ("aarch64", "arm64"):
            if m := re.fullmatch(rf"({REGISTER}):_\(p0\) = G_CONSTANT i64 0", line):
                line = f"{m[1]}:_(p0) = G_INTTOPTR i64 0"
                expanded.append("integral null pointer")
            # AArch64 vector comparisons return all ones for a true lane.
            if m := re.fullmatch(rf"({REGISTER}):_\((<(\d+) x [is](?:8|16|32|64)>)\) = (G_ICMP .+)", line):
                code.append(f"{tmp}:_(<{m[3]} x i1>) = {m[4]}")
                line = f"{m[1]}:_({m[2]}) = G_SEXT {tmp}"
                expanded.append("vector comparison mask")
            elif m := re.fullmatch(rf"(.+ = G_SELECT )({REGISTER})\((<(\d+) x [is](?:8|16|32|64)>)\)(, .+)", line):
                code.append(f"{tmp}:_(<{m[4]} x i1>) = G_TRUNC {m[2]}({m[3]})")
                line = f"{m[1]}{tmp}{m[5]}"
                expanded.append("vector condition low bit")
        if m := re.fullmatch(rf"({REGISTER}):_\(i(\d+)\) = G_INTRINSIC intrinsic\(@llvm\.(pext|pdep)\), "
                              rf"({REGISTER})\(i\2\), ({REGISTER})\(i\2\)", line):
            op = "G_" + m[3].upper()
            line = f"{m[1]}:_(i{m[2]}) = {op} {m[4]}(i{m[2]}), {m[5]}(i{m[2]})"
            expanded.append(op)
        elif target := re.search(r" = (G_AMDGPU_[SU]M(?:IN|AX)3|G_ORC_B) ", line):
            if target[1] == "G_ORC_B":
                check(arch in ("riscv32", "riscv64"), "expected RISC-V triple")
            else:
                check(is_amdgpu(arch), "expected AMDGPU triple")
            expanded.append(target[1])
        elif m := re.fullmatch(rf"({REGISTER}):_\((<\d+ x [is](8|16|32|64)>)\) = "
                             rf"G_V([AL])SHR ({REGISTER})(?:\(\2\))?, (\d+)", line):
            reg, ty, width, shift, value, amount = m.groups()
            check(arch == "aarch64" and 0 < int(amount) < int(width), "unsupported vector shift")
            code.append(f"{tmp}:_({ty}) = G_SPLAT_VECTOR i{width} {amount}")
            line = f"{reg}:_({ty}) = G_{shift}SHR {value}, {tmp}"
            expanded.append("G_V"+shift+"SHR")
        elif m := re.fullmatch(rf"({REGISTER}):_\(([fs]32)\) = G_AMDGPU_CVT_F32_UBYTE([0-3]) "
                               rf"({REGISTER})(?:\([is]32\))?", line):
            reg, ty, byte, value = m.groups()
            check(is_amdgpu(arch), "expected AMDGPU triple")
            code.append(f"{tmp}:_(i32) = G_UBFX {value}, i32 {8*int(byte)}, i32 8")
            line = f"{reg}:_({ty}) = G_UITOFP {tmp}"
            expanded.append("G_AMDGPU_CVT_F32_UBYTE"+byte)
        elif m := re.fullmatch(rf"({REGISTER}):_\({TYPE}\) = G_FCONSTANT (\w+) (.+)", line):
            reg, ty, keyword, text = m.groups()
            try:
                fmt = float_format.format_of(ty)
                check(keyword in ("half", "float", "double") and fmt.keyword == keyword,
                      "format mismatch")
                bits = float_format.constant(fmt, text)
            except ValueError as exc:
                raise Unsupported(f"G_FCONSTANT {exc}") from exc
            line = f"{reg}:_({ty}) = G_CONSTANT i{fmt.width} 0x{bits:0{fmt.width // 4}x}"
            expanded.append("G_FCONSTANT")
        code.append(line)
    return code, expanded
