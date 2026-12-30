"""Project matched machine traces to typed, pure SSA obligations."""
import json
import re

from dependencies import ensure_region_core

ensure_region_core()

from region_core.storage import shared_inputs  # noqa: E402
from worker import native_run  # noqa: E402
from ir_layout import check, check_p0_layout as check_p0_layout  # noqa: E402
from mir import (ASSERTIONS, CONVERSIONS, DIVFIX, COPIES, MINMAX3, OPS, POINTER_OPS, REGISTER,
                 TYPE, Unsupported, bindings)  # noqa: E402

PURE = ASSERTIONS | OPS | DIVFIX | set(MINMAX3) | COPIES | POINTER_OPS | CONVERSIONS | set("""
G_CONSTANT G_ICMP G_FCMP G_FMAXIMUM G_BUILD_VECTOR G_BUILD_VECTOR_TRUNC G_CONCAT_VECTORS
G_EXTRACT_VECTOR_ELT G_INSERT_VECTOR_ELT G_SPLAT_VECTOR G_SHUFFLE_VECTOR
G_EXTRACT_SUBVECTOR G_INSERT_SUBVECTOR G_UMULL G_SMULL G_EXTRACT G_INSERT
G_SEXT_INREG G_IS_FPCLASS G_ANYEXT G_FREEZE
""".split())
OUTPUT = re.compile(rf"(\$\w+) = COPY ({REGISTER})\({TYPE}\)")
USE = re.compile(rf"({REGISTER})(?:\({TYPE}\))?")
RETURN = r"(RET_ReallyLR|PseudoRET|RetRA|SI_RETURN|SI_RETURN_TO_EPILOG)( implicit \$\w+(, implicit \$\w+)*)?"


def memory_change(left, right):
    """Report changes to MMOs without claiming any fact about their validity."""
    if len(left) == len(right) and any(" :: " in line for line in left):
        return native_run("mir-text", "memory-changes", "", text=json.dumps(dict(base=left, head=right))) or None


def fresh_prefix(lines, prefix):
    while any(prefix in line for line in lines):
        prefix += "_"
    return prefix


def expand_accesses(lines):
    """Expand narrow accesses once, before collecting the trace and its byte footprint."""
    if not any(" :: " in line for line in lines):
        return lines
    try:
        expanded = native_run("mir-text", "accesses", "", text="\n".join(lines[1:]))
    except ValueError as exc:
        raise Unsupported(str(exc)) from exc
    return [lines[0], *expanded["lines"]]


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
    for line in (lines[1:] if ret is None else lines[1:-1]):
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
    request = dict(lines=lines[1:], live=live, body=body, little=little, store=store)
    try:
        result = native_run("mir-text", "bytes", "", text=json.dumps(request))
    except ValueError as exc:
        raise Unsupported(str(exc)) from exc
    return result["bytes"], result["live"], result["body"]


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
    left, right = expand_accesses(left), expand_accesses(right)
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
        first, x, src = byte_accesses(left, x, src, little, store)
        second, y, dst = byte_accesses(right, y, dst, little, store)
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


def lower_instructions(lines, triple):
    """Expand target instructions only when the dump identifies the target."""
    try:
        result = native_run("mir-text", "lower", triple, text="\n".join(lines))
    except ValueError as exc:
        raise Unsupported(str(exc)) from exc
    return result["lines"], result["expanded"]
