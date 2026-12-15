"""Project matched machine traces to typed, pure SSA obligations."""
import re

from mir import CONVERSIONS, COPIES, OPS, POINTER_OPS, REGISTER, TYPE, Unsupported, bindings

PURE = OPS | COPIES | POINTER_OPS | CONVERSIONS | set("""
G_CONSTANT G_ICMP G_FCMP G_BUILD_VECTOR G_BUILD_VECTOR_TRUNC G_CONCAT_VECTORS
G_EXTRACT_VECTOR_ELT G_INSERT_VECTOR_ELT G_SPLAT_VECTOR G_SHUFFLE_VECTOR
G_EXTRACT_SUBVECTOR G_INSERT_SUBVECTOR G_UMULL G_SMULL G_EXTRACT G_INSERT
G_SEXT_INREG G_IS_FPCLASS G_ANYEXT
""".split())
OUTPUT = re.compile(rf"(\$\w+) = COPY ({REGISTER})\({TYPE}\)")
USE = re.compile(rf"({REGISTER})(?:\({TYPE}\))?")
RETURN = r"(RET_ReallyLR|PseudoRET|RetRA|SI_RETURN|SI_RETURN_TO_EPILOG)( implicit \$\w+(, implicit \$\w+)*)?"


def check(ok, reason):
    if not ok:
        raise Unsupported(reason)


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
        if op != other or not sep or not new or not re.search(r"\bG_(LOAD|STORE) ", op):
            return None
        changes.append(dict(line=i+1, base=old, head=new))
    if changes:
        return dict(status="MEMORY_OPERAND_CHANGE", changes=changes)


def trace(lines, fixture, ids):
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

    for line in lines[1:] if ret is None else lines[1:-1]:
        if line.startswith("liveins:") and not types:
            continue
        if out := OUTPUT.fullmatch(line):
            check(out[1] not in outputs, "duplicate output")
            value(out[2], out[3])
            outputs[out[1]] = out[2]
            continue
        check(not outputs or "$" not in line, "physical use after output copy")
        if src := re.fullmatch(rf"({REGISTER}):_\({TYPE}\) = COPY (\$\w+)", line):
            check(src[3] not in live, "duplicate live-in")
            define(src[1], src[2], src[3])
            live[src[3]] = src[1]
            continue
        stmt, sep, mmo = line.partition(" :: ")
        lhs, eq, rhs = stmt.partition(" = ")
        if sep:
            load = re.fullmatch(rf"G_LOAD ({REGISTER})\((p\d+)\)", rhs)
            store = re.fullmatch(rf"G_STORE ({REGISTER})\({TYPE}\), ({REGISTER})\((p\d+)\)", stmt)
            check(load or store, "unmodeled memory instruction " + line)
            check(not re.search(r"\b(volatile|atomic|unordered|monotonic|acquire|release|seq_cst)\b", mmo),
                  "ordered memory access")
            if load:
                result = re.fullmatch(rf"({REGISTER}):_\({TYPE}\)", lhs)
                check(result, "invalid load result")
                reg, ty = result.groups()
                addr, ptr = load.groups()
                kind = "load"
            else:
                reg, ty, addr, ptr = store.groups()
                value(reg, ty)
                stores.append(reg)
                kind = "store"
            check(re.fullmatch(r'\((?:(?:invariant|dereferenceable|"amdgpu-noclobber") )*'
                               + kind + r' \(' + re.escape(ty) + r'\)(?:[ ,].*)?\)', mmo),
                  "expected ordinary full-width " + kind)
            effects.append((kind, ty, value(addr, ptr), mmo))
            if load:
                key = f"load{len(effects)}"
                define(reg, ty, key)
                live[key] = reg
            continue
        op = re.match(r"(?:[a-z]+ )*(G_\w+|COPY) ", rhs)
        check(eq and op and op[1] in PURE and not re.search(r"\$|;|\b(implicit|undef)\b", line),
              "unmodeled instruction " + line)
        defs = bindings(lhs)
        uses = [m[1] for m in USE.finditer(rhs)]
        key = USE.sub(lambda m: "#" + str(value(*m.groups())), rhs)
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
    return boundary, {p: (x, types[x]) for p,x in live.items() if x in needed}, "\n".join(body)+"\n"


def project(left, right, fixture):
    ids = {}
    a, x, src = trace(left, fixture, ids)
    b, y, dst = trace(right, fixture, ids)
    check(a[1] == b[1], "different memory order, address, type or metadata")
    check(a == b, "different physical boundaries")
    inputs = sorted(x.keys() | y.keys())
    types = []
    for p in inputs:
        ty = (x.get(p) or y[p])[1]
        check(p not in x or p not in y or y[p][1] == ty, "different live-in types")
        types.append(ty)
    decl = ", ".join(f"%in{i}:_({t})" for i,t in enumerate(types))

    def rename(live, text):
        names = {live[p][0]: f"%in{i}" for i,p in enumerate(inputs) if p in live}
        return re.sub(REGISTER, lambda m: names.get(m[0], "%v"+m[0][1:]), text)

    info = dict(inputs=inputs, outputs=[p for p,_ in a[2]], memory=a[1])
    return ("inputs "+decl+"\n" if decl else ""), rename(x, src), rename(y, dst), info


def lower_instructions(lines, triple):
    """Expand target instructions only when the dump identifies the target."""
    prefix = "%lower"
    while any(prefix in line for line in lines):
        prefix += "_"
    code, expanded = [], []
    arch = triple.partition("-")[0]
    for line in lines:
        tmp = prefix + str(len(code))
        if m := re.fullmatch(rf"({REGISTER}):_\((<\d+ x [is](8|16|32|64)>)\) = "
                             rf"G_V([AL])SHR ({REGISTER})(?:\(\2\))?, (\d+)", line):
            reg, ty, width, shift, value, amount = m.groups()
            check(arch == "aarch64" and 0 < int(amount) < int(width), "unsupported vector shift")
            code.append(f"{tmp}:_({ty}) = G_SPLAT_VECTOR i{width} {amount}")
            line = f"{reg}:_({ty}) = G_{shift}SHR {value}, {tmp}"
            expanded.append("G_V"+shift+"SHR")
        elif m := re.fullmatch(rf"({REGISTER}):_\(([fs]32)\) = G_AMDGPU_CVT_F32_UBYTE([0-3]) "
                               rf"({REGISTER})(?:\([is]32\))?", line):
            reg, ty, byte, value = m.groups()
            check(re.fullmatch(r"amdgcn|amdgpu(?:[0-9]+(?:\.[0-9]+)?)?", arch), "expected AMDGPU triple")
            code.append(f"{tmp}:_(i32) = G_UBFX {value}, i32 {8*int(byte)}, i32 8")
            line = f"{reg}:_({ty}) = G_UITOFP {tmp}"
            expanded.append("G_AMDGPU_CVT_F32_UBYTE"+byte)
        elif m := re.fullmatch(rf"({REGISTER}):_\(([fs]32)\) = G_FCONSTANT float f0x([a-fA-F0-9]{{8}})", line):
            line = f"{m[1]}:_({m[2]}) = G_CONSTANT i32 0x{m[3]}"
            expanded.append("G_FCONSTANT")
        code.append(line)
    return code, expanded
