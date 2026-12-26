"""Translate selected target instructions into scalar SSA proof obligations."""
import re

from ir import header, source_tokens
from mir import REGISTER, TYPE, literal
from slices import OUTPUT, USE, fresh_prefix, project
from target import modules
from worker import require


def lane_arguments(lines):
    """Project a complete sequence of terminal readfirstlane calls in return order."""
    require(re.fullmatch(r"SI_RETURN_TO_EPILOG implicit \$\w+(, implicit \$\w+)*", lines[-1]),
            "expected readfirstlane return")
    registers = re.findall(r"\$\w+", lines[-1])
    first = len(lines) - 1 - 2 * len(registers)
    require(first > 0, "missing readfirstlane calls")
    prefix = lines[:first]
    outputs = []
    for i, reg in enumerate(registers):
        pos = first + 2 * i
        lane = re.fullmatch(rf"({REGISTER}):_\(i32\) = G_INTRINSIC_CONVERGENT "
                            rf"intrinsic\(@llvm\.amdgcn\.readfirstlane\), ({REGISTER})\(i32\)", lines[pos])
        require(lane and lines[pos+1] == f"{reg} = COPY {lane[1]}(i32)",
                "expected one readfirstlane call per return register in order")
        outputs.append(f"{reg} = COPY {lane[2]}(i32)")

    # A freeze is an identity only under the explicit live-in guard.
    live, defined = {}, set()
    for i, line in enumerate(prefix):
        require(not (OUTPUT.fullmatch(line) or line.startswith("G_STORE ")
                     or "@llvm.amdgcn.readfirstlane" in line or (i and line.startswith("bb."))),
                "expected a single block with only readfirstlane outputs")
        if src := re.fullmatch(rf"({REGISTER}):_\(i32\) = COPY (\$\w+)", line):
            live[src[1]] = src[2]
        if freeze := re.fullmatch(rf"({REGISTER}):_\(i32\) = G_FREEZE ({REGISTER})", line):
            require(freeze[2] in live, "expected freeze of an i32 live-in")
            defined.add(live[freeze[2]])
            prefix[i] = f"{freeze[1]}:_(i32) = COPY {freeze[2]}(i32)"
    return [*prefix, *outputs, lines[-1]], defined


def aarch64_gpr(left, right):
    """Decode the shift in a selected logical instruction, including its kind."""
    src = [re.sub(r":gpr\((i32|i64)\)", r":_(\1)", s) for s in left]
    code = []
    prefix = fresh_prefix(right, "%shift")
    for line in right:
        if out := re.fullmatch(rf"(\$([wx])\d+) = COPY ({REGISTER})", line):
            width = 32 if out[2] == "w" else 64
            line += f"(i{width})"
        elif m := re.fullmatch(rf"({REGISTER}):gpr(32|64) = (\w+) (.+)", line):
            reg, width, opcode, args = m.groups()
            tag = "W" if width == "32" else "X"
            lhs = f"{reg}:_(i{width}) = "
            parts = args.split(", ")
            if opcode == "COPY":
                require(re.fullmatch(r"\$" + tag.lower() + r"\d+", args), "invalid GPR copy")
                line = lhs + "COPY " + args
            elif opcode == f"MOVi{width}imm":
                require(re.fullmatch(r"-?\d+", args), "invalid move immediate")
                line = lhs + f"G_CONSTANT i{width} {args}"
            elif opcode == f"RORV{tag}r":
                require(len(parts) == 2 and all(re.fullmatch(REGISTER, p) for p in parts),
                        "invalid register rotate")
                line = lhs + "G_ROTR " + args
            else:
                require(len(parts) == 3 and parts[2].isdecimal() and
                        all(re.fullmatch(REGISTER, p) for p in parts[:2]), "invalid shifted operands")
                x, y, imm = parts
                if opcode == f"EXTR{tag}rri":
                    require(x == y and int(imm) < int(width), "expected rotate alias")
                    line = lhs + f"G_ROTR {x}, i{width} {imm}"
                else:
                    op = {"EOR": "XOR", "AND": "AND", "ORR": "OR"}.get(opcode[:3])
                    kind, count = divmod(int(imm), 64)
                    require(op and opcode[3:] == tag+"rs" and kind < 4 and count < int(width),
                            "unsupported logical instruction or shift")
                    shift = ("SHL", "LSHR", "ASHR", "ROTR")[kind]
                    tmp = prefix + str(len(code))
                    code.append(f"{tmp}:_(i{width}) = G_{shift} {y}, i{width} {count}")
                    line = lhs + f"G_{op} {x}, {tmp}"
        else:
            require(line.startswith(("bb.", "liveins:", "RET_ReallyLR")), "unrecognized GPR instruction")
        code.append(line)
    inputs, before, after, info = project(src, code, True, original=False)
    info.update(scope="AArch64 selected GPR values")
    return inputs + before + "=>\n" + after, info


def lane_zero(lines, xlen):
    """Track lane zero and, for a two-word slide, lane one. Never infer a tail."""
    scalar = [lines[0]]
    types, constants, lanes, masks = {}, {}, {}, {}
    output = None
    for line in lines[1:-1]:
        if line.startswith("liveins:") and not types:
            continue
        if m := re.fullmatch(rf"(\$v\w+) = COPY ({REGISTER})\({TYPE}\)", line):
            p, r, ty = m.groups()
            require(not output and types.get(r) == ty and r in lanes and lanes[r][0],
                    "unresolved lane zero")
            output = p, ty
            scalar.append(f"{p} = COPY {lanes[r][0]}(i{shape(ty)[1]})")
            continue
        m = re.fullmatch(rf"({REGISTER}):_\({TYPE}\) = (\w+)(?: (.+))?", line)
        require(m and not output and m[1] not in types, "invalid vector SSA")
        reg, ty, op, args = m.groups()
        args = args.split(", ") if args else []
        refs = []
        for arg in args:
            if use := USE.fullmatch(arg):
                require(use[1] in types and use[2] in (None, types[use[1]]), "invalid vector operand")
                refs.append(use[1])
            else:
                refs.append(arg)
        ts = [types.get(r) for r in refs]
        types[reg] = ty
        if not ty.startswith("<"):
            require(op in ("G_CONSTANT", "G_MERGE_VALUES", "G_TRUNC", "G_ZEXT", "COPY", "G_AND", "G_ADD")
                    and not any(t and t.startswith("<") for t in ts), "unsupported scalar operand")
            if op == "G_CONSTANT":
                require(len(args) == 1 and args[0].startswith(ty + " "), "invalid constant")
                constants[reg] = int(literal(args[0])[2], 16)
            scalar.append(line)
            continue
        n, w = shape(ty)
        mask = f"<vscale x {n} x i1>"
        elt = f"i{w}"
        if op == "G_IMPLICIT_DEF" and not args or op == "COPY" and len(args) == 1 and re.fullmatch(r"\$v\w+", args[0]):
            lanes[reg] = None, None
        elif op in ("G_EXTRACT_SUBVECTOR", "G_INSERT_SUBVECTOR"):
            i = int(op == "G_INSERT_SUBVECTOR")
            require(len(refs) == i+2 and refs[-1] == "0" and (not i or ts[0] == ty)
                    and refs[i] in lanes, "unsupported subvector")
            size, width = shape(ts[i])
            require(w == width and (size <= n if i else size >= n), "subvector shape mismatch")
            lanes[reg] = lanes[refs[i]]
        elif op in ("G_INSERT_VECTOR_ELT", "G_VMV_S_X_VL"):
            insert = op == "G_INSERT_VECTOR_ELT"
            require(ts == [ty, elt, xlen] and constants.get(refs[2]) == (0 if insert else (1 << int(xlen[1:])) - 1)
                    and (insert or w <= int(xlen[1:])), "expected lane zero or VLMAX move")
            lanes[reg] = refs[1], None
        elif op == "G_VMSET_VL" and w == 1 and ts == [xlen] and constants.get(refs[0]) == 2:
            masks[reg] = refs[0]
        elif op == "G_VSLIDE1DOWN_VL":
            require(w == 32 and n >= 2 and ts == [ty, ty, elt, mask, xlen]
                    and masks.get(refs[3]) == refs[4] and refs[1] in lanes,
                    "expected two active words")
            lanes[reg] = lanes[refs[1]][1], refs[2]
        elif op == "G_BITCAST" and len(refs) == 1 and refs[0] in lanes:
            if w == 32 and n % 2 == 0 and ts[0] == f"<vscale x {n//2} x i64>":
                lanes[reg] = None, None
            else:
                lo, hi = lanes[refs[0]]
                require(w == 64 and ts[0] == f"<vscale x {2*n} x i32>" and lo and hi,
                        "unknown words of lane zero")
                scalar.append(f"{reg}:_(i64) = G_MERGE_VALUES {lo}, {hi}")
                lanes[reg] = reg, None
        elif op == "G_SPLAT_VECTOR" and ts == [elt]:
            lanes[reg] = refs[0], None
        elif op == "G_SELECT" and ts == [mask, ty, ty]:
            # A subsequent scalar move must overwrite this lane.
            lanes[reg] = None, None
        elif op in ("G_ICMP", "G_AND"):
            compare = op == "G_ICMP"
            require((compare and w == 1 and len(ts) == 3 and refs[0] == "intpred(ne)"
                     and ts[1] == ts[2] and ts[1] and shape(ts[1])[0] == n)
                    or (not compare and ts == [ty, ty]), "invalid lane operation")
            x, y = (lanes.get(r, (None,))[0] for r in refs[-2:])
            require(x and y, "unknown lane operand")
            pred = "intpred(ne), " if compare else ""
            scalar.append(f"{reg}:_({elt}) = {op} {pred}{x}, {y}")
            lanes[reg] = reg, None
        else:
            raise ValueError("unmodeled scalable operation " + op)
    require(output and lines[-1] == "PseudoRET implicit " + output[0], "invalid vector return")
    return scalar + [lines[-1]], output


def shape(ty):
    match = re.fullmatch(r"<vscale x ([1-9]\d*) x i(1|8|16|32|64)>", ty)
    require(match, "expected scalable integer vector")
    return tuple(map(int, match.groups()))


def riscv_insert(left, right, arch):
    xlen = "i" + arch.removeprefix("riscv")
    src, a = lane_zero(left, xlen)
    dst, b = lane_zero(right, xlen)
    require(a == b, "different vector outputs")
    inputs, before, after, info = project(src, dst, True, original=False)
    info.update(scope="returned lane 0 only, excluding tail lanes", vector=a[1])
    return inputs + before + "=>\n" + after, info


def riscv_select(definition, lines):
    """Lower one IR select independently of the compiler's choice of operands."""
    source = " ".join(word for word, _, _ in source_tokens(definition))
    match = re.fullmatch(
        r'define (< vscale x (\d+) x (i8|i16|i32|i64|half|float|double) >) @(?:[-\w.$]+|"[^"]+") '
        rf"\( (< vscale x \2 x i1 >) ({REGISTER}) , \1 ({REGISTER}) , \1 ({REGISTER}) \) "
        rf"\{{ (?:[\w.]+ : )?({REGISTER}) = select \4 \5 , \1 ({REGISTER}) , \1 ({REGISTER}) "
        r"ret \1 \8 \}", source)
    require(match and lines, "expected a single scalable vector select")
    ty, n, element, mask, cond, lhs, rhs, result, yes, no = match.groups()
    require(len({cond, lhs, rhs, result}) == 4 and {yes, no} <= {lhs, rhs}, "invalid select SSA")
    ty, mask = (t.replace("< ", "<").replace(" >", ">") for t in (ty, mask))
    bits = {"half": "i16", "float": "i32", "double": "i64"}.get(element, element)
    ty = ty.replace(element, bits)
    size = int(n) * int(bits[1:])
    require(size in (8, 16, 32, 64, 128, 256, 512), "invalid register group")
    group = max(1, size // 64)
    suffix = f"m{group}" if group > 1 else ""
    a, b = "$v8" + suffix, f"$v{8+group}" + suffix
    reference = ["bb.0:", f"{cond}:_({mask}) = COPY $v0", f"{lhs}:_({ty}) = COPY {a}",
                 f"{rhs}:_({ty}) = COPY {b}", f"{result}:_({ty}) = G_SELECT {cond}, {yes}, {no}",
                 f"{a} = COPY {result}({ty})", f"PseudoRET implicit {a}"]
    # Floating selects copy payload bits without floating-point arithmetic.
    target = [re.sub(r" x f(16|32|64)>", r" x i\1>", line) for line in lines]
    require(all(" = G_SELECT " in s or " = COPY " in s or
                s.startswith(("bb.", "liveins:", "PseudoRET ")) for s in target),
            "unexpected instruction in select lowering")
    inputs, before, after, info = project(reference, target, True, original=False)
    info.update(scope="IR select vs returned bits, assuming RISC-V vector argument registers",
                arguments=["$v0", a, b])
    info.pop("unchanged", None)
    return inputs + before + "=>\n" + after, info


def store_order(lines):
    """Trace i32 store lanes to physical inputs, preserving order and multiplicity."""
    require(lines and lines[0].startswith("bb.") and lines[-1] == "RET_ReallyLR",
            "expected a single store block")
    values = {}
    pointer = None
    for line in lines[1:-2]:
        if line.startswith("liveins:") and not values and not pointer:
            continue
        if p := re.fullmatch(rf"({REGISTER}):_\(p0\) = COPY \$x0", line):
            require(not pointer and p[1] not in values, "duplicate pointer")
            pointer = p[1]
            continue
        m = re.fullmatch(rf"({REGISTER}):_\(<(\d+) x i32>\) = (\w+) (.+)", line)
        require(m and m[1] not in values and m[1] != pointer, "invalid vector assignment")
        reg, size, op, args = m.groups()
        n = int(size)
        if op == "COPY":
            require(re.fullmatch(r"\$[dq][0-7]", args) and n == (2 if args[1] == "d" else 4),
                    "invalid vector source")
            lanes = [f"%v{args[2]}_{i}" for i in range(n)]
        else:
            pair = re.fullmatch(rf"({REGISTER})\(<(\d+) x i32>\), ({REGISTER})(?:\(<\2 x i32>\))?(.*)", args)
            require(pair and pair[1] in values and pair[3] in values and
                    len(values[pair[1]]) == len(values[pair[3]]) == int(pair[2]), "invalid vector pair")
            lanes = values[pair[1]] + values[pair[3]]
            if op == "G_SHUFFLE_VECTOR":
                mask = re.fullmatch(r", shufflemask\(([0-9, ]+)\)", pair[4])
                require(mask, "invalid shuffle mask")
                indexes = [int(i) for i in mask[1].split(", ")]
                require(all(0 <= i < len(lanes) for i in indexes), "out of bounds shuffle")
                lanes = [lanes[i] for i in indexes]
            else:
                require(op == "G_CONCAT_VECTORS" and not pair[4], "unknown vector instruction")
        require(len(lanes) == n, "vector width mismatch")
        values[reg] = lanes
    store, _, memory = lines[-2].partition(" :: ")
    require(pointer and store.endswith(f", {pointer}(p0)") and memory.startswith("(store ("),
            "expected ordinary store through x0")
    vector = store.removesuffix(f", {pointer}(p0)")
    if vector.startswith("G_STORE "):
        operands = [vector.removeprefix("G_STORE ")]
    else:
        neon = re.fullmatch(r"G_INTRINSIC_W_SIDE_EFFECTS intrinsic\(@llvm.aarch64.neon.st([234])\), (.*)", vector)
        require(neon, "expected NEON structure store")
        operands = neon[2].split(", ")
        require(len(operands) == int(neon[1]), "incorrect structure size")
    parts = []
    for arg in operands:
        use = re.fullmatch(rf"({REGISTER})\(<(\d+) x i32>\)", arg)
        require(use and use[1] in values and len(values[use[1]]) == int(use[2]), "invalid store value")
        parts.append(values[use[1]])
    return [v for group in zip(*parts, strict=True) for v in group], memory


def interleave(left, right):
    a, src = store_order(left)
    b, dst = store_order(right)
    require(src == dst and len(a) == len(b), "store size or metadata changed")
    names = sorted(set(a+b))
    inputs = ", ".join(x + ":_(i32)" for x in names)
    rewrite = f"inputs {inputs}\nret {', '.join(a)}\n=>\nret {', '.join(b)}\n"
    return rewrite, dict(scope="stored i32 lane order only, excluding memory legality",
                         source=a, target=b, memory=src)


def amdgpu_sext_inreg(left, right):
    """Compare the SGPR pair value only. SCC is outside this observation."""
    require(len(left) == len(right) == 5 and left[:2] == right[:2] and left[0] == "bb.0:",
            "expected one SGPR extract block")
    pair = re.fullmatch(r"liveins: (\$sgpr([0-9]{1,2})_sgpr([0-9]{1,2}))", left[1])
    require(pair and int(pair[2]) % 2 == 0 and int(pair[3]) == int(pair[2])+1,
            "expected adjacent aligned SGPR pair")
    phys = pair[1]

    def decode(lines, bank, operation):
        src = re.fullmatch(rf"({REGISTER}):{bank} = COPY " + re.escape(phys), lines[2])
        op = re.fullmatch(rf"({REGISTER}):{bank} = {operation}", lines[3])
        require(src and op and op[2] == src[1] and op[1] != src[1]
                and lines[4] == f"{phys} = COPY {op[1]}", "expected direct full-width SGPR dataflow")
        return int(op[3])

    width = decode(left, r"sgpr\(s64\)", rf"G_SEXT_INREG ({REGISTER}), ([1-9][0-9]?)")
    imm = decode(right, "sreg_64", rf"S_BFE_I64 ({REGISTER}), ([0-9]{{1,9}}), implicit-def \$scc")
    # S_BFE_I64 encodes offset in 5:0 and width in 22:16. Only model
    # offset zero, with no ignored bits or special width encodings.
    bits = imm >> 16
    require(0 < width < 64 and 0 < bits < 64 and imm == bits << 16,
            "unsupported S_BFE_I64 control or input width")
    shift = 64 - bits
    rewrite = (f"inputs %x:_(i64)\n%a:_(i64) = G_SEXT_INREG %x, {width}\nret %a\n=>\n"
               f"%b:_(i64) = G_SHL %x, i64 {shift}\n%c:_(i64) = G_ASHR %b, i64 {shift}\nret %c\n")
    return rewrite, dict(scope="SGPR pair value only, excluding SCC", inputs=[phys],
                         outputs=[phys], sourceWidth=width, selectedWidth=bits)


def scale_attributes(words, groups):
    """Read only attributes of a verified void stub. Never search inside strings."""
    tokens = iter(words)
    bound = None
    string_key = False
    for word in tokens:
        if word == "=":
            require(string_key and next(tokens, "").startswith('"'), "expected string attribute")
            string_key = False
            continue
        string_key = word.startswith('"')
        if string_key or word in ("nounwind", "noinline", "willreturn", "mustprogress", "norecurse", "nofree",
                    "nosync", "readnone", "uwtable", "optnone", "alwaysinline"):
            continue
        if word.startswith("#"):
            require(word in groups, "unknown vscale attribute group")
            value = groups[word]
            if value is None:
                continue
        else:
            require(word == "vscale_range" and next(tokens, "") == "(" and next(tokens, "") == "1",
                    "unsupported embedded vscale attribute")
            end = next(tokens, "")
            value = 1
            if end == ",":
                raw = next(tokens, "")
                require(re.fullmatch("[1-9][0-9]{0,3}", raw), "unsupported vscale maximum")
                value, end = int(raw), next(tokens, "")
            require(end == ")", "incomplete vscale attribute")
        require(bound is None, "ambiguous vscale range")
        bound = value
    return bound


def vscale_bound(embedded, name):
    require(len(embedded) <= 1, "ambiguous embedded module")
    if not embedded:
        return None
    tokens = source_tokens(embedded[0])
    defs, groups = {}, {}
    def take():
        return next(tokens, ("",))[0]

    for word, _, pos in tokens:
        if word in ("target", "source_filename"):
            if word == "target":
                require(take() in ("triple", "datalayout"), "unsupported target field")
            require(take() == "=" and take().startswith('"'), "invalid embedded header")
        elif word == "attributes":
            key = take()
            require(key.startswith("#") and key not in groups and take() == "=" and take() == "{",
                    "invalid vscale attribute group")
            attrs = []
            for token, _, _ in tokens:
                if token == "}":
                    break
                attrs.append(token)
            else:
                raise ValueError("incomplete vscale attribute group")
            groups[key] = scale_attributes(attrs, {})
        else:
            require(word == "define", "unsupported embedded vscale definition")
            owner, _, signature = header(tokens, pos)
            require(owner not in defs, "duplicate vscale definition")
            body, depth = [], 1
            for token, _, _ in tokens:
                require(token != "define", "incomplete vscale definition")
                depth += (token == "{") - (token == "}")
                if not depth:
                    break
                body.append(token)
            require(not depth, "incomplete vscale definition")
            defs[owner] = signature, body
    require(name in defs, "missing vscale definition")
    signature, body = defs[name]
    if signature[0] in ("internal", "private"):
        signature = signature[1:]
    if len(body) == 4 and body[1] == ":":
        body = body[2:]
    require(signature[0] == "void" and signature[1].startswith("@") and signature[2:4] == ["(", ")"]
            and body == ["ret", "void"], "expected embedded void stub")
    return scale_attributes(signature[4:-1], groups)


def vscale_values(left, right, name, text):
    """Expand same-width G_VSCALEs using one shared symbolic scale per pair."""
    pattern = re.compile(rf"({REGISTER}):_\((i(?:8|16|32|64))\) = G_VSCALE \2 (-?[0-9]{{1,20}})")
    matches = [pattern.fullmatch(s) for s in left + right if "G_VSCALE" in s]
    require(matches and all(matches) and len({m[2] for m in matches}) == 1,
            "expected unflagged same-width G_VSCALE")
    ty = matches[0][2]
    bound = vscale_bound(modules(text, indicators=True), name)
    if bound is not None:
        require(bound < 1 << int(ty[1:]) and bound & (bound - 1) == 0,
                "unsupported vscale range")
    key = "$vscale_input"
    require(all(key not in s for s in left + right), "reserved vscale input")
    tmp = fresh_prefix(left + right, "%scale")

    def expand(lines):
        start = 2 if len(lines) > 1 and lines[1].startswith("liveins:") else 1
        body = [*lines[:start], f"{tmp}:_({ty}) = COPY {key}"]
        scale = tmp
        for line in lines[start:]:
            if m := pattern.fullmatch(line):
                literal(f"{ty} {m[3]}")
                if bound and scale == tmp:
                    body += [f"{tmp}mask:_({ty}) = G_AND {tmp}, {ty} {bound-1}",
                             f"{tmp}val:_({ty}) = G_ADD {tmp}mask, {ty} 1"]
                    scale = tmp + "val"
                line = f"{m[1]}:_({ty}) = G_MUL {scale}, {ty} {m[3]}"
            body.append(line)
        return body

    decl, a, b, info = project(expand(left), expand(right), True, original=False)
    require(not info["memory"] and key in info["inputs"], "expected observable pure vscale arithmetic")
    index = info["inputs"].index(key)
    info.update(scope="scalar result with shared symbolic vscale", vscaleInput=index,
                vscaleRange=[1, bound] if bound else "all bit patterns, including zero")
    return decl + f"pre %in{index} defined\n" + a + "=>\n" + b, info
