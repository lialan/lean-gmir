"""Translate selected target instructions into scalar SSA proof obligations."""
import re

from ir import header, source_tokens
from mir import REGISTER, TYPE, literal
from slices import OUTPUT, USE, fresh_prefix, project
from target import modules
from worker import require


def add_lanes(left, right):
    """Compare both ordered operands of one observed f32 addition, not FP arithmetic."""
    prefix = fresh_prefix(left + right, "%project")

    def operands(body):
        require(len(body) >= 5 and body[-1] == "RET_ReallyLR implicit $s0",
                "expected a scalar f32 return")
        out = re.fullmatch(rf"\$s0 = COPY ({REGISTER})\(f32\)", body[-2])
        require(out, "expected scalar f32 result")
        # Only the terminal extract may observe the vector add. Retain the
        # complete shuffle and unmerge, including the chosen SSA result slot.
        vector = " = G_EXTRACT_VECTOR_ELT " in body[-3]
        ty = "<2 x f32>" if vector else "f32"
        stop = -4 if vector else -3
        add = re.fullmatch(rf"({REGISTER}):_\({ty}\) = G_FADD ({REGISTER})(?:\({ty}\))?, "
                           rf"({REGISTER})(?:\({ty}\))?", body[stop])
        require(add, "expected terminal unflagged G_FADD")
        code = body[:stop]
        require(not any(" :: " in line or line.startswith("$") for line in code),
                "unexpected side effect before lane add")
        defs = dict(re.findall(rf"({REGISTER}):_\({TYPE}\)", "\n".join(code)))
        require(add[1] not in defs and out[1] not in defs and defs.get(add[2]) == defs.get(add[3]) == ty,
                "invalid addition operands or result")
        if vector:
            take = re.fullmatch(rf"({REGISTER}):_\(f32\) = G_EXTRACT_VECTOR_ELT ({REGISTER})"
                                rf"\(<2 x f32>\), ({REGISTER})\(i64\)", body[-3])
            require(take and take[1] == out[1] and take[2] == add[1] and take[1] != take[2]
                    and defs.get(take[3]) == "i64", "unexpected vector add consumer")
        else:
            require(add[1] == out[1], "unexpected scalar add consumer")
        roots = []
        for i, reg in enumerate(add.groups()[1:]):
            if vector:
                name = f"{prefix}{i}"
                code.append(f"{name}:_(f32) = G_EXTRACT_VECTOR_ELT {reg}({ty}), {take[3]}(i64)")
                reg = name
            roots.append(f"$operand{i} = COPY {reg}(f32)")
        return code + roots + ["RET_ReallyLR implicit $operand0, implicit $operand1"]
    inputs, a, b, info = project(operands(left), operands(right), True, little=True)
    info["scope"] = "ordered f32 operands of the returned addition, excluding FP arithmetic"
    return inputs + a + "=>\n" + b, info


def widened_extract(row):
    """Project a terminal widened build/extract to all source-defined lanes.

    The same input index selects a lane on both sides. An out-of-bounds
    source extract is poison, so the extra destination lanes impose no goal.
    Never turn an observed implicit definition into a fixed bit pattern.
    """
    from mir import parse_text
    text = row["obligation"]
    if "G_EXTRACT_VECTOR_ELT" not in text or "G_BUILD_VECTOR" not in text:
        return
    try:
        obj = parse_text(text)
    except ValueError:
        return
    src, dst = obj["source"], obj["target"]
    if len(src) != 2 or len(dst) != 3 or dst[0][1] != "G_IMPLICIT_DEF":
        return
    inputs = dict(obj["inputs"])

    def read(body):
        (vec, op, shape, lanes), (root, take, result, args) = body[-2:]
        if (op != "G_BUILD_VECTOR" or take != "G_EXTRACT_VECTOR_ELT" or len(shape) != 1
                or len(args) != 2 or args[0] != vec or not isinstance(args[1], str)
                or inputs.get(args[1]) not in (32, 64) or len(result) != 1
                or shape[0] != (len(lanes), result[0]) or not isinstance(result[0], int)):
            return None
        return root, args[1], result[0], lanes
    a, b = read(src), read(dst)
    if not a or not b or a[1:3] != b[1:3] or obj["outputs"] != [[a[0], b[0]]]:
        return
    n, w = len(a[3]), a[2]
    if (n < 2 or len(b[3]) <= n or dst[0][2] != [w] or not all(x == dst[0][0] for x in b[3][n:])
            or not all(isinstance(x, str) and inputs.get(x) == w for x in a[3] + b[3][:n])):
        return
    row.update(status="SLICE_PENDING", obligation=text.splitlines()[0] + "\nret " +
               ", ".join(a[3]) + "\n=>\nret " + ", ".join(b[3][:n]) + "\n")
    row["boundary"].update(scope="all lanes reachable by a defined source extract",
                           index=a[1], sourceLanes=n, targetLanes=len(b[3]))


def bank_values(before, after):
    """Project changed banked instructions, never equate whole waves or stores."""
    # Same physical-register reads and SSA definitions up to the first edit.
    common = next((i for i, (a, b) in enumerate(zip(before, after)) if a != b), None)
    require(common and not any(s.startswith("bb.") for s in before[1:] + after[1:]),
            "expected a single bank transition")
    src, dst = before[common:], after[common:]
    defs = dict(re.findall(rf"({REGISTER}):sgpr\({TYPE}\)", "\n".join(before[:common])))
    add = re.fullmatch(rf"({REGISTER}):sgpr\(i16\) = G_ADD ({REGISTER}), ({REGISTER})", src[0])
    if add:
        # Quantify over the complete extended operands. Every ANYEXT
        # choice has the original operand as its low half. This also
        # preserves poison without inventing a poison high half.
        require(len(dst) >= 4 and defs.get(add[2]) == defs.get(add[3]) == "i16",
                "expected SGPR i16 arguments")
        copies = [re.fullmatch(rf"({REGISTER}):sgpr\(i32\) = G_ANYEXT ({REGISTER})\(i16\)", s)
                  for s in dst[:2]]
        wide = re.fullmatch(rf"({REGISTER}):sgpr\(i32\) = G_ADD ({REGISTER}), ({REGISTER})", dst[2])
        require(all(copies) and wide and tuple(m[2] for m in copies) == add.groups()[1:]
                and tuple(m[1] for m in copies) == wide.groups()[1:]
                and len({wide[1], add[1], copies[0][1], copies[1][1]}) == 4
                and dst[3] == f"{add[1]}:sgpr(i16) = G_TRUNC {wide[1]}(i32)",
                "unmatched promotion of SGPR addition")
        text = ("inputs %x:_(i32), %y:_(i32)\n"
                "%a:_(i16) = G_TRUNC %x\n%b:_(i16) = G_TRUNC %y\n"
                "%r:_(i16) = G_ADD %a, %b\nret %r\n=>\n"
                "%s:_(i32) = G_ADD %x, %y\n%r:_(i16) = G_TRUNC %s\nret %r\n")
        return text, dict(scope="low 16 bits of the promoted SGPR add only", output=add[1])

    # Only observe the operands reaching the same consumer in an active
    # lane. Do not model FP evaluation, EXEC or readfirstlane itself.
    copies = []
    for line in dst:
        match = re.fullmatch(rf"({REGISTER}):vgpr\((f16|i32)\) = COPY ({REGISTER})\(\2\)", line)
        if not match:
            break
        require(defs.get(match[3]) == match[2], "expected a typed uniform operand")
        copies.append(match)
    require(1 <= len(copies) <= 2 and len(dst) > len(copies), "expected bank copies and consumer")
    use = dst[len(copies)]
    if len(copies) == 1:
        reg, ty, original = copies[0].groups()
        require(ty == "i32" and src[0].endswith(" = G_INTRINSIC_CONVERGENT "
                f"intrinsic(@llvm.amdgcn.readfirstlane), {original}(i32)")
                and use == src[0].removesuffix(original + "(i32)") + reg + "(i32)",
                "expected readfirstlane of copied input")
        return ("inputs %x:_(i32)\nret %x\n=>\n%y:_(i32) = COPY %x\nret %y\n",
                dict(scope="first changed readfirstlane operand in an active lane", input=original))
    require(all(m[2] == "f16" for m in copies) and copies[0][1] != copies[1][1]
            and re.fullmatch(rf"{REGISTER}:sgpr\(f16\) = G_FMUL {copies[0][3]}, {copies[1][3]}", src[0])
            and re.fullmatch(rf"{REGISTER}:vgpr\(f16\) = G_FMUL {copies[0][1]}, {copies[1][1]}", use),
            "expected ordered uniform f16 product operands")
    return ("inputs %x:_(f16), %y:_(f16)\nret %x, %y\n=>\n"
            "%a:_(f16) = COPY %x\n%b:_(f16) = COPY %y\nret %a, %b\n",
            dict(scope="ordered f16 product operands in an active lane", inputs=[m[3] for m in copies]))


def endpgm_value(lines):
    """Expose one implicit virtual live-out as an ordered projection root."""
    end = re.fullmatch(rf"S_ENDPGM 0, implicit ({REGISTER})(?:\((i16|f16|s16)\))?", lines[-1])
    require(end and not any(" = COPY %" in s and s.startswith("$") for s in lines),
            "expected one implicit S_ENDPGM output")
    definitions = dict(re.findall(rf"({REGISTER}):_\({TYPE}\)", "\n".join(lines)))
    ty = definitions.get(end[1])
    require(ty in ("i16", "f16", "s16") and end[2] in (None, ty), "invalid implicit output type")
    # A synthetic output cannot alias a physical SGPR or VGPR. The bank
    # check ran on the original physical registers before this projection.
    return [*lines[:-1], f"$implicit0 = COPY {end[1]}({ty})", "SI_RETURN implicit $implicit0"]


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


def zero_projection(lines):
    """Compute the two entries of a pointwise signed-zero truth table."""
    import float_format
    import float_wide

    require(len(lines) >= 6 and re.fullmatch(r"bb\.\d+:", lines[0]), "expected one FP block")
    body = lines[1:-2]
    if body[0].startswith("liveins:"):
        body = body[1:]
    match = re.fullmatch(rf"({REGISTER}):_\({TYPE}\) = COPY (\$\w+)", body[0])
    require(match, "expected FP live-in")
    reg, ty, physical = match.groups()
    carrier = ty
    if ty == "<2 x i64>":
        cast = re.fullmatch(rf"({REGISTER}):_\(<4 x f32>\) = G_BITCAST {reg}\(<2 x i64>\)", body[1])
        require(cast and cast[1] != reg, "expected packed FP input")
        reg, ty, body = cast[1], "<4 x f32>", body[1:]
    require(len(body) >= 2, "missing FP computation")
    dims = re.fullmatch(r"(?:<(\d+) x (f16|f32|f64)>|(f16|f32|f64))", ty)
    require(dims, "expected an IEEE scalar or fixed vector")
    n, elem = int(dims[1] or 1), dims[2] or dims[3]
    f = float_format.format_of(elem)
    require(1 <= n <= 64 and n * f.width in (16, 32, 64, 128), "invalid FP shape")
    bits = {reg: (0, f.signbit)}
    types = {reg: ty}
    nsz = False
    for line in body[1:]:
        inst = re.fullmatch(rf"({REGISTER}):_\({TYPE}\) = (nsz )?(G_\w+) (.+)", line)
        require(inst, "expected FP select or extremum")
        dst, result, flag, op, args = inst.groups()
        require(dst not in bits and not nsz, "invalid FP SSA or intermediate fast math")
        nsz = bool(flag)
        require(not nsz or op == "G_SELECT", "unsupported FP flag")
        if op == "G_FCONSTANT":
            keyword, _, value = args.partition(" ")
            require(result == elem and keyword == f.keyword, "inconsistent FP type")
            x = float_format.constant(f, value)
            require(x in (0, f.signbit, f.bias << f.frac), "expected zero or one")
            bits[dst] = (x, x)
        else:
            operands = args.split(", ")
            pred = operands.pop(0) if op == "G_FCMP" else None
            mask = ty.replace(elem, "i1")
            expected = {"G_BUILD_VECTOR": [elem] * n, "G_SELECT": [mask, ty, ty],
                        "G_FCMP": [ty, ty], "G_FMAXIMUM": [ty, ty], "G_FMINIMUM": [ty, ty]}.get(op)
            require(expected and len(operands) == len(expected) and result == (mask if pred else ty),
                    "unexpected signed-zero operation")
            values = []
            for arg, want in zip(operands, expected):
                use = USE.fullmatch(arg)
                require(use and types.get(use[1]) == want and use[2] in (None, want), "mistyped FP operand")
                values.append(bits[use[1]])
            if op == "G_BUILD_VECTOR":
                require(n > 1 and len(set(values)) == 1, "expected a constant splat")
                bits[dst] = values[0]
            elif op == "G_FCMP":
                require(pred in {"floatpred(olt)", "floatpred(ult)", "floatpred(ogt)", "floatpred(ole)"},
                        "unsupported FP predicate")
                def test(a, b):
                    x, y = f.value(a), f.value(b)
                    return x > y if pred == "floatpred(ogt)" else x <= y if pred == "floatpred(ole)" else x < y
                bits[dst] = tuple(test(a, b) for a, b in zip(*values))
            elif op == "G_SELECT":
                bits[dst] = tuple(x if c else y for c, x, y in zip(*values))
            else:
                bits[dst] = tuple(float_wide.pick(f, op == "G_FMAXIMUM", x, y) for x, y in zip(*values))
        types[dst] = result
    out = OUTPUT.fullmatch(lines[-2])
    require(out and out[2] == dst and out[3] == result == ty and
            lines[-1] == "RET_ReallyLR implicit " + out[1], "unexpected FP return")
    return (physical, out[1], carrier, ty, f.width), bits[dst], nsz


def signed_zero(left, right):
    signature, a, ignored = zero_projection(left)
    other, b, relaxed = zero_projection(right)
    require(signature == other and not relaxed, "different FP boundary or relaxed target")
    width = signature[-1]
    if ignored:
        # Compare observations modulo the source's nsz permission.
        a, b = (tuple(0 if x == 1 << (width-1) else x for x in pair) for pair in (a, b))
    def side(pair):
        return f"%out:_(i{width}) = G_SELECT %sign, i{width} {pair[1]}, i{width} {pair[0]}\nret %out\n"
    return ("inputs %sign:_(i1)\n" + side(a) + "=>\n" + side(b),
            dict(scope="per-lane +0 and -0 inputs only, IEEE, no NaNs", signature=signature,
                 ignoreZeroSign=ignored, inputBits=[0, 1 << (width - 1)], beforeBits=a, afterBits=b))


def call_argument(left, right, layout):
    """A typed frame pointer cast at one call site, not a call/ABI equivalence."""
    from slices import check_p0_layout

    check_p0_layout(layout)
    def project_cast(lines):
        casts = [(i, m) for i, line in enumerate(lines) if
                 (m := re.fullmatch(rf"({REGISTER}):_\(([is]64)\) = G_PTRTOINT ({REGISTER})\(p0\)", line))]
        require(len(casts) == 1, "expected one frame pointer cast")
        i, (reg, ty, ptr) = casts[0][0], casts[0][1].groups()
        require(i + 2 < len(lines) and lines[i+1] == f"$x10 = COPY {reg}({ty})", "missing argument copy")
        require(any(re.fullmatch(re.escape(ptr) + r":_\(p0\) = G_FRAME_INDEX %stack\.\d+", l)
                    for l in lines[:i]), "expected frame address")
        j = i + 2
        while j < len(lines) and re.fullmatch(r"\$x1[1-7] = COPY %\w+\(i64\)", lines[j]):
            j += 1
        require(j < len(lines) and lines[j].startswith("PseudoCALL ") and
                "implicit $x10" in lines[j].split(", "), "missing argument consumer")
        normalized = [*lines[:i], *[s.replace("(s64)", "(i64)") for s in lines[i:i+2]], *lines[i+2:]]
        return normalized, ty

    a, x = project_cast(left)
    b, y = project_cast(right)
    require(a == b and {x, y} == {"i64", "s64"}, "more than a frame cast type change")
    def side(t):
        return f"%x:_({t}) = G_PTRTOINT %frame(p0)\nret %x\n"
    return ("inputs %frame:_(p0)\n" + side(x) + "=>\n" + side(y),
            dict(scope="bits passed in $x10 only, given the same frame address", types=[x, y]))


def splat_operand(lines, xlen):
    """Track lane zero only until the first broadcast. Other lanes are never read."""
    from mir import bindings
    require(lines and lines[0].startswith("bb."), "missing RVV block")
    types, values, constants, inputs, body = {}, {}, {}, {}, []
    for line in lines[1:]:
        if not types and line.startswith("liveins:"):
            continue
        lhs, eq, rhs = line.partition(" = ")
        require(eq, "expected a straight-line splat producer")
        defs = bindings(lhs)
        require(len(defs) == 1 and defs[0][0] not in types, "invalid RVV definition")
        dst, ty = defs[0]
        vec = re.fullmatch(r"<vscale x ([1-9]\d?) x ([if]32)>", ty)
        require(vec or ty in ("f32", "i32", xlen), "unsupported splat type")
        op, _, operands = rhs.partition(" ")
        args = operands.split(", ")

        def read(arg):
            use = USE.fullmatch(arg)
            require(use and use[1] in types and use[2] in (None, types[use[1]]), "invalid RVV operand")
            return use[1]

        name = "%r" + str(len(types))
        if op == "COPY" and operands.startswith("$"):
            require(re.fullmatch(r"\$\w+", operands), "invalid physical input")
            if vec:
                value = None
            else:
                require(operands not in inputs, "repeated scalar input")
                value = "%arg" + str(len(inputs))
                inputs[operands] = (value, ty)
        elif op == "G_IMPLICIT_DEF" and vec and not operands:
            value = None
        elif op == "G_CONSTANT" and operands in (xlen + " 0", xlen + " -1") and ty == xlen:
            constants[dst] = operands.split()[1]
            value = None
        elif op in ("G_INSERT_VECTOR_ELT", "G_VMV_S_X_VL") and vec and len(args) == 3:
            base, scalar, index = map(read, args)
            require(types[base] == ty and types[scalar] == vec[2] and values[scalar] and
                    constants.get(index) == ("0" if op == "G_INSERT_VECTOR_ELT" else "-1"),
                    "only lane zero or VL=VLMAX")
            # A fixed two-lane carrier suffices for insert/extract of index zero.
            body.append(f"{name}:_(<2 x i32>) = G_INSERT_VECTOR_ELT %tail, {values[scalar]}, i32 0")
            value = name
        elif op == "G_EXTRACT_SUBVECTOR" and vec and len(args) == 2 and args[1] == "0":
            src = read(args[0])
            require(types[src] == "<vscale x 4 x i32>" and ty == "<vscale x 2 x i32>", "invalid low subvector")
            value = values[src]
        elif op == "G_INSERT_SUBVECTOR" and vec and len(args) == 3 and args[2] == "0":
            base, src = map(read, args[:2])
            require(ty == types[base] == "<vscale x 4 x i32>" and types[src] == "<vscale x 2 x i32>",
                    "invalid low subvector")
            value = values[src]
        elif op in ("G_EXTRACT_VECTOR_ELT", "G_VMV_X_S"):
            src = read(args[0])
            st = re.fullmatch(r"<vscale x \d+ x ([if]32)>", types[src])
            require(st and values[src], "unknown lane zero")
            if op == "G_VMV_X_S":
                require(len(args) == 1 and st[1] == "i32" and ty == xlen, "invalid scalar move")
            else:
                require(len(args) == 2 and constants.get(read(args[1])) == "0" and st[1] == ty, "nonzero lane")
            body.append(f"{name}:_(i32) = G_EXTRACT_VECTOR_ELT {values[src]}, i32 0")
            value = name
            if ty == "i64":
                value = name + "ext"
                body.append(f"{value}:_(i64) = G_SEXT {name}")
        elif op in ("COPY", "G_TRUNC") and not vec and len(args) == 1:
            src = read(operands)
            require(values[src] and (types[src] == ty if op == "COPY" else (types[src], ty) == ("i64", "i32")),
                    "invalid splat cast")
            value = values[src]
            if op == "G_TRUNC":
                body.append(f"{name}:_(i32) = G_TRUNC {value}")
                value = name
        elif op == "G_SPLAT_VECTOR" and vec and len(args) == 1:
            src = read(operands)
            require(types[src] == vec[2] and values[src] and len(inputs) == 1, "missing splat scalar")
            body.append("ret " + values[src])
            return (list(inputs.items()), ty), body
        else:
            raise ValueError("unsupported splat producer " + line)
        types[dst], values[dst] = ty, value
    raise ValueError("missing RVV splat")


def riscv_splat(left, right, arch):
    xlen = "i" + arch.removeprefix("riscv")
    source, a = splat_operand(left, xlen)
    target, b = splat_operand(right, xlen)
    require(source == target, "mismatched splat interface")
    physical, (arg, ty) = source[0][0]
    decl = f"inputs {arg}:_({ty.replace('f32', 'i32')}), %tail:_(<2 x i32>)"
    return ("\n".join([decl, *a, "=>", *b, ""]),
            dict(scope="first RVV splat operand bits only, vscale >= 1, VLMAX for VL=-1",
                 physical=physical, vector=source[1]))


def pointer_payload(left, right, layout):
    """Little-endian AMDGPU global pointer payload. No memory-safety claim."""
    from mir import bindings
    from slices import check_p0_layout

    if layout:
        require(layout.startswith("e") and not re.search(r"(?:^|-)ni:(?:\d+:)*0*1(?:-|:|$)", layout),
                "nonintegral p1 or wrong byte order")
        specs = [s for s in layout.split("-") if re.match(r"p[euzo]*0*1[:(]", s)]
        require(len(specs) == 1 and re.fullmatch(r"p1:64:64(?::64){0,2}", specs[0]), "unknown p1 layout")
        check_p0_layout(layout)
    def prefix(lines):
        require(len(lines) >= 7 and lines[0] == "bb.0:" and lines[-1] == "S_ENDPGM 0" and
                lines[1] == "liveins: $vgpr0_vgpr1, $vgpr2_vgpr3", "unexpected global copy block")
        a = re.fullmatch(rf"({REGISTER}):_\(p1\) = COPY \$vgpr0_vgpr1", lines[2])
        b = re.fullmatch(rf"({REGISTER}):_\(p1\) = COPY \$vgpr2_vgpr3", lines[3])
        require(a and b and a[1] != b[1], "unknown global buffers")
        load = re.fullmatch(rf"({REGISTER}):_\(<(\d+) x (p1|i32)>\) = G_LOAD {a[1]}\(p1\) :: "
                            r"\(load \(<\2 x \3>\)(?:, align \d+)?, addrspace 1\)", lines[4])
        require(load and load[1] not in (a[1], b[1]), "unsupported pointer load")
        return a[1], b[1], load[1], int(load[2]), load[3]

    _, out, src, lanes, kind = prefix(left)
    require(kind == "p1" and len(left) == 7 and 2 <= lanes <= 16 and
            re.fullmatch(rf"G_STORE {src}\(<{lanes} x p1>\), {out}\(p1\) :: "
                         rf"\(store \(<{lanes} x p1>\)(?:, align \d+)?, addrspace 1\)", left[5]),
            "expected an ordinary pointer vector copy")
    inp, base, words, size, kind = prefix(right)
    require(kind == "i32" and 2 * lanes <= size <= 32 and size % 2 == 0, "unsupported pointer load size")
    seen, offsets, constants = {inp, base, words}, {base: 0}, {}
    chunks, stored, body = [], 0, []
    for line in right[5:-1]:
        if m := re.fullmatch(rf"G_STORE ({REGISTER})\(<(\d+) x i32>\), ({REGISTER})\(p1\) :: "
                             r"\(store \(<\2 x i32>\)(?: into unknown-address \+ (\d+))?"
                             r"(?:, align \d+)?, addrspace 1\)", line):
            count = int(m[2])
            require(m[1] in seen and count in (2, 4, 8) and offsets.get(m[3]) == stored * 4
                    and int(m[4] or 0) == stored * 4 and stored % count == 0, "non-contiguous store")
            chunks.append((m[1], stored, count))
            stored += count
            continue
        lhs, _, rhs = line.partition(" = ")
        defs = bindings(lhs)
        for reg, _ in defs:
            require(reg not in seen, "duplicate pointer SSA")
            seen.add(reg)
        if m := re.fullmatch(r"G_CONSTANT i64 (\d+)", rhs):
            require(len(defs) == 1 and defs[0][1] == "i64", "invalid offset")
            constants[defs[0][0]] = int(m[1])
        elif m := re.fullmatch(rf"(?:nuw inbounds )?G_PTR_ADD {base}(?:\(p1\))?, ({REGISTER})\(i64\)", rhs):
            require(len(defs) == 1 and defs[0][1] == "p1" and m[1] in constants, "invalid address")
            offsets[defs[0][0]] = constants[m[1]]
        else:
            require(rhs.split(" ", 1)[0] in ("G_UNMERGE_VALUES", "G_BITCAST", "G_INTTOPTR",
                                            "G_PTRTOINT", "G_CONCAT_VECTORS") and
                    all(t in ("p1", "i64", "<2 x i32>", "<4 x i32>", "<8 x i32>") for _, t in defs)
                    and "p0" not in line, "unsupported global payload instruction")
            # The SSA checker calls its integral 64-bit pointer carrier p0.
            # Addresses and memory effects never enter this value-only DAG.
            body.append(line.replace("(p1)", "(p0)"))
    require(stored == lanes * 2, "different byte footprint")
    ref = [f"%part{i}:_(<{n} x i32>) = G_EXTRACT_SUBVECTOR {words}, {start}"
           for i, (_, start, n) in enumerate(chunks)]
    ref.append("ret " + ", ".join(f"%part{i}" for i in range(len(chunks))))
    body.append("ret " + ", ".join(reg for reg, _, _ in chunks))
    # Poison granularity belongs to the source pointer lanes. Modeling
    # independent i32 halves admits inputs that no i64 pointer can have.
    payload = fresh_prefix(left + right, "%payload")
    split = f"{words}:_(<{size} x i32>) = G_BITCAST {payload}(<{size//2} x i64>)"
    return ("\n".join([f"inputs {payload}:_(<{size//2} x i64>)", split, *ref, "=>", split, *body, ""]),
            dict(scope="stored payload bits only, excluding memory legality and pointer provenance",
                 sourceBytes=8 * lanes, readBytes=4 * size, storedBytes=4 * stored,
                 requires="integral 64-bit AMDGPU p1, valid aligned accesses including widened read, "
                          "same source bytes, poison per pointer lane and defined pointer additions"))


def contraction_signs(left, right, *, promoted=None):
    """Compare the two signs at a finite contracted product/addend boundary."""
    # Bind the product to the actual producer, not just to any earlier FMUL.
    def match(lines, pattern):
        hits = [(i, m) for i, line in enumerate(lines) if (m := re.fullmatch(pattern, line))]
        require(len(hits) == 1, "expected one contracted expression")
        return hits[0]

    reg = REGISTER
    # FMAD rounds the multiply separately. Only a fused FMA needs both permissions.
    mad = any(" G_FMAD " in line for line in right)
    flag = "(?:contract )?" if mad else "contract "
    i, mul = match(left, rf"({reg}):_\((f16|bf16|f32|f64)\) = {flag}G_FMUL ({reg}), ({reg})")
    product, ty, a, b = mul.groups()
    j, absolute = match(left, rf"({reg}):_\({ty}\) = G_FABS {product}")
    k, add = match(left, rf"({reg}):_\({ty}\) = {flag}G_(FADD|FSUB) ({reg}), ({reg})")
    require(i < j and k in (j + 1, j + 2) and (add[3], add[4]).count(absolute[1]) == 1, "unrelated addend")
    first = add[3] == absolute[1]
    c = add[4] if first else add[3]
    negated = k == j + 2
    if negated:
        neg = re.fullmatch(rf"{c}:_\({ty}\) = G_FNEG ({reg})", left[j+1])
        require(neg and add[2] == "FADD", "expected negated addend")
        c = neg[1]
    require(len({a, b, c, product, absolute[1], add[1]}) == 6, "aliasing contraction inputs")
    # Physical inputs, conversion to the three scalar operands and any retained
    # store of the multiply must agree. Only the two signs below are observed.
    prefix = left[:i]
    require(prefix and prefix[0].startswith("bb.") and not any(t.startswith("bb.") for t in prefix[1:]),
            "expected one block")
    for name in (a, b, c):
        require(sum(t.startswith(f"{name}:_({ty}) = ") for t in prefix) == 1, "missing scalar operand")
    if i + 1 < j:
        require(j == i + 2 and left[i+1].startswith(f"G_STORE {product}({ty}), "), "unexpected multiply use")
        prefix = left[:j]
    require(right[:len(prefix)] == prefix, "different input producers")
    last, fma = match(right, rf"({reg}):_\({ty}\) = (?:contract )?G_(FMA|FMAD) ({reg}), ({reg}), ({reg})")
    require(mad == (fma[2] == "FMAD"), "mixed multiply-add kinds")
    require(last > len(prefix) and k + 1 < len(left), "missing contraction or consumer")
    def suffix(lines, pos, name):
        tail = lines[pos+1:]
        token = re.compile(re.escape(name) + r"(?!\w)")
        require(tail and token.search(tail[0]) and tail[-1].startswith("SI_RETURN "), "unobserved result")
        return [token.sub("%result", s) for s in tail]
    if promoted:
        require(ty == "bf16" and fma[2] == "FMA", "unexpected promoted type")
        suffix(left, k, add[1])
        suffix(right, last, fma[1])
    else:
        require(suffix(left, k, add[1]) == suffix(right, last, fma[1]), "different result consumers")

    def unary(result, source, negate):
        return f"{result}:_(i1) = " + ("G_XOR " + source + ", i1 1" if negate else "G_AND " + source + ", i1 0")

    before = ["%mul:_(i1) = G_XOR %x, %y", unary("%abs", "%mul", False)]
    acc, term = "%z", "%abs"
    if negated:
        before.append(unary("%minus", acc, True))
        acc = "%minus"
    elif add[2] == "FSUB":
        before.append(unary("%minus", acc if first else term, True))
        if first:
            acc = "%minus"
        else:
            term = "%minus"
    before.append(f"ret {term}, {acc}")
    values = {a: (a, "%x"), b: (b, "%y"), c: (c, "%z")}
    after = []
    for line in right[len(prefix):last]:
        m = re.fullmatch(rf"({reg}):_\({ty}\) = G_(FABS|FNEG) ({reg})", line)
        require(m and m[3] in values and m[1] not in values, "unsupported FMA operand")
        base, source = values[m[3]]
        dst = "%s" + str(len(after))
        after.append(unary(dst, source, m[2] == "FNEG"))
        values[m[1]] = base, dst
    require(all(r in values for r in fma.groups()[2:]), "unknown FMA input")
    x, y, z = [values[r] for r in fma.groups()[2:]]
    require({x[0], y[0]} == {a, b} and z[0] == c, "changed FMA operands")
    after.extend([f"%mul:_(i1) = G_XOR {x[1]}, {y[1]}", "ret %mul, " + z[1]])
    return ("\n".join(["inputs %x:_(i1), %y:_(i1), %z:_(i1)", *before, "=>", *after, ""]),
            dict(scope="finite product and addend signs only" + ("" if mad else ", assuming permitted contraction"),
                 promotion=promoted, negatedAddend=negated,
                 excludes="rounding, exceptional values, numerical equality and memory effects",
                 format=ty, source=add[2], target=fma[2]))


def bf16_fma_signs(before, after):
    """Match scalar BF16 before legalization to the inputs of a promoted or packed FMA."""
    reg = REGISTER
    # Permit a direct truncation and the equivalent truncation plus bitcast.
    def inputs(lines, shared=None):
        require(len(lines) > 2 and lines[0].startswith("bb.") and lines[1].startswith("liveins:"),
                "expected a BF16 entry block")
        i, canonical, sources, raw = 2, list(lines[:2]), set(), {}
        while i < len(lines) and (load := re.fullmatch(rf"({reg}):_\(i32\) = COPY (\$vgpr\d+)", lines[i])):
            require(i + 1 < len(lines) and load[2] not in sources, "invalid BF16 input")
            sources.add(load[2])
            trunc = re.fullmatch(rf"({reg}):_\((i16|bf16)\) = G_TRUNC {load[1]}\(i32\)", lines[i+1])
            if not trunc and shared:
                # A promoted addend can be shifted directly from its physical copy.
                alias = next((s for s in shared[2:] if s.endswith(" = COPY " + load[2])), None)
                require(alias, "unmatched BF16 input")
                raw[load[1]] = ("low", alias.split(":")[0])
                canonical.append(alias)
                i += 1
                continue
            require(trunc, "missing low half")
            name = trunc[1]
            i += 2
            if trunc[2] == "i16":
                cast = i < len(lines) and re.fullmatch(rf"({reg}):_\(bf16\) = G_BITCAST {name}\(i16\)", lines[i])
                require(cast, "expected BF16 bitcast")
                name = cast[1]
                i += 1
            raw[load[1]] = ("low", name)
            canonical.append(f"{name}:_(bf16) = COPY {load[2]}")
        require(len(sources) == 3 and len(raw) == 3, "expected three BF16 inputs")
        return canonical, lines[i:], raw

    prefix, left, _ = inputs(before)
    other, right, raw = inputs(after, prefix)
    require(prefix == other, "different BF16 live-ins")
    # Values carry the BF16 SSA register whose sign is observed. An extension
    # alone does not establish the sign of an f32. Require a shift by 16.
    tags, signs = dict(raw), []
    for line in prefix[2:]:
        name = line.split(":")[0]
        if any(s.startswith(name + ":_(bf16) = ") for s in after[:len(after)-len(right)]):
            require(name not in tags, "duplicate BF16 input")
            tags[name] = ("bf16", name)
    for i, line in enumerate(right):
        m = re.fullmatch(rf"({reg}):_\((bf16|i16|i32|f32|<2 x bf16>)\) = (.+)", line)
        require(m and m[1] not in tags, "invalid BF16 producer")
        dst, ty, rhs = m.groups()
        if fma := re.fullmatch(rf"contract G_FMA ({reg}), ({reg}), ({reg})", rhs):
            require(ty in ("f32", "<2 x bf16>") and all(tags.get(x, (None,))[0] == ty for x in fma.groups()),
                    "bad promoted FMA inputs")
            args = ", ".join(tags[x][1] for x in fma.groups())
            projected = f"{dst}:_(bf16) = contract G_FMA {args}"
            return contraction_signs(prefix + left, prefix + signs + [projected] + right[i+1:],
                                     promoted="f32" if ty == "f32" else "packed BF16 lane zero")
        if ty == "i32" and rhs == "G_CONSTANT i32 16":
            tag = ("shift16", None)
        elif ty == "bf16" and rhs == "G_IMPLICIT_DEF":
            tag = ("undef", None)
        elif ty == "bf16" and (op := re.fullmatch(rf"G_(?:FABS|FNEG) ({reg})", rhs)):
            require(tags.get(op[1], (None,))[0] == "bf16", "unknown BF16 sign")
            signs.append(line)
            tag = ("bf16", dst)
        elif ty == "<2 x bf16>" and (op := re.fullmatch(rf"G_BUILD_VECTOR ({reg})\(bf16\), ({reg})\(bf16\)", rhs)):
            require(tags.get(op[1], (None,))[0] == "bf16" and tags.get(op[2]) == ("undef", None), "wrong BF16 lane")
            tag = (ty, op[1])
        elif ty == "i32" and (op := re.fullmatch(rf"G_SHL ({reg}), ({reg})\(i32\)", rhs)):
            require(tags.get(op[2]) == ("shift16", None), "invalid BF16 shift")
            require(tags.get(op[1], (None,))[0] == "low", "missing low bits")
            tag = ("high", tags[op[1]][1])
        elif op := re.fullmatch(rf"(G_BITCAST|G_ANYEXT) ({reg})\((i16|i32|bf16)\)", rhs):
            casts = {("i16", "G_BITCAST", "bf16"): ("bf16", "i16"),
                     ("i32", "G_ANYEXT", "bf16"): ("bf16", "low"),
                     ("i32", "G_ANYEXT", "i16"): ("i16", "low"),
                     ("f32", "G_BITCAST", "i32"): ("high", "f32")}
            shape = casts.get((ty, op[1], op[3]))
            require(shape and tags.get(op[2], (None,))[0] == shape[0], "invalid BF16 cast")
            tag = (shape[1], tags[op[2]][1])
        else:
            raise ValueError("unknown BF16 sign producer")
        tags[dst] = tag
    raise ValueError("missing BF16 FMA")
