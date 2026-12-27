"""Translate a small, checked subset of LLVM IR to reference GMIR."""
import re

from mir import REGISTER, Unsupported, bit_pattern
from ir_layout import check, check_p0_layout
from target import CLOSE, OPEN, byte_order, name_of, yaml_breaks
from worker import require

SCALAR = r"(?:i(?:8|16|32|64)|ptr)"
TY = rf"(?:{SCALAR}|<(?:vscale x )?[1-9][0-9]? x {SCALAR}>)"


# Index the original source, including its line numbers and FileCheck comments.
# The compiler remains responsible for validating the IR. Keep strings and
# comments opaque so braces and attribute references in them have no effect.
TOKEN = re.compile(r';[^\n]*|/\*(?:[^*]|\*[^/])*+\*/|[@%!]?"[^"]*"|'
                   r'[@%!]?[\w.$-]+|#\d+|/\*|\S')


def source_tokens(text):
    line, pos = 1, 0
    for match in TOKEN.finditer(text):
        line += text.count("\n", pos, match.start())
        pos = match.start()
        word = match[0]
        require(word not in ('"', '/*'), "incomplete IR string or comment")
        if not word.startswith((";", "/*")):
            yield word, line, pos


def header(tokens, start, *, decode=name_of, extended=False):
    """Read through the opening body brace, balancing aggregate types and arguments."""
    stack, refs, signature = [], [], []
    name = None
    arguments = False
    operands = 0
    for word, _, pos in tokens:
        require(pos - start < 1 << 16 and word not in ("define", "declare", "attributes"),
                "unsupported IR function header")
        signature.append(word)
        if not stack:
            if name is None and word.startswith("@"):
                name = decode(word)
                require(name, "empty IR function name")
                continue
            if name is not None and not arguments:
                require(word == "(", "invalid IR function header")
                arguments = True
            elif arguments:
                # Live selection can skip complete aggregate operands. The
                # reference decoder rejects these unsupported header forms.
                if operands:
                    operands -= 1
                elif word == "{":
                    return name, refs, signature
                elif word in ("prefix", "prologue", "!"):
                    require(extended, "ambiguous IR function header")
                    operands = 1 if word == "!" else 2  # metadata tuple or type + constant
                elif word.startswith("#"):
                    refs.append((pos, word))
        if word in OPEN:
            stack.append(CLOSE[OPEN.index(word)])
        elif word in CLOSE:
            require(stack and stack.pop() == word, "unbalanced IR function header")
    raise ValueError("incomplete IR function header")


def plain_definition(signature, body):
    """Normalize spelling only. The reference decoder checks every instruction."""
    at = next(i for i, word in enumerate(signature) if word.startswith("@"))
    if signature[-2] != ")" or "(" in signature[at+2:-2] or ")" in signature[at+2:-2]:
        return None  # Do not drop attributes, a calling convention or a nested signature.
    names = {}

    def render(words):
        def local(word):
            if not word.startswith("%"):
                return word
            # An unnamed numeric slot and a quoted numeric name are distinct.
            key = word[1:].isdecimal(), name_of(word)
            return names.setdefault(key, "%local" + str(len(names)))
        text = " ".join(local(word) for word in words)
        return re.sub(r" ([,>\]})])", r"\1", re.sub(r"([<\[{(]) ", r"\1", text))

    result = render(signature[:at])
    args = render(signature[at+2:-2])
    if len(body) >= 2 and body[1] == ":":
        body = body[2:]  # The only optional label is the entry label.
    # LLVM does not use physical line breaks as instruction separators.
    # Retain every token, including any unsupported or trailing instruction.
    starts = [i for i, token in enumerate(body)
              if token == "ret" or (token.startswith("%") and body[i+1:i+2] == ["="])]
    if not starts or starts[0] != 0:
        return None
    return result, args, [render(body[a:b]) for a, b in zip(starts, starts[1:] + [len(body)])]


def definitions(text):
    """Bind complete source definitions to the same names as PR selection."""
    result = {}
    tokens = source_tokens(yaml_breaks(text))
    try:
        for word, _, start in tokens:
            if word != "define":
                continue
            name, _, signature = header(tokens, start)
            check(name not in result, "duplicate IR function " + name)
            body = []
            depth = 1
            for token, _, _ in tokens:
                check(token != "define", "incomplete IR function")
                depth += (token == "{") - (token == "}")
                if not depth:
                    break
                body.append(token)
            else:
                raise Unsupported("incomplete IR function")
            result[name] = plain_definition(signature, body)
    except ValueError as exc:
        raise Unsupported(str(exc)) from exc
    return result


def split(text):
    parts = []
    start = depth = 0
    for i, c in enumerate(text):
        if c in "[{<":
            depth += 1
        if c in "]}>":
            depth -= 1
        check(0 <= depth <= 12, "bad aggregate nesting")
        if not depth and c == ",":
            parts.append(text[start:i].strip())
            start = i+1
    check(not depth, "unbalanced aggregate")
    return parts + [text[start:].strip()]


def layout(ty, alignments):
    """Return allocation size, alignment and field (offset, type) pairs."""
    def align(x, n):
        return (x+n-1)//n*n

    if ty in alignments:
        size = 8 if ty == "ptr" else int(ty[1:])//8
        return align(size, alignments[ty]), alignments[ty], []
    if m := re.fullmatch(r"\[([0-9]{1,9}) x (.+)\]", ty):
        size, alignment, _ = layout(m[2], alignments)
        return size*int(m[1]), alignment, []
    check(ty.startswith("{") and ty.endswith("}"), "unsupported element " + ty)
    fields, size, alignment = [], 0, 1
    for field in split(ty[1:-1]):
        length, a, _ = layout(field, alignments)
        size = align(size, a)
        fields.append((size, field))
        size += length
        alignment = max(alignment, a)
    return align(size, alignment), alignment, fields


def abi(ty, gp, vector):
    """AAPCS64 register class, incoming GMIR type and optional lane truncation."""
    if ty in ("ptr", "i64", "i32"):
        check(gp < 8, "stack argument")
        return ("w" if ty == "i32" else "x")+str(gp), ty, False
    m = re.fullmatch(r"<(vscale x )?(\d+) x (i32|i64|ptr)>", ty)
    check(m and vector < 8, "unsupported AArch64 register class")
    if m[1]:
        check(m[2] == "2", "expected two scalable 64-bit ABI lanes")
        return "z"+str(vector), ty.replace("i32", "i64"), m[3] == "i32"
    bits = int(m[2]) * (32 if m[3] == "i32" else 64)
    check(bits in (64, 128), "unsupported fixed vector ABI")
    return ("q" if bits == 128 else "d")+str(vector), ty, False


def fold_insert_extract(lines):
    """Recognize a scalar splat seed built by inserting and reading lane zero."""
    if not any("G_IMPLICIT_DEF" in line for line in lines):
        return lines
    # The undef vector must have no other uses. The inserted lane is always
    # in bounds for a positive vscale and the extract reads only that lane.
    text = "\n".join(lines)
    counts = re.findall(REGISTER, text)
    pattern = (rf"^({REGISTER}):_\((<vscale x [1-9]\d* x i64>)\) = G_IMPLICIT_DEF\n"
               rf"({REGISTER}):_\(i64\) = G_CONSTANT i64 (-?\d+)\n"
               rf"({REGISTER}):_\(i64\) = G_CONSTANT i64 0\n"
               rf"({REGISTER}):_\(\2\) = G_INSERT_VECTOR_ELT \1, \3\(i64\), \5\(i64\)\n"
               rf"({REGISTER}):_\(i64\) = G_EXTRACT_VECTOR_ELT \6\(\2\), \5\(i64\)$")

    def replace(m):
        check(all(counts.count(m[i]) == n for i,n in [(1,2), (3,2), (5,3), (6,2)]),
              "shared insert/extract seed")
        return f"{m[7]}:_(i64) = G_CONSTANT i64 {m[4]}"

    return re.sub(pattern, replace, text, flags=re.M).splitlines()


def abi_alignments(target):
    # Target strings are already decoded. A literal backslash is outside this subset.
    data = target["layout"]
    check("\\" not in data, "unsupported DataLayout escape")
    check(check_p0_layout(data) == (64, 64), "unsupported p0 alignment")
    alignments = dict(i8=1, i16=2, i32=4, i64=4, ptr=8)
    aggregate = 1
    for part in data.split("-"):
        if not part.startswith(("a", "i")):
            continue
        # Aggregate size may be omitted or zero. Only its ABI alignment
        # may use zero to mean one byte.
        m = re.fullmatch(r"(?:i0*([0-9]{1,8})|a0*):0*([0-9]{1,5})(?::0*([0-9]{1,5}))?", part)
        check(m, "invalid integer or aggregate layout")
        abi_bits = int(m[2])
        if m[1] is None and abi_bits == 0:
            abi_bits = 8
        pref_bits = int(m[3]) if m[3] else abi_bits
        check(all(8 <= n < (1 << 16) and n & (n - 1) == 0 for n in (abi_bits, pref_bits))
              and pref_bits >= abi_bits, "invalid alignment")
        if m[1] is None:
            aggregate = abi_bits // 8
        else:
            width = int(m[1])
            check(0 < width < (1 << 24), "invalid integer width")
            check(width != 8 or abi_bits == 8, "invalid i8 alignment")
            ty = f"i{width}"
            if ty in alignments:
                alignments[ty] = abi_bits // 8
    # Validate each spec above, then check support for the effective layout.
    check(target["triple"].split("-")[0] == "aarch64" and data.startswith("e-") and byte_order(data) is True,
          "expected little-endian AArch64 with DataLayout")
    check(aggregate == 1, "unsupported aggregate alignment")
    check(all(n in (1, 2, 4, 8, 16) for n in alignments.values()), "unsupported integer alignment")
    return alignments


def reference(definition, signature, target):
    check(definition, "unsupported definition or attributes")
    alignments = abi_alignments(target)

    ret, args, lines = definition
    check(re.fullmatch(TY, ret) and lines, "unsupported return type")
    out, _, truncate = abi(ret, 0, 0)
    boundary, live, outputs = signature
    check(not truncate and boundary == "RET_ReallyLR implicit $" + out
          and outputs == [("$"+out, ret.replace("ptr","p0"))], "unexpected return ABI")
    code, values = [], {}

    def emit(ty, op):
        name = f"%ref{len(code)}"
        code.append(f"{name}:_({ty.replace('ptr','p0')}) = {op}")
        return name

    def operand(ty, x):
        if x in values:
            check(values[x][0] == ty, "IR operand type mismatch")
            return values[x][1]
        check(re.fullmatch(r"i\d+", ty) and re.fullmatch(r"-?\d+", x), "unsupported IR operand " + x)
        bit_pattern(int(ty[1:]), x)
        return ty+" "+x

    gp = vec = 0
    for arg in split(args) if args.strip() else []:
        m = re.fullmatch(rf"({TY}) +({REGISTER})", arg)
        check(m and m[2] not in values, "unsupported argument " + arg)
        ty, x = m.groups()
        reg, incoming, truncate = abi(ty, gp, vec)
        pair = ("$"+reg, incoming.replace("ptr", "p0"))
        check(pair in live, "missing or mistyped ABI register $" + reg)
        ref = f"%in{live.index(pair)}"
        values[x] = ty, emit(ty, "G_TRUNC "+ref) if truncate else ref
        if ty.startswith("<"):
            vec += 1
        else:
            gp += 1
    check(len(values) == len(live), "extra physical live-in")

    def gep(expr):
        parts = split(expr)
        check(len(parts) >= 3, "missing GEP index")
        first = re.fullmatch(r"((?:(?:inbounds|nusw|nuw) )*)(.+)", parts[0])
        check(first, "expected GEP element type")
        flags, elem = first.groups()
        base = re.fullmatch(rf"({TY}) ({REGISTER})", parts[1])
        check(base and "ptr" in base[1], "expected pointer base")
        ptr = operand(*base.groups())
        vector = base[1] if base[1].startswith("<") else None
        offset, dynamic = 0, None
        for i, index in enumerate(parts[2:]):
            if m := re.fullmatch(r"<(vscale x [1-9]\d* x )i64> splat \(i64 (-?\d+)\)", index):
                ptrty = "<"+m[1]+"ptr>"
                check(not vector or vector == ptrty, "GEP vector mismatch")
                vector = ptrty
                index = "i64 "+m[2]
            m = re.fullmatch(rf"({TY}) ({REGISTER}|-?\d+)", index)
            check(m and "ptr" not in m[1], "unsupported GEP index")
            ty, x = m.groups()
            value = operand(ty, x)
            if i:
                if elem.startswith("{"):
                    fields = layout(elem, alignments)[2]
                    check(ty == "i32" and x.isdigit() and int(x) < len(fields), "bad struct index")
                    delta, elem = fields[int(x)]
                    offset += delta
                    continue
                array = re.fullmatch(r"\[\d+ x (.+)\]", elem)
                check(array, "expected array or struct")
                elem = array[1]
            stride = layout(elem, alignments)[0]
            if x.startswith("%"):
                check(dynamic is None, "multiple variable indices")
                if ty.startswith("<"):
                    ptrty = re.sub(r"i\d+", "ptr", ty)
                    check(not vector or vector == ptrty, "GEP vector mismatch")
                    vector = ptrty
                dynamic = ty, value, stride
            else:
                width = int(ty[1:])
                offset += ((int(x)+(1 << (width-1))) % (1 << width) - (1 << (width-1))) * stride
        check(not flags or (len(parts) == 3 and dynamic and "i64" in dynamic[0]),
              "flagged GEP needs one variable i64 index")
        result = vector or "ptr"
        wide = result.replace("ptr", "i64")

        def splat(ty, ref):
            return emit(ty, "G_SPLAT_VECTOR "+ref) if vector else ref

        if vector and base[1] == "ptr":
            ptr = splat(result, ptr)
        if offset or not dynamic:
            constant = splat(wide, "i64 "+str(offset % (1 << 64)))
            ptr = emit(result, f"G_PTR_ADD {ptr}, {constant}")
        if dynamic:
            ty, value, stride = dynamic
            signed = "nusw" in flags or "inbounds" in flags
            unsigned = "nuw" in flags
            if "i64" not in ty:
                value = emit(re.sub(r"i\d+", "i64", ty), "G_SEXT "+value)
            if not ty.startswith("<"):
                value = splat(wide, value)
            if stride != 1:
                mul = ("nuw " if unsigned else "") + ("nsw " if signed else "")
                scale = splat(wide, f"i64 {stride}")
                value = emit(wide, f"{mul}G_MUL {value}, {scale}")
            ptr = emit(result, f"{flags}G_PTR_ADD {ptr}, {value}")
        return result, ptr

    if re.fullmatch(r"[\w.]+:", lines[0]):
        lines = lines[1:]
    check(lines, "empty IR body")
    for line in lines[:-1]:
        lhs, eq, rhs = line.partition(" = ")
        check(eq and re.fullmatch(REGISTER, lhs) and lhs not in values, "expected SSA definition")
        if rhs.startswith("getelementptr "):
            values[lhs] = gep(rhs.removeprefix("getelementptr "))
        elif m := re.fullmatch(rf"(zext|sext) ({TY}) ({REGISTER}) to ({TY})", rhs):
            op, src, x, dst = m.groups()
            check("i32" in src and dst == src.replace("i32", "i64"), "expected i32 to i64 extension")
            values[lhs] = dst, emit(dst, f"G_{op.upper()} {operand(src, x)}")
        elif m := re.fullmatch(rf"(add|sub|mul|and|or|xor|shl|ashr|lshr) ((?:(?:nsw|nuw|exact|disjoint) )*)({TY}) ([^,]+), (.+)", rhs):
            op, flags, ty, a, b = m.groups()
            check("ptr" not in ty, "integer operation on pointer")
            values[lhs] = ty, emit(ty, f"{flags}G_{op.upper()} {operand(ty,a)}, {operand(ty,b)}")
        else:
            raise Unsupported("unsupported LLVM IR " + rhs)
    m = re.fullmatch(rf"ret ({TY}) ({REGISTER})", lines[-1])
    check(m and m[1] == ret, "expected matching return")
    return "\n".join([*code, "ret "+operand(*m.groups())])+"\n"
