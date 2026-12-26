"""Read a pure scalar or vector SSA rewrite. Lean checks the resulting typed DAG."""
from collections import deque
import json
import re

import fixed_point
from families import OPERATIONS, modeled
from float_format import DOUBLE, HALF, SINGLE
from worker import call, canonical, evaluate_encoded, evaluation_purpose, unique


class Invalid(ValueError):
    pass


class Unsupported(ValueError):
    pass


def expect(condition, message):
    if not condition:
        raise Invalid(message)


def invalid_number(value):
    raise Invalid(f"invalid JSON number {value}")


def parse(text):
    try:
        return json.loads(text, object_pairs_hook=unique, parse_float=invalid_number,
                          parse_constant=invalid_number)
    except (ValueError, RecursionError) as e:
        raise Invalid(str(e)) from e


def array(value, size=None):
    expect(type(value) is list and (size is None or len(value) == size),
           f"expected array of length {size}" if size is not None else "expected array")
    return value


REGISTER = r"%(?:[a-zA-Z_][a-zA-Z_0-9]*|0|[1-9][0-9]*)"
TYPE = r"(bf16|p[0-9]+|s1024|[isf][1-9][0-9]{0,2}|<[^<>]+>)"


def pointer(t):
    return t in ("p0", "p8") or t.endswith("p0>")


def shape(text):
    if text == "p8":
        return 128
    if text == "bf16":
        return text
    if text == "s1024":
        return 1024
    if text.startswith("p"):
        if text != "p0":
            raise Unsupported("only integral 64-bit p0 pointers")
        return 64
    if text.startswith("f") and text not in ("f16", "f32", "f64", "f128"):
        raise Unsupported("unsupported floating-point type " + text)
    if not text.startswith("<"):
        return width(int(text[1:]))
    m = re.fullmatch(r"<(vscale\s+x\s+)?([1-9][0-9]{0,2})\s+x\s+(bf16|s1024|[isf][1-9][0-9]{0,2}|p[0-9]+)>", text)
    expect(m, "invalid vector type")
    if m[3].startswith("f") and m[3] not in ("f16","f32","f64"):
        raise Unsupported("expected binary16, binary32 or binary64 lanes")
    if m[3] == "p8":
        raise Unsupported("vector buffer resource pointers")
    n = int(m[2])
    if m[1]:
        if n > 64:
            raise Unsupported("expected scalable factor up to 64")
        return f"vscale x {n}", shape(m[3])
    if not 2 <= n <= 64:
        raise Unsupported("expected 2 to 64 lanes")
    return n, shape(m[3])


def bindings(text):
    result = []
    for item in text.split(","):
        match = re.fullmatch(rf"({REGISTER}):_\({TYPE}\)", item.strip())
        expect(match, f"expected typed register, got {item.strip()}")
        result.append((match[1], match[2]))
    return result


def bit_pattern(w, text):
    expect(re.fullmatch(r"0x[0-9a-fA-F]{1,64}|-?[0-9]{1,78}", text),
           f"expected integer, got {text}")
    value = int(text, 16 if text.startswith("0x") else 10)
    expect(-(1 << (w-1)) <= value < 1 << w, f"integer out of range for i{w}")
    return f"{value % (1 << w):0{(w+3)//4}x}"


def literal(text):
    match = re.fullmatch(r"i([1-9][0-9]{0,2})\s+(\S+)", text)
    expect(match, f"expected typed integer or register, got {text}")
    w = width(int(match[1]))
    if w == 1 and match[2] in ("true", "false"):
        return ["lit", 1, "1" if match[2] == "true" else "0"]
    return ["lit", w, bit_pattern(w, match[2])]


USE = rf"({REGISTER})(?:\({TYPE}\))?"
FIELD = re.compile(r"(KnownBits|SignBits|IsKnownNeverZero|FPClasses|SignBitKnown):\s*(\([^()]*\)|\S+)(?:\s+|$)")
FP_CLASSES = dict(snan=1, qnan=2, ninf=4, nnorm=8, nsub=16, nzero=32,
                  pzero=64, psub=128, pnorm=256, pinf=512, nan=3, inf=516,
                  zero=96, sub=144, norm=264, all=1023, none=0)
GUARD_ARITY = dict(defined=1, zero=1, ones=1, nonzero=1, powerof2=1,
                   ranges=2, signbits=2, signbit=2, fpclasses=2, align=2, required=2,
                   knownbits=2, ult=2, masks=3, srange=3, urange=3, udivfits=3, sdivfits=3)
MAX_GUARDS = 256


def printer_fields(text):
    fields = {}
    while text:
        match = FIELD.match(text)
        expect(match, "invalid value tracking field")
        key, value = match.groups()
        expect(key not in fields, "duplicate " + key)
        fields[key] = value
        text = text[match.end():]
    return fields


def printer_guards(x, text):
    for key, value in printer_fields(text).items():
        if key == "KnownBits":
            expect(re.fullmatch("[01?]+", value), "invalid KnownBits")
            yield ["knownbits", x, value]
        elif key == "SignBits":
            expect(re.fullmatch("[1-9][0-9]*", value), "invalid SignBits")
            yield ["signbits", x, value]
        elif key == "IsKnownNeverZero":
            expect(value in ("0","1"), "invalid IsKnownNeverZero")
            if value == "1":
                yield ["nonzero", x]
        elif key == "SignBitKnown":
            expect(value in ("0","1","?"), "invalid SignBitKnown")
            if value != "?":
                yield ["signbit", x, value]
        else:
            expect(value.startswith("(") and value.endswith(")"), "expected FPClasses list")
            names = value[1:-1].split()
            expect(names and ("none" not in names or names == ["none"]), "invalid FPClasses")
            mask = 0
            for name in names:
                expect(name in FP_CLASSES and not mask & FP_CLASSES[name], "invalid FPClass " + name)
                mask |= FP_CLASSES[name]
            if mask != 1023:
                yield ["fpclasses", x, str(mask)]


def conjunction(atoms):
    if len(atoms) > MAX_GUARDS:
        raise Unsupported(f"more than {MAX_GUARDS} scalar guards")
    result = atoms.pop() if atoms else ["true"]
    for atom in reversed(atoms):
        result = ["and", atom, result]
    return result


def known_masks(w, pattern):
    expect(type(pattern) is str and len(pattern) == w and re.fullmatch("[01?]+", pattern),
           f"expected {w} known bits (0, 1 or ?)")
    one = int(pattern.replace("?", "0"), 2)
    zero = int(pattern.replace("?", "1"), 2) ^ ((1 << w) - 1)
    return [f"{mask:0{(w+3)//4}x}" for mask in (zero, one)]


def precondition(terms, types):
    terms_parsed = []
    for term in terms:
        if match := re.fullmatch(rf"({REGISTER})(?::[\w.]+)?(?:\({TYPE}\))?\s+(.+)", term):
            x, annotation, predicate = match.groups()
            expect(x in types, "unknown guard input")
            expect(not annotation or annotation.split() == types[x].split(), "guard type mismatch")
            if ":" in predicate:
                terms_parsed.extend(printer_guards(x, predicate))
                continue
            if kb := re.fullmatch(r"knownbits\s+([01?]+)", predicate):
                terms_parsed.append(["knownbits", x, kb[1]])
            else:
                expect(predicate in ("defined","zero","ones","nonzero","powerof2"), "expected guard predicate")
                terms_parsed.append([predicate, x])
        else:
            match = re.fullmatch(r"(isPowerOf2|[a-z][a-z0-9]*)\(([^()]*)\)", term)
            expect(match, "expected guard predicate")
            terms_parsed.append([match[1], *(a.strip() for a in match[2].split(","))])
    predicates = []
    known = {}
    for op, *args in terms_parsed:
        if op == "isPowerOf2":
            op = "powerof2"
        if op == "ranges":
            expect(len(args) >= 3 and len(args) % 2 == 1, "expected range pairs")
            args = [args[0], args[1:]]
        if op == "fpclasses" and args[0] in types and "bf16" in types[args[0]]:
            raise Unsupported("bfloat class guard")
        if op in GUARD_ARITY:
            array(args, GUARD_ARITY[op])
        if op in ("signbits", "signbit", "fpclasses"):
            expect(re.fullmatch("[0-9]{1,4}", args[1]), "expected number")
            args[1] = int(args[1])
            if op == "signbit":
                expect(args[1] <= 1, "expected sign bit")
                args[1] = bool(args[1])
        if op in ("align", "urange", "srange", "ranges"):
            x = args[0]
            expect(x in types, "unknown guard input")
            w = shape(types[x])
            w = w[1] if isinstance(w, tuple) else w
            if w == "bf16":
                raise Unsupported("bf16 guard")
            if op == "ranges":
                args[1] = [bit_pattern(w, a) for a in args[1]]
            elif op == "align":
                expect(re.fullmatch("0x[0-9a-fA-F]{1,65}|[1-9][0-9]{0,77}", args[1]), "invalid alignment")
                n = int(args[1], 0)
                expect(0 < n <= 1 << w and n & (n-1) == 0, "expected power-of-two alignment")
                args[1] = bit_pattern(w, str(n-1))
            else:
                lo, hi = [bit_pattern(w, a) for a in args[1:]]
                if op == "urange":
                    expect(not any(a.startswith("-") for a in args[1:]), "unsigned bound")
                else:
                    expect(all(a.startswith("0x") or int(a) < 1 << (w-1) for a in args[1:]), "signed bound")
                args[1:] = lo, hi
        if op == "knownbits":
            x, pattern = array(args, 2)
            if x in known:
                expect(known[x] == pattern, f"inconsistent KnownBits for {x}")
                continue
            known[x] = pattern
        if op in ("udivfits", "sdivfits"):
            _, _, k = array(args, 3)
            expect(re.fullmatch("[1-9][0-9]{0,2}", k), "division width")
            args[2] = int(k)
        if op == "required":
            x, mask = array(args, 2)
            expect(x in types, "unknown guard input")
            if "bf16" in types[x]:
                raise Unsupported("bf16 guard")
            w = shape(types[x])
            args[1] = bit_pattern(w[1] if isinstance(w, tuple) else w, mask)
        if op == "masks":
            _, _, polarity = array(args, 3)
            expect(polarity in ("true", "false"), "mask polarity")
            args[2] = polarity == "true"
        predicates.append([op, *args])
    return conjunction(predicates)


AARCH64 = "aarch64-unknown-linux-gnu generic ieee-preserve"
GFX1100 = "amdgcn-amd-amdhsa gfx1100 ieee-preserve"
INTRINSIC = "G_INTRINSIC:" + GFX1100.replace(" ", ":") + ":llvm.amdgcn."


FLAGS = {
    "nnan": {"G_FMINNUM", "G_FABS", "G_FNEG", "G_FPEXT", "G_FPTRUNC"},
    "ninf": {"G_FABS", "G_FNEG", "G_FPEXT", "G_FPTRUNC"},
    "nuw": {"G_ADD", "G_SUB", "G_MUL", "G_SHL", "G_TRUNC", "G_PTR_ADD"},
    "nsw": {"G_ADD", "G_SUB", "G_MUL", "G_SHL", "G_TRUNC"},
    "nusw": {"G_PTR_ADD"},
    "inbounds": {"G_PTR_ADD"},
    "exact": {"G_SDIV", "G_UDIV", "G_ASHR", "G_LSHR"},
    "disjoint": {"G_OR"},
    "nneg": {"G_ZEXT", "G_UITOFP"},
    "samesign": {"G_ICMP"},
}
# A family can state a flag of its operations.
for _op in OPERATIONS.values():
    for _flag in _op.flags or ():
        FLAGS.setdefault(_flag, set()).add(_op.name)
# These flags are legal on their operations and have no meaning for the value (`family.Operation.hints`).
HINTS = {}
for _op in OPERATIONS.values():
    for _flag in _op.hints:
        HINTS.setdefault(_flag, set()).add(_op.name)


ASSERTIONS = {"G_ASSERT_ZEXT", "G_ASSERT_SEXT", "G_ASSERT_ALIGN"}
POINTER_OPS = {"G_PTR_ADD", "G_PTRMASK", "G_INTTOPTR", "G_PTRTOINT"}
COPIES = {"COPY", "G_CONSTANT_FOLD_BARRIER", "G_BITCAST"}


# Repeated type indices in GenericOpcodes.td. Widths and lane counts are
# checked by the lowerer, but it erases the distinction between iN and fN.
SAME_TYPE = {"G_" + op for op in """
ADD SUB MUL SDIV UDIV SREM UREM SDIVREM UDIVREM AND OR XOR ABS
SMAX SMIN UMAX UMIN UAVGFLOOR UAVGCEIL SAVGFLOOR SAVGCEIL ABDS ABDU
PEXT PDEP CLMUL CLMULH CLMULR UMULH SMULH UADDSAT SADDSAT USUBSAT SSUBSAT
BSWAP BITREVERSE SEXT_INREG FREEZE CONSTANT_FOLD_BARRIER FNEG FABS
FADD FSUB FMUL FDIV FMINNUM FMAXNUM
""".split()}
SAME_FIRST = {"G_" + op for op in """
SHL LSHR ASHR ROTL ROTR USHLSAT SSHLSAT FCOPYSIGN INSERT INSERT_VECTOR_ELT
FLDEXP
""".split()}


def element(t):
    return t.rstrip(">").split()[-1]


def compatible(a, b):
    # LLT any-scalar is compatible with either kind. Shape and width are
    # checked separately, including for live-outs.
    return a == b or a.startswith("s") or b.startswith("s")


def vector_index_width(arch):
    # MachineVerifier checks getVectorIdxWidth. AArch64 uses i64 even for ILP32.
    if arch in ("aarch64", "aarch64_be", "aarch64_32", "arm64", "arm64_32", "arm64e"):
        return 64
    if re.fullmatch(r"amdgcn|amdgpu(?:[0-9]+(?:\.[0-9]+)?)?|r600", arch):
        return 32
    return None


def check_vector_index(triple, ty):
    arch = triple.partition("-")[0]
    width = vector_index_width(arch)
    if width is not None and not re.fullmatch(rf"[isf]{width}", ty):
        raise Unsupported(f"expected {width}-bit vector index for {arch}")


def assertion_size(op, ty, text):
    expect(re.fullmatch("[1-9][0-9]{0,18}", text), "invalid assertion immediate")
    n = int(text)
    w = ty[1] if isinstance(ty, tuple) else ty
    expect(isinstance(w, int), "unsupported assertion type")
    if op == "G_ASSERT_ALIGN":
        expect(n & (n-1) == 0 and n <= 1 << w and n < 1 << 63, "invalid alignment")
    else:
        expect(n < w, "invalid extension size")
    return n, w


UNNAMED = "fp-format-unknown: a 16-bit type without a format"
# The other operations with one format -> True if the result has it, and False if the operands have it.
ONE_FORMAT = {"G_SITOFP": True, "G_UITOFP": True, **dict.fromkeys(
    ("G_FPTOSI", "G_FPTOUI", "G_FPTOSI_SAT", "G_FPTOUI_SAT", "G_FCMP", "G_IS_FPCLASS"), False)}


def require_formats(text):
    """Refuse a statement of a user in which a 16-bit type of a floating-point value names no format.

    A statement of a region has no such name either. There the graph has the format (families/floats.py), so `read_rewrite` accepts
    the text.
    """
    found = []
    try:
        parse_text(text, unnamed=found)
    except (Invalid, Unsupported):
        return      # `read_rewrite` gives the reason, or the text is no list of instructions.
    if found:
        raise Unsupported(UNNAMED)


def check_types(op, defs, args, types):
    op = op.partition(":")[0]
    dst = defs[0][1]
    if op in ("G_FPEXT", "G_FPTRUNC") and any(element(t) in ("s16", "i16") for t in (*types, dst)):
        # `f16` and `bf16` have this width. The operation does not say which one it is.
        raise Unsupported(UNNAMED)
    if op == "G_BITCAST":
        expect(len(defs) == len(types) == 1 and dst.split() != types[0].split(),
               "bitcast must change the type")
        return

    # Inline literals carry raw bits. Like sN, they have no specific kind.
    def same(ts):
        if ts:
            expect(all(compatible(ts[0], t) for t in ts), "type mismatch in " + op)

    results = [element(t) for _,t in defs]
    args = [element(t) if arg.startswith("%") else "s" for arg,t in zip(args, types, strict=True)]
    if op in ("G_UMULL","G_SMULL"):
        # MachineVerifier requires explicit integer kinds on dst and src1.
        expect(len(types) == 2 and results[0].startswith("i") and
               element(types[0]).startswith("i"), "expected integer type for " + op)
        # A literal in src1 supplies the required integer kind too.
        same([element(t) for t in types])
    elif op in ("G_INTTOPTR","G_PTRTOINT","G_PTRMASK","G_ANYEXT"):
        expect(not any(t.startswith(("f","bf")) for t in results + args),
               "expected integer type for " + op)
    elif op == "COPY" or op in SAME_TYPE or op in ASSERTIONS:
        same(results + args)
    elif op in SAME_FIRST:
        same(results + args[:1])
    elif op in MULFIX:
        expect(not dst.startswith("<"), "vector fixed-point multiplication")
        same(results + args)
    elif op in ("G_FSHL","G_FSHR") or op in DIVFIX:
        same(results + args[:2])
    elif op == "G_FFREXP":
        same(results[:1] + args)
    elif op in ("G_UBFX","G_SBFX"):
        expect(not dst.startswith("<"), "vector bitfield extraction")
        same(results + args[:1])
        same(args[1:])
    elif op == "G_SELECT":
        same(results + args[1:])
    elif op in ("G_UADDO","G_SADDO","G_USUBO","G_SSUBO","G_UMULO","G_SMULO",
                "G_UADDE","G_SADDE","G_USUBE","G_SSUBE"):
        same(results[:1] + args[:2])
        same(results[1:] + args[2:])
    elif op in ("G_ICMP","G_FCMP","G_UCMP","G_SCMP","G_MERGE_VALUES",
                "G_BUILD_VECTOR_TRUNC","G_CONCAT_VECTORS"):
        same(args)
    elif op in ("G_BUILD_VECTOR","G_SHUFFLE_VECTOR"):
        same(args)
        same(results + args[:1])
    elif op == "G_UNMERGE_VALUES":
        same(results + (args if dst.startswith("<") else []))
    elif op in ("G_EXTRACT_SUBVECTOR","G_INSERT_SUBVECTOR"):
        same(results + args)


def check_pointers(op, defs, types):
    dst = pointer(defs[0][1])
    ps = [pointer(t) for t in types]
    if not any(pointer(t) for _,t in defs) and not any(ps) and op not in POINTER_OPS:
        return
    if "p8" in types or any(t == "p8" for _,t in defs):
        results = [t for _,t in defs]
        if op == "G_PTRMASK":
            valid = results == ["p8"] and types in (["p8","i48"], ["p8","s48"])
        elif op == "G_UNMERGE_VALUES":
            valid = types == ["p8"] and len(results) == 2 and all(
                t in ("i64","s64") for t in results)
        elif op == "G_MERGE_VALUES":
            valid = results == ["p8"] and len(types) == 2 and all(
                t in ("i64","s64") for t in types)
        elif op == "COPY":
            valid = results == types == ["p8"]
        else:
            raise Unsupported("buffer resource pointer operation " + op)
        expect(valid, "invalid p8 signature for " + op)
        return
    expect(len(defs) == 1, "pointer result count")
    if op in ("G_PTR_ADD", "G_PTRMASK"):
        valid = dst and ps == [True,False] and shape(types[1]) == shape(defs[0][1])
    elif op in ("G_INTTOPTR", "G_PTRTOINT"):
        valid = dst == (op == "G_INTTOPTR") and ps == [not dst]
    elif op == "G_BITCAST":
        # Equal-width integral pointer lanes preserve their representation.
        valid = (len(types) == 1 and ps == [not dst] and
                 {element(types[0]), element(defs[0][1])} in ({"p0", "i64"}, {"p0", "s64"}) and
                 types[0].startswith("<") and defs[0][1].startswith("<"))
    elif op.startswith("G_ASSERT_ALIGN:"):
        valid = dst and ps == [True]
    elif op.startswith("G_ICMP:"):
        valid = not dst and ps == [True,True]
    elif op == "G_SELECT":
        valid = dst and ps == [False,True,True]
    elif op == "G_EXTRACT_VECTOR_ELT":
        valid = dst and ps == [True,False]
    elif op == "G_INSERT_VECTOR_ELT":
        valid = dst and ps == [True,True,False]
    elif op in ("G_SPLAT_VECTOR","G_BUILD_VECTOR","G_CONCAT_VECTORS","COPY",
                "G_CONSTANT_FOLD_BARRIER") or op.startswith("G_SHUFFLE_VECTOR:"):
        valid = dst and all(ps)
    else:
        valid = False
    expect(valid, "invalid pointer signature for " + op)


def parse_side(lines, inputs, profile, *, infer=False, guards=None, unnamed=None, fp_select=False):
    # Map every named result to the existing instruction/slot representation.
    registers = {x: (x, t) for x, t in inputs.items()}
    count = 0
    unused = set()
    statements = []

    def operand(text):
        if not text.startswith("%"):
            return literal(text), text.split()[0]
        match = re.fullmatch(rf"{USE}(?:\s+(.+))?", text)
        expect(match, f"invalid register {text}")
        x, annotation, pattern = match.groups()
        if infer and x not in registers:
            expect(annotation, f"missing type on first use of {x}")
            inputs[x] = annotation
            registers[x] = (x, annotation)
        expect(x in registers, f"unknown register {text}")
        if pattern:
            expect(guards is not None and x in inputs, "analysis requires a source live-in")
            guards.append(f"{x} {pattern}")
        ref, t = registers[x]
        expect(not annotation or annotation.split() == t.split(), f"inconsistent type for {text}")
        unused.discard(ref.partition(".")[0] if isinstance(ref, str) else x)
        return ref, t

    while lines:
        number, line = lines.popleft()
        if line.startswith("ret "):
            items = [item.strip() for item in line[4:].split(",")]
            outputs = [operand(item) for item in items]
            expect(not unused, "dead definition")
            ptrs = {t for _,t in registers.values() if pointer(t)}
            if any(profile == AARCH64 or (t == "p8") != bool(profile) for t in ptrs):
                raise Unsupported("pointer layout for target profile")
            kinds = [element(t) if item.startswith("%") else "s"
                     for item, (_, t) in zip(items, outputs, strict=True)]
            return statements, [r for r,_ in outputs], kinds, "p8" in ptrs
        count += 1
        if count > 64:
            raise Unsupported("too many instructions")
        lhs, sep, rhs = line.partition("=")
        expect(sep, f"line {number} expected assignment or ret")
        bank = None
        if profile == AARCH64 and (m := re.fullmatch(rf"({REGISTER}):(gpr64all|fpr64)", lhs.strip())):
            bank = m[2]
            lhs = m[1] + ":_(i64)"
        defs = bindings(lhs)
        expect(len(defs) <= 64, "too many instruction results")
        widths = [shape(t) for _, t in defs]
        base = defs[0][0]
        parts = rhs.split(None, 1)
        if bank and parts[0] not in ("COPY", "SQADDv1i64"):
            raise Unsupported("unmodeled register bank instruction")
        if parts == ["G_IMPLICIT_DEF"]:
            expect(len(defs) == 1 and not pointer(defs[0][1]), "implicit definition")
            expect(base not in registers, "duplicate definition")
            registers[base] = (base, defs[0][1])
            statements.append([base, parts[0], widths, []])
            unused.add(base)
            continue
        expect(len(parts) == 2, f"line {number} expected opcode and operands")
        op, arguments = parts
        flags = set()
        while op in FLAGS or op in HINTS:
            expect(op not in flags, f"duplicate flag {op}")
            flags.add(op)
            op, arguments = array(arguments.split(None, 1), 2)
        if fp_select and op == "nsz" and arguments.startswith("G_SELECT "):
            op, arguments = "nsz G_SELECT", arguments[9:]
        if op in ("nsz", "arcp", "contract", "afn", "reassoc", "nofpexcept"):
            raise Unsupported("unmodeled floating-point flag " + op)
        for flag in flags:
            expect(op in FLAGS.get(flag, HINTS.get(flag)), f"invalid flag {flag} on {op}")
        flags -= HINTS.keys()
        if "inbounds" in flags:
            flags.add("nusw")
        expect(op not in ("require", "within"), "reserved opcode")
        if op == "G_CONSTANT":
            expect(not pointer(defs[0][1]), "use G_INTTOPTR for integer addresses")
            value = literal(arguments)
            expect(len(defs) == 1 and widths[0] == value[1], "constant width mismatch")
            refs = [value]
        else:
            args = [a.strip() for a in arguments.split(",")]
            if op in DIVFIX:
                expect(len(args) == 3, "expected fixed division operands and scale")
                if re.fullmatch("[0-9]+", args[2]):
                    args[2] = "i32 " + args[2]
            elif op in MULFIX:
                expect(len(args) == 3 and re.fullmatch(OPERATIONS[op].immediate.pattern, args[2]),
                       "expected fixed multiplication operands and scale")
                op += ":" + args.pop()
                if not fixed_point.exact(op):
                    raise Unsupported("rounding direction of " + op)
            elif op.partition(":")[0] in MULFIX:
                raise Invalid("expected a separate scale")
            elif op == "G_SHUFFLE_VECTOR":
                mask = re.fullmatch(r"shufflemask\(([^()]*)\)", ",".join(args[2:]))
                expect(mask, "expected constant shufflemask")
                indices = [a.strip() for a in mask[1].split(",")]
                expect(all(re.fullmatch("[0-9]{1,3}|undef", i) for i in indices), "invalid shuffle")
                op += ":" + ".".join(indices)
                args = args[:2]
            elif op.startswith("G_SHUFFLE_VECTOR:"):
                raise Invalid("expected G_SHUFFLE_VECTOR with shufflemask")
            elif op in ("G_INTRINSIC", "G_INTRINSIC_CONVERGENT"):
                match = re.fullmatch(r"intrinsic\(@(llvm\.[a-z0-9_.]+)\)", args.pop(0))
                expect(match, "expected intrinsic(@llvm.name)")
                expect(profile, "missing target declaration")
                if match[1] == "llvm.amdgcn.readfirstlane" and op != "G_INTRINSIC_CONVERGENT":
                    raise Unsupported("llvm.amdgcn.readfirstlane requires G_INTRINSIC_CONVERGENT")
                if op == "G_INTRINSIC_CONVERGENT" and (
                        profile != GFX1100 or match[1] != "llvm.amdgcn.readfirstlane"):
                    raise Unsupported("unmodeled convergent intrinsic")
                if match[1] in ("llvm.amdgcn.cvt.pk.fp8.f32", "llvm.amdgcn.cvt.pk.bf8.f32"):
                    if len(args) == 4 and args[-1] in ("0", "-1", "1"):
                        args[-1] = "i32 " + args[-1]
                op += ":" + profile.replace(" ", ":") + ":" + match[1]
            elif op.startswith(("G_INTRINSIC:", "G_INTRINSIC_CONVERGENT:")):
                raise Invalid("expected G_INTRINSIC intrinsic(@llvm.name)")
            elif op in ("G_ICMP", "G_FCMP"):
                kind = "intpred" if op == "G_ICMP" else "floatpred"
                pred = re.fullmatch(rf"{kind}\(([a-z]+)\)", args.pop(0))
                expect(pred, f"expected {kind} predicate")
                op += ":" + pred[1]
            elif op in ASSERTIONS:
                # The operand can be a literal: a statement with facts writes the value of a constant register (region_facts.py).
                expect(len(args) == 2 and len(defs) == 1, "invalid assertion")
                n, _ = assertion_size(op, widths[0], args.pop())
                op += ":" + str(n)
            elif op.partition(":")[0] in ASSERTIONS:
                raise Invalid("expected a separate assertion immediate")
            elif op in ("G_INSERT", "G_EXTRACT", "G_SEXT_INREG", "G_IS_FPCLASS"):
                op += ":" + args.pop()
            elif op in ("G_EXTRACT_SUBVECTOR", "G_INSERT_SUBVECTOR"):
                index = args.pop()
                expect(re.fullmatch("[0-9]{1,3}", index), "expected subvector index")
                op += ":" + index
            elif op.startswith(("G_INSERT_SUBVECTOR:", "G_EXTRACT_SUBVECTOR:")):
                raise Invalid("expected a separate subvector index")
            elif op in ("G_VASHR", "G_VLSHR"):
                raise Unsupported("AArch64-specific " + op)
            elif op in EXPANDED and (immediate := EXPANDED[op].immediate):
                expect(args, "invalid immediate of " + op)
                match = re.fullmatch(immediate.pattern, args.pop(0 if immediate.place == "first" else -1))
                expect(match, "invalid immediate of " + op)
                op += ":" + match[1]
            operands = [operand(a) for a in args]
            types = [t for _,t in operands]
            if profile and op in ("G_EXTRACT_VECTOR_ELT", "G_INSERT_VECTOR_ELT"):
                check_vector_index(profile.split()[0], types[-1])
            check_types(op, defs, args, types)
            if unnamed is not None and (result := ONE_FORMAT.get(op.partition(":")[0])) is not None and any(
                    element(t) in ("s16", "i16") for t in ([defs[0][1]] if result else types)):
                unnamed.append(op)
            check_pointers(op, defs, types)
            op = " ".join([*(f for f in FLAGS if f in flags), op])
            if bank:
                op = bank + " " + op
            # The scale zero gives an exact product, so the rounding direction is not a choice.
            up = [["lit", 1, "0"]] if op.partition(":")[0] in MULFIX else []
            statements.append([base, op, widths, [r for r,_ in operands] + up])
            refs = [base if i == 0 else f"{base}.{i}" for i in range(len(defs))]
        unused.add(base)
        for (x, t), ref in zip(defs, refs, strict=True):
            expect(x not in registers, f"duplicate definition {x}")
            registers[x] = (ref, t)
    raise Invalid("missing ret")


# The first line of a statement whose divisions can trap. `integration/traps.py` gives its meaning.
UNDEFINED = "undefined division"
# The next line of a statement with premises: `given N`. The first N values of the source `ret` are
# conditions of the context, and the target has `i1 true` in their place (`integration/traps.py`).
GIVEN = re.compile(r"given ([1-9][0-9]?)")
# The next line of a statement with an operation that has no result for some operands. The statement gives poison
# there. LLVM does not say that, so only `integration/region_partial.py` can use such a statement for a verdict. A text
# without this line is unsupported, and `verify.py` and strict replay refuse one that a user gives.
PARTIAL = "partial results"


def is_partial(op, args):
    """A bit field with an operand from a register, a fixed-point product without saturation, or a wide truth value."""
    return op == "TRUTH" or op in ("G_SBFX", "G_UBFX") and any(type(a) is not list or a[0] != "lit" for a in args[1:]) or \
        fixed_point.exact(op) and not fixed_point.parse(op)[2]


def statement_lines(text):
    stripped = (line.partition(";")[0].strip().expandtabs() for line in text.splitlines())
    return deque((i, line) for i, line in enumerate(stripped, 1) if line)


def take_header(lines):
    """Remove the lines `undefined division`, `partial results` and `given N` from the front, in this order.

    Return if the first is there, if the second is there, and N or 0.
    """
    trapping = bool(lines) and lines[0][1] == UNDEFINED
    if trapping:
        lines.popleft()
    partial = bool(lines) and lines[0][1] == PARTIAL
    if partial:
        lines.popleft()
    given = GIVEN.fullmatch(lines[0][1]) if lines else None
    if given:
        lines.popleft()
    return trapping, partial, int(given[1]) if given else 0


def header(text):
    """`take_header` for a text as `parse_text` reads it."""
    lines = statement_lines(text)
    if lines and lines[0][1].startswith("target "):
        lines.popleft()
    return take_header(lines)


def conditions(text):
    """The line `undefined division` and N of `given N`. With one of them, the two directions have different conditions."""
    trapping, _, given = header(text)
    return trapping, given


def partial_text(text):
    """True if `parse_text` reads the line `partial results` in the text."""
    return header(text)[1]


def parse_text(text, *, input_types=None, unnamed=None, fp_select=False):
    lines = statement_lines(text)
    profile = None
    if lines and lines[0][1].startswith("target "):
        triple, cpu, mode = array(lines.popleft()[1].split()[1:], 3)
        profile = " ".join((triple, cpu, mode))
        if profile not in (GFX1100, AARCH64):
            raise Unsupported("target " + profile)
    trapping, partial, given = take_header(lines)
    explicit = lines and lines[0][1].startswith("inputs ")
    declared = bindings(lines.popleft()[1][7:]) if explicit else []
    types = dict(declared)
    expect(len(types) == len(declared), "duplicate input")
    guards = []
    while lines and lines[0][1].startswith("pre "):
        guards.extend(t.strip() for t in lines.popleft()[1][4:].split("&&"))
    source, src, src_types, src_p8 = parse_side(lines, types, profile, infer=not explicit, guards=guards, unnamed=unnamed, fp_select=fp_select)
    if input_types is not None:
        input_types.update(types)
    inputs = [[x, shape(t)] for x, t in types.items()]
    condition = precondition(guards, types)
    expect(lines and lines.popleft()[1] == "=>", "expected => after source ret")
    target, dst, dst_types, dst_p8 = parse_side(lines, types, profile, unnamed=unnamed, fp_select=fp_select)
    expect(not lines, "unexpected text after target ret")
    expect(len(src) == len(dst), "different numbers of live-outs")
    for a, b in zip(src_types, dst_types, strict=True):
        expect(pointer(a) == pointer(b) and compatible(a, b), "live-out type mismatch")
    pointers = [x for x,t in types.items() if pointer(t)]
    obj = dict(inputs=inputs, guard=condition, source=source, target=target,
                p8=src_p8 or dst_p8, pointers=pointers, pointer_outputs=[i for i,p in enumerate(src_types) if pointer(p)],
                outputs=[[s, t] for s, t in zip(src, dst, strict=True)])
    if profile == AARCH64:
        obj["profile"] = profile
    if trapping:
        obj["trapping"] = True
    if given:
        obj["given"] = given
    if partial:
        obj["partial"] = True
    return obj


def name(value, expanded=False):
    pattern = REGISTER + (r"(?:\.(?:lo|hi))?(?:\[[0-9]+\])?" if expanded else "")
    expect(type(value) is str and re.fullmatch(pattern, value),
           "expected SSA name")
    return value


def width(w):
    expect(type(w) is int and w > 0, "expected positive integer width")
    if w > 256:
        raise Unsupported("width above 256")
    return w


def bits(w, s):
    expect(type(s) is str and len(s) == (w+3)//4 and re.fullmatch("[0-9a-f]+", s)
           and int(s, 16) < 1 << w, f"expected {w}-bit hexadecimal value")
    return s


def guard(g, inputs, limit=MAX_GUARDS, expanded=False):
    expect(array(g) and type(g[0]) is str, "expected guard")
    op, *args = g
    if op == "true":
        array(args, 0)
        return g
    if op == "and" and limit > 1:
        left, right = array(args, 2)
        return [op, guard(left, inputs, 1, expanded), guard(right, inputs, limit-1, expanded)]
    if op in ("udivfits", "sdivfits"):
        x, y, k = array(args, 3)
        expect(name(x, expanded) in inputs and name(y, expanded) in inputs, "division inputs")
        _, i, w = inputs[x]
        expect(inputs[y][2] == w and width(k) <= w, "division guard width")
        return [op, w, i, inputs[y][1], k]
    if op not in GUARD_ARITY:
        raise Unsupported("guard " + op)
    array(args, GUARD_ARITY[op])
    expect(name(args[0], expanded) in inputs, "unknown guard input")
    _, i, w = inputs[args[0]]
    result = [op, w, i]
    if op == "knownbits":
        result.extend(known_masks(w, args[1]))
    if op in ("required", "align"):
        result.append(bits(w, args[1]))
        if op == "align":
            mask = int(args[1], 16)
            expect(mask & (mask+1) == 0, "invalid alignment mask")
    if op == "signbits":
        expect(type(args[1]) is int and 1 <= args[1] <= w, "sign bit count")
        result.append(args[1])
    if op == "signbit":
        expect(type(args[1]) is bool, "sign bit")
        result.append(args[1])
    if op == "fpclasses":
        expect(type(args[1]) is int and 0 <= args[1] < 1024, "FP classes")
        if w not in (16, 32, 64):
            raise Unsupported("FP classes require binary16, binary32 or binary64")
        result.append(args[1])
    if op == "ranges":
        bounds = array(args[1])
        expect(bounds and len(bounds) % 2 == 0, "expected range pairs")
        result.append([bits(w, v) for v in bounds])
    if op in ("urange", "srange"):
        lo, hi = [bits(w, v) for v in args[1:]]
        sign = 1 << (w-1) if op == "srange" else 0
        expect(int(lo,16) ^ sign <= int(hi,16) ^ sign, "empty range")
        result.extend([lo,hi])
    if op in ("masks", "ult"):
        expect(name(args[1], expanded) in inputs, "unknown guard input")
        result.append(inputs[args[1]][1])
        if op == "masks":
            expect(type(args[2]) is bool, "mask polarity")
            result.append(args[2])
    return result


# integration/fixed_point.py has the names and the rule for an exact form, for this file and for families/fixedpoint.py.
DIVFIX = {op for op in fixed_point.NAMES if fixed_point.divides(op + ":0")}
MULFIX = set(fixed_point.NAMES) - DIVFIX
MINMAX3 = {"G_AMDGPU_"+op+"3": "G_"+op for op in ("SMIN", "SMAX", "UMIN", "UMAX")}
OPS = {"G_" + op for op in """
AND OR XOR ADD SUB MUL SDIV UDIV SREM UREM SDIVREM UDIVREM SMAX SMIN UMAX UMIN ABS SHL ASHR LSHR ROTL ROTR
UADDSAT SADDSAT USUBSAT SSUBSAT USHLSAT SSHLSAT UMULH SMULH SCMP UCMP
UAVGFLOOR UAVGCEIL SAVGFLOOR SAVGCEIL ABDS ABDU PEXT PDEP CLMUL CLMULH CLMULR
FSHL FSHR SBFX UBFX TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U
BSWAP BITREVERSE TRUNC ZEXT SEXT SELECT MERGE_VALUES UNMERGE_VALUES
UADDO SADDO USUBO SSUBO UMULO SMULO UADDE SADDE USUBE SSUBE
CTPOP CTLZ CTTZ CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON
FNEG FABS FCOPYSIGN ORC_B
""".split()}
OPS.update(op + ":0" for op in MULFIX)
OPS.update("G_ICMP:" + p for p in "eq ne slt sgt ult ugt sle sge ule uge".split())


CONVERSIONS = {"G_" + op for op in """
FPTOSI FPTOUI SITOFP UITOFP FPTOSI_SAT FPTOUI_SAT FPEXT FPTRUNC
""".split()}
OPS.update(CONVERSIONS)
# LangRef.md permits a set of NaN results of these operations.
RESIZES = ("G_FPEXT", "G_FPTRUNC")
# The operations that a family adds to local statements. GMIR/Decode.lean must read them too.
OPS.update(op.name for op in OPERATIONS.values() if op.syntax)
# These have no Lean expression of their own. The reader writes their nodes, as it does for flags, so Lean sees only these.
# An assertion has one reading here: the one of fixed.py.
EXPANDED = {name: op for name, op in OPERATIONS.items() if op.expand and name not in ASSERTIONS}


def check_conversion(op, ws, args, nodes):
    if len(ws) != 1 or len(args) != 1:
        raise Invalid("conversion signature")
    kind, i, slot = args[0]
    src = nodes[i][1][slot] if kind == "n" else i if kind == "lit" else slot
    if op in ("G_FPEXT","G_FPTRUNC","G_FPTOSI","G_FPTOUI","G_FPTOSI_SAT","G_FPTOUI_SAT"):
        if src not in (16,32,64) or (op in ("G_FPEXT","G_FPTRUNC") and ws[0] not in (16,32,64)):
            raise Unsupported("expected binary16, binary32 or binary64")
    elif src > 64 or ws[0] not in (16,32,64):
        raise Unsupported("expected at most 64 bits to binary16, binary32 or binary64")
    return src


def definition(side, a):
    """The name, the result slot, the operation, the widths and the operands of a reference. None for an input or a literal."""
    x, _, slot = a.partition(".") if type(a) is str else (None, "", "")
    return (x, int(slot or 0), *side[x]) if x in side else None


def never_nan(side, a):
    if type(a) is list:
        f = {16: HALF, 32: SINGLE, 64: DOUBLE}.get(a[1])
        return f is not None and not f.is_nan(int(a[2], 16))
    found = definition(side, a)
    return bool(found) and (found[2] in ("G_SITOFP", "G_UITOFP") or found[2] in RESIZES and never_nan(side, found[4][0]))


def nan_choices(side, a):
    """The conversions below `a` that can have a NaN operand, so LangRef.md permits a set of results. `side` maps a name to its row."""
    seen, todo, result = set(), [a], set()
    while todo:
        found = definition(side, todo.pop())
        if found and found[0] not in seen:
            x, _, op, _, args = found
            seen.add(x)
            todo += args
            if op in RESIZES and not never_nan(side, args[0]):
                result.add(x)
    return result


def by_name(rows):
    return {x: (op, ws, args) for x, op, ws, args in rows}


def more_results(source, target, outputs):
    """The target can have a NaN result that no execution of the source has, although each conversion has one value in the model.

    LangRef.md permits a set of NaN results of G_FPEXT and G_FPTRUNC, and two conversions of one value can have two results. The
    statement has one result, so its proof says nothing about the other results of the target. They are results of the source too
    if each output with such a conversion is the same term on both sides, and each source conversion gives its result to one
    target conversion only. The nodes of the DAG do not show this, because two equal conversions are one node. So this function
    reads the instructions. No other operation of `OPS` has a set of results.

    A premise has no such conversion (`traps.expand`). Without a premise, a source that is poison or traps for the result of the
    model is no problem: this execution is one of the source.
    """
    old, new = by_name(source), by_name(target)
    if not any(op in RESIZES for op, _, _ in new.values()):
        return False

    partner, same = {}, set()

    def match(a, b):
        s, t = definition(old, a), definition(new, b)
        if not s or not t:
            return not s and not t and a == b
        if s[2] == "require" != t[2]:
            # Without its condition the source is poison, and then each result of the target is right.
            return match(s[4][1], b)
        if (s[0], t[0]) not in same:
            if s[2:4] != t[2:4] or len(s[4]) != len(t[4]) or not all(map(match, s[4], t[4])):
                return False
            if s[2] in RESIZES and not never_nan(old, s[4][0]) and partner.setdefault(s[0], t[0]) != t[0]:
                return False
            same.add((s[0], t[0]))
        return s[1] == t[1]

    free = [bool(nan_choices(new, t)) for _, t in outputs]
    if not all(match(s, t) for (s, t), some in zip(outputs, free, strict=True) if some):
        return True
    # The other outputs have the results of the model, so they cannot read a conversion that follows the target.
    return any(nan_choices(old, s) & partner.keys() for (s, _), some in zip(outputs, free, strict=True) if not some)


def lower(text):
    names, dag, _ = read_rewrite(text)
    return names, dag


def read_rewrite(text, *, reverse=False):
    """Decode a statement. `reverse` gives the other direction of a text with `conditions`."""
    expect(not reverse or any(conditions(text)), "only a conditional statement has its own reverse encoding")
    expect(len(text.encode()) <= 65536, "rewrite too large")
    layout, trapping, partial = None, False, False
    if text.startswith("fp32 ieee\n"):
        import float_select
        return float_select.decode(text.split("\n", 1)[1])
    numeric_json = text.lstrip().startswith("{")
    if numeric_json:
        obj = parse(text)
    else:
        from models import match
        if text.lstrip().startswith(("stackpair ", "rvvcast ", "narrow ", "policy ", "select ", "asm ", "x86 ", "ds ", "mips ", "wave ", "stack ", "volatile ", "interleave ", "banks ")):
            kind = text.split(None, 1)[0]
            obj = {kind: [line.strip() for line in text.splitlines() if line.strip()]}
            if hit := match(obj):
                return [], dict(model=hit[0], mir=obj), None
            if kind in ("select", "policy"):
                raise Unsupported("unsupported or mismatched " + kind + " projection")
            if kind == "mips":
                raise Unsupported("unmodeled mips operation or mismatched target")
            if kind == "ds":
                raise Unsupported("unmodeled ds operation or mismatched target")
            if kind == "x86":
                raise Unsupported("unmodeled x86 operation or mismatched target")
            if kind == "asm":
                raise Unsupported("unmodeled asm operation or mismatched target")
            if kind == "interleave":
                raise Unsupported("unmodeled interleaved store or mismatched lane order")
            if kind == "banks":
                raise Unsupported("unmodeled register bank selection")
            if kind == "volatile":
                raise Unsupported("unmodeled volatile load decomposition")
            if kind == "stack":
                raise Unsupported("expected a captured stack pointer and matching restore")
            raise Unsupported("expected a wave-width SI_LOOP mask exit PHI")
        obj = parse_text(text)
        trapping, partial, given = obj.pop("trapping", False), obj.pop("partial", False), obj.pop("given", 0)
        types = [w for _,w in obj["inputs"]]
        types.extend(w for key in ("source","target") for _,_,ws,_ in obj[key] for w in ws)
        if any(isinstance(t, tuple) and t[1] == "bf16" for t in types):
            if obj["guard"] != ["true"]:
                raise Unsupported("bfloat vector guard")
            # Restrict bfloat lanes to representation changes. Never route
            # arithmetic on these lanes to binary16 semantics.
            def payload_width(t):
                if isinstance(t, tuple):
                    return t[0], payload_width(t[1])
                return 16 if t == "bf16" else t

            for x in obj["inputs"]:
                x[1] = payload_width(x[1])
            for _, op, ws, _ in obj["source"] + obj["target"]:
                # The integer producers may precede a truncation and a
                # payload bitcast. Never treat a bf16 addition as integer.
                producer = op in {"G_SPLAT_VECTOR", "G_ADD", "G_LSHR"} and all(
                    isinstance(t, tuple) and t[1] == 32 for t in ws)
                if not producer and op not in {
                        "G_BITCAST", "G_UNMERGE_VALUES", "G_MERGE_VALUES", "COPY", "G_CONCAT_VECTORS",
                        "G_TRUNC", "G_AND", "G_OR", "G_SHL", "G_ANYEXT", "G_IMPLICIT_DEF"}:
                    raise Unsupported("expected bit operations on bfloat lanes")
                ws[:] = map(payload_width, ws)
            types = list(map(payload_width, types))
        if hit := match(obj):
            expect(not trapping and not given, "division or premise statement of a model")
            return [x for x, _ in obj["inputs"]], dict(model=hit[0], mir=obj), None
        p8 = obj.pop("p8")
        if obj.get("profile") == AARCH64:
            raise Unsupported("unmodeled AArch64 rewrite")
        if "bf16" in types:
            raise Unsupported("unmodeled bf16 rewrite or missing payload premise")
        pointers, ptr_out = obj.pop("pointers"), obj.pop("pointer_outputs")
        ops = {op for key in ("source", "target") for _, op, _, _ in obj[key]}
        if any(isinstance(t, tuple) and isinstance(t[0], str) for t in types) and any(
                op.split()[-1] in RESIZES for op in ops):
            raise Unsupported("scalable FP conversion can share NaN choices across lanes")
        if "G_AMDGPU_FMED3" in ops or "nnan G_FMINNUM" in ops:
            raise Unsupported("unmodeled median or missing inner nnan")
        # The conditions of traps.py are about scalar integers. A vector is refused before `fixed.expand` hides it.
        if (trapping or given) and (pointers or ptr_out or any(isinstance(t, tuple) for t in types)):
            raise Unsupported(("division that can trap" if trapping else "premise") + " in a statement with vectors or pointers")
        frozen = "G_FREEZE" in ops
        if frozen:
            allowed = {"G_BITCAST", "G_LSHR", "G_SHL", "G_AND", "G_OR", "G_TRUNC", "G_FREEZE", "G_IMPLICIT_DEF", "COPY", "G_BUILD_VECTOR",
                       "G_UNMERGE_VALUES", "G_CONCAT_VECTORS", "G_SHUFFLE_VECTOR",
                       "G_SPLAT_VECTOR", "G_INSERT_VECTOR_ELT", "G_EXTRACT_VECTOR_ELT",
                       "G_INSERT_SUBVECTOR", "G_EXTRACT_SUBVECTOR"}
            if pointers or ptr_out or any(op.partition(":")[0] not in allowed for op in ops):
                raise Unsupported("unsupported freeze region")
        if not frozen and any((t[1] if isinstance(t, tuple) else t) > 256 for t in types):
            raise Unsupported("width above 256")
        if frozen or pointers or ptr_out or any(isinstance(w, tuple) for w in types) or any(
                " " in op or op.partition(":")[0] in ASSERTIONS or op in MINMAX3 or op in POINTER_OPS | COPIES | {"G_UMULL","G_SMULL","G_ANYEXT"}
                for key in ("source","target") for _,op,_,_ in obj[key]):
            from fixed import expand
            obj, layout = expand(obj, pointers, ptr_out)
            if p8:
                layout["pointer_layout"] = "p8:128:128:128:48"
            if frozen:
                from frozen import decode
                expect(not trapping and not given, "division or premise statement with G_FREEZE")
                return decode(obj, layout)
        if trapping or given:
            from traps import expand
            obj, layout = expand(obj, layout, trapping, given, reverse)
    expect(type(obj) is dict and obj.keys() == {"inputs","guard","source","target","outputs"},
           "expected inputs, guard, source, target and outputs")
    inputs = {}
    for i, binding in enumerate(array(obj["inputs"])):
        x, w = array(binding, 2)
        expect(name(x, layout) not in inputs, "duplicate input")
        inputs[x] = ["in", i, width(w)]
    if len(inputs) > 16 or len(array(obj["outputs"])) > 64:
        raise Unsupported("too many inputs or outputs")
    expect(obj["outputs"], "missing live-outs")
    nodes, indices = [], {}

    def side(key):
        definitions, emitted = {}, {}
        if len(array(obj[key])) > 64:
            raise Unsupported("too many instructions")
        for stmt in obj[key]:
            x, op, ws, args = array(stmt, 4)
            expect(name(x, layout) not in definitions and x not in inputs, "duplicate definition")
            expect(type(op) is str, "expected opcode")
            if op.partition(":")[0] in ("G_EXTRACT", "G_INSERT", "G_SEXT_INREG"):
                expect(re.fullmatch(r"G_[A-Z_]+:(0|[1-9][0-9]{0,2})", op), "invalid immediate")
            elif op.partition(":")[0] == "G_IS_FPCLASS":
                expect(re.fullmatch(r"G_IS_FPCLASS:(0|[1-9][0-9]{0,3})", op), "invalid class mask")
            elif op.startswith("G_FCMP:"):
                expect(re.fullmatch(r"G_FCMP:[a-z]+", op), "invalid comparison predicate")
            elif op.startswith(INTRINSIC):
                expect(re.fullmatch("[a-z0-9_.]+", op[len(INTRINSIC):]), "invalid intrinsic")
            elif op.partition(":")[0] in EXPANDED:
                expect(modeled(op), "invalid immediate")
            elif op not in OPS and not (layout and op in ("require", "within")):
                raise Unsupported(op)
            pieces = 64 if op == "G_MERGE_VALUES" else 8
            expect(array(ws) and len(ws) <= 64 and len(array(args)) <= pieces, "instruction shape")
            for w in ws:
                width(w)
            for a in args:
                if type(a) is not list:
                    expect(type(a) is str and (a in inputs or a.partition(".")[0] in definitions),
                           "undefined or forward reference")
            # `parse_side` writes this literal. An operand that can be poison would make an exact product poison.
            expect(not (op in OPS and op.partition(":")[0] in MULFIX) or args[2:] == [["lit", 1, "0"]], "rounding operand of " + op)
            if is_partial(op, args) and not partial:
                raise Unsupported("variable bitfield range" if op in ("G_SBFX", "G_UBFX") else "range of " + op)
            definitions[x] = (op, ws, args)

        def intern(node):
            k = canonical(node)
            if k not in indices:
                indices[k] = len(nodes)
                nodes.append(node)
            return indices[k]

        def expanded(op, ws, args):
            """The nodes of an operation with `expand`. An operand becomes a node when the tree reaches it."""
            kinds = [a[1] if type(a) is list else inputs[a][2] if a in inputs else
                     definitions[a.partition(".")[0]][1][int(a.partition(".")[2] or 0)] for a in args]
            name, _, extra = op.partition(":")
            decl = EXPANDED[name]
            expect(len(ws) == 1 and len(args) == decl.operands and decl.types(ws, kinds, extra), "invalid instruction signature")

            def emit(tree):
                if tree[0] == "in":
                    return ref(args[tree[1]])
                if tree[0] == "lit":
                    return list(tree)
                _, key, widths, slot, operands = tree
                return ["n", intern([key, widths, [emit(x) for x in operands]]), slot]
            return emit(decl.expand(ws[0], [("in", k, w) for k, w in enumerate(kinds)], extra))

        def ref(a):
            if type(a) is list:
                tag, w, lit = array(a, 3)
                expect(tag == "lit", "expected literal")
                return [tag, width(w), bits(w, lit)]
            expect(type(a) is str, "expected reference")
            x, sep, suffix = a.partition(".")
            if a in inputs:
                return inputs[a]
            expect(x in definitions and (not sep or re.fullmatch("0|[1-9][0-9]?", suffix)),
                   f"unknown value or invalid result slot {a}")
            op, ws, args = definitions[x]
            slot = int(suffix or 0)
            expect(slot < len(ws), f"invalid result slot {a}")
            if x not in emitted and op.partition(":")[0] in EXPANDED:
                emitted[x] = expanded(op, ws, args)
            elif x not in emitted:
                node = [op, ws, [ref(arg) for arg in args]]
                if op in CONVERSIONS:
                    src = check_conversion(op, ws, node[2], nodes)
                    if numeric_json and op in RESIZES and 16 in (src, ws[0]):
                        # The cast direction is known even when the 16-bit format is not.
                        expect(src < ws[0] if op == "G_FPEXT" else src > ws[0], "floating cast")
                        raise Unsupported("fp-format-unknown: JSON does not distinguish f16 from bf16")
                emitted[x] = intern(node)
            return emitted[x] if type(emitted[x]) is list else ["n", emitted[x], slot]
        return ref, definitions.keys(), emitted.keys()

    src, dst = side("source"), side("target")
    outputs = [[src[0](s), dst[0](t)] for s,t in (array(o, 2) for o in obj["outputs"])]
    condition = guard(obj["guard"], inputs, expanded=bool(layout))
    dag = dict(inputs=[a[2] for a in inputs.values()], guard=condition, nodes=nodes, outputs=outputs)
    # Validate even lanes hidden by a shuffle or extract. Keep only observable
    # nodes in the final proposition after checking every discarded operation.
    live = len(nodes)
    extra = []
    for ref, defs, used in (src, dst):
        if not layout:
            expect(used == defs, "dead definition")
        for x in defs:
            if x not in used:
                r = ref(x)
                extra.append([r,r])
    if len(nodes) > 64 or len(outputs) + len(extra) > 64:
        raise Unsupported("too many nodes or lane checks")
    if extra:
        validate(dict(dag, outputs=outputs+extra))
        del nodes[live:]
    validate(dag)
    if any(op in RESIZES for op, _, _ in nodes):
        source, target, outputs = obj["source"], obj["target"], obj["outputs"]
        # `traps.reverse` changes the outputs. So a trapping statement with such a conversion in its source has no reverse proof.
        back = [[["lit", 1, "1"] if trapping else t, s] for s, t in outputs]
        # `proof.py` gives no proof of a direction in this list.
        found = [d for d, more in (("forward", more_results(source, target, outputs)), ("reverse", more_results(target, source, back)))
                 if more]
        # Interning erases distinct executions of equal conversions. Bind their def-use
        # topology (including operand and result slots) without binding register names.
        def topology(rows, column):
            names = {name: i for i, (name, _) in enumerate(obj["inputs"])}
            def edge(value):
                if isinstance(value, list):
                    return value
                name, _, slot = value.partition(".")
                return [names[name], int(slot or 0)]
            steps = []
            for name, op, widths, args in rows:
                steps.append([op, widths, list(map(edge, args))])
                names[name] = len(names)
            return [steps, [edge(pair[column]) for pair in outputs]]
        layout = dict(layout or {}, conversionGraphs=[topology(source, 0), topology(target, 1)])
        if found:
            layout["moreResults"] = found
    return list(inputs), dag, layout


def validate(dag):
    """Check the typed decoder without constructing any environment."""
    result, = call("validate", [dict(dag=dag)])
    expect(checked(result) == {"status": "valid"}, "decoder response")


def evaluate(dag, row):
    """Evaluate one explicit assignment or witness."""
    result, = call("eval", [dict(dag=dag, inputs=row, purpose=evaluation_purpose(row))])
    return checked(result)


def checked(result):
    if "diagnostic" in result:
        reason = result["reason"]
        if reason in ("expression budget", "unsupported divisor", "unsupported intrinsic"):
            raise Unsupported(reason)
        # The CLI has already identified the opcode and checked profile limits.
        # A known opcode in the wrong overload can miss the binary decoder.
        if reason == "unsupported":
            raise Invalid("invalid instruction signature")
        raise Invalid(reason)
    return result


def group_inputs(names, values):
    result = {}
    for name, value in zip(names, values, strict=True):
        base, sep, _ = name.partition("[")
        if sep:
            result.setdefault(base, []).append(value)
        else:
            result[base] = value
    return result


def encode_inputs(names, dag, bindings):
    groups = group_inputs(names, names)
    expect(type(bindings) is dict and bindings.keys() == groups.keys(), "input bindings")
    flat = []
    for x, indices in groups.items():
        if isinstance(indices, list):
            flat.extend(array(bindings[x], len(indices)))
        else:
            flat.append(bindings[x])
    row = []
    for v,w in zip(flat, dag["inputs"], strict=True):
        if type(v) is str:
            v = [v] + ["0" * ((w+3)//4)] * 2
        if type(v) is list and len(v) == 2:
            v = [v[0], *known_masks(w, v[1])]
        value, zero, one = array(v, 3)
        if value != "poison":
            bits(w, value)
        row.append([value, bits(w, zero), bits(w, one)])
    return row


def evaluate_inputs(names, dag, layout, bindings):
    if not layout or "scalable" not in layout:
        row = encode_inputs(names, dag, bindings)
        return evaluate_encoded(bindings, [row], lambda: evaluate(dag, row))
    expect(type(bindings) is dict and bindings.keys() == set(names), "input bindings")
    factor = layout["scalable"]
    vectors = {x for x,n,_ in layout["inputs"] if n != 1}
    sizes = {len(array(bindings[x])) for x in vectors}
    expect(len(sizes) <= 1, "inconsistent scalable input lengths")
    count = sizes.pop() if sizes else factor
    expect(count and count % factor == 0, "expected a positive multiple of the scalable factor")
    if count > 256:
        raise Unsupported("more than 256 evaluation lanes")
    rows = [encode_inputs(names, dag, {x: v[i] if x in vectors else v for x,v in bindings.items()})
            for i in range(count)]

    def lanes():
        items = [dict(dag=dag, inputs=row, purpose=evaluation_purpose(row)) for row in rows]
        size = max(1, min(128, 250000 // (max(len(canonical(item)) for item in items) + 1)))
        return [checked(reply) for i in range(0, len(rows), size) for reply in call("eval", items[i:i+size])]
    results = evaluate_encoded(bindings, rows, lanes)
    return dict(vscale=count//factor, guard=all(r["guard"] for r in results),
                refines=all(r["refines"] for r in results),
                outputs=[r["outputs"][j] for j in range(len(dag["outputs"])) for r in results])


def replay_input(names, dag, witness, bindings, observe):
    """Bind the recorded assignment or its validated scalable lane projection."""
    row = encode_inputs(names, dag, bindings)
    return evaluate_encoded(witness, [row], lambda: observe(dag, row))
