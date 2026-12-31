"""The probes of the opcode support table: one fixed, hand-written form for each opcode family and representative type.

A probe is one instruction with its operands. The same instruction lines go to both product paths:

- rewrite path: `rewrite` makes a file for `gmir verify` with the instruction on both sides,
- function path: `function` makes one side of a pair for `gmir diff`. `gmir diff` makes no proof for equal functions. So the
  two sides also differ in a calculation that does not use the instruction: the same three operations on constants have a
  different order.

The mutant of a probe has a wrong second side: the first result of the instruction is changed by `flip`, or the probe gives
its own wrong side. Each value here is a constant of this file. Nothing is sampled.
"""
from dataclasses import dataclass, replace
import re

BOTH = ("rewrite", "function")
FUNCTION, REWRITE = ("function",), ("rewrite",)
V4, V4H, V4B, V4F, V2D = "<4 x i32>", "<4 x i16>", "<4 x i1>", "<4 x f32>", "<2 x i64>"
V16B, V16, V8D = "<16 x i8>", "<16 x i32>", "<8 x i64>"
NX4 = "<vscale x 4 x i32>"
NAMES = "xyzw"
FLIP = "flip"


@dataclass(frozen=True)
class Probe:
    opcode: str
    types: str                      # The label in the table
    inputs: tuple = ()              # The types of %x, %y, %z, %w
    body: tuple = ()                # The instruction lines
    outputs: tuple = ()             # (register, type) of each result
    mutant: object = FLIP           # FLIP, None, or (first side, wrong second side)
    paths: tuple = BOTH
    header: str = ""                # The target line of the rewrite
    guard: str = ""                 # The precondition of the rewrite
    pattern: str = ""               # A complete rewrite, for an opcode that has only closed library patterns
    blocks: bool = False            # The body has its own blocks
    change: tuple = ()              # (first side, second side), if the independent calculation is not possible
    ir: str = ""                    # The body of the IR function
    yaml: str = ""                  # More fields of the MIR function
    licence: bool = False           # `change` needs a fast-math flag of the first side, on each path


# Categories. Each opcode of opcodes.txt is in exactly one of them.
CATEGORIES = {
    "Integer arithmetic": "ABDS ABDU ABS ADD CLMUL CLMULH CLMULR MUL SAVGCEIL SAVGFLOOR SMAX SMIN SMULFIX SMULH SUB UAVGCEIL "
                          "UAVGFLOOR UMAX UMIN UMULFIX UMULH",
    "Integer division": "SDIV SDIVFIX SDIVFIXSAT SDIVREM SREM UDIV UDIVFIX UDIVFIXSAT UDIVREM UREM",
    "Overflow and saturation": "SADDE SADDO SADDSAT SMULFIXSAT SMULO SSHLSAT SSUBE SSUBO SSUBSAT TRUNC_SSAT_S TRUNC_SSAT_U "
                               "TRUNC_USAT_U UADDE UADDO UADDSAT UMULFIXSAT UMULO USHLSAT USUBE USUBO USUBSAT",
    "Bitwise": "AND BITREVERSE BSWAP CTLS CTLZ CTLZ_ZERO_POISON CTPOP CTTZ CTTZ_ZERO_POISON OR SBFX UBFX XOR",
    "Shift and rotate": "ASHR FSHL FSHR LSHR ROTL ROTR SHL",
    "Compare and select": "ICMP SCMP SELECT UCMP",
    "Extension and truncation": "ANYEXT ASSERT_ALIGN ASSERT_SEXT ASSERT_ZEXT SEXT SEXT_INREG TRUNC ZEXT",
    "Constants and values": "BITCAST CONSTANT CONSTANT_FOLD_BARRIER EXTRACT FCONSTANT FREEZE IMPLICIT_DEF INSERT MERGE_VALUES "
                            "UNMERGE_VALUES",
    "Fixed and scalable vectors": "BUILD_VECTOR BUILD_VECTOR_TRUNC CONCAT_VECTORS EXTRACT_SUBVECTOR EXTRACT_VECTOR_ELT "
                                  "INSERT_SUBVECTOR INSERT_VECTOR_ELT SHUFFLE_VECTOR SPLAT_VECTOR STEP_VECTOR VECTOR_COMPRESS VSCALE",
    "Vector reductions": "VECREDUCE_ADD VECREDUCE_AND VECREDUCE_FADD VECREDUCE_FMAX VECREDUCE_FMAXIMUM VECREDUCE_FMAXIMUMNUM "
                         "VECREDUCE_FMIN VECREDUCE_FMINIMUM VECREDUCE_FMINIMUMNUM VECREDUCE_FMUL VECREDUCE_MUL VECREDUCE_OR "
                         "VECREDUCE_SEQ_FADD VECREDUCE_SEQ_FMUL VECREDUCE_SMAX VECREDUCE_SMIN VECREDUCE_UMAX VECREDUCE_UMIN "
                         "VECREDUCE_XOR",
    "Floating point": "FABS FACOS FADD FASIN FATAN FATAN2 FCANONICALIZE FCEIL FCMP FCOPYSIGN FCOS FCOSH FDIV FEXP FEXP10 FEXP2 "
                      "FFLOOR FFREXP FLDEXP FLOG FLOG10 FLOG2 FMA FMAD FMAXIMUM FMAXIMUMNUM FMAXNUM FMAXNUM_IEEE FMINIMUM "
                      "FMINIMUMNUM FMINNUM FMINNUM_IEEE FMODF FMUL FNEARBYINT FNEG FPEXT FPOW FPOWI FPTOSI FPTOSI_SAT FPTOUI "
                      "FPTOUI_SAT FPTRUNC FREM FRINT FSIN FSINCOS FSINH FSQRT FSUB FTAN FTANH INTRINSIC_FPTRUNC_ROUND "
                      "INTRINSIC_LLRINT INTRINSIC_LRINT INTRINSIC_ROUND INTRINSIC_ROUNDEVEN INTRINSIC_TRUNC IS_FPCLASS LLROUND "
                      "LROUND SITOFP UITOFP",
    "Strict floating point and environment": "GET_FPENV GET_FPMODE GET_ROUNDING RESET_FPENV RESET_FPMODE SET_FPENV SET_FPMODE "
                                             "SET_ROUNDING STRICT_FADD STRICT_FCMP STRICT_FCMPS STRICT_FDIV STRICT_FLDEXP "
                                             "STRICT_FMA STRICT_FMUL STRICT_FREM STRICT_FSQRT STRICT_FSUB",
    "Pointers and addresses": "ADDRSPACE_CAST BLOCK_ADDR CONSTANT_POOL DYN_STACKALLOC FRAME_INDEX GLOBAL_VALUE INTTOPTR JUMP_TABLE "
                              "PTRAUTH_GLOBAL_VALUE PTRMASK PTRTOINT PTR_ADD STACKRESTORE STACKSAVE",
    "Loads and stores": "FPEXTLOAD FPTRUNCSTORE INDEXED_LOAD INDEXED_SEXTLOAD INDEXED_STORE INDEXED_ZEXTLOAD LOAD SEXTLOAD STORE "
                        "ZEXTLOAD",
    "Memory operations": "BZERO MEMCPY MEMCPY_INLINE MEMMOVE MEMSET MEMSET_INLINE PREFETCH",
    "Atomics": "ATOMICRMW_ADD ATOMICRMW_AND ATOMICRMW_FADD ATOMICRMW_FMAX ATOMICRMW_FMAXIMUM ATOMICRMW_FMAXIMUMNUM ATOMICRMW_FMIN "
               "ATOMICRMW_FMINIMUM ATOMICRMW_FMINIMUMNUM ATOMICRMW_FSUB ATOMICRMW_MAX ATOMICRMW_MIN ATOMICRMW_NAND ATOMICRMW_OR "
               "ATOMICRMW_SUB ATOMICRMW_UDEC_WRAP ATOMICRMW_UINC_WRAP ATOMICRMW_UMAX ATOMICRMW_UMIN ATOMICRMW_USUB_COND "
               "ATOMICRMW_USUB_SAT ATOMICRMW_XCHG ATOMICRMW_XOR ATOMIC_CMPXCHG ATOMIC_CMPXCHG_WITH_SUCCESS FENCE",
    "Control flow": "BR BRCOND BRINDIRECT BRJT DEBUGTRAP INVOKE_REGION_START PHI TRAP UBSANTRAP",
    "Intrinsics": "INTRINSIC INTRINSIC_CONVERGENT INTRINSIC_CONVERGENT_W_SIDE_EFFECTS INTRINSIC_W_SIDE_EFFECTS",
    "System and variadic": "READCYCLECOUNTER READSTEADYCOUNTER READ_REGISTER VAARG VASTART WRITE_REGISTER",
}


def category():
    """Opcode to category."""
    found = {}
    for name, ops in CATEGORIES.items():
        for op in ops.split():
            if found.setdefault(f"G_{op}", name) != name:
                raise ValueError(f"G_{op} has two categories")
    return found


def shape(ty):
    """(lanes, element kind, element width) of a type. A scalar has one lane."""
    m = re.fullmatch(r"<(\d+) x ([if])(\d+)>|([ifp])(\d+)", ty)
    if not m:
        raise ValueError(ty)
    if m[1]:
        return int(m[1]), m[2], int(m[3])
    # The 64-bit and 32-bit address spaces that the probes use.
    return 1, m[4], ({"0": 64, "1": 64, "2": 32, "3": 32, "5": 32}[m[5]] if m[4] == "p" else int(m[5]))


def splat(name, n, ty, value):
    """A vector constant."""
    return [f"%{name}e:_({ty}) = G_CONSTANT {ty} {value}",
            f"%{name}:_(<{n} x {ty}>) = G_BUILD_VECTOR " + ", ".join([f"%{name}e"] * n)]


def flip(name, ty):
    """Lines that make %flipped, a value that is different from the register for each defined integer, number or address."""
    n, kind, w = shape(ty)
    if kind == "f":
        return [f"%flipped:_({ty}) = G_FNEG %{name}"]
    if kind == "p":
        t = f"i{w}"
        return [f"%one:_({t}) = G_CONSTANT {t} 1", f"%flipped:_({ty}) = G_PTR_ADD %{name}, %one(i{w})"]
    t = f"i{w}"
    one = "true" if w == 1 else "1"
    made = splat("one", n, t, one) if n > 1 else [f"%one:_({t}) = G_CONSTANT {t} {one}"]
    return [*made, f"%flipped:_({ty}) = G_XOR %{name}, %one"]


def sides(probe, wrong):
    """((lines, outputs) of the first side, the same of the second side)."""
    if not wrong and probe.licence:
        return tuple((lines, probe.outputs) for lines in probe.change)
    if not wrong:
        return ((probe.body, probe.outputs),) * 2
    if probe.mutant != FLIP:
        old, new = probe.mutant
        return (old, probe.outputs), (new, probe.outputs)
    (name, ty), *rest = probe.outputs
    return (probe.body, probe.outputs), ((*probe.body, *flip(name, ty)), (("flipped", ty), *rest))


def rewrite(probe, wrong=False):
    """The text for `gmir verify`."""
    if probe.pattern:
        return probe.pattern
    text = probe.header
    if probe.inputs:
        text += "inputs " + ", ".join(f"%{n}:_({t})" for n, t in zip(NAMES, probe.inputs)) + "\n"
    text += probe.guard
    parts = []
    for lines, outputs in sides(probe, wrong):
        parts.append("\n".join([*lines, "ret " + ", ".join(f"%{n}" for n, _ in outputs)]) + "\n")
    return text + "=>\n".join(parts)


# The function path. The target is the one with the most complete support in the function reader.
LAYOUT = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
HEAD = f'''--- |
  target datalayout = "{LAYOUT}"
  target triple = "amdgcn-amd-amdhsa"
  @object = external global i32
'''
TAIL = '''  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
  !registers = !{!0}
  !0 = !{!"m0"}
...
'''
# The two sides give equal terms without an input. So the change does not use the budgets of the driver, for example the limit
# on the inputs of a proof.
TERMS = "%n1:_(i32) = G_AND %n, %c255", "%n2:_(i32) = G_XOR %n, %c15"
INDEPENDENT = tuple((*order, "%n3:_(i32) = G_OR %n1, %n2") for order in (TERMS, TERMS[::-1]))


def tuple_of(at, width):
    return "$" + "_".join(f"vgpr{at + k}" for k in range(max(width // 32, 1)))


def entry(name, ty, at):
    """Read an input from VGPRs. A small type is the low part of a 32-bit register."""
    n, kind, w = shape(ty)
    if w >= 32:
        return [f"%{name}:_({ty}) = COPY {tuple_of(at, n * w)}"], at + n * w // 32
    wide = "i32" if n == 1 else f"<{n} x i32>"
    rows = [f"%{name}_wide:_({wide}) = COPY {tuple_of(at, 32 * n)}"]
    if kind == "f":
        rows += [f"%{name}_bits:_(i{w}) = G_TRUNC %{name}_wide({wide})", f"%{name}:_({ty}) = G_BITCAST %{name}_bits(i{w})"]
    else:
        rows.append(f"%{name}:_({ty}) = G_TRUNC %{name}_wide({wide})")
    return rows, at + n


def leave(name, ty, at):
    """(lines, copy to VGPRs, next VGPR) for a result. The function needs all copies at its end."""
    n, kind, w = shape(ty)
    if w >= 32:
        return [], f"{tuple_of(at, n * w)} = COPY %{name}({ty})", at + n * w // 32
    wide = "i32" if n == 1 else f"<{n} x i32>"
    rows, source, narrow = [], name, ty
    if kind == "f":
        source, narrow = f"{name}_bits_out", f"i{w}"
        rows.append(f"%{source}:_({narrow}) = G_BITCAST %{name}({ty})")
    rows.append(f"%{name}_wide_out:_({wide}) = G_ZEXT %{source}({narrow})")
    return rows, f"{tuple_of(at, 32 * n)} = COPY %{name}_wide_out({wide})", at + n


def side(probe, second, wrong):
    """The instruction lines of one side of a function pair."""
    lines, at = [], 0
    for name, ty in zip(NAMES, probe.inputs):
        rows, at = entry(name, ty, at)
        lines += rows
    code, outputs = sides(probe, wrong)[second]
    code, copies, at = list(code), [], 16
    change = ()
    if not wrong and probe.change:
        code = list(probe.change[second])
    elif not wrong:
        # The independent calculation. Only the correct pair needs it: the two sides of a mutant are different.
        lines += ["%n:_(i32) = G_CONSTANT i32 7", "%c255:_(i32) = G_CONSTANT i32 255", "%c15:_(i32) = G_CONSTANT i32 15"]
        change = INDEPENDENT[second]
    for name, ty in outputs:
        rows, copy, at = leave(name, ty, at)
        code += rows
        copies.append(copy)
    if change:
        copies.append("$vgpr41 = COPY %n3(i32)")
    end = ", ".join(["S_ENDPGM 0", *("implicit " + s.split(" = ")[0] for s in copies)])
    cut = code.index("ENTRY") if probe.blocks else 0
    return ["bb.0:", *code[:cut], *lines, *change, *code[cut + bool(probe.blocks):], *copies, end]


def function(name, probe, second, wrong=False):
    """(IR definition, MIR document) of one side of a function pair. Virtual registers get numbers."""
    ids, rows, live = {}, [], []

    def number(m):
        return f"%{ids.setdefault(m[1], len(ids))}"
    for line in side(probe, second, wrong):
        for reg in re.findall(r"= COPY \$(\w+)", line):
            live += [f"$vgpr{k}" for k in re.findall(r"vgpr(\d+)", reg)]
        line = line.replace("@SELF", f"@{name}")
        rows.append(line if line.startswith("bb.") else re.sub(r"%(?!bb\.|stack\.|const\.|jump-table\.|ir-block\.)(\w+)", number, line))
    if live:
        first = 1 + (len(rows) > 1 and rows[1].startswith("successors:"))
        rows.insert(first, "liveins: " + ", ".join(live))
    body = "".join(("  " if s.startswith("bb.") else "    ") + s + "\n" for s in rows)
    listed = "liveins:\n" + "".join(f"  - {{ reg: '{r}', virtual-reg: '' }}\n" for r in live) if live else ""
    ir = f"  define void @{name}() #0 {{\n{probe.ir or '    unreachable'}\n  }}\n"
    return ir, (f"---\nname: {name}\nlegalized: false\nregBankSelected: false\nselected: false\nfailedISel: false\n"
                f"tracksRegLiveness: true\n{listed}{probe.yaml}body: |\n{body}...\n")


def module(rows, second):
    """One MIR file for `gmir diff`. `rows` has (function name, probe, wrong)."""
    parts = [function(name, probe, second, wrong) for name, probe, wrong in rows]
    return HEAD + "".join(ir for ir, _ in parts) + TAIL + "".join(mir for _, mir in parts)


def build(example):
    """Each probe, in the order of the table. `example` gives the text of a rewrite in examples/."""
    found = []

    def add(ops, types, inputs, body, outputs, **more):
        """One probe for each opcode name. `OP` in the body is the opcode."""
        inputs = tuple(inputs.split("; ")) if isinstance(inputs, str) else tuple(inputs)
        if inputs == ("",):
            inputs = ()
        lines = [body] if isinstance(body, str) else body
        if isinstance(outputs, str):
            outputs = (("r", outputs),)
        for op in ops.split():
            def named(rows):
                return tuple(re.sub(r"\bOP\b", f"G_{op}", s) for s in rows)
            made = dict(more)
            for key in ("mutant", "change"):
                if isinstance(made.get(key), tuple) and made[key]:
                    made[key] = tuple(named(rows) for rows in made[key])
            found.append(Probe(f"G_{op}", types, inputs, named(lines), tuple(outputs), **made))

    def simple(ops, count, types, args="", result=None, **more):
        """An instruction with `count` operands of one type and a result of the same type."""
        for ty in types:
            names = ", ".join(f"%{n}" for n in NAMES[:count])
            out = result(ty) if result else ty
            add(ops, ty, [ty] * count, f"%r:_({out}) = OP {names}{args}", out, **more)

    integers, fp = ("i8", "i32", "i64", V4), ("f16", "f32", "f64", V4F)

    # Integers.
    simple("ABDS ABDU ADD SUB MUL AND OR XOR SMAX SMIN UMAX UMIN SMULH UMULH SAVGCEIL SAVGFLOOR UAVGCEIL UAVGFLOOR CLMUL CLMULH CLMULR "
           "SADDSAT SSUBSAT UADDSAT USUBSAT", 2, integers)
    simple("ABS BITREVERSE CONSTANT_FOLD_BARRIER", 1, integers)
    simple("BSWAP", 1, ("i16", "i32", "i64", V4))
    for ty, amount in (("i8", "i32"), ("i32", "i32"), ("i64", "i32"), (V4, V4)):
        add("SHL LSHR ASHR SSHLSAT USHLSAT ROTL ROTR", ty, (ty, amount), f"%r:_({ty}) = OP %x, %y", ty)
        add("FSHL FSHR", ty, (ty, ty, amount), f"%r:_({ty}) = OP %x, %y, %z", ty)
        out = V4 if ty == V4 else "i32"
        add("CTLS CTLZ CTLZ_ZERO_POISON CTPOP CTTZ CTTZ_ZERO_POISON", ty, ty, f"%r:_({out}) = OP %x", out)
        if ty != "i8":
            add("SCMP UCMP", ty, (ty, ty), f"%r:_({out}) = OP %x, %y", out)
    simple("SMULFIX UMULFIX SMULFIXSAT UMULFIXSAT SDIVFIX UDIVFIX SDIVFIXSAT UDIVFIXSAT", 2, ("i32", V4), ", 2")
    # Without fraction bits a saturating product is exact.
    for ty in ("i32", V4):
        add("SMULFIXSAT UMULFIXSAT", f"{ty}, scale 0", (ty, ty), f"%r:_({ty}) = OP %x, %y, 0", ty, paths=FUNCTION)
    for ty in ("i32", "i64"):
        constants = [f"%lsb:_({ty}) = G_CONSTANT {ty} 4", f"%width:_({ty}) = G_CONSTANT {ty} 8"]
        add("SBFX UBFX", f"{ty}, constant range", ty, [*constants, f"%r:_({ty}) = OP %x, %lsb, %width"], ty)
    add("SBFX UBFX", "i32, register range", "i32; i32; i32", "%r:_(i32) = OP %x, %y, %z", "i32")
    # The operands of these functions are in the range for which LLVM gives a result.
    add("SBFX UBFX", "i32, bounded register offset", "i32; i32",
        ["%m:_(i32) = G_CONSTANT i32 15", "%lsb:_(i32) = G_AND %y, %m", "%width:_(i32) = G_CONSTANT i32 4",
         "%r:_(i32) = OP %x, %lsb, %width"], "i32", paths=FUNCTION)
    for op, narrow in (("SMULFIX", "ASHR"), ("UMULFIX", "LSHR")):
        add(op, "i32, scale 0, factors of 16 bits", "i32; i32",
            ["%s:_(i32) = G_CONSTANT i32 16", f"%p:_(i32) = G_{narrow} %x, %s", f"%q:_(i32) = G_{narrow} %y, %s",
             "%r:_(i32) = OP %p, %q, 0"], "i32", paths=FUNCTION)

    # Division. A constant divisor that cannot trap, and a register divisor.
    for ty in ("i8", "i32", "i64", V4):
        n, _, w = shape(ty)
        three = splat("d", n, f"i{w}", 3) if n > 1 else [f"%d:_({ty}) = G_CONSTANT {ty} 3"]
        add("SDIV SREM UDIV UREM", f"{ty}, constant divisor", ty, [*three, f"%r:_({ty}) = OP %x, %d"], ty)
        add("SDIVREM UDIVREM", f"{ty}, constant divisor", ty, [*three, f"%r:_({ty}), %s:_({ty}) = OP %x, %d"], (("r", ty), ("s", ty)))
    for op, guard in (("SDIV SREM", "sdivfits"), ("UDIV UREM", "udivfits")):
        add(op, "i32, register divisor", "i32; i32", "%r:_(i32) = OP %x, %y", "i32", paths=FUNCTION)
        add(op, "i32, guarded divisor", "i32; i32", "%r:_(i32) = OP %x, %y", "i32", paths=REWRITE,
            guard=f"pre {guard}(%x, %y, 32)\n")
    for op, guard in (("SDIVREM", "sdivfits"), ("UDIVREM", "udivfits")):
        both = (("r", "i32"), ("s", "i32"))
        add(op, "i32, register divisor", "i32; i32", "%r:_(i32), %s:_(i32) = OP %x, %y", both, paths=FUNCTION)
        add(op, "i32, guarded divisor", "i32; i32", "%r:_(i32), %s:_(i32) = OP %x, %y", both, paths=REWRITE,
            guard=f"pre {guard}(%x, %y, 32)\n")

    # Two results.
    for ty, bit in (("i32", "i1"), ("i64", "i1"), (V4, V4B)):
        both = (("r", ty), ("s", bit))
        add("SADDO SSUBO UADDO USUBO SMULO UMULO", ty, (ty, ty), f"%r:_({ty}), %s:_({bit}) = OP %x, %y", both)
        add("SADDE SSUBE UADDE USUBE", ty, (ty, ty, bit), f"%r:_({ty}), %s:_({bit}) = OP %x, %y, %z", both)

    # Comparison and selection.
    for ty, bit in (("i32", "i1"), ("i64", "i1"), ("p0", "i1"), (V4, V4B)):
        add("ICMP", ty, (ty, ty), f"%r:_({bit}) = OP intpred(slt), %x, %y", bit)
    for ty, bit in (("i32", "i1"), ("i64", "i1"), ("f32", "i1"), ("p0", "i1"), (V4, V4B)):
        add("SELECT", ty, (ty, ty, bit), f"%r:_({ty}) = OP %z, %x, %y", ty)

    # Extension and truncation.
    for small, large in (("i8", "i32"), ("i32", "i64"), (V4H, V4)):
        add("SEXT ZEXT ANYEXT", f"{small} to {large}", small, f"%r:_({large}) = OP %x", large)
        add("TRUNC TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U", f"{large} to {small}", large, f"%r:_({small}) = OP %x", small)
    simple("SEXT_INREG ASSERT_SEXT ASSERT_ZEXT", 1, ("i32", "i64", V4), ", 8")
    simple("ASSERT_ALIGN", 1, ("i32", "p0"), ", 8")

    # Values and bit containers.
    add("BITCAST", "f32 to i32", "f32", "%r:_(i32) = OP %x", "i32")
    add("BITCAST", f"{V4} to {V2D}", V4, f"%r:_({V2D}) = OP %x", V2D)
    add("BITCAST", f"{V4H} to i64", V4H, "%r:_(i64) = OP %x", "i64")
    for ty in ("i8", "i32", "i64"):
        add("CONSTANT", ty, "", f"%r:_({ty}) = OP {ty} 5", ty)
    add("FCONSTANT", "f32", "", "%r:_(f32) = OP float 1.500000e+00", "f32")
    add("FCONSTANT", "f64", "", "%r:_(f64) = OP double 1.500000e+00", "f64")
    for ty in ("i32", "i64", V4):
        # A rewrite with G_FREEZE has no arithmetic on the frozen value, so the mutant freezes a different input.
        add("FREEZE", ty, (ty, ty), f"%r:_({ty}) = OP %x", ty, mutant=((f"%r:_({ty}) = OP %x",), (f"%r:_({ty}) = OP %y",)))
        n, _, w = shape(ty)
        zero = splat("r", n, f"i{w}", 0) if n > 1 else [f"%r:_({ty}) = G_CONSTANT {ty} 0"]
        add("IMPLICIT_DEF", ty, "", f"%r:_({ty}) = OP", ty, mutant=(tuple(zero), (f"%r:_({ty}) = OP",)))
    add("EXTRACT", "i8 from i32", "i32", "%r:_(i8) = OP %x, 8", "i8")
    add("EXTRACT", "i32 from i64", "i64", "%r:_(i32) = OP %x, 32", "i32")
    add("EXTRACT", f"<2 x i32> from {V4}", V4, "%r:_(<2 x i32>) = OP %x, 64", "<2 x i32>")
    add("INSERT", f"<2 x i32> into {V4}", f"{V4}; <2 x i32>", f"%r:_({V4}) = OP %x, %y, 64", V4)
    add("INSERT", "i8 into i32", "i32; i8", "%r:_(i32) = OP %x, %y, 8", "i32")
    add("INSERT", "i32 into i64", "i64; i32", "%r:_(i64) = OP %x, %y, 32", "i64")
    add("MERGE_VALUES", "2 x i8 to i16", "i8; i8", "%r:_(i16) = OP %x, %y", "i16")
    add("MERGE_VALUES", "2 x i32 to i64", "i32; i32", "%r:_(i64) = OP %x, %y", "i64")
    add("UNMERGE_VALUES", "i16 to 2 x i8", "i16", "%r:_(i8), %s:_(i8) = OP %x", (("r", "i8"), ("s", "i8")))
    add("UNMERGE_VALUES", "i64 to 2 x i32", "i64", "%r:_(i32), %s:_(i32) = OP %x", (("r", "i32"), ("s", "i32")))
    # AMDGPU passes an f64 value in two registers.
    add("MERGE_VALUES", "2 x i32 to f64", "i32; i32", ("%m:_(f64) = OP %x, %y", "%r:_(f64) = G_FADD %m, %m"), "f64")
    add("UNMERGE_VALUES", "f64 to 2 x i32", "f64; f64", ("%m:_(f64) = G_FADD %x, %y", "%r:_(i32), %s:_(i32) = OP %m"),
        (("r", "i32"), ("s", "i32")))
    # The exit of a function can have four results, and the independent calculation is one of them.
    for paths, results in ((REWRITE, "rstu"), (FUNCTION, "rsu")):
        add("UNMERGE_VALUES", f"{V4} to 4 x i32", V4, "%r:_(i32), %s:_(i32), %t:_(i32), %u:_(i32) = OP %x",
            tuple((n, "i32") for n in results), paths=paths)

    # Vectors.
    add("BUILD_VECTOR", V4, "i32; i32; i32; i32", f"%r:_({V4}) = OP %x, %y, %z, %w", V4)
    add("BUILD_VECTOR", V2D, "i64; i64", f"%r:_({V2D}) = OP %x, %y", V2D)
    add("BUILD_VECTOR_TRUNC", V4H, "i32; i32; i32; i32", f"%r:_({V4H}) = OP %x, %y, %z, %w", V4H)
    add("CONCAT_VECTORS", V4, "<2 x i32>; <2 x i32>", f"%r:_({V4}) = OP %x, %y", V4)
    add("SPLAT_VECTOR", V4, "i32", f"%r:_({V4}) = OP %x", V4)
    add("EXTRACT_SUBVECTOR", f"<2 x i32> from {V4}", V4, "%r:_(<2 x i32>) = OP %x, 2", "<2 x i32>")
    add("INSERT_SUBVECTOR", f"<2 x i32> into {V4}", f"{V4}; <2 x i32>", f"%r:_({V4}) = OP %x, %y, 2", V4)
    # The type of an index follows the target that reads the instruction: i64 in a rewrite, i32 in the function.
    for paths, index in ((REWRITE, "i64"), (FUNCTION, "i32")):
        two = f"%k:_({index}) = G_CONSTANT {index} 2"
        add("EXTRACT_VECTOR_ELT", f"{V4}, constant index", V4, [two, f"%r:_(i32) = OP %x, %k({index})"], "i32", paths=paths)
        add("EXTRACT_VECTOR_ELT", f"{V4}, register index", (V4, index), f"%r:_(i32) = OP %x, %y({index})", "i32", paths=paths)
        add("INSERT_VECTOR_ELT", f"{V4}, constant index", (V4, "i32"), [two, f"%r:_({V4}) = OP %x, %y(i32), %k({index})"], V4, paths=paths)
        add("INSERT_VECTOR_ELT", f"{V4}, register index", (V4, "i32", index), f"%r:_({V4}) = OP %x, %y(i32), %z({index})", V4, paths=paths)
    add("SHUFFLE_VECTOR", V4, (V4, V4), f"%r:_({V4}) = OP %x(<4 x i32>), %y, shufflemask(0, 5, 2, 7)", V4)
    # More lanes than the rewrite path accepts. The function has one value proof for equal lanes.
    wide = {"paths": FUNCTION}
    for ty in (V16B, V16, V8D):
        simple("ADD SUB AND XOR SMAX UMIN", 2, (ty,), **wide)
    for ty, bit in ((V16B, "<16 x i1>"), (V16, "<16 x i1>"), (V8D, "<8 x i1>")):
        add("ICMP", ty, (ty, ty), f"%r:_({bit}) = OP intpred(slt), %x, %y", bit, **wide)
    simple("SHL LSHR ASHR", 2, (V16,), **wide)
    add("SELECT", V16B, (V16B, V16B), ["%c:_(<16 x i1>) = G_ICMP intpred(ult), %x, %y", f"%r:_({V16B}) = OP %c, %x, %y"], V16B, **wide)
    add("SEXT ZEXT", f"{V16B} to {V16}", V16B, f"%r:_({V16}) = OP %x", V16, **wide)
    add("TRUNC", f"{V16} to {V16B}", V16, f"%r:_({V16B}) = OP %x", V16B, **wide)
    add("BITCAST", f"{V8D} to {V16}", V8D, f"%r:_({V16}) = OP %x", V16, **wide)
    add("CONCAT_VECTORS", V16, "<8 x i32>; <8 x i32>", f"%r:_({V16}) = OP %x, %y", V16, **wide)
    add("UNMERGE_VALUES", f"{V16} to 2 x <8 x i32>", V16, "%r:_(<8 x i32>), %s:_(<8 x i32>) = OP %x",
        (("r", "<8 x i32>"), ("s", "<8 x i32>")), **wide)
    order = ", ".join(str(k + 16 * (k % 2)) for k in range(16))
    add("SHUFFLE_VECTOR", V16, (V16, V16), f"%r:_({V16}) = OP %x({V16}), %y, shufflemask({order})", V16, **wide)
    last = "%k:_(i32) = G_CONSTANT i32 13"
    add("EXTRACT_VECTOR_ELT", f"{V16}, constant index", V16, [last, "%r:_(i32) = OP %x, %k(i32)"], "i32", **wide)
    add("INSERT_VECTOR_ELT", f"{V16}, constant index", (V16, "i32"), [last, f"%r:_({V16}) = OP %x, %y(i32), %k(i32)"], V16, **wide)
    add("VECTOR_COMPRESS", V4, (V4, V4B, V4), f"%r:_({V4}) = OP %x, %y, %z", V4)
    # A scalable value has no register in the function, so one lane of it is the result.
    lane = ["%k:_(i32) = G_CONSTANT i32 0", f"%r:_(i32) = G_EXTRACT_VECTOR_ELT %v({NX4}), %k(i32)"]
    add("STEP_VECTOR", NX4, "", [f"%v:_({NX4}) = OP i32 1", *lane], "i32", paths=FUNCTION)
    add("STEP_VECTOR", NX4, "", f"%r:_({NX4}) = OP i32 1", NX4, paths=REWRITE, mutant=None)
    add("SPLAT_VECTOR", NX4, "i32", f"%r:_({NX4}) = OP %x", NX4, paths=REWRITE,
        mutant=((f"%r:_({NX4}) = OP %x",), ("%one:_(i32) = G_CONSTANT i32 1", "%f:_(i32) = G_XOR %x, %one", f"%r:_({NX4}) = OP %f")))
    add("VSCALE", "i32", "", "%r:_(i32) = OP i32 4", "i32")
    add("VSCALE", "i64", "", "%r:_(i64) = OP i64 4", "i64")
    reductions = "VECREDUCE_ADD VECREDUCE_MUL VECREDUCE_AND VECREDUCE_OR VECREDUCE_XOR VECREDUCE_SMAX VECREDUCE_SMIN VECREDUCE_UMAX VECREDUCE_UMIN"
    add(reductions, f"i16 from {V4H}", V4H, "%r:_(i16) = OP %x", "i16")
    add(reductions, f"i32 from {V4}", V4, "%r:_(i32) = OP %x", "i32")
    add("VECREDUCE_FADD VECREDUCE_FMUL VECREDUCE_FMAX VECREDUCE_FMIN VECREDUCE_FMAXIMUM VECREDUCE_FMINIMUM VECREDUCE_FMAXIMUMNUM "
        "VECREDUCE_FMINIMUMNUM", f"f32 from {V4F}", V4F, "%r:_(f32) = OP %x", "f32")
    add("VECREDUCE_SEQ_FADD VECREDUCE_SEQ_FMUL", f"f32 from {V4F}", ("f32", V4F), f"%r:_(f32) = OP %x(f32), %y({V4F})", "f32")

    # Floating point.
    simple("FNEG FABS FCANONICALIZE FCEIL FFLOOR FNEARBYINT FRINT FSQRT INTRINSIC_ROUND INTRINSIC_ROUNDEVEN INTRINSIC_TRUNC FACOS FASIN "
           "FATAN FCOS FCOSH FEXP FEXP10 FEXP2 FLOG FLOG10 FLOG2 FSIN FSINH FTAN FTANH STRICT_FSQRT", 1, fp)
    simple("FADD FSUB FMUL FDIV FREM FMAXIMUM FMAXIMUMNUM FMAXNUM FMAXNUM_IEEE FMINIMUM FMINIMUMNUM FMINNUM FMINNUM_IEEE FCOPYSIGN FATAN2 "
           "FPOW STRICT_FADD STRICT_FSUB STRICT_FMUL STRICT_FDIV STRICT_FREM", 2, fp)
    simple("FMA FMAD STRICT_FMA", 3, fp)
    # Fast-math flags: the same flag on both sides, a rewrite that a flag permits, and a value that a flag makes unknown.
    for flag, ops in (("contract", "FADD FSUB FMUL"), ("arcp", "FDIV"), ("contract", "FMA")):
        operands = ("%x", "%y", "%z")[:3 if ops == "FMA" else 2]
        add(ops, f"f32, kept {flag}", ("f32",) * len(operands), f"%r:_(f32) = {flag} OP {', '.join(operands)}", "f32")
    add("FDIV FREM", "f32, kept afn", ("f32", "f32"), "%r:_(f32) = afn OP %x, %y", "f32")
    add("FSQRT", "f32, kept afn", "f32", "%r:_(f32) = afn OP %x", "f32")
    separate = "%m:_(f32) = contract G_FMUL %x, %y", "%r:_(f32) = contract G_FADD %m, %z"
    add("FMA", "f32, from G_FMUL and G_FADD with contract", ("f32",) * 3, separate, "f32", licence=True,
        change=(separate, ("%r:_(f32) = contract OP %x, %y, %z",)), mutant=(separate, ("%r:_(f32) = contract OP %x, %z, %y",)))
    # A wrong grouping has no counterexample, because the tool does not have each rewrite that reassoc permits.
    for name in ("FADD", "FMUL"):
        add(name, "f32, another grouping with reassoc", ("f32",) * 3, separate, "f32", licence=True, mutant=None,
            change=(("%m:_(f32) = reassoc OP %x, %y", "%r:_(f32) = reassoc OP %m, %z"),
                    ("%m:_(f32) = reassoc OP %y, %z", "%r:_(f32) = reassoc OP %x, %m")))
    divide = ("%r:_(f32) = arcp OP %x, %y",)
    # A rewrite file has no G_FCONSTANT on the path that decides this change.
    inverse = ("%k:_(i32) = G_CONSTANT i32 1065353216", "%o:_(f32) = G_BITCAST %k(i32)", "%i:_(f32) = arcp OP %o, %{}",
               "%r:_(f32) = arcp G_FMUL %{}, %i")
    add("FDIV", "f32, to a reciprocal with arcp", ("f32", "f32"), divide, "f32", licence=True,
        change=(divide, tuple(line.format("y" if "OP" in line else "x") for line in inverse)),
        mutant=(divide, tuple(line.format("x" if "OP" in line else "y") for line in inverse)))
    # The rewrite path takes a number selection only with a positive normal constant bound.
    bound = ["%k:_(i32) = G_CONSTANT i32 1082130432", "%c:_(f32) = G_BITCAST %k(i32)", "%r:_(f32) = nnan OP %x, %c"]
    add("FMAXNUM FMAXNUM_IEEE FMINNUM FMINNUM_IEEE", "f32, nnan, constant bound 4.0", "f32", bound, "f32", paths=REWRITE)
    add("FPEXT", "f16 to f32", "f16", "%r:_(f32) = OP %x", "f32")
    add("FPEXT", "f32 to f64", "f32", "%r:_(f64) = OP %x", "f64")
    add("FPTRUNC", "f32 to f16", "f32", "%r:_(f16) = OP %x", "f16")
    add("FPTRUNC", "f64 to f32", "f64", "%r:_(f32) = OP %x", "f32")
    add("INTRINSIC_FPTRUNC_ROUND", "f32 to f16", "f32", "%r:_(f16) = OP %x, 1", "f16")
    for f, i in (("f32", "i32"), ("f64", "i64")):
        add("FPTOSI FPTOSI_SAT FPTOUI FPTOUI_SAT", f"{f} to {i}", f, f"%r:_({i}) = OP %x", i)
        add("INTRINSIC_LRINT INTRINSIC_LLRINT LROUND LLROUND", f"{f} to {i}", f, f"%r:_({i}) = OP %x", i)
        add("SITOFP UITOFP", f"{i} to {f}", i, f"%r:_({f}) = OP %x", f)
        add("FCMP STRICT_FCMP STRICT_FCMPS", f, (f, f), "%r:_(i1) = OP floatpred(olt), %x, %y", "i1")
        add("IS_FPCLASS", f, f, "%r:_(i1) = OP %x, 3", "i1")
        add("FLDEXP STRICT_FLDEXP", f"{f}, i32 exponent", (f, "i32"), f"%r:_({f}) = OP %x, %y", f)
        add("FPOWI", f"{f}, i32 exponent", (f, "i32"), f"%r:_({f}) = OP %x, %y", f)
        add("FFREXP", f"{f}, i32 exponent", f, f"%r:_({f}), %s:_(i32) = OP %x", (("r", f), ("s", "i32")))
        add("FMODF FSINCOS", f, f, f"%r:_({f}), %s:_({f}) = OP %x", (("r", f), ("s", f)))
    add("GET_FPENV", "i64", "", "%r:_(i64) = OP", "i64")
    add("GET_FPMODE GET_ROUNDING", "i32", "", "%r:_(i32) = OP", "i32")

    # An instruction without a result. The function returns its input after the effect.
    def effect(ops, types, inputs, line, first="i32", **more):
        add(ops, types, inputs, [line], (("x", first),), **more)
    effect("SET_FPENV", "i64", "i64", "OP %x(i64)", "i64")
    effect("SET_FPMODE SET_ROUNDING", "i32", "i32", "OP %x(i32)")
    effect("RESET_FPENV RESET_FPMODE", "no operand", "i32", "OP")
    effect("TRAP DEBUGTRAP", "no operand", "i32", "OP")
    effect("UBSANTRAP", "no operand", "i32", "OP 0")
    effect("FENCE", "seq_cst", "i32", "OP 7, 1")

    # Pointers.
    add("ADDRSPACE_CAST", "p1 to p0", "p1", "%r:_(p0) = OP %x(p1)", "p0")
    add("INTTOPTR", "i64 to p0", "i64", "%r:_(p0) = OP %x(i64)", "p0")
    add("PTRTOINT", "p0 to i64", "p0", "%r:_(i64) = OP %x(p0)", "i64")
    add("PTR_ADD PTRMASK", "p0, i64", "p0; i64", "%r:_(p0) = OP %x, %y(i64)", "p0")
    # Other address spaces. The data layout gives them 32 bits.
    for space in ("p2", "p3", "p5"):
        add("INTTOPTR", f"i32 to {space}", "i32", f"%r:_({space}) = OP %x(i32)", space, **wide)
        add("PTRTOINT", f"{space} to i32", space, f"%r:_(i32) = OP %x({space})", "i32", **wide)
        add("PTR_ADD PTRMASK", f"{space}, i32", f"{space}; i32", f"%r:_({space}) = OP %x, %y(i32)", space, **wide)
        add("ICMP", space, f"{space}; {space}", f"%r:_(i1) = OP intpred(eq), %x({space}), %y", "i1", **wide)
    add("ADDRSPACE_CAST", "p5 to p0", "p5", "%r:_(p0) = OP %x(p5)", "p0", **wide)
    add("FRAME_INDEX", "p5", "", "%r:_(p5) = OP %stack.0", "p5", yaml="stack:\n  - { id: 0, size: 4, alignment: 4 }\n")
    add("GLOBAL_VALUE", "p0", "", "%r:_(p0) = OP @object", "p0")
    add("CONSTANT_POOL", "p0", "", "%r:_(p0) = OP %const.0", "p0", yaml="constants:\n  - id: 0\n    value: 'float 1.500000e+00'\n    alignment: 4\n")
    table = "jumpTable:\n  kind: block-address\n  entries:\n    - id: 0\n      blocks: [ '%bb.0' ]\n"
    add("JUMP_TABLE", "p0", "", "%r:_(p0) = OP %jump-table.0", "p0", yaml=table)
    add("PTRAUTH_GLOBAL_VALUE", "p0", "p0; p0", "%r:_(p0) = OP %x(p0), 0, %y(p0), 0", "p0")
    add("DYN_STACKALLOC", "p5, i32", "i32", "%r:_(p5) = OP %x(i32), 4", "p5")
    add("STACKSAVE", "p5", "", "%r:_(p5) = OP", "p5")
    effect("STACKRESTORE", "p5", "p5", "OP %x(p5)", "p5")

    # Memory.
    for space in ("p0", "p1"):
        tail = ", addrspace 1)" if space == "p1" else ")"
        for ty, size in (("i32", "s32"), ("i64", "s64"), (V4, "<4 x s32>")):
            add("LOAD", f"{ty}, {space}", space, f"%r:_({ty}) = OP %x({space}) :: (load ({size}){tail}", ty)
        add("SEXTLOAD ZEXTLOAD", f"i32 from 8 bits, {space}", space, f"%r:_(i32) = OP %x({space}) :: (load (s8){tail}", "i32")
        for ty, size in (("i32", "s32"), ("i64", "s64"), (V4, "<4 x s32>")):
            n, _, w = shape(ty)
            t, line = f"i{w}", f"OP %v({ty}), %y({space}) :: (store ({size}){tail}"

            def masked(mask, ty=ty, n=n, t=t):
                return splat(f"m{mask}", n, t, mask) if n > 1 else [f"%m{mask}:_({ty}) = G_CONSTANT {ty} {mask}"]
            # The stored value has the correct change or the wrong change. The store is the only observation.
            old = (*masked(255), *masked(15), f"%u:_({ty}) = G_AND %x, %m255", f"%v:_({ty}) = G_AND %u, %m15", line)
            add("STORE", f"{ty}, {space}", (ty, space), line.replace("%v", "%x"), (), paths=FUNCTION,
                change=(old, (*masked(15), f"%v:_({ty}) = G_AND %x, %m15", line)),
                mutant=(old, (*masked(14), f"%v:_({ty}) = G_AND %x, %m14", line)))
        add("STORE", f"i32, {space}", ("i32", space), f"OP %x(i32), %y({space}) :: (store (s32){tail}", (("x", "i32"),), paths=REWRITE)
    add("FPEXTLOAD", "f32 from 16 bits, p1", "p1", "%r:_(f32) = OP %x(p1) :: (load (s16), addrspace 1)", "f32")
    effect("FPTRUNCSTORE", "f32 to 16 bits, p1", "f32; p1", "OP %x(f32), %y(p1) :: (store (s16), addrspace 1)", "f32")
    add("INDEXED_LOAD", "i32, p1", "p1; i64", "%r:_(i32), %s:_(p1) = OP %x(p1), %y(i64), 0 :: (load (s32), addrspace 1)",
        (("r", "i32"), ("s", "p1")))
    add("INDEXED_SEXTLOAD INDEXED_ZEXTLOAD", "i32 from 8 bits, p1", "p1; i64",
        "%r:_(i32), %s:_(p1) = OP %x(p1), %y(i64), 0 :: (load (s8), addrspace 1)", (("r", "i32"), ("s", "p1")))
    add("INDEXED_STORE", "i32, p1", "i32; p1; i64", "%r:_(p1) = OP %x(i32), %y(p1), %z(i64), 0 :: (store (s32), addrspace 1)", "p1")
    pair = ":: (store (s8), addrspace 1), (load (s8), addrspace 1)"
    effect("MEMCPY MEMMOVE", "p1, i64", "p1; p1; i64", f"OP %x(p1), %y(p1), %z(i64), 0 {pair}", "p1")
    effect("MEMCPY_INLINE", "p1, i64", "p1; p1", f"OP %x(p1), %y(p1), %size(i64) {pair}", "p1")
    effect("MEMCPY MEMMOVE", "p1, 16 bytes", "p1; p1", f"OP %x(p1), %y(p1), %size(i64), 0 {pair}", "p1")
    effect("MEMSET", "p1, i8, 16 bytes", "p1; i8", "OP %x(p1), %y(i8), %size(i64), 0 :: (store (s8), addrspace 1)", "p1")
    effect("BZERO", "p1, 16 bytes", "p1", "OP %x(p1), %size(i64), 0 :: (store (s8), addrspace 1)", "p1")
    effect("MEMSET", "p1, i8, i64", "p1; i8; i64", "OP %x(p1), %y(i8), %z(i64), 0 :: (store (s8), addrspace 1)", "p1")
    effect("MEMSET_INLINE", "p1, i8, i64", "p1; i8", "OP %x(p1), %y(i8), %size(i64) :: (store (s8), addrspace 1)", "p1")
    effect("BZERO", "p1, i64", "p1; i64", "OP %x(p1), %y(i64), 0 :: (store (s8), addrspace 1)", "p1")
    effect("PREFETCH", "p1", "p1", "OP %x(p1), 0, 3, 1 :: (load unknown-size, addrspace 1)", "p1")
    for k, p in enumerate(found):
        if any("%size(i64)" in line for line in p.body):
            found[k] = replace(p, body=("%size:_(i64) = G_CONSTANT i64 16", *p.body))
    order = ":: (load store monotonic (s32), addrspace 1)"
    add(" ".join(f"ATOMICRMW_{op}" for op in "XCHG ADD SUB AND NAND OR XOR MAX MIN UMAX UMIN UINC_WRAP UDEC_WRAP USUB_COND USUB_SAT".split()),
        "i32, p1", "p1; i32", f"%r:_(i32) = OP %x(p1), %y {order}", "i32")
    add(" ".join(f"ATOMICRMW_{op}" for op in "FADD FSUB FMAX FMIN FMAXIMUM FMINIMUM FMAXIMUMNUM FMINIMUMNUM".split()),
        "f32, p1", "p1; f32", f"%r:_(f32) = OP %x(p1), %y {order}", "f32")
    # Each atomic access also needs the model with one thread.
    add("LOAD", "i32 acquire, p1", "p1", "%r:_(i32) = OP %x(p1) :: (load acquire (s32), addrspace 1)", "i32", paths=FUNCTION)
    effect("STORE", "i32 release, p1", "i32; p1", "OP %x(i32), %y(p1) :: (store release (s32), addrspace 1)", paths=FUNCTION)
    exchange = ":: (load store monotonic monotonic (s32), addrspace 1)"
    add("ATOMIC_CMPXCHG", "i32, p1", "p1; i32; i32", f"%r:_(i32) = OP %x(p1), %y, %z {exchange}", "i32")
    add("ATOMIC_CMPXCHG_WITH_SUCCESS", "i32, p1", "p1; i32; i32", f"%r:_(i32), %s:_(i1) = OP %x(p1), %y, %z {exchange}",
        (("r", "i32"), ("s", "i1")))

    # Control flow. The body has its own blocks. A rewrite cannot state it, and the driver gives the reason.
    def flow(op, types, inputs, code, out, line, **more):
        """A tuple in `code` has the text of the first side and the text of the second side."""
        first, second = (tuple(s if isinstance(s, str) else s[k] for s in code) for k in (0, 1))
        add(op, types, inputs, first, out, blocks=True, paths=FUNCTION, change=(first, second), **more)
        add(op, types, inputs, line, (("x", out),), paths=REWRITE)
    # The functions have only the two inputs of the control-flow form, and the condition comes from a comparison.
    for ty in ("i32", V4):
        inputs, test = ((ty, ty), "%x(i32), %y") if ty == "i32" else ((ty, ty, "i32", "i32"), "%z(i32), %w")
        diamond = ["successors: %bb.1, %bb.2", "ENTRY", f"%c:_(i1) = G_ICMP intpred(ult), {test}", "G_BRCOND %c(i1), %bb.1", "G_BR %bb.2",
                   "bb.1:", "successors: %bb.2", (f"%u:_({ty}) = G_XOR %x, %y", f"%u:_({ty}) = G_XOR %y, %x"), "G_BR %bb.2",
                   "bb.2:", f"%r:_({ty}) = G_PHI %x({ty}), %bb.0, %u({ty}), %bb.1"]
        flow("PHI", ty, inputs, diamond, ty, f"%r:_({ty}) = OP %x({ty}), %bb.0")
        flow("BRCOND", f"i1, {ty} value", inputs, diamond, ty, "OP %x, %bb.0")
    xor = "%r:_(i32) = G_XOR %x, %y", "%r:_(i32) = G_XOR %y, %x"
    flow("BR", "i32 value", "i32; i32", ["successors: %bb.1", "ENTRY", "G_BR %bb.1", "bb.1:", xor], "i32", "OP %bb.0")
    flow("BRINDIRECT", "p0", "i32; i32; p0", ["successors: %bb.1", "ENTRY", "G_BRINDIRECT %z(p0)", "bb.1 (machine-block-address-taken):",
                                              xor], "i32", "OP %z(p0)")
    flow("BRJT", "p0, i64", "i32; i32; i64", ["successors: %bb.1", "ENTRY", "%t:_(p0) = G_JUMP_TABLE %jump-table.0",
                                              "G_BRJT %t(p0), %jump-table.0, %z(i64)", "bb.1:", xor], "i32",
         "OP %z(i64), %jump-table.0, %z(i64)", yaml=table.replace("bb.0", "bb.1"))
    flow("INVOKE_REGION_START", "no operand", "i32; i32", ["successors: %bb.1", "ENTRY", "G_INVOKE_REGION_START", "G_BR %bb.1", "bb.1:",
                                                           xor], "i32", "OP")
    address = ["successors: %bb.1", "ENTRY", "G_BR %bb.1", "bb.1.next (ir-block-address-taken %ir-block.next):"]
    add("BLOCK_ADDR", "p0", "", [*address, "%r:_(p0) = OP blockaddress(@SELF, %ir-block.next)"], "p0", blocks=True, paths=FUNCTION,
        ir="  entry:\n    br label %next\n  next:\n    unreachable")
    add("BLOCK_ADDR", "p0", "", "%r:_(p0) = OP blockaddress(@side, %ir-block.next)", "p0", paths=REWRITE)

    # Intrinsics. Each opcode has the forms of the intrinsics that the documentation names, and one ordinary form.
    amd = "target amdgcn-amd-amdhsa gfx1100 ieee-preserve\n"
    add("INTRINSIC", "llvm.amdgcn.mul.i24", "i32; i32", "%r:_(i32) = OP intrinsic(@llvm.amdgcn.mul.i24), %x(i32), %y(i32)", "i32", header=amd)
    add("INTRINSIC", "llvm.riscv.orc.b", "i32", "%r:_(i32) = OP intrinsic(@llvm.riscv.orc.b), %x(i32)", "i32", paths=REWRITE)
    add("INTRINSIC", "llvm.amdgcn.frexp.mant", "f32", "%r:_(f32) = OP intrinsic(@llvm.amdgcn.frexp.mant), %x(f32)", "f32", header=amd)
    add("INTRINSIC", "llvm.amdgcn.groupstaticsize", "", "%r:_(i32) = OP intrinsic(@llvm.amdgcn.groupstaticsize)", "i32", header=amd)
    read = "OP intrinsic(@llvm.amdgcn.readfirstlane), %x(i32)"
    add("INTRINSIC_CONVERGENT", "llvm.amdgcn.readfirstlane", "i32", f"%r:_(i32) = {read}", "i32", header=amd, paths=REWRITE)
    # After a lane read, each result of the function must have the same value in each lane. So the change uses the lane read.
    first = "%m:_(i32) = G_CONSTANT i32 255", "%k:_(i32) = G_CONSTANT i32 15", f"%s:_(i32) = {read}"
    masked = (*first, "%u:_(i32) = G_AND %s, %m", "%r:_(i32) = G_AND %u, %k")
    add("INTRINSIC_CONVERGENT", "llvm.amdgcn.readfirstlane", "i32", masked, "i32", paths=FUNCTION,
        change=(masked, (*first, "%r:_(i32) = G_AND %s, %k")), mutant=(masked, (*first, "%r:_(i32) = G_AND %s, %m")))
    effect("INTRINSIC_W_SIDE_EFFECTS", "llvm.amdgcn.s.sendmsg", "i32", "OP intrinsic(@llvm.amdgcn.s.sendmsg), 0, %x(i32)", header=amd)
    effect("INTRINSIC_CONVERGENT_W_SIDE_EFFECTS", "llvm.amdgcn.s.barrier", "i32", "OP intrinsic(@llvm.amdgcn.s.barrier)", header=amd)

    # System state and variadic arguments.
    add("READCYCLECOUNTER READSTEADYCOUNTER", "i64", "", "%r:_(i64) = OP", "i64")
    add("READ_REGISTER", "i32", "", "%r:_(i32) = OP !0", "i32")
    effect("WRITE_REGISTER", "i32", "i32", "OP !0, %x(i32)")
    add("VAARG", "i32, p5", "p5", "%r:_(i32) = OP %x(p5), 4", "i32")
    effect("VASTART", "p5", "p5", "OP %x(p5) :: (store (s32), addrspace 5)", "p5")

    # Opcodes that a rewrite can have only in a closed library pattern. The pattern is an example of the repository.
    for op, file in (("ANYEXT", "widen-rotr"), ("SDIVFIX", "sdivfix"), ("UDIVFIX", "udivfix-zero"), ("SDIVFIXSAT", "sdivfix16"),
                     ("UDIVFIXSAT", "udivfixsat"), ("INTRINSIC_CONVERGENT", "readanylane"), ("FADD", "bf16-add"),
                     ("STORE", "st2"), ("INTRINSIC_W_SIDE_EFFECTS", "st2"), ("IMPLICIT_DEF", "freeze-trunc"),
                     ("FREEZE", "freeze-shuffle"), ("INSERT_VECTOR_ELT", "slide-insert")):
        found.append(Probe(f"G_{op}", f"examples/{file}.mir", mutant=None, paths=REWRITE, pattern=example(file)))
    for op in ("FSUB", "FMUL", "FDIV"):
        found.append(Probe(f"G_{op}", f"examples/bf16-add.mir with G_{op}", mutant=None, paths=REWRITE,
                           pattern=example("bf16-add").replace("G_FADD", f"G_{op}")))
    found.append(Probe("G_FMAXIMUM", "fp32 ieee, f32, maximum with 0.0 to select", mutant=None, paths=REWRITE, pattern=(
        "fp32 ieee\ninputs %x:_(f32)\n%c:_(f32) = G_CONSTANT i32 0\n%r:_(f32) = G_FMAXIMUM %x, %c\nret %r\n=>\n"
        "%c:_(f32) = G_CONSTANT i32 0\n%p:_(i1) = G_FCMP floatpred(ole), %x, %c\n%r:_(f32) = G_SELECT %p, %c, %x\nret %r\n")))
    for op in ("SMULFIXSAT", "UMULFIXSAT"):
        product = f'[["%r", "G_{op}:0", [32], ["%x", "%y", ["lit", 1, "0"]]]]'
        found.append(Probe(f"G_{op}", "JSON rewrite, i32, scale 0", mutant=None, paths=REWRITE,
                           pattern=f'{{"inputs": [["%x", 32], ["%y", 32]], "guard": ["true"], "source": {product}, '
                                   f'"target": {product}, "outputs": [["%r", "%r"]]}}\n'))
    return found
