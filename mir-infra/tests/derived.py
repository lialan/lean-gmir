"""Check operations that LLVM defines by other generic instructions, with fixed function pairs."""
import json
import os
import re
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
gm = ".lake/build/bin/gmir"
os.environ["GMIR_LLC"] = str(root / ".build/llvm/out/bin/llc")

HEAD = '''--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
  target triple = "amdgcn-amd-amdhsa"
'''
TAIL = '''  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
  attributes #1 = { denormal_fpenv(preservesign|ieee) "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
  !scopes = !{!0}
  !0 = !{!1}
  !1 = distinct !{!1, !2}
  !2 = distinct !{!2}
...
'''
ENTRY = ["%x:_(f32) = COPY $vgpr0", "%y:_(f32) = COPY $vgpr1", "%v:_(<4 x f32>) = COPY $vgpr4_vgpr5_vgpr6_vgpr7",
         "%d:_(f64) = COPY $vgpr2_vgpr3", "%w:_(<2 x f32>) = COPY $vgpr2_vgpr3",
         "%ptr:_(p1) = COPY $vgpr4_vgpr5", "%off:_(i64) = COPY $vgpr6_vgpr7", "%word:_(i32) = COPY $vgpr0",
         "%src:_(p1) = COPY $vgpr6_vgpr7", "%len:_(i64) = COPY $vgpr2_vgpr3"]


def body(lines, outputs):
    """The function reads only the inputs that it uses. An output has the type f32, or the type after its name."""
    copies = []
    for i, output in enumerate(outputs):
        name, _, ty = output.partition(":")
        reg = f"$vgpr{16 + 2 * i}" + (f"_vgpr{17 + 2 * i}" if ty == "p1" else "")
        copies.append(f"{reg} = COPY %{name}({ty or 'f32'})")
    end = ", ".join(["S_ENDPGM 0", *("implicit " + copy.split(" = ")[0] for copy in copies)])
    live = "liveins: " + ", ".join(f"$vgpr{i}" for i in range(8))
    used = set(re.findall(r"%(\w+)", " ".join([*lines, *copies])))
    return ["bb.0:", live, *(line for line in ENTRY if line[1:line.index(":")] in used), *lines, *copies, end]


def module(cases, side):
    """The cases of one file have one target. An AArch64 body has its own return."""
    arm = any("RET_ReallyLR" in line for case in cases.values() for line in case[side])
    head, tail = ('--- |\n  target triple = "aarch64-linux-gnu"\n', "...\n") if arm else (HEAD, TAIL)
    # The results of these functions can be flushed, but not their operands.
    flushed = {name for name in cases if name.endswith("_flushed")}
    names = "".join(f"  define void @{name}() {'' if arm else '#1 ' if name in flushed else '#0 '}{{\n    unreachable\n  }}\n"
                    for name in cases)
    modes = "machineFunctionInfo:\n  mode:\n    fp32-output-denormals: false\n    fp64-fp16-output-denormals: false\n"
    table = "jumpTable:\n  kind: block-address\n  entries:\n    - id: 0\n      blocks: [ '%bb.0' ]\n"
    functions = "".join(f"---\nname: {name}\ntracksRegLiveness: true\n" +
                        (table if "%jump-table" in str(case[side]) else "") + (modes if name in flushed else "") + "body: |\n" +
                        "".join(("  " if line.startswith("bb.") else "    ") + line + "\n" for line in case[side]) + "...\n"
                        for name, case in cases.items())
    return head + names + tail + functions


def compare(directory, cases, code, *options):
    paths = []
    for side in range(2):
        path = Path(f"{directory}-{side}.mir")
        path.write_text(module(cases, side))
        paths.append(path)
    result = subprocess.run([gm, "diff", *paths, *options, "--strict-ci", "--no-cache", "--output", directory],
                            capture_output=True, text=True)
    assert result.returncode == code, (result.returncode, result.stdout, result.stderr)
    run, = json.loads(result.stdout)["runs"]
    rows = run["functions"]
    assert rows.keys() == cases.keys(), rows.keys()
    for name, (_, _, status, detail) in cases.items():
        row = rows[name]
        assert row["status"] == status, (name, row)
        for field, names in FIELDS.items():
            assert (field in row) == (name in names), (name, field, row)
        if directory == "both":
            # The new side can use each order and each rule for equal ranges. So only one direction has a proof.
            back = row["reverse"]
            assert row["forwardStatus"] == "PROVED" and row["theorem"] == "programVerified", (name, row)
            assert back["status"] == "UNKNOWN" and back["reason"] == detail and "claim" not in back, (name, row)
            assert row["conclusion"] == "unresolved", (name, row)
            continue
        if status == "PROVED":
            assert row["theorem"] == (detail or "programVerified") and row["scope"] == "Function", (name, row)
            if not options:
                assert row["reverse"]["status"] == "PROVED", (name, row)
        elif status == "REFUTED":
            assert "witness" in row, (name, row)
        else:
            assert detail in row["reason"] and "witness" not in row and "claim" not in row, (name, row)


def pair(old, new, outputs, status="PROVED", detail=""):
    """`detail` is the theorem of a proof, or a part of the reason. A tuple in `outputs` has the outputs of each side."""
    left, right = outputs if isinstance(outputs, tuple) else (outputs, outputs)
    return body(old, left), body(new, right), status, detail


LANES = "%a:_(f32), %b:_(f32), %c:_(f32), %e:_(f32) = G_UNMERGE_VALUES %v(<4 x f32>)"


def chain(op, lanes, flags=""):
    """Apply `op` from left to right. The result is %r."""
    names = [*(f"t{k}" for k in range(len(lanes) - 2)), "r"]
    return [f"%{name}:_(f32) = {flags}{op} %{names[k - 1] if k else lanes[0]}, %{lanes[k + 1]}" for k, name in enumerate(names)]


def tree(op, flags=""):
    """The order of LegalizerHelper::fewerElementsVectorReductions for scalar parts."""
    return [LANES, f"%p:_(f32) = {flags}{op} %a, %b", f"%q:_(f32) = {flags}{op} %c, %e", f"%r:_(f32) = {flags}{op} %p, %q"]


ADD, MUL = ("%r:_(f32) = {}G_VECREDUCE_SEQ_F" + op + " %x(f32), %v(<4 x f32>)" for op in ("ADD", "MUL"))
FREE = "%r:_(f32) = {}G_VECREDUCE_{} %v(<4 x f32>)"
MODF = "%r:_(f32), %s:_(f32) = {}G_FMODF %x"
PARTS = "%x0:_(f32), %x1:_(f32) = G_UNMERGE_VALUES %w(<2 x f32>)"
VECTOR = ["%f:_(<2 x f32>), %i:_(<2 x f32>) = G_FMODF %w", "%r:_(f32), %r1:_(f32) = G_UNMERGE_VALUES %f(<2 x f32>)",
          "%s:_(f32), %s1:_(f32) = G_UNMERGE_VALUES %i(<2 x f32>)"]
SCALARS = [PARTS, "%r:_(f32), %s:_(f32) = G_FMODF %x0", "%r1:_(f32), %s1:_(f32) = G_FMODF %x1"]
NEGATE = "%n:_(f32) = G_FNEG %r", "%m:_(f32) = G_FNEG %n"
GLOBAL = "addrspace 1)"


def load(op, mode, flags="s32"):
    return [f"%r:_(i32), %s:_(p1) = {op} %ptr(p1), %off(i64), {mode} :: (load ({flags}), {GLOBAL}"]


def split_load(op, mode, flags="s32"):
    """The address and the access as separate instructions."""
    return ["%s:_(p1) = G_PTR_ADD %ptr, %off(i64)", f"%r:_(i32) = {op} %{'s' if mode else 'ptr'}(p1) :: (load ({flags}), {GLOBAL}"]


def store(mode):
    return [f"%s:_(p1) = G_INDEXED_STORE %word(i32), %ptr(p1), %off(i64), {mode} :: (store (s32), {GLOBAL}"]


def split_store(mode):
    return ["%s:_(p1) = G_PTR_ADD %ptr, %off(i64)", f"G_STORE %word(i32), %{'s' if mode else 'ptr'}(p1) :: (store (s32), {GLOBAL}"]


BOTH = ["r:i32", "s:p1"]


def block(op, size, source="%src(p1)", flags="", align=4):
    """A block operation. Its memory operands have one byte for each length, as the IRTranslator makes them."""
    tail = "" if op.endswith("_INLINE") else ", 0"
    memory = f":: ({flags}store (s8), align {align}, {GLOBAL}"
    if source.endswith("(p1)"):
        memory += f", ({flags}load (s8), align {align}, {GLOBAL}"
    length = "%len" if size is None else "%n"
    head = [] if size is None else [f"%n:_(i64) = G_CONSTANT i64 {size}"]
    return [*head, f"{op} %ptr(p1), " + (f"{source}, " if source else "") + f"{length}(i64){tail} {memory}"]


def steps(order, ty="i32", value=""):
    """Loads and stores of 4 bytes, for example l0 s0 l4 s4. The value of a store is the load at the same offset, or `value`."""
    lines, size = [], ty.replace("i", "s")
    for step in order.split():
        load, at = step[0] == "l", int(step[1:])
        pointer = "src" if load else "ptr"
        if at:
            lines += [f"%o{step}:_(i64) = G_CONSTANT i64 {at}", f"%p{step}:_(p1) = G_PTR_ADD %{pointer}, %o{step}(i64)"]
            pointer = f"p{step}"
        lines.append(f"%v{at}:_({ty}) = G_LOAD %{pointer}(p1) :: (load ({size}), align 4, {GLOBAL}" if load else
                     f"G_STORE %{value or f'v{at}'}({ty}), %{pointer}(p1) :: (store ({size}), align 4, {GLOBAL}")
    return lines


def local_copy():
    """A copy from private memory to flat memory."""
    return ["%flat:_(p0) = COPY $vgpr4_vgpr5", "%private:_(p5) = COPY $vgpr6", "%n:_(i64) = G_CONSTANT i64 4",
            "G_MEMCPY %flat(p0), %private(p5), %n(i64), 0 :: (store (s8), align 4), (load (s8), align 4, addrspace 5)"]


BYTE = "%byte:_(i8) = G_TRUNC %word(i32)"
SPLAT = [BYTE, "%wide:_(i32) = G_ZEXT %byte(i8)", "%ones:_(i32) = G_CONSTANT i32 16843009", "%fill:_(i32) = G_MUL %wide, %ones"]
DEAD = "%dead:_(i32) = G_ADD %word, %word"
# The integral operations of the library have exact results, so each direction has a proof.
EQUAL = {
    "seq_fadd": pair([ADD.format("")], [LANES, *chain("G_FADD", "xabce")], ["r"]),
    "seq_fmul": pair([MUL.format("")], [LANES, *chain("G_FMUL", "xabce")], ["r"]),
    "seq_fadd_nnan": pair([ADD.format("nnan ")], [LANES, *chain("G_FADD", "xabce", "nnan ")], ["r"]),
    # The flag goes to each step, as LegalizerHelper does it.
    "seq_fadd_nsz": pair([ADD.format("nsz ")], [LANES, *chain("G_FADD", "xabce", "nsz ")], ["r"]),
    "modf_nsz": pair([MODF.format("nsz "), *NEGATE], [MODF.format("nsz ")], (["m", "s"], ["r", "s"])),
    "seq_fadd_kept": pair([ADD.format(""), *NEGATE], [ADD.format("")], (["m"], ["r"])),
    "modf_kept": pair([MODF.format(""), *NEGATE], [MODF.format("")], (["m", "s"], ["r", "s"])),
    "modf_lanes": pair(VECTOR, SCALARS, ["r", "r1", "s", "s1"]),
    "load_post": pair(load("G_INDEXED_LOAD", 0), split_load("G_LOAD", 0), BOTH),
    "load_pre": pair(load("G_INDEXED_LOAD", 1), split_load("G_LOAD", 1), BOTH),
    "sextload_post": pair(load("G_INDEXED_SEXTLOAD", 0, "s8"), split_load("G_SEXTLOAD", 0, "s8"), BOTH),
    "zextload_pre": pair(load("G_INDEXED_ZEXTLOAD", 1, "s16"), split_load("G_ZEXTLOAD", 1, "s16"), BOTH),
    "store_post": pair(store(0), split_store(0), ["s:p1"]),
    "store_pre": pair(store(1), split_store(1), ["s:p1"]),
}
ORDER = "the order is free: G_VECREDUCE_"
KNOWN = "operation is not known: G_VECREDUCE_"
ONE_WAY = {
    "fmax_tree": pair([FREE.format("", "FMAX")], tree("G_FMAXNUM"), ["r"]),
    "fmin_chain": pair([FREE.format("", "FMIN")], [LANES, *chain("G_FMINNUM", "abce")], ["r"]),
    "fmaximum_vector": pair([FREE.format("", "FMAXIMUM")], [
        "%g:_(<2 x f32>), %h:_(<2 x f32>) = G_UNMERGE_VALUES %v(<4 x f32>)", "%j:_(<2 x f32>) = G_FMAXIMUM %g, %h",
        "%k:_(f32), %l:_(f32) = G_UNMERGE_VALUES %j(<2 x f32>)", "%r:_(f32) = G_FMAXIMUM %k, %l"], ["r"]),
    "fminimumnum_nnan": pair([FREE.format("nnan ", "FMINIMUMNUM")], tree("G_FMINIMUMNUM", "nnan "), ["r"]),
    **{f"{op.lower()}_kept": pair([FREE.format("", op), *NEGATE], [FREE.format("", op)], (["m"], ["r"]), "PROVED", "opaqueVerified")
       for op in "FADD FMUL FMAX FMIN FMAXIMUM FMINIMUM FMAXIMUMNUM FMINIMUMNUM".split()},
}
WRONG = {
    "seq_fadd_order": pair([ADD.format("")], [LANES, *chain("G_FADD", "xecba")], ["r"], "REFUTED"),
    "seq_fmul_start": pair([MUL.format("")], [LANES, *chain("G_FMUL", "abce")], ["r"], "REFUTED"),
    "seq_fadd_product": pair([ADD.format("")], [LANES, *chain("G_FMUL", "xabce")], ["r"], "REFUTED"),
    "modf_swapped": pair([MODF.format("")], [MODF.format("")], (["r", "s"], ["s", "r"]), "REFUTED"),
    "modf_floor": pair([MODF.format("")], [MODF.format(""), "%t:_(f32) = G_FFLOOR %x"], (["r", "s"], ["r", "t"]), "REFUTED"),
}
WRONG |= {
    "load_mode": pair(load("G_INDEXED_LOAD", 0), split_load("G_LOAD", 1), BOTH, "REFUTED"),
    "load_extension": pair(load("G_INDEXED_SEXTLOAD", 0, "s8"), split_load("G_ZEXTLOAD", 0, "s8"), BOTH, "REFUTED"),
    "zextload_extension": pair(load("G_INDEXED_ZEXTLOAD", 0, "s8"), split_load("G_SEXTLOAD", 0, "s8"), BOTH, "REFUTED"),
    "store_mode": pair(store(1), split_store(0), ["s:p1"], "REFUTED"),
    "store_address": pair(store(1), [*store(1), "%u:_(p1) = G_PTR_ADD %s, %off(i64)"], (["s:p1"], ["u:p1"]), "REFUTED"),
}


def arm(lines, status="PROVED", detail=""):
    """The two sides of an AArch64 pair, the target whose combiner makes the indexed opcodes."""
    entry = ["bb.0:", "liveins: $x0, $x1, $w2", "%p:_(p0) = COPY $x0", "%o:_(i64) = COPY $x1", "%v:_(i32) = COPY $w2"]
    return *([*entry, *side] for side in lines), status, detail


def arm_store(mode, split):
    code = (["%s:_(p0) = G_PTR_ADD %p, %o(i64)", f"G_STORE %v(i32), %{'s' if mode else 'p'}(p0) :: (store (s32))"] if split else
            [f"%s:_(p0) = G_INDEXED_STORE %v(i32), %p(p0), %o(i64), {mode} :: (store (s32))"])
    return [*code, "$x0 = COPY %s(p0)", "RET_ReallyLR implicit $x0"]


def arm_load(mode, split):
    code = (["%s:_(p0) = G_PTR_ADD %p, %o(i64)", f"%r:_(i32) = G_LOAD %{'s' if mode else 'p'}(p0) :: (load (s32))"] if split else
            [f"%r:_(i32), %s:_(p0) = G_INDEXED_LOAD %p(p0), %o(i64), {mode} :: (load (s32))"])
    return [*code, "$x0 = COPY %s(p0)", "$w1 = COPY %r(i32)", "RET_ReallyLR implicit $x0, implicit $w1"]


BLOCKS = {
    "copy_word": pair(block("G_MEMCPY", 4), steps("l0 s0"), []),
    "copy_two": pair(block("G_MEMCPY", 8), steps("l0 s0 l4 s4"), []),
    "copy_vector": pair(block("G_MEMCPY", 16), steps("l0 s0", "<4 x i32>"), []),
    "copy_inline": pair(block("G_MEMCPY_INLINE", 8), steps("l0 s0 l4 s4"), []),
    "copy_nothing": pair(block("G_MEMCPY", 0), [], ["word:i32"]),
    "copy_kept": pair(block("G_MEMCPY", 16), [DEAD, *block("G_MEMCPY", 16)], []),
    "copy_inline_kept": pair(block("G_MEMCPY_INLINE", 8), [DEAD, *block("G_MEMCPY_INLINE", 8)], ["word:i32"], "PROVED", "opaqueVerified"),
    "move_two": pair(block("G_MEMMOVE", 8), steps("l0 l4 s0 s4"), []),
    # The largest length. Eight parts of 16 bytes reach the time limit of Lean.
    "copy_128": pair(block("G_MEMCPY", 128), steps("l0 s0 l64 s64", "<16 x i32>"), []),
    "copy_to_move": pair(block("G_MEMCPY", 8), block("G_MEMMOVE", 8), []),
    "fill_inline": pair([BYTE, *block("G_MEMSET_INLINE", 8, "%byte(i8)")], [*SPLAT, *steps("s0 s4", value="fill")], []),
    "fill_inline_kept": pair([BYTE, *block("G_MEMSET_INLINE", 8, "%byte(i8)")],
                             [BYTE, DEAD, *block("G_MEMSET_INLINE", 8, "%byte(i8)")], []),
    "fill_byte": pair([BYTE, *block("G_MEMSET", 8, "%byte(i8)")], [*SPLAT, *steps("s0 s4", value="fill")], []),
    "fill_constant": pair(["%byte:_(i8) = G_CONSTANT i8 -91", *block("G_MEMSET", 4, "%byte(i8)")],
                          ["%fill:_(i32) = G_CONSTANT i32 -1515870811", *steps("s0", value="fill")], []),
    "fill_zero": pair(block("G_BZERO", 8, ""), ["%fill:_(i32) = G_CONSTANT i32 0", *steps("s0 s4", value="fill")], []),
}
WRONG |= {
    "copy_short": pair(block("G_MEMCPY", 8), steps("l0 s0"), [], "REFUTED"),
    # The first store changes the source of the second load if the ranges overlap.
    "move_early_store": pair(block("G_MEMMOVE", 8), steps("l0 s0 l4 s4"), [], "REFUTED"),
    "fill_wrong_byte": pair([BYTE, *block("G_MEMSET", 8, "%byte(i8)")], [*SPLAT, *steps("s0 s4", value="wide")], [], "REFUTED"),
    "fill_inline_short": pair([BYTE, *block("G_MEMSET_INLINE", 8, "%byte(i8)")], [*SPLAT, *steps("s0", value="fill")], [], "REFUTED"),
    "fill_value": pair(block("G_BZERO", 4, ""), ["%fill:_(i32) = G_CONSTANT i32 1", *steps("s0", value="fill")], [], "REFUTED"),
}

FLAT = ["%q:_(p0) = COPY $x1", "%n:_(i64) = G_CONSTANT i64 8"]
ARM = {
    "arm_copy": arm([[*FLAT, "G_MEMCPY %p(p0), %q(p0), %n(i64), 0 :: (store (s8), align 8), (load (s8), align 8)", "RET_ReallyLR"],
                     [*FLAT, "%w:_(i64) = G_LOAD %q(p0) :: (load (s64))", "G_STORE %w(i64), %p(p0) :: (store (s64))", "RET_ReallyLR"]]),
    "arm_store_pre": arm([arm_store(1, True), arm_store(1, False)]),
    "arm_store_post": arm([arm_store(0, True), arm_store(0, False)]),
    "arm_load_pre": arm([arm_load(1, True), arm_load(1, False)]),
    "arm_load_mode": arm([arm_load(0, True), arm_load(1, False)], "REFUTED"),
}
OPEN = {
    # A minimum in place of a maximum. One order of the steps cannot give a counterexample.
    "fmax_minimum": pair([FREE.format("", "FMAX")], tree("G_FMINNUM"), ["r"], "UNKNOWN", ORDER + "FMAX"),
    # The new side can use each order.
    "fmax_formed": pair(tree("G_FMAXNUM"), [FREE.format("", "FMAX")], ["r"], "UNKNOWN", KNOWN + "FMAX"),
    # The scalar steps are not the only permitted order, and no flag gives a meaning here.
    "fadd_chain": pair([FREE.format("reassoc ", "FADD")], [LANES, *chain("G_FADD", "abce")], ["r"], "UNKNOWN", KNOWN + "FADD"),
}
OPEN |= {
    # LangRef has two rules for equal ranges of this opcode.
    "copy_inline_short": pair(block("G_MEMCPY_INLINE", 8), steps("l0 s0"), [], "UNKNOWN", "equal ranges have two rules: G_MEMCPY_INLINE"),
    # The copy is undefined for ranges that overlap. The query for a counterexample accepts only a new side that returns.
    "copy_formed": pair(steps("l0 s0 l4 s4"), block("G_MEMCPY", 8), [], "UNKNOWN", "kernel did not discharge the complete claim"),
    "move_to_copy": pair(block("G_MEMMOVE", 8), block("G_MEMCPY", 8), [], "UNKNOWN", "kernel did not discharge the complete claim"),
}
RULES = "unconstrained equal ranges of G_MEMCPY_INLINE"
OTHER_WAY = {
    "fmax_tree": (*ONE_WAY["fmax_tree"][:2], "UNKNOWN", "unconstrained order of G_VECREDUCE_FMAX"),
    "copy_inline": (*BLOCKS["copy_inline"][:2], "UNKNOWN", RULES),
    "copy_inline_changed": pair(block("G_MEMCPY_INLINE", 8), block("G_MEMCPY", 8), [], "UNKNOWN", RULES),
    "copy_to_move": (*BLOCKS["copy_to_move"][:2], "UNKNOWN", "kernel did not discharge the complete claim"),
}
FREE_CASES = {"fmax_tree", "fmin_chain", "fmaximum_vector", "fminimumnum_nnan", "fmax_minimum"}
RULE_CASES = {"copy_inline", "copy_inline_changed", "copy_inline_short"}
FIELDS = {
    "freeOrder": FREE_CASES,
    "openRanges": RULE_CASES,
    # Each expanded copy with a part of more than one byte.
    "copies": RULE_CASES | {"copy_word", "copy_two", "copy_vector", "copy_kept", "copy_128", "copy_to_move", "move_two", "copy_short",
                            "move_early_store", "arm_copy", "copy_formed", "move_to_copy"},
}
ALIAS = [line.replace("(store (s8), align 4,", "(store (s8), align 4, !noalias !0,") for line in block("G_MEMCPY_INLINE", 8)]
REFUSED = {
    "load_volatile": pair([line.replace("(load (", "(volatile load (") for line in load("G_INDEXED_LOAD", 0)], split_load("G_LOAD", 0), BOTH,
                          "UNSUPPORTED", "unsupported load"),
    "load_atomic": pair([line.replace("(load (", "(load acquire (") for line in load("G_INDEXED_LOAD", 0)], split_load("G_LOAD", 0), BOTH,
                        "UNSUPPORTED", "G_INDEXED_LOAD: together with an atomic access"),
    "copy_129": pair(block("G_MEMCPY", 129), [DEAD, *block("G_MEMCPY", 129)], [], "UNSUPPORTED",
                     "G_MEMCPY: a length of more than 128 bytes"),
    "copy_private_to_flat": pair(local_copy(), [DEAD, *local_copy()], [], "UNSUPPORTED",
                                 "G_MEMCPY: a flat pointer can name the bytes of the other pointer"),
    "copy_inline_alias": pair(block("G_MEMCPY_INLINE", 8), [DEAD, *ALIAS], [], "UNSUPPORTED", "unsupported attribute memory operand metadata"),
    # The same if only the old side has the operation.
    "copy_inline_alias_lowered": pair(ALIAS, steps("l0 s0 l4 s4"), [], "UNSUPPORTED",
                                      "G_MEMCPY_INLINE: unsupported attribute memory operand metadata"),
    # The fraction of a denormal is a denormal. The model has no choice to flush it.
    "modf_flushed": pair([MODF.format(""), *NEGATE], [MODF.format("")], (["m", "s"], ["r", "s"]), "UNSUPPORTED",
                         "requires preserved denormal results for G_FMODF"),
    "jump_table": pair(["%t:_(p0) = G_JUMP_TABLE %jump-table.0"], [DEAD, "%t:_(p0) = G_JUMP_TABLE %jump-table.0"], ["word:i32"],
                       "UNSUPPORTED", "G_JUMP_TABLE: the branch through a jump table has no model"),
    "copy_variable": pair(block("G_MEMCPY", None), [DEAD, *block("G_MEMCPY", None)], [], "UNSUPPORTED",
                          "G_MEMCPY: the length is not a constant"),
    "copy_volatile": pair(block("G_MEMCPY", 4, flags="volatile "), steps("l0 s0"), [], "UNSUPPORTED", "G_MEMCPY: a volatile access"),
    "copy_after_store": pair(["G_STORE %word(i32), %src(p1) :: (store (s32), addrspace 1)", *block("G_MEMCPY", 8)],
                             ["G_STORE %word(i32), %src(p1) :: (store (s32), addrspace 1)", *steps("l0 s0 l4 s4")], [], "UNSUPPORTED",
                             "G_MEMCPY: a write before the copy can leave a part of the source undefined"),
    "seq_fadd_ninf": pair([ADD.format("ninf ")], [LANES, *chain("G_FADD", "xabce", "ninf ")], ["r"], "UNSUPPORTED",
                          "G_VECREDUCE_SEQ_FADD: the flag ninf without nnan"),
}

SETS = (("equal", EQUAL, 0), ("aarch64", ARM, 4, "--forward"), ("one-way", ONE_WAY, 0, "--forward"), ("blocks", BLOCKS, 0, "--forward"),
        ("wrong", WRONG, 4, "--forward"), ("open", OPEN, 5, "--forward"), ("refused", REFUSED, 3, "--forward"), ("both", OTHER_WAY, 5))
if sys.argv[1] == "prove":
    for case in SETS:
        compare(*case)
else:
    for name, *_ in SETS:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert result["status"] == "ACCEPTED", name
        assert result["summary"] == json.loads(Path(name, "report.json").read_bytes())["summary"]
