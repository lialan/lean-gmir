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
...
'''
ENTRY = ["%x:_(f32) = COPY $vgpr0", "%y:_(f32) = COPY $vgpr1", "%v:_(<4 x f32>) = COPY $vgpr4_vgpr5_vgpr6_vgpr7",
         "%d:_(f64) = COPY $vgpr2_vgpr3", "%w:_(<2 x f32>) = COPY $vgpr2_vgpr3",
         "%ptr:_(p1) = COPY $vgpr4_vgpr5", "%off:_(i64) = COPY $vgpr6_vgpr7", "%word:_(i32) = COPY $vgpr0"]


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
    group = "" if arm else "#0 "
    names = "".join(f"  define void @{name}() {group}{{\n    unreachable\n  }}\n" for name in cases)
    functions = "".join(f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n" +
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
# The integral operations of the library have exact results, so each direction has a proof.
EQUAL = {
    "seq_fadd": pair([ADD.format("")], [LANES, *chain("G_FADD", "xabce")], ["r"]),
    "seq_fmul": pair([MUL.format("")], [LANES, *chain("G_FMUL", "xabce")], ["r"]),
    "seq_fadd_nnan": pair([ADD.format("nnan ")], [LANES, *chain("G_FADD", "xabce", "nnan ")], ["r"]),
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


ARM = {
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
REFUSED = {
    "seq_fadd_ninf": pair([ADD.format("ninf ")], [LANES, *chain("G_FADD", "xabce", "ninf ")], ["r"], "UNSUPPORTED",
                          "G_VECREDUCE_SEQ_FADD: the flag ninf without nnan"),
}

SETS = (("equal", EQUAL, 0), ("aarch64", ARM, 4, "--forward"), ("one-way", ONE_WAY, 0, "--forward"), ("wrong", WRONG, 4, "--forward"), ("open", OPEN, 5, "--forward"),
        ("refused", REFUSED, 3, "--forward"))
if sys.argv[1] == "prove":
    for case in SETS:
        compare(*case)
else:
    for name, *_ in SETS:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert result["status"] == "ACCEPTED", name
        assert result["summary"] == json.loads(Path(name, "report.json").read_bytes())["summary"]
