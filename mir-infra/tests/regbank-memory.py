"""Check the AMDGPU register bank selection of functions with memory accesses and uninterpreted operations."""
import json
import os
import re
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
gm = ".lake/build/bin/gmir"
os.environ["GMIR_LLC"] = str(root / ".build/llvm/out/bin/llc")

# The value of a name that starts with "s" is uniform: it comes from SGPRs. A 64-bit pointer has two words, as after the legalizer.
ENTRY = {"p": ("p1", "$vgpr0", "$vgpr1"), "q": ("p1", "$vgpr2", "$vgpr3"), "f": ("p0", "$vgpr5", "$vgpr6"), "sp": ("p1", "$sgpr0", "$sgpr1"),
         "x": ("i32", "$vgpr4"), "l": ("p3", "$vgpr7"), "m": ("p5", "$vgpr8"), "y": ("f32", "$vgpr9"), "sx": ("i32", "$sgpr2"), "sy": ("f32", "$sgpr4"),
         "sl": ("p3", "$sgpr6"), "sm": ("p5", "$sgpr7")}


def function(name, sides, banks):
    """Both sides have the inputs that one of them uses. The old side has the same registers without a bank."""
    lines, end = list(sides[banks]), "S_ENDPGM 0"
    used = set(re.findall(r"%(\w+)", " ".join([*sides[0], *sides[1]])))
    if "r" in used:
        lines.append(f"$vgpr16 = COPY %r({'f32' if name.startswith('libm') else 'i32'})")
        end += ", implicit $vgpr16"
    entry, live = [], []
    for value, (ty, *words) in ENTRY.items():
        if value in used:
            live += words
            bank = "sgpr" if words[0].startswith("$sgpr") else "vgpr"
            if len(words) == 2:
                entry += [f"%{value}{k}:{bank}(i32) = COPY {word}" for k, word in enumerate(words)]
                entry.append(f"%{value}:{bank}({ty}) = G_MERGE_VALUES %{value}0(i32), %{value}1(i32)")
            else:
                entry.append(f"%{value}:{bank}({ty}) = COPY {words[0]}")
    lines = ["liveins: " + ", ".join(live), *entry, *lines, end]
    if not banks:
        lines = [re.sub(r":([sv]gpr|vcc)\(", ":_(", line) for line in lines]
    return (f"---\nname: {name}\nlegalized: true\n{'regBankSelected: true' if banks else 'regBankSelected: false'}\n"
            "tracksRegLiveness: true\nbody: |\n  bb.0:\n" + "".join(f"    {line}\n" for line in lines) + "...\n")


def access(space, size=32, kind="load"):
    return f":: ({kind} (i{size}){f', addrspace {space}' if space else ''})"


def sums(pointer, space, *, old_op="G_SEXTLOAD", new_op="G_SEXTLOAD", value="G_ADD", to=None, load=None):
    """A load, a sum with a uniform value and a store. The new side copies the uniform value to a VGPR."""
    def side(new):
        op, add, out = (new_op, value, to or pointer) if new else (old_op, "G_ADD", pointer)
        return [f"%v:vgpr(i32) = {op} %{pointer}(p{space}) {access(space, 8)}", *["%c:vgpr(i32) = COPY %sx(i32)"] * new,
                f"%d:vgpr(i32) = {add} %v, %{'c' if new else 'sx'}", f"G_STORE %d(i32), %{out}(p{space}) {access(space, kind='store')}"]
    return side(False), side(True)


def update(result, pointer, value, op="XCHG", order="monotonic", size=32, space=1):
    return (f"%{result}:vgpr(i32) = G_ATOMICRMW_{op} %{pointer}(p{space}), %{value} :: "
            f"(load store {order} (i{size}){f', addrspace {space}' if space else ''})")


def store(value, pointer):
    return f"G_STORE %{value}(i32), %{pointer}(p1) {access(1, kind='store')}"


def narrow(op, *, pointer="p", result="vgpr", operand="vgpr", used=True):
    """An atomic operation on 16 bits with 32-bit registers. The tool removes the extension and the wide result before the proof."""
    space = {"p": 1, "l": 3}[pointer]
    lines = ["%h:vgpr(i16) = G_TRUNC %x(i32)", "%e:vgpr(i32) = G_ANYEXT %h(i16)",
             f"%u:vgpr(i32) = G_ATOMICRMW_{op} %{pointer}(p{space}), %e :: (load store monotonic (i16), addrspace {space})",
             *(["%t:vgpr(i16) = G_TRUNC %u(i32)", "%r:vgpr(i32) = G_ZEXT %t(i16)"] if used else ["%r:vgpr(i32) = COPY %x(i32)"])]
    return lines, [line.replace("%e:vgpr", f"%e:{operand}").replace("%u:vgpr", f"%u:{result}") for line in lines]


def low(size, operation):
    """Use the low bits of the result %u of an atomic operation."""
    return [operation, f"%t:vgpr(i{size}) = G_TRUNC %u(i32)", f"%r:vgpr(i32) = G_ZEXT %t(i{size})"]


def compare(old="x", new="sx", *, size=32, bank="vgpr"):
    """A compare-exchange operation with a success bit for each lane."""
    line = (f"%u:{bank}(i32), %s:vcc(i1) = G_ATOMIC_CMPXCHG_WITH_SUCCESS %p(p1), %{old}, %{new} :: "
            f"(load store monotonic monotonic (i{size}), addrspace 1)")
    return [line, "%r:vgpr(i32) = COPY %u(i32)"] if size == 32 else low(size, line)


def swap_if(old, new):
    return f"%r:vgpr(i32) = G_ATOMIC_CMPXCHG %p(p1), %{old}, %{new} :: (load store monotonic monotonic (i32), addrspace 1)"


def reads(name, space, *, add="G_ADD"):
    """A load through a pointer in one SGPR, and a store through the VGPR pointer of the same address space."""
    load, save = f"%v:vgpr(i32) = G_LOAD %{{}}(p{space}) {access(space)}", f"G_STORE %d(i32), %{name}(p{space}) {access(space, kind='store')}"
    return ([load.format("s" + name), "%d:vgpr(i32) = G_ADD %v, %x", save],
            [f"%cp:vgpr(p{space}) = COPY %s{name}(p{space})", load.format("cp"), f"%d:vgpr(i32) = {add} %v, %x", save])


def fill(bank, value="%x"):
    size = "%k:sgpr(i64) = G_CONSTANT i64 3"
    return [size, f"%b:{bank}(i8) = G_TRUNC {value}(i32)", "G_MEMSET %p(p1), %b(i8), %k(i64), 0 :: (store (i8), addrspace 1)"]


COPY = "%c:vgpr(i32) = COPY %sx(i32)"
LOAD = f"%v:vgpr(i32) = G_LOAD %p(p1) {access(1)}"
UNIFORM = f"%v:vgpr(i32) = G_LOAD %sp(p1) {access(1)}"
DOUBLE = "%d:sgpr(i32) = G_ADD %sx, %sx"
# The value has a different bank on the new side. The new address is the pointer %p plus the offset %w.
INDEXED = f"%w:vgpr(i64) = G_MERGE_VALUES %x(i32), %x(i32)\n    %v:{{}}(i32), %n:vgpr(p1) = G_INDEXED_LOAD %p(p1), %w, 0 {access(1)}"
OFFSET = "%k:sgpr(i64) = G_CONSTANT i64 4\n    %n:{}(p1) = nuw G_PTR_ADD %q, %k(i64)"
INDEXED_STORE = store("v", "n")

RIGHT = {
    "load_flat": sums("f", 0), "load_global": sums("p", 1), "load_local": sums("l", 3), "load_private": sums("m", 5),
    # Each lane reads the same address, with and without a copy to a VGPR.
    "load_uniform": ([UNIFORM, store("v", "q")], ["%cp:vgpr(p1) = COPY %sp(p1)", UNIFORM.replace("%sp", "%cp"), store("v", "q")]),
    "pointer_flags_kept": ([OFFSET.format("vgpr"), store("sx", "n")], [COPY, OFFSET.format("vgpr"), store("c", "n")]),
    "load_scalar_address": ([UNIFORM, "%d:vgpr(i32) = G_ADD %v, %x", store("d", "sp")], [UNIFORM, "%d:vgpr(i32) = G_ADD %x, %v", store("d", "sp")]),
    # Each lane writes its value. The bank of an operand of a store is free.
    "store_scalar_value": ([DOUBLE, store("d", "q")], [DOUBLE, store("d", "q")]),
    "store_scalar_address": (["%d:vgpr(i32) = G_ADD %x, %sx", store("d", "sp")], [COPY, "%d:vgpr(i32) = G_ADD %x, %c", store("d", "sp")]),
    "atomic": ([update("r", "p", "sx")], [COPY, update("r", "p", "c")]),
    "atomic_add": ([update("r", "p", "sx", "ADD")], [COPY, update("r", "p", "c", "ADD")]),
    # A uniform operand and a different result for each lane.
    "atomic_scalar_value": ([update("r", "p", "sx")], ["%cp:vgpr(p1) = COPY %p(p1)", update("r", "cp", "sx")]),
    "low_16": (low(16, update("u", "p", "sx", "ADD", size=16)), [COPY, *low(16, update("u", "p", "c", "ADD", size=16))]),
    "low_8": (low(8, update("u", "p", "sx", "UMAX", size=8)), [COPY, *low(8, update("u", "p", "c", "UMAX", size=8))]),
    "low_scalar_value": (low(16, update("u", "p", "sx", size=16)), low(16, update("u", "p", "sx", size=16))[:1] +
                         ["%t:vgpr(i16) = G_TRUNC %u(i32)", "%k:sgpr(i32) = G_CONSTANT i32 65535", "%c:vgpr(i32) = COPY %k(i32)",
                          "%r:vgpr(i32) = G_AND %u, %c"]),
    "compare": ([swap_if("x", "sx")], [COPY, swap_if("x", "c")]), "compare_success": (compare(), [COPY, *compare(new="c")]),
    "compare_16": (compare(size=16), [COPY, *compare(new="c", size=16)]), "compare_8": (compare(size=8), [COPY, *compare(new="c", size=8)]),
    "fill": (fill("vgpr", "%sx"), [COPY, *fill("vgpr", "%c")]),
    # A pointer of 32 bits in one SGPR.
    "load_scalar_local": reads("l", 3), "load_scalar_private": reads("m", 5),
    "narrow_add": narrow("ADD"), "narrow_local": narrow("XCHG", pointer="l"),
    "libm": (["%r:vgpr(f32) = G_FSIN %sy"], ["%c:vgpr(f32) = COPY %sy(f32)", "%r:vgpr(f32) = G_FSIN %c"]),
}
WRONG = {
    "wrong_extension_flat": sums("f", 0, new_op="G_ZEXTLOAD"), "wrong_extension_local": sums("l", 3, new_op="G_ZEXTLOAD"),
    "wrong_value_global": sums("p", 1, value="G_SUB"), "wrong_value_private": sums("m", 5, value="G_SUB"),
    "wrong_address": ([LOAD, store("v", "q")], [LOAD, store("v", "p")]),
    "wrong_scalar_local": reads("l", 3, add="G_XOR"), "wrong_scalar_private": reads("m", 5, add="G_XOR"),
    "wrong_low_16": (low(16, update("u", "p", "sx", "ADD", size=16)), [COPY, *low(16, update("u", "p", "c", "SUB", size=16))]),
    "wrong_low_8": (low(8, update("u", "p", "sx", "ADD", size=8)), [COPY, *low(8, update("u", "p", "x", "ADD", size=8))]),
    "wrong_low_bits": (low(16, update("u", "p", "sx", size=16)), [COPY, *low(8, update("u", "p", "c", size=16))]),
    "wrong_compare": ([swap_if("x", "sx")], [COPY, swap_if("c", "x")]),
    "wrong_compare_16": (compare(size=16), [COPY, *compare("c", "x", size=16)]),
    # The two operations have equal attributes, so only the values are different.
    "wrong_atomic_order": ([update("v", "p", "sx"), update("r", "p", "x", "ADD")], [update("r", "p", "x", "ADD"), update("v", "p", "sx")]),
    "wrong_atomic": ([update("r", "p", "sx")], [update("r", "p", "x")]),
    "wrong_order": ([store("x", "q"), store("sx", "p")], [COPY, store("c", "p"), store("x", "q")]),
}
# The model has no proof for a different list of atomic accesses.
DIFFERENT = {
    "atomic_dropped": ([update("v", "p", "sx"), update("r", "p", "x")], [update("r", "p", "x")]),
    "atomic_repeated": ([update("r", "p", "x")], [update("v", "p", "x"), update("r", "p", "x")]),
    "atomic_moved": ([store("x", "p"), update("r", "p", "sx")], [update("r", "p", "sx"), store("x", "p")]),
    "atomic_order": ([update("r", "p", "sx", order="seq_cst")], [COPY, update("r", "p", "c")]),
    "atomic_scope": ([update("r", "p", "sx")], [COPY, update("r", "p", "c", order='syncscope("agent") monotonic')]),
    "atomic_width": (low(8, update("u", "p", "sx", size=16)), low(8, update("u", "p", "sx", size=8))),
    "atomic_space": ([update("r", "p", "sx")], ["%g:vgpr(p0) = G_MERGE_VALUES %p0(i32), %p1(i32)", update("r", "g", "sx", space=0)]),
    "atomic_plain": ([update("r", "p", "sx")], [LOAD.replace("%v", "%r"), store("sx", "p")]),
}
MEMORY, LANE = "SGPR result of a memory access", "lane-varying input to scalar bank"
REFUSED = {
    "scalar_load": ([UNIFORM, store("v", "q")], [UNIFORM.replace("v:vgpr", "v:sgpr"), store("v", "q")], MEMORY),
    "scalar_load_lane": ([LOAD, store("v", "q")], [LOAD.replace("v:vgpr", "v:sgpr"), store("v", "q")], MEMORY),
    "scalar_load_private": ([f"%v:vgpr(i32) = G_LOAD %m(p5) {access(5)}", store("v", "q")],
                            [f"%v:sgpr(i32) = G_LOAD %m(p5) {access(5)}", store("v", "q")], MEMORY),
    "scalar_load_after_write": ([update("v", "sp", "x"), UNIFORM.replace("%v", "%r")],
                                [update("v", "sp", "x"), UNIFORM.replace("v:vgpr", "u:sgpr"), "%r:vgpr(i32) = COPY %u(i32)"], MEMORY),
    "scalar_atomic": ([update("r", "sp", "sx")], [update("u", "sp", "sx").replace("u:vgpr", "u:sgpr"), "%r:vgpr(i32) = COPY %u(i32)"], MEMORY),
    "narrow_result_add": (*narrow("ADD", result="sgpr"), MEMORY), "narrow_result_xchg": (*narrow("XCHG", result="sgpr"), MEMORY),
    "narrow_result_and": (*narrow("AND", result="sgpr"), MEMORY), "narrow_result_umax": (*narrow("UMAX", result="sgpr"), MEMORY),
    "narrow_result_local": (*narrow("ADD", pointer="l", result="sgpr"), MEMORY),
    "compare_result": (compare(), compare(bank="sgpr"), MEMORY), "compare_result_8": (compare(size=8), compare(size=8, bank="sgpr"), MEMORY),
    "compare_result_16": (compare(size=16), compare(size=16, bank="sgpr"), MEMORY),
    "low_result_16": (low(16, update("u", "p", "sx", size=16)), low(16, update("u", "p", "sx", size=16).replace("u:vgpr", "u:sgpr")), MEMORY),
    "low_result_8": (low(8, update("u", "p", "sx", size=8)), low(8, update("u", "p", "sx", size=8).replace("u:vgpr", "u:sgpr")), MEMORY),
    "indexed_result": ([INDEXED.format("vgpr"), INDEXED_STORE], [INDEXED.format("sgpr"), INDEXED_STORE], MEMORY),
    "fill_value": (fill("vgpr"), fill("sgpr"), LANE),
    "atomic_freeze": ([update("v", "p", "sx"), "%r:vgpr(i32) = G_FREEZE %v"],) * 2 + ("G_FREEZE together with G_ATOMICRMW_XCHG",),
    "atomic_extension": ([update("v", "p", "sx"), "%t:vgpr(i16) = G_TRUNC %v(i32)", "%r:vgpr(i32) = G_ANYEXT %t(i16)"],) * 2 +
                        ("G_ANYEXT together with G_ATOMICRMW_XCHG",),
    "narrow_operand_add": (*narrow("ADD", operand="sgpr"), LANE), "narrow_operand_local": (*narrow("ADD", pointer="l", operand="sgpr"), LANE),
    "narrow_operand_only": (*narrow("XCHG", operand="sgpr", used=False), LANE),
    "pointer_flags": ([OFFSET.format("vgpr"), store("x", "n")], [OFFSET.format("sgpr"), store("x", "n")], LANE),
    "scalar_address": ([store("x", "q")], ["%cp:sgpr(p1) = COPY %q(p1)", store("x", "cp")], LANE),
    "scalar_value": ([store("x", "q")], ["%u:sgpr(i32) = COPY %x(i32)", store("u", "q")], LANE),
    "lane_read": ([LOAD, store("v", "q")], [LOAD, "%u:sgpr(i32) = G_AMDGPU_READANYLANE %v", store("u", "q")], "lane read in a function with a memory access"),
    **{name: ([LOAD, store("v", "q")], [LOAD, f"%u:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.{name.replace('_', '')}), {args}", store("u", "q")],
              "lane read in a function with a memory access") for name, args in {"read_first_lane": "%v(i32)", "read_lane": "%v(i32), %sx(i32)"}.items()},
    "lane_read_condition": (["%d:vcc(i1) = G_ICMP intpred(eq), %sx(i32), %sx", "%u:vgpr(i32) = G_ZEXT %d(i1)", update("r", "p", "u")],
                            ["%d:vcc(i1) = G_ICMP intpred(eq), %sx(i32), %sx", "%u:sgpr(i32) = G_AMDGPU_COPY_SCC_VCC %d(i1)", update("r", "p", "u")],
                            "lane read in a function with a memory access"),
    # The closed list of operations that can write an SGPR does not have G_FSIN.
    "libm_scalar": (["%r:vgpr(f32) = G_FSIN %sy"], ["%u:sgpr(f32) = G_FSIN %sy", "%r:vgpr(f32) = COPY %u(f32)"],
                    "SGPR result of an operation that is not known to be uniform: G_FSIN"),
    "libm_lane": (["%r:vgpr(f32) = G_FSIN %y"], ["%u:sgpr(f32) = G_FSIN %y", "%r:vgpr(f32) = COPY %u(f32)"], LANE),
    "workitem": (["%w:vgpr(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.x)", store("w", "q")],) * 2 + ("workitem ID in a function with register banks",),
}
# The output directory, the cases and the exit code.
RUNS = {"regbank-memory": (RIGHT, 0), "regbank-memory-wrong": (WRONG, 4), "regbank-memory-different": (DIFFERENT, 5), "regbank-memory-refused": (REFUSED, 3)}


def files(out, cases):
    """Write the two sides of the cases."""
    head = ('--- |\n  target triple = "amdgcn-amd-amdhsa"\n' + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in cases) +
            '  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }\n...\n')
    paths = [Path(f"{out}-{side}.mir") for side in (0, 1)]
    for side, path in enumerate(paths):
        path.write_text(head + "".join(function(name, case[:2], banks=side == 1) for name, case in cases.items()))
    return paths


def check(cases, rows):
    assert rows.keys() == cases.keys(), rows.keys()
    for name, row in rows.items():
        if cases is REFUSED:
            assert (row["status"], row["reason"]) == ("UNSUPPORTED", REFUSED[name][2]), (name, row)
        elif cases is DIFFERENT:
            assert row["status"] == "UNKNOWN" and "the memory accesses is different" in row["reason"] and "witness" not in row, (name, row)
        else:
            assert (row["status"], row["scope"]) == ("PROVED" if cases is RIGHT else "REFUTED", "Function"), (name, row)
            assert row["theorem"] == ("opaqueVerified" if name.startswith("libm") else "programVerified"), (name, row)
            assert ("witness" in row) == (cases is WRONG), (name, row)


if __name__ == "__main__":
    for out, (cases, code) in RUNS.items():
        if sys.argv[1] == "prove":
            result = subprocess.run([gm, "diff", *files(out, cases), "--forward", "--strict-ci", "--output", out], capture_output=True, text=True)
            assert result.returncode == code, (result.returncode, result.stdout, result.stderr)
            check(cases, json.loads(result.stdout)["runs"][0]["functions"])
        elif cases is RIGHT or cases is WRONG:
            result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
            assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1, result
