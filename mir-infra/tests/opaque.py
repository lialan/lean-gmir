"""Check the preservation claims for operations without a given meaning, with fixed function pairs."""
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
  !registers = !{!0, !1, !2}
  !domains = !{!3, !4}
  !0 = !{!"m0"}
  !1 = !{!"vcc"}
  !2 = !{!"exec"}
  !3 = !{!"amdgpu-synchronize-as", !"local"}
  !4 = !{!"amdgpu-synchronize-as", !"global"}
...
'''
ENTRY = ["%x:_(f32) = COPY $vgpr0", "%y:_(f32) = COPY $vgpr1", "%n:_(i32) = COPY $vgpr2", "%p:_(p1) = COPY $vgpr4_vgpr5",
         "%v:_(<2 x f32>) = COPY $vgpr6_vgpr7", "%c255:_(i32) = G_CONSTANT i32 255", "%c15:_(i32) = G_CONSTANT i32 15"]
# A valid change of an independent calculation, and the same calculation with a wrong mask.
OLD = ["%m:_(i32) = G_AND %n, %c255", "%k:_(i32) = G_AND %m, %c15"]
NEW = ["%k:_(i32) = G_AND %n, %c15"]
WRONG = ["%k:_(i32) = G_AND %n, %c255"]


def body(lines, outputs):
    """The function reads only the inputs that it uses."""
    copies = [f"$vgpr{16 + i} = COPY %{name}({ty})" for i, (name, ty) in enumerate(outputs)]
    end = ", ".join(["S_ENDPGM 0", *(f"implicit $vgpr{16 + i}" for i in range(len(outputs)))])
    live = "liveins: " + ", ".join(f"$vgpr{i}" for i in (0, 1, 2, 4, 5, 6, 7))
    used = set(re.findall(r"%(\w+)", " ".join([*lines, *copies])))
    entry = [line for line in ENTRY if line[1:line.index(":")] in used]
    return ["bb.0:", live, *entry, *lines, *copies, end]


def module(cases, side, head=HEAD, tail=TAIL):
    attributes = " #0" if "#0" in tail else ""
    names = "".join(f"  define void @{name}(){attributes} {{\n    unreachable\n  }}\n" for name in cases)
    functions = "".join(f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n" +
                        "".join(("  " if line.startswith("bb.") else "    ") + line + "\n" for line in case[side]) + "...\n"
                        for name, case in cases.items())
    return head + names + tail + functions


def compare(directory, cases, code, options=("--forward",), **frame):
    paths = []
    for side in range(2):
        path = Path(f"{directory}-{side}.mir")
        path.write_text(module(cases, side, **frame))
        paths.append(path)
    result = subprocess.run([gm, "diff", *paths, *options, "--strict-ci", "--no-cache", "--output", directory],
                            capture_output=True, text=True)
    assert result.returncode == code, (result.returncode, result.stdout, result.stderr)
    run, = json.loads(result.stdout)["runs"]
    rows = run["functions"]
    assert rows.keys() == cases.keys(), rows.keys()
    for name, (_, _, status, reason) in cases.items():
        row = rows[name]
        assert row["status"] == status, (name, row)
        if status == "PROVED":
            assert row["theorem"] == "opaqueVerified" and row["scope"] == "Function" and row["opaque"], (name, row)
            if not options:
                assert row["reverse"]["status"] == "PROVED" and row["reverse"]["theorem"] == "opaqueVerified", (name, row)
        else:
            assert reason in row["reason"] and "witness" not in row and "claim" not in row, (name, row)


def pair(old, new, outputs, status="PROVED", reason="", first=OLD, second=NEW):
    """Two sides with the independent calculation. `new` is None if it is equal to `old`. A tuple in `outputs` has the outputs of
    each side."""
    sides = outputs if isinstance(outputs, tuple) else (outputs, outputs)
    left, right = ([("k", "i32"), *((name, "f32") if isinstance(name, str) else name for name in side)] for side in sides)
    return body([*first, *old], left), body([*(old if new is None else new), *second], right), status, reason


UNARY = "FSIN FCOS FTAN FASIN FACOS FATAN FSINH FCOSH FTANH FEXP FEXP2 FEXP10 FLOG FLOG2 FLOG10".split()
SIN, SIN2 = "%r:_(f32) = G_FSIN %x", "%s:_(f32) = G_FSIN %x"
COS = "%s:_(f32) = G_FCOS %x"
ADD = "%a:_(f32) = G_FADD %r, %y"
CLOCK, CLOCK2 = ("%{}:_(i64) = G_READCYCLECOUNTER".format(name) for name in ("t", "u"))
HALVES = "%t0:_(i32), %t1:_(i32) = G_UNMERGE_VALUES %t(i64)"
HALVES2 = "%u0:_(i32), %u1:_(i32) = G_UNMERGE_VALUES %u(i64)"
# A function can observe four registers.
T, LOW, LOW2 = [("t0", "i32"), ("t1", "i32")], ("t0", "i32"), ("u0", "i32")
FENCE, WEAK = "G_FENCE 7, 1", "G_FENCE 4, 1"
LOCAL, GLOBAL = "G_FENCE 7, 1, mmra !3", "G_FENCE 7, 1, mmra !4"
PREFETCH = "G_PREFETCH %p(p1), 0, 3, 1 :: (load unknown-size, addrspace 1)"
WRITE = "G_WRITE_REGISTER !0, %n(i32)"
BARRIER = "G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS intrinsic(@llvm.amdgcn.s.barrier)"
ROUND = "G_SET_ROUNDING %n(i32)"
HALF = "%b:_(i16) = G_TRUNC %n(i32)", "%g:_(f16) = G_BITCAST %b(i16)"
RESULT = "%d:_(i16) = G_BITCAST %h(f16)", "%e:_(i32) = G_ZEXT %d(i16)"
STORE = "G_STORE %n(i32), %p(p1) :: (store (s32), addrspace 1)"



def target(name, args="%x", result="r", flags="", ty="f32"):
    """A pure intrinsic of AMDGPU. LLVM gives no bit-exact meaning to most of these."""
    return f"%{result}:_({ty}) = {flags}G_INTRINSIC intrinsic(@llvm.amdgcn.{name}), {args}"


LOG, LOG2 = target("log"), target("log", result="s")
ESTIMATE = "log exp2 sin cos rcp rsq sqrt rsq.clamp rcp.legacy".split()


def packed(first="h0", second="h1"):
    """Two lanes of one register. G_BITCAST combines the poison of the result lanes."""
    return ["%u:_(<2 x f16>) = COPY $vgpr5", "%b0:_(f16), %b1:_(f16) = G_UNMERGE_VALUES %u(<2 x f16>)", target("log", "%b0", "l0", ty="f16"),
            target("log", "%b1", "l1", ty="f16"), "%h0:_(f16) = G_FADD %l0, %b1", "%h1:_(f16) = G_FADD %l1, %b0",
            f"%w:_(<2 x f16>) = G_BUILD_VECTOR %{first}(f16), %{second}(f16)", "%z:_(i32) = G_BITCAST %w(<2 x f16>)"]


def epilog(case):
    """The same function as the main part of a shader."""
    return *([line.replace("S_ENDPGM 0, ", "SI_RETURN_TO_EPILOG ") for line in side] for side in case[:2]), *case[2:]


# The operation is kept, and the other instructions change in a valid way.
FUNCTIONS = {
    **{op.lower(): pair([f"%r:_(f32) = G_{op} %x"], None, ["r"]) for op in UNARY},
    "fatan2": pair(["%r:_(f32) = G_FATAN2 %x, %y"], None, ["r"]),
    "fpow": pair(["%r:_(f32) = nnan ninf G_FPOW %x, %y"], None, ["r"]),
    "fpowi": pair(["%r:_(f32) = G_FPOWI %x, %n(i32)"], None, ["r"]),
    "fsincos": pair(["%r:_(f32), %s:_(f32) = G_FSINCOS %x"], None, ["r", "s"]),
    **{"target_" + name.replace(".", "_"): pair([target(name)], None, ["r"]) for name in ESTIMATE},
    "target_fdiv_fast": pair([target("fdiv.fast", "%x, %y")], None, ["r"]),
    "target_fma_legacy": pair([target("fma.legacy", "%x, %y, %x")], None, ["r"]),
    "target_flags": pair([target("rcp", flags="nnan contract afn ")], None, ["r"]),
    "target_merged": pair([LOG, LOG2], [LOG], (["r", "s"], ["r", "r"])),
    "target_unused": pair([LOG, target("exp2", result="s")], [LOG], ["r"]),
    "target_reordered": pair([LOG, target("exp2", result="s")], [target("exp2", result="s"), LOG], ["r", "s"]),
    "target_nested": pair([LOG, target("exp2", "%r", "s")], None, ["s"]),
    "target_arithmetic": pair([LOG, ADD], None, ["a"]),
    "target_and_function": pair([SIN, target("log", "%r", "s")], None, ["s"]),
    "target_double_sign": pair([LOG, "%a:_(f32) = G_FNEG %r", "%b:_(f32) = G_FNEG %a"], [LOG], (["b"], ["r"])),
    "target_epilog": epilog(pair([LOG, ADD], None, ["a"])),
    "target_packed": pair(packed(), None, [("z", "i32")]),
    "merged": pair([SIN, SIN2], [SIN], (["r", "s"], ["r", "r"])),
    "unused": pair([SIN, COS], [SIN], ["r"]),
    "reordered": pair([SIN, COS], [COS, SIN], ["r", "s"]),
    "nested": pair([SIN, "%s:_(f32) = G_FCOS %r"], None, ["s"]),
    "sign_use": pair([SIN, "%a:_(f32) = G_FNEG %r", "%b:_(f32) = G_FNEG %a"], [SIN], (["b"], ["r"])),
    "arithmetic_use": pair([SIN, ADD], None, ["a"]),
    # The entry register has more bits than the operand.
    "half": pair([*HALF, "%h:_(f16) = G_FEXP10 %g", *RESULT], None, [("e", "i32")]),
    "half_event": pair([*HALF, "%h:_(f16) = G_FEXP10 %g", "G_FENCE 7, 1", *RESULT], None, [("e", "i32")]),
    "vector_split": pair(["%w:_(<2 x f32>) = G_FSIN %v", "%r:_(f32), %s:_(f32) = G_UNMERGE_VALUES %w(<2 x f32>)"],
                         ["%i:_(f32), %j:_(f32) = G_UNMERGE_VALUES %v(<2 x f32>)", "%r:_(f32) = G_FSIN %i",
                          "%s:_(f32) = G_FSIN %j"], ["r", "s"]),
}
EVENTS = {
    "clock": pair([CLOCK, HALVES], None, T),
    "steady": pair([CLOCK.replace("CYCLE", "STEADY"), HALVES], None, T),
    "clocks": pair([CLOCK, HALVES, CLOCK2, HALVES2], None, [LOW, LOW2]),
    "fence": pair([FENCE], None, []),
    "fence_domain": pair([LOCAL], None, []),
    "prefetch": pair([PREFETCH], None, []),
    "read_register": pair(["%a:_(i32) = G_READ_REGISTER !0"], None, [("a", "i32")]),
    "write_register": pair([WRITE], None, []),
    "barrier": pair([BARRIER], None, []),
    # The barrier has no address. The claim says only that the two sides have the same memory operand.
    "barrier_memory": pair([BARRIER + " :: (load (s32), addrspace 3)"], None, []),
    "trap": pair(["G_TRAP"], None, []),
    "debugtrap": pair(["G_DEBUGTRAP", FENCE], None, []),
    "ubsantrap": pair(["G_UBSANTRAP 12"], None, []),
    "get_rounding": pair(["%a:_(i32) = G_GET_ROUNDING"], None, [("a", "i32")]),
    "get_mode": pair(["%a:_(i32) = G_GET_FPMODE"], None, [("a", "i32")]),
    "get_environment": pair([CLOCK.replace("READCYCLECOUNTER", "GET_FPENV"), HALVES], None, T),
    "set_rounding": pair([ROUND], None, []),
    "set_mode": pair(["G_SET_FPMODE %n(i32)"], None, []),
    "reset_mode": pair(["G_RESET_FPMODE"], None, []),
    "set_environment": pair(["%e:_(i64) = G_ZEXT %n(i32)", "G_SET_FPENV %e(i64)"], None, []),
    "reset_environment": pair(["G_RESET_FPENV"], None, []),
    "stack_save": pair(["%a:_(p5) = G_STACKSAVE", "G_STACKRESTORE %a(p5)"], None, []),
    "stack_allocation": pair(["%a:_(p5) = G_DYN_STACKALLOC %n(i32), 4"], None, [("a", "p5")]),
    "va_start": pair(["%a:_(p5) = COPY $vgpr2", "G_VASTART %a(p5) :: (store (s32), addrspace 5)"], None, []),
    "va_arg": pair(["%a:_(p5) = COPY $vgpr2", "%b:_(i32) = G_VAARG %a(p5), 4"], None, [("b", "i32")]),
    "function_across_event": pair([SIN, FENCE], [FENCE, SIN], ["r"]),
}

# A wrong change, or a change that is correct only for some functions. No case is a counterexample.
VALUE = "value of an operation is not known: "
ORDER = ": the order, the operands or the number of the ordered effects is different"


def half(ty):
    """The registers have equal widths for `f16` and `bf16`, but the functions are different."""
    return ["%h:_(i16) = G_TRUNC %n(i32)", f"%b:_({ty}) = G_BITCAST %h(i16)", f"%s:_({ty}) = G_FSIN %b", f"%t:_(i16) = G_BITCAST %s({ty})",
            "%z:_(i32) = G_ZEXT %t(i16)"]


OPEN = {
    "half_to_bfloat": pair(half("f16"), half("bf16"), [("z", "i32")], "UNKNOWN", VALUE + "G_FSIN"),
    # The replay accepts a proof and an open result in one report.
    "kept": pair([SIN], None, ["r"]),
    "removed": pair([SIN], [], (["r"], ["x"]), "UNKNOWN", VALUE + "G_FSIN"),
    "constant": pair([SIN], ["%r:_(f32) = G_FCONSTANT float 0.0"], ["r"], "UNKNOWN", VALUE + "G_FSIN"),
    "other_function": pair([SIN], ["%r:_(f32) = G_FCOS %x"], ["r"], "UNKNOWN", VALUE + "G_FCOS G_FSIN"),
    "swapped_power": pair(["%r:_(f32) = G_FPOW %x, %y"], ["%r:_(f32) = G_FPOW %y, %x"], ["r"], "UNKNOWN", VALUE + "G_FPOW"),
    "swapped_angle": pair(["%r:_(f32) = G_FATAN2 %x, %y"], ["%r:_(f32) = G_FATAN2 %y, %x"], ["r"], "UNKNOWN", VALUE + "G_FATAN2"),
    "added_flag": pair([SIN], ["%r:_(f32) = nnan G_FSIN %x"], ["r"], "UNKNOWN", VALUE + "G_FSIN"),
    "other_flag": pair(["%r:_(f32) = nnan G_FSIN %x"], ["%r:_(f32) = ninf G_FSIN %x"], ["r"], "UNKNOWN", VALUE + "G_FSIN"),
    "swapped_results": pair(["%r:_(f32), %s:_(f32) = G_FSINCOS %x"], None, (["r", "s"], ["s", "r"]), "UNKNOWN", VALUE + "G_FSINCOS"),
    "duplicated": pair([SIN], [SIN, SIN2], (["r", "r"], ["r", "s"]), "UNKNOWN", VALUE + "G_FSIN"),
    "wrong_neighbor": pair([SIN], None, ["r"], "UNKNOWN", VALUE + "G_FSIN", second=WRONG),
    "target_other": pair([LOG], [target("exp2")], ["r"], "UNKNOWN", VALUE + "G_INTRINSIC llvm.amdgcn.exp2 G_INTRINSIC llvm.amdgcn.log"),
    "target_operand": pair([LOG], [target("log", "%y")], ["r"], "UNKNOWN", VALUE + "G_INTRINSIC llvm.amdgcn.log"),
    "target_added_flag": pair([LOG], [target("log", flags="nnan ")], ["r"], "UNKNOWN", VALUE + "G_INTRINSIC llvm.amdgcn.log"),
    "target_exchanged": pair([target("fdiv.fast", "%x, %y")], [target("fdiv.fast", "%y, %x")], ["r"], "UNKNOWN",
                             VALUE + "G_INTRINSIC llvm.amdgcn.fdiv.fast"),
    "target_duplicated": pair([LOG], [LOG, LOG2], (["r", "r"], ["r", "s"]), "UNKNOWN", VALUE + "G_INTRINSIC llvm.amdgcn.log"),
    "target_result": pair([LOG, ADD], [LOG, ADD.replace("FADD", "FSUB")], ["a"], "UNKNOWN", VALUE + "G_INTRINSIC llvm.amdgcn.log"),
    "target_epilog_result": epilog(pair([LOG, ADD], [LOG, ADD.replace("FADD", "FSUB")], ["a"], "UNKNOWN",
                                        VALUE + "G_INTRINSIC llvm.amdgcn.log")),
    "target_lanes_exchanged": pair(packed(), packed("h1", "h0"), [("z", "i32")], "UNKNOWN", VALUE + "G_INTRINSIC llvm.amdgcn.log"),
    "target_wrong_neighbor": pair([LOG], None, ["r"], "UNKNOWN", VALUE + "G_INTRINSIC llvm.amdgcn.log", second=WRONG),
    # The generic operation has more accuracy than the intrinsic. The tool does not compare two different operations.
    "target_lowering": pair(["%r:_(f32) = afn G_FLOG2 %x"], [target("log", flags="afn ")], ["r"], "UNKNOWN",
                            VALUE + "G_FLOG2 G_INTRINSIC llvm.amdgcn.log"),
    "event_removed": pair([FENCE], [], [], "UNKNOWN", "G_FENCE" + ORDER),
    "event_added": pair([], [FENCE], [], "UNKNOWN", "G_FENCE" + ORDER),
    "event_duplicated": pair([FENCE], [FENCE, FENCE], [], "UNKNOWN", "G_FENCE" + ORDER),
    "event_moved": pair([FENCE, CLOCK, HALVES], [CLOCK, HALVES, FENCE], T, "UNKNOWN", "G_FENCE" + ORDER),
    "trap_removed": pair(["G_TRAP"], [], [], "UNKNOWN", "G_TRAP" + ORDER),
    "trap_returns": pair(["G_TRAP"], ["G_DEBUGTRAP"], [], "UNKNOWN", "G_TRAP" + ORDER),
    "trap_kind": pair(["G_UBSANTRAP 12"], ["G_UBSANTRAP 13"], [], "UNKNOWN", "G_UBSANTRAP" + ORDER),
    "trap_moved": pair([FENCE, "G_TRAP"], ["G_TRAP", FENCE], [], "UNKNOWN", "G_FENCE" + ORDER),
    "debugtrap_duplicated": pair(["G_DEBUGTRAP"], ["G_DEBUGTRAP", "G_DEBUGTRAP"], [], "UNKNOWN", "G_DEBUGTRAP" + ORDER),
    "event_attribute": pair([FENCE], [WEAK], [], "UNKNOWN", "G_FENCE" + ORDER),
    "domain_added": pair([FENCE], [LOCAL], [], "UNKNOWN", "G_FENCE" + ORDER),
    "domain_removed": pair([LOCAL], [FENCE], [], "UNKNOWN", "G_FENCE" + ORDER),
    "domain_changed": pair([GLOBAL], [LOCAL], [], "UNKNOWN", "G_FENCE" + ORDER),
    "prefetch_locality": pair([PREFETCH], [PREFETCH.replace("0, 3, 1", "0, 2, 1")], [], "UNKNOWN", "G_PREFETCH" + ORDER),
    "event_operand": pair([WRITE], ["G_WRITE_REGISTER !0, %c15(i32)"], [], "UNKNOWN", "G_WRITE_REGISTER" + ORDER),
    "event_register": pair([WRITE], ["G_WRITE_REGISTER !1, %n(i32)"], [], "UNKNOWN", "G_WRITE_REGISTER" + ORDER),
    "events_merged": pair([CLOCK, HALVES, CLOCK2, HALVES2], [CLOCK, HALVES], ([LOW, LOW2], [LOW, LOW]), "UNKNOWN",
                          "G_READCYCLECOUNTER" + ORDER),
    "results_exchanged": pair([CLOCK, HALVES, CLOCK2, HALVES2], None, ([LOW, LOW2], [LOW2, LOW]), "UNKNOWN", VALUE + "G_READCYCLECOUNTER"),
    "event_wrong_neighbor": pair([FENCE], None, [], "UNKNOWN", VALUE + "G_FENCE", second=WRONG),
}
DIVIDE = "%q:_(i32) = G_UDIV %n, %c15"
# The other suites have the control flow. Here the block of the operation is not the only one.
SPLIT = [["bb.0:", "successors: %bb.1", "liveins: $vgpr2", "%n:_(i32) = COPY $vgpr2", "%c255:_(i32) = G_CONSTANT i32 255",
          "%c15:_(i32) = G_CONSTANT i32 15", FENCE, "G_BR %bb.1", "bb.1:", *change, "$vgpr16 = COPY %k(i32)",
          "S_ENDPGM 0, implicit $vgpr16"] for change in (OLD, NEW)]
LATE = "%z:_(i32) = COPY $vgpr2"
SPACES = "the memory operand and the pointer name different address spaces"
REFUSED = {
    "rounding_and_addition": pair([ROUND, "%a:_(f32) = G_FADD %x, %y"], ["%a:_(f32) = G_FADD %x, %y", ROUND], ["a"], "UNSUPPORTED",
                                  "G_SET_ROUNDING can change the floating-point mode that G_FADD uses"),
    "rounding_and_function": pair([ROUND, SIN], [SIN, ROUND], ["r"], "UNSUPPORTED",
                                  "G_SET_ROUNDING can change the floating-point mode that G_FSIN uses"),
    "rounding_and_target": pair([ROUND, LOG], [LOG, ROUND], ["r"], "UNSUPPORTED",
                                "G_SET_ROUNDING can change the floating-point mode that G_INTRINSIC uses"),
    "target_and_store": pair([LOG, STORE], None, ["r"], "UNSUPPORTED", "G_INTRINSIC llvm.amdgcn.log together with a memory access"),
    "target_and_division": pair([LOG, DIVIDE], None, ["r", ("q", "i32")], "UNSUPPORTED",
                                "G_INTRINSIC llvm.amdgcn.log together with a division: G_UDIV"),
    "target_vector": pair(["%w:_(<2 x f32>) = G_INTRINSIC intrinsic(@llvm.amdgcn.log), %v",
                           "%r:_(f32), %s:_(f32) = G_UNMERGE_VALUES %w(<2 x f32>)"], None, ["r"], "UNSUPPORTED",
                          "unsupported vector operand"),
    # An intrinsic that reads another state or another lane has no place in the list. The number of a workitem and the
    # size of a wave have an exact meaning (mir-infra/tests/amdgpu-intrinsics.py), so these cases use other intrinsics.
    "target_state": pair([target("workgroup.id.y", "").replace(", ", "").replace("f32", "i32")], None, [("r", "i32")],
                         "UNSUPPORTED", "unsupported AMDGPU intrinsic"),
    "target_state_and_log": pair([LOG, target("dispatch.id", "", "q").replace(", ", "").replace("f32", "i32")], None,
                                 ["r", ("q", "i32")], "UNSUPPORTED", "unsupported AMDGPU intrinsic"),
    "target_lane": pair([LOG, "%q:_(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %n"], None,
                        ["r", ("q", "i32")], "UNSUPPORTED", "lane-local exit"),
    "fence_and_store": pair([FENCE, STORE], [STORE, FENCE], [], "UNSUPPORTED", "G_FENCE together with a memory access"),
    "function_and_store": pair([SIN, STORE], None, ["r"], "UNSUPPORTED", "G_FSIN together with a memory access"),
    "function_and_freeze": pair([SIN, "%a:_(i32) = G_FREEZE %n"], None, ["r", ("a", "i32")], "UNSUPPORTED",
                                "a choice or a memory access together with an operation without a given meaning"),
    "event_and_division": pair([FENCE, DIVIDE], None, [("q", "i32")], "UNSUPPORTED", "G_FENCE together with a division: G_UDIV"),
    "function_and_division": pair([SIN, ADD, DIVIDE], None, ["a", ("q", "i32")], "UNSUPPORTED",
                                  "G_FSIN together with a division: G_UDIV"),
    "two_blocks": (*SPLIT, "UNSUPPORTED", "G_FENCE in a function with more than one block"),
    # The pointer and the memory operand name different address spaces.
    "prefetch_space": pair([PREFETCH.replace("addrspace 1", "addrspace 3")], None, [], "UNSUPPORTED", SPACES),
    "va_start_space": pair(["%a:_(p5) = COPY $vgpr2", "G_VASTART %a(p5) :: (store (s32), addrspace 1)"], None, [], "UNSUPPORTED", SPACES),
    "event_sections": pair([FENCE + ", pcsections !0"], None, [], "UNSUPPORTED", "unsupported attribute pcsections"),
    "read_after_event": pair([LATE, WRITE], [WRITE, LATE], [("z", "i32")], "UNSUPPORTED",
                             "an event can read or change the register VGPR2"),
    "execution_mask": pair(["G_WRITE_REGISTER !2, %n(i32)"], None, [], "UNSUPPORTED", "a write of the execution mask"),
    "execution_intrinsic": pair(["G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS intrinsic(@llvm.amdgcn.init.exec), 1"], None, [], "UNSUPPORTED",
                                "llvm.amdgcn.init.exec can have an effect without a model"),
}


def scalar(lines, end):
    return ["bb.0:", "liveins: $s0, $x0", "%x:_(s32) = COPY $s0", "%n:_(s64) = COPY $x0", "%c255:_(s64) = G_CONSTANT i64 255",
            "%c15:_(s64) = G_CONSTANT i64 15", *lines, "$s0 = COPY %a(s32)", "$x0 = COPY %k(s64)", end]


# The same claims on a target with registers of a different kind.
LONG = ["%m:_(s64) = G_AND %n, %c255", "%k:_(s64) = G_AND %m, %c15"], ["%k:_(s64) = G_AND %n, %c15"]
CALLED = "RET_ReallyLR implicit $s0, implicit $x0"
SCALAR = {
    "sine": (*(scalar([*("%r:_(s32) = G_FSIN %x", "G_FENCE 7, 1", "%a:_(s32) = G_FNEG %r"), *change], CALLED) for change in LONG),
             "PROVED", ""),
}
# The MIR parser accepts the intrinsics of another target.
FOREIGN = {name: (*(scalar([f"%a:_(s32) = G_INTRINSIC intrinsic(@llvm.amdgcn.{name}), %x(s32)", *change], CALLED) for change in LONG),
                  "UNSUPPORTED", "") for name in ("fract", "log")}
LINUX = dict(head="--- |\n  target triple = \"aarch64-linux-gnu\"\n", tail="...\n")

# These intrinsics have steps for some CPUs, types and flags (mir-infra/tests/amdgpu-intrinsics.py). Without the steps, they are
# in this tier. The CPU gfx900 has no steps.
SCALE = "%{}:_(f32), %{}:_(i1) = {}G_INTRINSIC intrinsic(@llvm.amdgcn.div.scale), {}(f32), {}(f32), {}"
CONDITION = "%t:_(i1) = G_TRUNC %n(i32)"
WORD = "%e:_(i32) = G_ZEXT %c(i1)"


def scale(numerator, value="r", flag="c", flags="", x="%x", y="%y"):
    return SCALE.format(value, flag, flags, x, y, numerator)


def fmas(args="%x, %y, %z, %t", flags=""):
    return ["%z:_(f32) = G_FNEG %x", CONDITION, target("div.fmas", args, flags=flags)]


def quotient(denominator="%y"):
    """The shape of the lowering of G_FDIV."""
    return [scale(0, "d", "u"), scale(1, "l", "c"), target("rcp", "%d", "i"), "%q:_(f32) = G_FNEG %i",
            target("div.fmas", "%l, %d, %q, %c", "s"), target("div.fixup", f"%s, {denominator}, %x")]


FIXUP, LEGACY, MEDIAN = (target(name, "%x, %y, %x" if name != "fmul.legacy" else "%x, %y") for name in ("div.fixup", "fmul.legacy", "fmed3"))
FLAG, BOTH_RESULTS = [("e", "i32")], ["r", ("e", "i32")]
# The type f16 has no steps on each CPU.
SMALL = [*HALF, target("fract", "%g", "h", ty="f16"), *RESULT]
FRACTION = target("fract")
STEPS = ["%f:_(f32) = G_FFLOOR %x", "%l:_(f32) = G_FSUB %x, %f", "%k1:_(f32) = G_FCONSTANT float 0x3FEFFFFFE0000000",
         "%c:_(i1) = G_FCMP floatpred(ogt), %l, %k1", "%r:_(f32) = G_SELECT %c, %k1, %l"]
STEPLESS = {
    "fract": pair([FRACTION], None, ["r"]),
    "fract_half": pair(SMALL, None, FLAG),
    "fract_flags": pair([target("fract", flags="nnan contract ")], None, ["r"]),
    "legacy": pair([LEGACY], None, ["r"]),
    "median": pair([MEDIAN], None, ["r"]),
    "fixup": pair([FIXUP], None, ["r"]),
    "fmas": pair(fmas(), None, ["r"]),
    "scale_0": pair([scale(0)], None, ["r"]),
    "scale_1": pair([scale(1), WORD], None, BOTH_RESULTS),
    "scale_flags": pair([scale(1, flags="nnan "), WORD], None, BOTH_RESULTS),
    "scale_merged": pair([scale(1), scale(1, "s", "u"), "%e:_(i32) = G_ZEXT %u(i1)"], [scale(1), WORD], BOTH_RESULTS),
    "scale_reordered": pair([scale(0), scale(1, "s", "u")], [scale(1, "s", "u"), scale(0)], ["r", "s"]),
    "quotient": pair(quotient(), None, ["r"]),
}


def changed(old, new, name, outputs=("r",)):
    return pair(old, new, list(outputs), "UNKNOWN", VALUE + f"G_INTRINSIC llvm.amdgcn.{name}")


STEPLESS_OPEN = {
    "fract_operand": changed([FRACTION], [target("fract", "%y")], "fract"),
    "fract_added_flag": changed([FRACTION], [target("fract", flags="nnan ")], "fract"),
    # The tier does not know the value, also if the steps of another CPU are equal to it.
    "fract_steps": changed(STEPS, [FRACTION], "fract"),
    "legacy_exchanged": changed([LEGACY], [target("fmul.legacy", "%y, %x")], "fmul.legacy"),
    "legacy_added_flag": changed([LEGACY], [target("fmul.legacy", "%x, %y", flags="nnan ")], "fmul.legacy"),
    "median_operand": changed([MEDIAN], [target("fmed3", "%y, %x, %x")], "fmed3"),
    "median_added_flag": changed([MEDIAN], [target("fmed3", "%x, %y, %x", flags="nnan ")], "fmed3"),
    "fixup_operand": changed([FIXUP], [target("div.fixup", "%y, %x, %x")], "div.fixup"),
    "fixup_added_flag": changed([FIXUP], [target("div.fixup", "%x, %y, %x", flags="nnan ")], "div.fixup"),
    "fmas_operand": changed(fmas(), fmas("%y, %x, %z, %t"), "div.fmas"),
    "fmas_condition": changed(fmas(), [*fmas("%x, %y, %z, %o")[:2], "%w:_(i1) = G_CONSTANT i1 true", "%o:_(i1) = G_XOR %t, %w",
                                       fmas("%x, %y, %z, %o")[2]], "div.fmas"),
    "fmas_added_flag": changed(fmas(), fmas(flags="nnan "), "div.fmas"),
    "scale_operand": changed([scale(0)], [scale(0, x="%y", y="%x")], "div.scale"),
    "scale_immediate": changed([scale(0)], [scale(1)], "div.scale"),
    # The two conditions are equal, but only the steps show it.
    "scale_immediate_flag": changed([scale(0), WORD], [scale(1), WORD], "div.scale", FLAG),
    "scale_added_flag": changed([scale(0)], [scale(0, flags="nnan ")], "div.scale"),
    "scale_wrong_flag": changed([scale(0), scale(1, "s", "u", y="%x"), WORD],
                                [scale(0), scale(1, "s", "u", y="%x"), "%e:_(i32) = G_ZEXT %u(i1)"], "div.scale", FLAG),
    "scale_duplicated": pair([scale(0), WORD], [scale(0, flag="u"), scale(0, "s"), WORD], BOTH_RESULTS, "UNKNOWN",
                             VALUE + "G_INTRINSIC llvm.amdgcn.div.scale"),
    "quotient_operand": pair(quotient(), quotient("%x"), ["r"], "UNKNOWN", VALUE + "G_INTRINSIC llvm.amdgcn.div.fixup"),
}
SETREG = "S_SETREG_IMM32_B32 3, 2305, implicit-def $mode, implicit $mode"
STEPLESS_REFUSED = {
    "mode_register": pair([SETREG, scale(0)], [scale(0), SETREG], ["r"], "UNSUPPORTED", "llvm.amdgcn.div.scale: no model for the CPU gfx900"),
    "mode_register_log": pair([SETREG, LOG], [LOG, SETREG], ["r"], "UNSUPPORTED",
                              "S_SETREG_IMM32_B32 can change the floating-point mode that G_INTRINSIC uses"),
    "scale_and_store": pair([scale(0), STORE], None, ["r"], "UNSUPPORTED", "llvm.amdgcn.div.scale: no model for the CPU gfx900"),
    # LLVM does not check the operands of an intrinsic in a MIR file. The place of an immediate has no meaning here.
    "immediate_place": pair([target("rcp", "1, %x")], [target("rcp", "%x, 1")], ["r"], "UNSUPPORTED", "unsupported operands"),
    "fixup_immediate_place": pair([target("div.fixup", "1, %x, %y")], [target("div.fixup", "%x, 1, %y")], ["r"], "UNSUPPORTED",
                                  "llvm.amdgcn.div.fixup: unsupported operands"),
    "fract_and_state": pair([FRACTION, target("dispatch.id", "", "q").replace(", ", "").replace("f32", "i32")], None,
                            ["r", ("q", "i32")], "UNSUPPORTED", "llvm.amdgcn.fract: no model for the CPU gfx900"),
}
# The CPU gfx1250 has steps for f32 and not for f16. If one operation has no steps, no operation of the two sides uses its steps.
PARTIAL = {"fract_types": pair([FRACTION, *SMALL], None, ["r", ("e", "i32")])}
PARTIAL_OPEN = {"fract_one_side": changed([*STEPS, *SMALL], [FRACTION, *SMALL], "fract", ["r", ("e", "i32")])}
OLDER = dict(tail=TAIL.replace("gfx1250", "gfx900").replace(' "target-features"="+wavefrontsize32"', ""))

# These operations have a model with limits. They are in this tier only if the function has no binding with the model. The model of
# G_FLDEXP is not for a function with arithmetic, because a NaN has more than one result. G_AMDGPU_RCP_IFLAG has no model on the old side.
RCP, RCP2 = "%r:_(f32) = G_AMDGPU_RCP_IFLAG %x", "%s:_(f32) = G_AMDGPU_RCP_IFLAG %x"


def ldexp(value="%x", exponent="%n", result="r", flags=""):
    return f"%{result}:_(f32) = {flags}G_FLDEXP {value}, {exponent}(i32)"


LANES = ["%g:_(<2 x i32>) = G_BUILD_VECTOR %n(i32), %c15(i32)"]
ALSO = "%b:_(f32) = G_FADD %x, %y"
LIMITED = {
    "ldexp": pair([ldexp(), ADD], None, ["a"]),
    "ldexp_flags": pair([ldexp(flags="nnan "), ADD], None, ["a"]),
    "ldexp_merged": pair([ldexp(), ldexp(result="s"), ALSO], [ldexp(), ALSO], (["r", "s", "b"], ["r", "r", "b"])),
    "ldexp_log": pair([LOG, ldexp("%r", result="s"), ALSO], None, ["s", "b"]),
    "ldexp_lanes": pair([*LANES, "%z:_(<2 x f32>) = G_FLDEXP %v, %g(<2 x i32>)", "%r:_(f32), %s:_(f32) = G_UNMERGE_VALUES %z(<2 x f32>)", ALSO],
                        ["%i:_(f32), %j:_(f32) = G_UNMERGE_VALUES %v(<2 x f32>)", ldexp("%i"), ldexp("%j", "%c15", "s"), ALSO],
                        ["r", "s", "b"]),
    "reciprocal": pair([RCP], None, ["r"]),
    "reciprocal_merged": pair([RCP, RCP2], [RCP], (["r", "s"], ["r", "r"])),
    "reciprocal_sign": pair([RCP, "%a:_(f32) = G_FNEG %r", "%b:_(f32) = G_FNEG %a"], [RCP], (["b"], ["r"])),
}


def kept(old, new, name):
    return pair([old, ALSO], [new, ALSO], ["r", "b"], "UNKNOWN", VALUE + name)


LIMITED_OPEN = {
    "ldexp_exponent": kept(ldexp(), ldexp(exponent="%c15"), "G_FLDEXP"),
    "ldexp_value": kept(ldexp(), ldexp("%y"), "G_FLDEXP"),
    "ldexp_added_flag": kept(ldexp(), ldexp(flags="nnan "), "G_FLDEXP"),
    "ldexp_duplicated": pair([ldexp(), ALSO], [ldexp(), ldexp(result="s"), ALSO], (["r", "r", "b"], ["r", "s", "b"]), "UNKNOWN",
                             VALUE + "G_FLDEXP"),
    "ldexp_removed": pair([ldexp(), ALSO], [ALSO], (["r", "b"], ["x", "b"]), "UNKNOWN", VALUE + "G_FLDEXP"),
    # The operand of the kept operation can be one of several NaN values, and the checker compares only exact values.
    "ldexp_of_sum": pair([ALSO, ldexp("%b")], None, ["r"], "UNKNOWN", VALUE + "G_FLDEXP"),
    "reciprocal_operand": kept(RCP, RCP.replace("%x", "%y"), "G_AMDGPU_RCP_IFLAG"),
    "reciprocal_added_flag": kept(RCP, RCP.replace("G_", "nnan G_"), "G_AMDGPU_RCP_IFLAG"),
    "reciprocal_duplicated": pair([RCP], [RCP, RCP2], (["r", "r"], ["r", "s"]), "UNKNOWN", VALUE + "G_AMDGPU_RCP_IFLAG"),
    # The two instructions have different accuracy.
    "reciprocal_other": kept(RCP, target("rcp"), "G_AMDGPU_RCP_IFLAG G_INTRINSIC llvm.amdgcn.rcp"),
}
LIMITED_REFUSED = {
    "rounding_and_reciprocal": pair([ROUND, RCP], [RCP, ROUND], ["r"], "UNSUPPORTED",
                                    "G_SET_ROUNDING can change the floating-point mode that G_AMDGPU_RCP_IFLAG uses"),
    "rounding_and_ldexp": pair([ROUND, ldexp(), ADD], [ldexp(), ADD, ROUND], ["a"], "UNSUPPORTED",
                               "G_SET_ROUNDING can change the floating-point mode that G_FADD uses"),
    "reciprocal_and_store": pair([RCP, STORE], None, ["r"], "UNSUPPORTED", "unsupported G_AMDGPU_RCP_IFLAG"),
}

BOTH = {name: {**FUNCTIONS, **EVENTS}[name] for name in ("fsin", "fence", "target_log")}

SETS = (("functions", FUNCTIONS, 0), ("events", EVENTS, 0), ("open", OPEN, 6), ("refused", REFUSED, 3), ("aarch64", SCALAR, 0, LINUX), ("foreign", FOREIGN, 3, LINUX),
        ("stepless", STEPLESS, 0, OLDER), ("stepless-open", STEPLESS_OPEN, 5, OLDER), ("stepless-refused", STEPLESS_REFUSED, 3, OLDER),
        ("limited", LIMITED, 0), ("limited-open", LIMITED_OPEN, 5), ("limited-refused", LIMITED_REFUSED, 3),
        ("partial", PARTIAL, 0), ("partial-open", PARTIAL_OPEN, 5),
        ("both", BOTH, 0, dict(options=())))
if sys.argv[1] == "prove":
    for name, cases, code, *frame in SETS:
        compare(name, cases, code, **dict(*frame))
else:
    for name, *_ in SETS:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert result["status"] == "ACCEPTED", name
        assert result["summary"] == json.loads(Path(name, "report.json").read_bytes())["summary"]
    # The replay computes the reason of an open result again. It does not accept the reason of another operation.
    report = Path("open", "report.json")
    recorded = report.read_text()
    reason = "operation is not known: G_FSIN\""
    assert reason in recorded
    report.write_text(recorded.replace(reason, reason.replace("SIN", "COS")))
    result = subprocess.run([gm, "replay", "--strict", "--evidence", "open"], capture_output=True, text=True)
    report.write_text(recorded)
    assert result.returncode == 2 and "invalid unresolved proof diagnostic" in result.stderr, result.stderr
