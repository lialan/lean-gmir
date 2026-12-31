"""Check that `gmir analyze` reads the dumps of `llc -print-after`. The same functions from MIR in YAML are the reference."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
llc = root / ".build/llvm/out/bin/llc"
gm = ".lake/build/bin/gmir"

IR = """target triple = "aarch64-unknown-linux-gnu"
define i32 @branch(i32 %x, i32 %y) {
entry:
  %c = icmp eq i32 %x, %y
  br i1 %c, label %"then a", label %exit
"then a":
  %d = mul nuw nsw i32 %x, 3
  br label %exit
exit:
  %p = phi i32 [ %x, %entry ], [ %d, %"then a" ]
  ret i32 %p
}
define ptr @frame(i32 %x, [9 x i64] %big, i64 %last) {
  %a = alloca i32
  ret ptr %a
}
define double @constant(double %x) {
  %r = fmul double %x, 1.0e-4
  ret double %r
}
define i32 @asm(i32 %x) {
  %r = call i32 asm sideeffect "mov $0, $1; ldr wzr, [sp]", "=r,r"(i32 %x)
  ret i32 %r
}
define i32 @tied(i32 %x, i32 %y) {
  %r = call i32 asm sideeffect "add $0, $0, $2", "=r,0,r"(i32 %x, i32 %y)
  ret i32 %r
}
"""
NAMES = {"branch", "frame", "constant", "asm", "tied"}
# An IR value has a name in a dump, but no definition.
LOAD = """target triple = "aarch64-unknown-linux-gnu"
define i32 @load(ptr %p) {
  %v = load i32, ptr %p
  ret i32 %v
}
"""
# All tables that LLVM can print before the first block. The first fixed object is dead.
TABLES = """# Machine code for function tables: IsSSA
Frame Objects:
  fi#-2: dead
  fi#-1: size=8, align=16, fixed, at location [SP+8]
  fi#0: id=2 variable sized, align=1, at location [SP-32]
  fi#1: size=4, align=4
save/restore points:
save points:
%bb.1
restore points are empty
Jump Tables:
%jump-table.0: %bb.1 %bb.2 %bb.1
%jump-table.1:

Constant Pool:
  cp#0: double 1.000000e-04, align=8
Function Live Ins: $w0 in %0, $x1

bb.1.first (align 4):
  %0:_(i32) = COPY $w0
  %1:_(p0) = G_JUMP_TABLE %jump-table.0
  G_BRJT %1:_(p0), %jump-table.0, %0:_(i32), debug-location !7; a.c:1:2

bb.2:
  RET_ReallyLR

# End machine code for function tables.
"""
EMPTY = "# Machine code for function : IsSSA\nbb.0:\n  RET_ReallyLR\n# End machine code for function .\n"


def analyze(text, *options, code=0):
    Path("input.log").write_text(text)
    result = subprocess.run([gm, "analyze", "input.log", *options], capture_output=True, text=True)
    assert result.returncode == code, (options, result.returncode, result.stdout[:2000], result.stderr[:2000])
    report = json.loads(result.stdout)
    assert report["status"] == ("INVALID_INPUT" if code else "ANALYZED"), report
    return report["reason"] if code else report


def compile_ir(text, *options):
    """The MIR and the log of one run of llc."""
    Path("input.ll").write_text(text)
    result = subprocess.run([llc, "-O0", "-global-isel", *options, "input.ll", "-o", "output.mir"], capture_output=True, text=True, check=True)
    return Path("output.mir").read_text(), result.stderr


def facts(function):
    """The facts that a dump and MIR in YAML have in common."""
    return {
        "blocks": [{key: block.get(key) for key in ("name", "irBlock", "start", "predecessors", "successors", "branchTargets")}
                   for block in function["blocks"]],
        "body": [{key: item.get(key) for key in ("opcode", "flags", "defs", "uses", "block", "incoming", "frameIndices")}
                 | {"memory": [access["type"] for access in item["memory"]]} for item in function["body"]],
        "registers": {name: {key: register.get(key) for key in ("type", "definitions", "uses")}
                      for name, register in function["registers"].items()},
        "frame": {name: {key: item[key] for key in ("id", "size", "align")} for name, item in function.get("frameObjects", {}).items()},
        "pool": function.get("constantPool")}


if __name__ == "__main__" and sys.argv[1] == "prove":
    mir, log = compile_ir(IR, "-stop-after=ir-translator", "-print-after=ir-translator")
    expected = {name: facts(function) for name, function in analyze(mir)["functions"].items()}
    assert expected.keys() == NAMES
    functions = analyze(log)["functions"]
    assert {name: facts(function) for name, function in functions.items()} == expected
    for function in functions.values():
        assert function["pass"] == {"position": "After", "name": "IRTranslator", "id": "ir-translator"}, function["pass"]
    assert [block["irBlock"] for block in functions["branch"]["blocks"]] == ["%ir-block.entry", '%ir-block."then a"', "%ir-block.exit"]
    # The dump gives the place of an object from the stack pointer, and the text of inline assembly does not change.
    assert functions["frame"]["frameObjects"]["%fixed-stack.0"]["spOffset"] == 72 and "offset" not in functions["frame"]["frameObjects"]["%stack.0"]

    # The number in `tiedto:$0` is an operand and not a register. The other registers of the function select the target.
    assert "tiedto:$0" in log
    function, = analyze(log, "--function", "tied")["functions"].values()
    assert facts(function) == expected["tied"]

    # The complete log has LLVM IR and functions after the register allocation. A pass selects one snapshot of each function.
    _, log = compile_ir(IR, "-print-after-all")
    for name in ("ir-translator", "IRTranslator"):
        assert {key: facts(function) for key, function in analyze(log, "--pass", name)["functions"].items()} == expected
    function, = analyze(log, "--pass", "ir-translator", "--function", "asm")["functions"].values()
    assert facts(function) == expected["asm"]
    reason = analyze(log, code=2)
    assert "is not in SSA form: select a pass with --pass" in reason, reason
    assert analyze(log, "--pass", "missing", code=2) == "no matching machine snapshots"

    # Two passes give the snapshots in their order. The constant pool exists after the selection.
    _, log = compile_ir(IR, "-print-after=ir-translator,instruction-select")
    snapshots = analyze(log)["snapshots"]
    assert snapshots.keys() == NAMES
    for name, group in snapshots.items():
        assert [item["pass"]["id"] for item in group] == ["ir-translator", "instruction-select"] and facts(group[0]) == expected[name], group
    selected = snapshots["constant"][1]
    assert selected["constantPool"] == {"%const.0": {"value": "double 1.000000e-04", "align": 8}}, selected["constantPool"]

    # Dumps without the header of a pass.
    assert len(analyze(EMPTY * 2)["snapshots"][""]) == 2
    function = analyze(TABLES, "--mtriple", "aarch64")["functions"]["tables"]
    assert "pass" not in function
    assert function["frameObjects"] == {"%fixed-stack.1": {"id": 1, "size": 8, "align": 16, "spOffset": 8},
                                        "%stack.0": {"id": 0, "size": None, "align": 1, "spOffset": -32},
                                        "%stack.1": {"id": 1, "size": 4, "align": 4}}, function["frameObjects"]
    assert function["jumpTables"] == {"%jump-table.0": ["%bb.1", "%bb.2", "%bb.1"], "%jump-table.1": []}, function["jumpTables"]
    assert function["constantPool"] == {"%const.0": {"value": "double 1.000000e-04", "align": 8}}, function["constantPool"]
    assert (function["blocks"][0]["irBlock"], function["blocks"][0]["alignment"]) == ("%ir-block.first", 4), function["blocks"]
    assert [item["opcode"] for item in function["body"]] == ["COPY", "G_JUMP_TABLE", "G_BRJT", "RET_ReallyLR"], function["body"]

    # LLVM prints these forms, but its MIR parser needs the LLVM IR for them or does not read them.
    _, log = compile_ir(LOAD, "-print-after=ir-translator")
    reason = analyze(log, code=2)
    assert "function load after pass ir-translator: " in reason and "use of undefined IR value '%ir.p'" in reason, reason
    title = "# Machine code for function f: IsSSA\n"
    end = "# End machine code for function f.\n"
    reason = analyze(title + "bb.0:\n  %1:_(ppcf128) = G_IMPLICIT_DEF\n  RET_ReallyLR\n" + end, code=2)
    assert "LLVM prints the type ppcf128, but its MIR parser does not read it" in reason, reason
    # A log that is not complete, or that has another form, has no answer.
    header = "# *** IR Dump After Legalizer (legalizer) ***:\n"
    body = title + "bb.0:\n  RET_ReallyLR\n"
    for text, message in ((header + body, "truncated machine function f"), (body + body + end, "truncated machine function f"),
                          (body + end + header, "truncated dump header"), (header + header + body + end, "invalid dump header"),
                          (header.replace(" ***:", "") + body + end, "invalid dump header"),
                          (body + end.replace("f.", "g."), "machine function mismatch"),
                          (title + "Other table:\nbb.0:\n  RET_ReallyLR\n" + end, "unexpected line before the first block: Other table:"),
                          (body + end + "; *** IR Dump After Legalizer on f ***\n" + body + end, "the log has dumps of two pass managers"),
                          ("*** IR Dump After Verifier (verify) ***\ndefine void @f() {\n}\n", "no machine function in the dump")):
        assert analyze(text, code=2) == message, (text, message)
