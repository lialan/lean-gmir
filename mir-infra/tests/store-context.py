"""Check bank legalization after a common vector read and reject changed observations."""
import json
from pathlib import Path
import subprocess
import sys

GMIR = ".lake/build/bin/gmir"
CASES = ("widen", "broadcast", "bad_sum", "swapped", "pointer", "offset", "wide", "flag")
LANE, MEMORY = "lane-varying input to scalar bank", "SGPR result of a memory access"
ADDRESS = "    %0:sgpr(p4) = COPY $sgpr0_sgpr1\n"
ID = "    %20:sgpr(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.x)\n"
SUM = "    %6:sgpr(i16) = G_TRUNC %4\n"
# The claim of this model has an exception from the bank rule for the loads of the equal prefix. These changes of "widen" are on both sides.
# Each one has an SGPR that can be different in each lane, or another operation. No row can have a proof.
WRONG = {
    "body_id": ((SUM, ID + "    %6:sgpr(i16) = G_TRUNC %20(i32)\n"),),
    "prefix_id": ((ADDRESS, ID + ADDRESS),),
    "body_copy": ((SUM, "    %21:vgpr(i64) = COPY %4(i64)\n    %22:sgpr(i64) = COPY %21(i64)\n    %6:sgpr(i16) = G_TRUNC %22\n"),),
    "prefix_copy": (("$sgpr0_sgpr1", "$vgpr0_vgpr1"),),
    "prefix_address": (("$sgpr0_sgpr1", "$vgpr0_vgpr1"), ("%0:sgpr", "%0:vgpr"), ("%2:sgpr", "%2:vgpr")),
    "prefix_offset": (("%2:sgpr", "%2:vgpr"),),
    # Each lane has its own private memory, and a flat address can name it.
    "prefix_private": ((ADDRESS, "    %0:sgpr(p5) = COPY $sgpr0\n"), ("%1:sgpr(i64) = G_CONSTANT i64", "%1:sgpr(i32) = G_CONSTANT i32"),
                       ("%2:sgpr(p4)", "%2:sgpr(p5)"), ("addrspace 4", "addrspace 5")),
    "prefix_flat": (("(p4)", "(p0)"), (", addrspace 4)", ")")),
    # The type of the pointer decides which memory the load reads. The memory operand names the space 4.
    "prefix_private_marked": ((ADDRESS, "    %0:sgpr(p5) = COPY $sgpr0\n"), ("%1:sgpr(i64) = G_CONSTANT i64", "%1:sgpr(i32) = G_CONSTANT i32"),
                              ("%2:sgpr(p4)", "%2:sgpr(p5)")),
    "prefix_flat_marked": (("%0:sgpr(p4)", "%0:sgpr(p0)"), ("%2:sgpr(p4)", "%2:sgpr(p0)")),
    "prefix_global_marked": (("%0:sgpr(p4)", "%0:sgpr(p1)"), ("%2:sgpr(p4)", "%2:sgpr(p1)")),
    "body_operation": ((SUM, "    %21:sgpr(i64) = G_BSWAP %4\n    %6:sgpr(i16) = G_TRUNC %21\n"),),
    "body_entry": ((SUM, "    %21:sgpr(i32) = COPY $vgpr0\n    %6:sgpr(i16) = G_TRUNC %21(i32)\n"), ("$sgpr0_sgpr1\n    %0", "$sgpr0_sgpr1, $vgpr0\n    %0")),
    # Only the new side has the bank VGPR for the result of the load.
    "prefix_bank": (("%3:sgpr", "%3:vgpr"), ("%4:sgpr(i64), %5:sgpr", "%4:vgpr(i64), %5:vgpr"), ("%6:sgpr(i16) = G_TRUNC", "%6:vgpr(i16) = G_TRUNC"),
                    ("%8:sgpr", "%8:vgpr"), ("%10:sgpr", "%10:vgpr"), ("%11:sgpr", "%11:vgpr"), ("%14:sgpr", "%14:vgpr"), ("%13:sgpr", "%13:vgpr")),
}


def fixture(new):
    text = """--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
  target triple = "amdgcn-amd-amdhsa"
"""
    for name in (*CASES, *WRONG):
        text += f"  define void @{name}() #0 {{ unreachable }}\n"
    text += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    for name in CASES:
        offset = 16 if new and name == "offset" else 8
        text += f"""---
name: {name}
legalized: true
regBankSelected: true
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $sgpr0_sgpr1
    %0:sgpr(p4) = COPY $sgpr0_sgpr1
    %1:sgpr(i64) = G_CONSTANT i64 {offset}
    %2:sgpr(p4) = inbounds G_PTR_ADD %0, %1
    %3:sgpr(<2 x i64>) = G_LOAD %2 :: (load (<2 x i64>), addrspace 4)
    %4:sgpr(i64), %5:sgpr(i64) = G_UNMERGE_VALUES %3
"""
        if name in ("broadcast", "swapped"):
            text += """    %6:sgpr(f16) = G_TRUNC %4
    %7:sgpr(f16) = G_FCONSTANT half 3.000000e+00
"""
            args = "%9, %8" if name == "swapped" else "%8, %9"
            text += (f"""    %8:vgpr(f16) = COPY %6
    %9:vgpr(f16) = COPY %7
    %10:vgpr(f16) = G_FMUL {args}
    %12:vgpr(i32) = G_ANYEXT %10
""" if new else """    %10:sgpr(f16) = G_FMUL %6, %7
    %12:sgpr(i32) = G_ANYEXT %10
""")
            width = "f16"
        else:
            value = 7 if new and name == "bad_sum" else 9
            flag = "nsw " if name == "flag" else ""
            text += f"""    %6:sgpr(i16) = G_TRUNC %4
    %7:sgpr(i16) = G_CONSTANT i16 {value}
"""
            text += (f"""    %8:sgpr(i32) = G_ANYEXT %6
    %9:sgpr(i32) = G_ANYEXT %7
    %10:sgpr(i32) = {flag}G_ADD %8, %9
    %11:sgpr(i16) = G_TRUNC %10
    %14:sgpr(i32) = G_ANYEXT %11
    %12:vgpr(i32) = COPY %14
""" if new else """    %11:sgpr(i16) = G_ADD %6, %7
    %12:sgpr(i32) = G_ANYEXT %11
""")
            width = "i32" if name == "wide" else "i16"
        addr = 4 if new and name == "pointer" else 5
        text += f"""    %13:sgpr(p1) = G_INTTOPTR %{addr}
    G_STORE %12, %13 :: (store ({width}), addrspace 1)
    S_ENDPGM 0
...
"""
    widen = text[text.index("---\nname: widen\n"):text.index("---\nname: broadcast\n")]
    for name, changes in WRONG.items():
        function = widen.replace("widen", name)
        for before, after in changes if new or name != "prefix_bank" else ():
            assert before in function, (name, before)
            function = function.replace(before, after)
        text += function
    return text


if sys.argv[1] == "prove":
    for new, path in enumerate(("input-context.mir", "right-context.mir")):
        Path(path).write_text(fixture(new))
    result = subprocess.run([GMIR, "diff", "input-context.mir", "right-context.mir",
                             "--forward", "--strict-ci", "--output", "store-context"],
                            stdout=subprocess.PIPE)
    assert result.returncode == 6, (result.returncode, result.stdout)
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert set(rows) == {*CASES, *WRONG}
    for name in CASES[:2]:
        row = rows[name]
        assert row["status"] == "PROVED" and row["scope"] == "Function"
        assert row["memory"]["model"] == "common-context" and row["memory"]["prefixLength"] == 5
        claim = Path("store-context", row["claim"]).read_text()
        assert "run : (Fin n → Body) → Result" in claim
        assert claim.count(":= mul 0") == (2 if name == "broadcast" else 0)
    for name in CASES[2:5]:
        assert rows[name]["status"] == "UNKNOWN" and "claim" not in rows[name]
    for name in CASES[5:]:
        assert rows[name]["status"] == "UNSUPPORTED"
    # The exception is only for a claim of this model. Without it, the model of one lane refuses the SGPR result of the load.
    reasons = {"prefix_copy": LANE, **dict.fromkeys(("prefix_address", "prefix_offset", "prefix_private", "prefix_flat", "prefix_private_marked",
                                                            "prefix_flat_marked", "prefix_global_marked"), MEMORY),
               **dict.fromkeys(("body_id", "prefix_id"), "missing or different intrinsic context")}
    for name in WRONG:
        # The model of one lane accepts the pointer from the entry register, and refuses the flag of the sum.
        assert (rows[name]["status"], rows[name]["reason"]) == ("UNSUPPORTED", reasons.get(name, "unsupported G_PTR_ADD: instruction flags")), (name, rows[name])
else:
    command = [GMIR, "replay", "--strict", "--evidence", "store-context"]
    checked = json.loads(subprocess.check_output(command))
    assert checked["status"] == "ACCEPTED" and checked["libraryChecks"] == 1
    path = Path("store-context/binding-0.json")
    original = path.read_bytes()
    binding = json.loads(original)
    binding["commonPrefix"][2]["flags"] = 0
    path.write_text(json.dumps(binding))
    try:
        rejected = subprocess.run(command, capture_output=True)
        assert rejected.returncode and b"binding-0.json" in rejected.stderr, rejected
    finally:
        path.write_bytes(original)
