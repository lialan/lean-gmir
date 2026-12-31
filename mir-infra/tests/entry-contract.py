"""Check the entry contract of a function: each physical live-in has a defined value.

Both sides read the same arbitrary defined word from an ordinary physical live-in. Thus a counterexample cannot use
a poison live-in, and a proof can assume the contract of GMIR/EntryContract.lean. The inputs of a virtual interface
are not physical registers. They can be poison."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import check_inputs

gm = ".lake/build/bin/gmir"
P, R, N = "PROVED", "REFUTED", "UNKNOWN"
POLICY = "gmir-entry-v2"
CONTRACT = "(GMIR.EntryContract.Holds entryContract)"
V2, V4, W2 = "<2 x i16>", "<4 x i8>", "<2 x i32>"


def words(ty):
    """Two inputs in one register each."""
    return f"%0:_({ty}) = COPY $vgpr0\n%1:_({ty}) = COPY $vgpr1\n"


def packed(ty, op):
    """The operation on each lane, and the operation on the complete words."""
    cast = f"%2:_(i32) = G_BITCAST %0({ty})\n%3:_(i32) = G_BITCAST %1({ty})\n"
    return (words(ty) + f"%9:_({ty}) = {op} %0, %1", words(ty) + cast + f"%4:_(i32) = {op} %2, %3\n%9:_({ty}) = G_BITCAST %4(i32)", ty)


ONE = f"%0:_({V2}) = COPY $vgpr0\n"
BYTES = f"%0:_({V4}) = COPY $vgpr0\n"
PAIR = f"%0:_({W2}) = COPY $vgpr0_vgpr1\n"
WORD = "%0:_(i32) = COPY $vgpr0\n"
SHIFT = "%1:_(i32) = G_BITCAST %0(<2 x i16>)\n%2:_(i32) = G_CONSTANT i32 16\n%3:_(i32) = G_SHL %1, %2\n%4:_(i32) = G_LSHR %1, %2\n"

# Name: old body, new body, type of the result %9, forward status, reverse status, the contract in the two claims.
# A reverse proof without the contract holds for each entry state.
CASES = {
    # A poison lane makes the complete packed word poison. Only a poison live-in separates the two sides.
    # The proof text for each entry state does not close the reverse direction, so it also uses the contract.
    "xor_i16": (*packed(V2, "G_XOR"), P, P, True, True),
    # The tool stops before the proof: one lane of the packed word depends on eight inputs.
    "xor_i8": (*packed(V4, "G_XOR"), N, None, False, False),
    "round_trip": (BYTES + f"%9:_({V4}) = COPY %0", BYTES + f"%1:_(i32) = G_BITCAST %0({V4})\n%9:_({V4}) = G_BITCAST %1(i32)", V4,
                   P, P, True, False),
    "rotate": (ONE + f"%9:_({V2}) = G_SHUFFLE_VECTOR %0({V2}), %0, shufflemask(1, 0)",
               ONE + SHIFT + f"%5:_(i32) = G_OR %3, %4\n%9:_({V2}) = G_BITCAST %5(i32)", V2, P, P, True, False),
    "high_half": (PAIR + f"%1:_(i32) = G_CONSTANT i32 1\n%9:_(i32) = G_EXTRACT_VECTOR_ELT %0({W2}), %1",
                  PAIR + f"%1:_(i64) = G_BITCAST %0({W2})\n%2:_(i32) = G_CONSTANT i32 32\n%3:_(i64) = G_LSHR %1, %2\n%9:_(i32) = G_TRUNC %3(i64)",
                  "i32", P, P, True, False),
    # The same for a scalar: x xor x is poison if x is poison.
    "scalar": (WORD + "%9:_(i32) = G_CONSTANT i32 0", WORD + "%9:_(i32) = G_XOR %0, %0", "i32", P, P, True, False),
    # Only the new side reads the live-in.
    "one_side": ("%9:_(i32) = G_CONSTANT i32 0", WORD + "%9:_(i32) = G_XOR %0, %0", "i32", P, P, True, False),
    # These pairs are wrong for a defined input. A carry crosses the lanes, and an operation can give poison.
    "add_i16": (*packed(V2, "G_ADD"), R, R, True, True),
    "overflow": (WORD + "%1:_(i32) = G_CONSTANT i32 1\n%9:_(i32) = G_ADD %0, %1",
                 WORD + "%1:_(i32) = G_CONSTANT i32 1\n%9:_(i32) = nuw G_ADD %0, %1", "i32", R, P, True, False),
}
# Name: old body, new body, type of the result %9, forward status, reverse status. A volatile read gives an arbitrary
# reply to an address that is legal. The contract applies to each other live-in of such a function.
READ = """liveins: $vgpr0_vgpr1, $vgpr2
%0:_(p1) = COPY $vgpr0_vgpr1
%1:_(i32) = COPY $vgpr2
"""
WHOLE = READ + "%2:_(i32) = G_LOAD %0 :: (volatile load (i32), addrspace 1)\n"
HALF = READ + "%2:_(i16) = G_LOAD %0 :: (volatile load (i16), addrspace 1)\n"
READS = {
    # Only a poison $vgpr2 separates the two sides. The proof of the old side against the new side has no place for the contract.
    "read_unused": (WHOLE + "%9:_(i32) = COPY %2", WHOLE + "%3:_(i32) = G_XOR %1, %1\n%9:_(i32) = G_OR %2, %3", N, P),
    "read_changed": (WHOLE + "%9:_(i32) = G_ADD %2, %1", WHOLE + "%9:_(i32) = G_SUB %2, %1", R, R),
    # The high bits of G_ANYEXT are a choice of the new side.
    "read_extended": (HALF + "%3:_(i32) = G_ZEXT %2\n%9:_(i32) = G_ADD %3, %1",
                      HALF + "%3:_(i32) = G_ANYEXT %2\n%9:_(i32) = G_ADD %3, %1", R, P),
}
# Name: complete old body, complete new body, forward status, reverse status. The proofs of choices, control flow and
# lane reads have no place for the contract. Each counterexample has it.
STEP = WORD + "%1:_(i32) = G_CONSTANT i32 1\n"
END = "\n$vgpr2 = COPY %9(i32)\nS_ENDPGM 0, implicit $vgpr2"
BOTH = "liveins: $vgpr0, $vgpr1\n" + words("i32") + "%2:_(i32) = G_CONSTANT i32 1\n"
FLAG = "%3:_(i32) = nuw G_ADD %1, %2\n"
SELECT = "%4:_(i1) = G_TRUNC %0\n%5:_(i1) = G_TRUNC {}\n%6:_(i1) = G_SELECT %4, %5, %4\n%9:_(i32) = G_ANYEXT %6"
MASK = "%7:_(i32) = G_AND %0, {}\n%6:_(i1) = G_TRUNC %7\n%9:_(i32) = G_ANYEXT %6"
NEXT = "successors: %bb.1\nliveins: $vgpr0\n" + STEP + "G_BR %bb.1\n\nbb.1:\n"
LANE = "liveins: $sgpr0\n%0:_(i32) = COPY $sgpr0\n"
READ_LANE = "%9:_(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), {}(i32)\n$sgpr0 = COPY %9(i32)\n" \
            "SI_RETURN_TO_EPILOG implicit $sgpr0"
FLOWS = {
    # Only a poison $vgpr1 separates the select from the bitwise operation.
    "choice": (BOTH + SELECT.format("%1") + END, BOTH + MASK.format("%1") + END, N, P),
    # The addition can overflow and give poison, also for a defined live-in. The new side needs a freeze.
    "choice_overflow": (BOTH + FLAG + SELECT.format("%3") + END, BOTH + FLAG + MASK.format("%3") + END, R, N),
    # The reverse direction removes the freeze of such an addition. It never has a proof.
    "freeze": (BOTH + FLAG + "%9:_(i32) = G_XOR %0, %3" + END,
               BOTH + FLAG + "%4:_(i32) = G_FREEZE %3\n%9:_(i32) = G_XOR %0, %4" + END, P, N),
    "control": (NEXT + "%9:_(i32) = G_CONSTANT i32 0" + END, NEXT + "%9:_(i32) = G_XOR %0, %0" + END, N, P),
    "control_changed": (NEXT + "%9:_(i32) = G_ADD %0, %1" + END, NEXT + "%9:_(i32) = G_SUB %0, %1" + END, R, R),
    "wave": (LANE + "%1:_(i32) = G_CONSTANT i32 0\n" + READ_LANE.format("%1"),
             LANE + "%1:_(i32) = G_XOR %0, %0\n" + READ_LANE.format("%1"), N, P),
    "wave_changed": (LANE + "%1:_(i32) = G_CONSTANT i32 1\n%2:_(i32) = G_ADD %0, %1\n" + READ_LANE.format("%2"),
                     LANE + "%1:_(i32) = G_CONSTANT i32 2\n%2:_(i32) = G_ADD %0, %1\n" + READ_LANE.format("%2"), R, R),
}
# Name: the live-ins, the copies of the live-ins, the old operation, the new operation, the results, the entry list with its
# widths. The list of a witness has one value for each item of the entry list, in the same order. Here the order of the widths,
# the order of the names and the list of the registers with a reader are each different from that order.
SHIFTED = "%4:_(i64) = G_CONSTANT i64 1\n%5:_(i64) = G_SHL %4, %1(i32)\n"
REMAINDER = (SHIFTED + "%6:_(i64) = G_CONSTANT i64 -1\n%7:_(i64) = G_ADD %5, %6\n%8:_(i64) = G_AND %0, %7",
             SHIFTED + "%8:_(i64) = G_UREM %0, %5", "$vgpr0_vgpr1 = COPY %8(i64)\nS_ENDPGM 0, implicit $vgpr0_vgpr1")
WITNESSES = {
    "wide_first": ("$vgpr0_vgpr1, $vgpr2", "%0:_(i64) = COPY $vgpr0_vgpr1\n%1:_(i32) = COPY $vgpr2\n", *REMAINDER,
                   [("VGPR0_VGPR1", 64), ("VGPR2", 32)]),
    "no_reader": ("$vgpr0_vgpr1, $vgpr2, $vgpr3", "%0:_(i64) = COPY $vgpr0_vgpr1\n%1:_(i32) = COPY $vgpr3\n", *REMAINDER,
                  [("VGPR0_VGPR1", 64), ("VGPR2", 32), ("VGPR3", 32)]),
    "lanes_first": ("$vgpr1, $vgpr10", f"%0:_({V2}) = COPY $vgpr1\n%1:_(i32) = COPY $vgpr10\n",
                    "%4:_(i32) = G_CONSTANT i32 7\n%5:_(i1) = G_ICMP intpred(eq), %1(i32), %4\n%8:_(i32) = G_ZEXT %5(i1)",
                    "%8:_(i32) = G_CONSTANT i32 0",
                    f"$vgpr2 = COPY %0({V2})\n$vgpr3 = COPY %8(i32)\nS_ENDPGM 0, implicit $vgpr2, implicit $vgpr3",
                    [("VGPR1[0:2xi16]", 16), ("VGPR1[1:2xi16]", 16), ("VGPR10", 32)]),
}
STORE = """    liveins: $vgpr0_vgpr1, $vgpr2
    %0:_(p1) = COPY $vgpr0_vgpr1
    %1:_(i32) = COPY $vgpr2
    %2:_(i32) = G_CONSTANT i32 1
    %3:_(i32) = G_{} %1, %2
    G_STORE %3, %0 :: (store (i32), addrspace 1)
    S_ENDPGM 0
"""


def body(name, side):
    if name == "store":
        return STORE.format(("ADD", "SUB")[side])
    if name in READS or name in FLOWS:
        text = FLOWS[name][side] if name in FLOWS else READS[name][side] + "\n$vgpr0 = COPY %9(i32)\nS_ENDPGM 0, implicit $vgpr0"
        return "".join(("  " if line.startswith("bb.") else "    ") * bool(line) + line + "\n" for line in text.split("\n"))
    code, ty = CASES[name][side], CASES[name][2]
    live = "$vgpr0, $vgpr1" if "$vgpr1" in code or "_vgpr1" in code else "$vgpr0"
    lines = [f"liveins: {live}", *code.split("\n"), f"$vgpr2 = COPY %9({ty})", "S_ENDPGM 0, implicit $vgpr2"]
    return "".join(f"    {line}\n" for line in lines)


def functions():
    names = [*CASES, *READS, *FLOWS, "store"]
    header = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n' + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in names)
    header += '  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }\n...\n'
    paths = Path("entry-old.mir"), Path("entry-new.mir")
    for side, path in enumerate(paths):
        path.write_text(header + "".join(f"---\nname: {name}\nbody: |\n  bb.0:\n{body(name, side)}...\n" for name in names))
    result = subprocess.run([gm, "diff", *paths, "--strict-ci", "--output", "entry"], stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert set(rows) == set(names), rows
    for name, (_, _, _, forward, reverse, *stated) in CASES.items():
        row = rows[name]
        if forward == N:
            assert (row["status"], row["reason"]) == (N, "poison case split limit"), (name, row)
            continue
        assert (row["forwardStatus"], row["reverse"]["status"]) == (forward, reverse), (name, row)
        for verdict, status, assumed in ((row, forward, stated[0]), (row["reverse"], reverse, stated[1])):
            assert verdict.get("entryPolicy") == (POLICY if assumed else None), (name, verdict)
            claim = Path("entry", verdict["claim"]).read_text()
            statement, = [line for line in claim.split("\n") if line.startswith("theorem programVerified")]
            assert (CONTRACT in statement) == assumed, (name, statement)
            assert statement.startswith("theorem programVerified : ¬") == (status == R), (name, statement)
            if status == R:
                inputs, outputs = verdict["witness"]
                assert inputs and None not in inputs, (name, verdict)
                assert any(old is not None and old != new for old, new in outputs), (name, verdict)
    for name, (_, _, forward, reverse) in READS.items():
        row = rows[name]
        assert (row["composition"], row["forwardStatus"], row["reverse"]["status"]) == ("volatile-read", forward, reverse), (name, row)
        if forward == N:
            assert row["reason"] == "kernel did not discharge the complete claim", (name, row)
        for verdict, status in ((row, forward), (row["reverse"], reverse)):
            assert verdict.get("entryPolicy") == (POLICY if status == R else None), (name, verdict)
            if status == R:
                claim = Path("entry", verdict["claim"]).read_text()
                assert f"¬beforeRead.RefinesWithOn afterRead {CONTRACT} (beforeP.RefinesOn afterP)" in claim, claim
                # The request has the address. The last item has the width, the register and the value of $vgpr2.
                (_, (_, live)), (old, new) = verdict["witness"]
                if name == "read_extended":
                    live = live[1]
                (width, (_, value)), = live
                assert width == 32 and value is not None, (name, verdict)
                assert old != new and None not in old, (name, verdict)
    for name, (_, _, forward, reverse) in FLOWS.items():
        row = rows[name]
        assert (row["forwardStatus"], row["reverse"]["status"]) == (forward, reverse), (name, row)
        if forward == N:
            assert row["reason"] == "kernel did not discharge the complete claim", (name, row)
        for verdict, status in ((row, forward), (row["reverse"], reverse)):
            assert verdict.get("entryPolicy") == (POLICY if status == R else None), (name, verdict)
            if status == R:
                assert "null" not in json.dumps(verdict["witness"][0]), (name, verdict)
                assert "GMIR.EntryContract.Holds" in Path("entry", verdict["claim"]).read_text(), (name, verdict)
    # An input of a region can be poison. The proof of the function does not prove the rule of the region.
    region, = rows["scalar"]["regions"]
    assert region["status"] == N, region
    # A memory program states the same contract.
    row = rows["store"]
    assert (row["status"], row["entryPolicy"]) == (R, POLICY), row
    claim = Path("entry", row["claim"]).read_text()
    assert f"¬beforeP.RefinesOn contract afterP {CONTRACT}" in claim, claim


def partial():
    """The contract does not cover the bits of a register that the list of live-ins does not declare."""
    cases = {"declared": ("$x0", "true", P), "low_half": ("$w0", "true", N), "low_half_untracked": ("$w0", "false", N),
             "no_list": (None, "false", P)}
    names = [name + order for name in cases for order in ("", "_swapped")]
    paths = Path("partial-old.mir"), Path("partial-new.mir")
    codes = "G_CONSTANT i64 0", "G_XOR %0, %0"
    for side, path in enumerate(paths):
        text = '--- |\n  target triple = "aarch64-linux-gnu"\n' + "".join(f"  define void @{name}() {{ ret void }}\n" for name in names)
        text += "...\n"
        for name in names:
            live, tracked, _ = cases[name.removesuffix("_swapped")]
            code = codes[side ^ name.endswith("_swapped")]
            text += f"---\nname: {name}\ntracksRegLiveness: {tracked}\nbody: |\n  bb.0:\n" + (f"    liveins: {live}\n" if live else "")
            text += f"    %0:_(i64) = COPY $x0\n    %9:_(i64) = {code}\n    $x2 = COPY %9(i64)\n    RET_ReallyLR implicit $x2\n...\n"
        path.write_text(text)
    result = subprocess.run([gm, "diff", *paths, "--output", "partial"], stdout=subprocess.PIPE)
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == set(names), rows
    for name in names:
        row, status = rows[name], cases[name.removesuffix("_swapped")][2]
        limited, free = (row["forwardStatus"], row.get("entryPolicy")), (row["reverse"]["status"], row["reverse"].get("entryPolicy"))
        # The direction that needs the contract is the reverse direction of a swapped pair.
        if name.endswith("_swapped"):
            limited, free = free, limited
        assert limited == (status, POLICY if status == P else None) and free == (P, None), (name, row)
        assert row["status"] == status, (name, row)


def interface():
    """The same scalar pair with a virtual input is wrong, because %x can be poison."""
    paths = Path("virtual-old.mir"), Path("virtual-new.mir")
    for path, code in zip(paths, ("%9:_(i32) = G_CONSTANT i32 0", "%9:_(i32) = G_XOR %0, %0"), strict=True):
        path.write_text(f"---\nname: scalar\nbody: |\n  bb.0:\n    %0:_(i32) = G_IMPLICIT_DEF\n    {code}\n    FAKE_USE %9\n...\n")
    Path("virtual.txt").write_text("inputs %x:_(i32)\nret i32\n")
    result = subprocess.run([gm, "diff", *paths, "--interface", "virtual.txt", "--forward", "--strict-ci", "--output", "virtual"],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    row = json.loads(result.stdout)["runs"][0]["functions"]["scalar"]
    assert row["status"] == R and "entryPolicy" not in row, row
    # Only poison gives a different result. An input of an interface can carry facts, so its known bits follow the value.
    ((value, _, _),), outputs = row["witness"]
    assert value == "poison" and outputs == [[0, None]], row
    assert "EntryContract" not in Path("virtual", row["claim"]).read_text()


def compare(directory, copies):
    """The rows of WITNESSES with these copies of the live-ins."""
    header = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n' + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in WITNESSES)
    header += '  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }\n...\n'
    paths = Path(f"{directory}-old.mir"), Path(f"{directory}-new.mir")
    for side, path in enumerate(paths):
        text = header
        for name, (live, _, old, new, results, _) in WITNESSES.items():
            code = f"liveins: {live}\n{copies[name]}{(old, new)[side]}\n{results}"
            text += f"---\nname: {name}\nbody: |\n  bb.0:\n" + "".join(f"    {line}\n" for line in code.split("\n")) + "...\n"
        path.write_text(text)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", directory], stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == WITNESSES.keys() and all(row["status"] == R for row in rows.values()), rows
    return rows


def witnesses():
    """The values of a witness are in the order of the entry list. The product checks this pairing: it must refute the same
    pair again with each complete live-in replaced by the constant that the witness has for its name."""
    closed = {}
    for name, row in compare("order", {name: case[1] for name, case in WITNESSES.items()}).items():
        entry = json.loads(Path("order", f"binding-{row['index']}.json").read_bytes())["entry"]
        want, values = WITNESSES[name][-1], row["witness"][0]
        assert entry == [[register, i] for i, (register, _) in enumerate(want)], (name, entry)
        check_inputs(values, [width for _, width in want])
        closed[name] = WITNESSES[name][1]
        for (register, width), value in zip(want, values):
            closed[name] = closed[name].replace(f"COPY ${register.lower()}\n", f"G_CONSTANT i{width} {value}\n")
        assert "G_CONSTANT" in closed[name], (name, closed[name])
    compare("closed", closed)


if sys.argv[1] == "prove":
    functions()
    partial()
    interface()
    witnesses()
else:
    for evidence in ("entry", "partial", "virtual", "order", "closed"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", evidence]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1, result
    # A report cannot hide the assumption of a proof, and it cannot add one.
    path = Path("entry/report.json")
    text = path.read_text()
    for hide in (True, False):
        report = json.loads(text)
        row = report["runs"][0]["functions"]["scalar"]
        if hide:
            del row["entryPolicy"]
        else:
            assert row["reverse"]["status"] == P and "entryPolicy" not in row["reverse"], row
            row["reverse"]["entryPolicy"] = POLICY
        path.write_text(json.dumps(report, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n")
        bad = subprocess.run([gm, "replay", "--strict", "--evidence", "entry"], capture_output=True)
        path.write_text(text)
        assert bad.returncode and b"mismatch" in bad.stderr, bad
