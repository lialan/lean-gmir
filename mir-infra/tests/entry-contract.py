"""Check the entry contract of a function: each physical live-in has a defined value.

Both sides read the same arbitrary defined word from an ordinary physical live-in. Thus a counterexample cannot use
a poison live-in, and a proof can assume the contract of GMIR/EntryContract.lean. The inputs of a virtual interface
are not physical registers. They can be poison."""
import json
from pathlib import Path
import subprocess
import sys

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
    "xor_i16": (*packed(V2, "G_XOR"), P, P, True, False),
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
    # These pairs are wrong for a defined input. A carry crosses the lanes, and an operation can give poison.
    "add_i16": (*packed(V2, "G_ADD"), R, R, True, True),
    "overflow": (WORD + "%1:_(i32) = G_CONSTANT i32 1\n%9:_(i32) = G_ADD %0, %1",
                 WORD + "%1:_(i32) = G_CONSTANT i32 1\n%9:_(i32) = nuw G_ADD %0, %1", "i32", R, P, True, False),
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
    code, ty = CASES[name][side], CASES[name][2]
    live = "$vgpr0, $vgpr1" if "$vgpr1" in code or "_vgpr1" in code else "$vgpr0"
    lines = [f"liveins: {live}", *code.split("\n"), f"$vgpr2 = COPY %9({ty})", "S_ENDPGM 0, implicit $vgpr2"]
    return "".join(f"    {line}\n" for line in lines)


def functions():
    names = [*CASES, "store"]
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
    # A memory program states the same contract.
    row = rows["store"]
    assert (row["status"], row["entryPolicy"]) == (R, POLICY), row
    claim = Path("entry", row["claim"]).read_text()
    assert f"¬beforeP.RefinesOn contract afterP {CONTRACT}" in claim, claim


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
    # The value and its known bits. An input of an interface can carry facts.
    assert row["witness"] == [[["poison", "00000000", "00000000"]], [[0, None]]], row
    assert "EntryContract" not in Path("virtual", row["claim"]).read_text()


if sys.argv[1] == "prove":
    functions()
    interface()
else:
    for evidence in ("entry", "virtual"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", evidence]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1, result
    # A report cannot hide the assumption of a proof.
    path = Path("entry/report.json")
    text = path.read_text()
    report = json.loads(text)
    del report["runs"][0]["functions"]["scalar"]["entryPolicy"]
    path.write_text(json.dumps(report))
    bad = subprocess.run([gm, "replay", "--strict", "--evidence", "entry"], capture_output=True)
    path.write_text(text)
    assert bad.returncode and b"mismatch" in bad.stderr, bad
