"""Check AArch64 widened integer and floating-point comparisons at the physical return."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"


def run(name, code, *args):
    result = subprocess.run(
        [gm, *args, "--no-cache", "--strict-ci", "--output", name], stdout=subprocess.PIPE
    )
    assert result.returncode == code, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    for row in rows.values():
        assert row["direction"] == "new_refines_old", row
        if row["status"] != "UNSUPPORTED":
            assert row["scope"] == "Function" and row["theorem"] == "programVerified", row
        assert row["pairCheck"] == ("pass" if args[0] == "pass" else "not-run"), row
    return rows


def check_swap():
    path = source / "postlegalizer-lowering-swap-compare-operands.mir"
    command = next(line[7:] for line in path.read_text().splitlines() if line.startswith("# RUN: "))
    rows = run("swap", 0, "pass", path, "--run", command)
    assert len(rows) == 10
    for row in rows.values():
        assert row["status"] == "PROVED", row
    index = rows["swap_cmn_lhs"]["index"]
    binding = json.loads(Path(f"swap/binding-{index}.json").read_bytes())
    for program in binding["programs"]:
        cmp, ext = program["insts"][-3:-1]
        assert cmp[1] == 1 and cmp[3] == "G_ICMP:ne"
        assert ext[1] == 32 and ext[3:] == ["G_ZEXT", [["read", 1, cmp[2]]]]


def check_masks():
    paths = Path("before.mir"), Path("after.mir")
    for after, path in enumerate(paths):
        path.write_text(f"""--- |
  target triple = "aarch64"
  define void @scalar_mask() {{ ret void }}
  define void @vector_mask() {{ ret void }}
...
---
name: scalar_mask
body: |
  bb.0:
    %x:_(i32) = G_CONSTANT i32 5
    %r:_(i32) = {'G_CONSTANT i32 -1' if after else 'G_ICMP intpred(eq), %x, %x'}
    $w0 = COPY %r
    RET_ReallyLR implicit $w0
...
---
name: vector_mask
body: |
  bb.0:
    %x:_(i32) = G_CONSTANT i32 1
    %v:_(<2 x i32>) = G_SPLAT_VECTOR %x
    %r:_(<2 x i32>) = {'COPY %v' if after else 'G_ICMP intpred(eq), %v, %v'}
    $d0 = COPY %r
    RET_ReallyLR implicit $d0
...
""")
    rows = run("masks", 4, "diff", *paths, "--forward")
    row = rows["scalar_mask"]
    assert row["status"] == "REFUTED" and row["witness"] == [[], [[1, 0xFFFFFFFF]]], row
    row = rows["vector_mask"]
    assert row["status"] == "REFUTED" and row["witness"] == [[], [[0xFFFFFFFF, 1]] * 2], row


def check_vector_compare():
    path = source / "combine-sext-inreg.mir"
    command = next(line[7:] for line in path.read_text().splitlines() if line.startswith("# RUN: "))
    rows = run("vector-compare", 0, "pass", path, "--run", command)
    assert len(rows) == 7
    for row in rows.values():
        assert row["status"] == "PROVED", row
    index = rows["zext_unmerge_sextinreg_v4i32"]["index"]
    binding = json.loads(Path(f"vector-compare/binding-{index}.json").read_bytes())
    for program in binding["programs"]:
        code = program["insts"]
        for lane in range(8):
            cmp, ext = code[8 + lane], code[16 + lane]
            assert cmp[1] == 1 and cmp[3] == "G_ICMP:eq"
            assert ext[1] == 8 and ext[3:] == ["G_SEXT", [["read", 1, cmp[2]]]]


def check_legalizer():
    path = source / "legalize-vector-cmp.mir"
    command = next(line[7:] for line in path.read_text().splitlines() if line.startswith("# RUN: "))
    rows = run("legalize", 0, "pass", path, "--run", command)
    assert len(rows) == 69
    for row in rows.values():
        assert row["status"] == "PROVED", row
    cases = {
        "test_v16i8_eq": (8, 16), "test_v2p0_eq": (64, 2),
        "fcmp_v4s32": (32, 4), "fcmp_8xs1": (32, 8), "fcmp_8xs32": (32, 8),
    }
    predicates = {"fcmp_v4s32": ("olt", 4), "fcmp_8xs1": ("one", 6), "fcmp_8xs32": ("oeq", 1)}
    for name, (width, lanes) in cases.items():
        index = rows[name]["index"]
        binding = json.loads(Path(f"legalize/binding-{index}.json").read_bytes())
        if name != "fcmp_8xs32":
            assert binding["fixExtensions"] == "return"
        assert binding["dag"]["inputs"] == [width] * (2 * lanes)
        assert len(binding["dag"]["outputs"]) == lanes
        for program in binding.get("effects", binding.get("programs")):
            assert len(program["observations"]) == lanes
            if name in predicates:
                pred, code = predicates[name]
                assert any(node[0] == f"G_FCMP:{pred}" for node in binding["dag"]["nodes"])
                cmps = [mi[3] for mi in program["insts"] if mi[3].startswith("G_FCMP:")]
                assert cmps == [f"G_FCMP:{code}"] * lanes


def check_neon():
    path = source / "lower-neon-vector-fcmp.mir"
    command = next(line[7:] for line in path.read_text().splitlines() if line.startswith("# RUN: "))
    rows = run("neon", 0, "pass", path, "--run", command)
    assert len(rows) == 29
    for row in rows.values():
        assert row["status"] == "PROVED", row
    for name, pred in (("olt", 2), ("ole", 3)):
        index = rows[name]["index"]
        binding = json.loads(Path(f"neon/binding-{index}.json").read_bytes())
        assert binding["dag"]["nodes"][0][0] == f"G_FCMP:{name}"
        after = binding["programs"][1]["insts"]
        for lane in range(2):
            cmp, mask = after[4 + lane], after[6 + lane]
            assert cmp[1] == 1 and cmp[3] == f"G_FCMP:{pred}"
            assert cmp[4] == [["read", 64, 2 + lane], ["read", 64, lane]]
            assert mask[1] == 64 and mask[3:] == ["G_SEXT", [["read", 1, cmp[2]]]]

    paths = Path("greater.mir"), Path("greater-equal.mir")
    for path, op in zip(paths, ("G_FCMP floatpred(ogt),", "G_FCMGE")):
        path.write_text(f"""--- |
  target triple = "aarch64"
  define void @wrong_pred() {{ ret void }}
...
---
name: wrong_pred
body: |
  bb.0:
    liveins: $d0, $d1
    %x:_(<2 x f32>) = COPY $d0
    %y:_(<2 x f32>) = COPY $d1
    %r:_(<2 x i32>) = {op} %x, %y
    $d0 = COPY %r
    RET_ReallyLR implicit $d0
...
""")
    row = run("wrong", 4, "diff", *paths, "--forward")["wrong_pred"]
    assert row["status"] == "REFUTED", row
    assert row["witness"] == [[None, 0, 0, 0], [[None, None], [0, 0xFFFFFFFF]]], row


def check_predicates():
    paths = Path("oeq.mir"), Path("one.mir")
    for path in paths:
        text = """--- |
  target triple = "aarch64"
  define void @compare() { ret void }
  define void @flush() "denormal-fp-math"="preserve-sign" { ret void }
  define void @flagged() { ret void }
...
"""
        for name in ("compare", "flush", "flagged"):
            flags = "nnan " if name == "flagged" else ""
            text += f"""---
name: {name}
body: |
  bb.0:
    liveins: $d0
    %x:_(<2 x f32>) = COPY $d0
    %r:_(<2 x i32>) = {flags}G_FCMP floatpred({path.stem}), %x, %x
    $d0 = COPY %r
    RET_ReallyLR implicit $d0
...
"""
        path.write_text(text)
    rows = run("predicates", 4, "diff", *paths, "--forward")
    row = rows["compare"]
    assert row["status"] == "REFUTED", row
    assert row["witness"] == [[None, 0], [[None, None], [0xFFFFFFFF, 0]]], row
    for name, reason in (("flush", "floating-point environment"), ("flagged", "comparison flags")):
        assert rows[name]["status"] == "UNSUPPORTED" and reason in rows[name]["reason"], rows[name]


if sys.argv[1] == "prove":
    check_masks()
    check_swap()
    check_vector_compare()
    check_predicates()
    check_neon()
    check_legalizer()
else:
    for name, verdict, count in (
        ("swap", "proven", 10), ("masks", "refuted", 2), ("vector-compare", "proven", 7),
        ("neon", "proven", 29), ("wrong", "refuted", 1),
        ("predicates", "refuted", 1), ("legalize", "proven", 69),
    ):
        replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
        assert replay["summary"][verdict] == count
