"""Check byte offsets, lane indices and permutations in AArch64 shuffle lowering."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"
suites = {"ext": 14, "shuffle-duplane": 5, "rev": 3, "zip": 9, "uzp": 6, "trn": 8}


def check_lowering(name, count):
    path = source / f"postlegalizer-lowering-{name}.mir"
    run = next(line[7:] for line in path.read_text().splitlines() if line.startswith("# RUN: "))
    output = Path(name)
    result = subprocess.run(
        [gm, "pass", path, "--run", run, "--strict-ci", "--no-cache", "--output", output],
        stdout=subprocess.PIPE,
    )
    assert result.returncode == (6 if name == "trn" else 0), result.stdout
    report = json.loads(result.stdout)
    # These functions write D0 but return the full Q0 register.
    gaps = {"trn1_v8s8", "trn2_v8s8"} if name == "trn" else set()
    expected = {"PROVED": count}
    if gaps:
        expected["UNSUPPORTED"] = len(gaps)
    assert report["counts"] == expected, report
    rows = report["runs"][0]["functions"]
    assert len(rows) == count + len(gaps) and gaps <= rows.keys()
    for function, row in rows.items():
        if function in gaps:
            assert row["status"] == "UNSUPPORTED" and row["reason"] == "exit observation"
            continue
        assert row["scope"] == "Function" and row["pairCheck"] == "pass"
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
    if name == "ext":
        row = rows["undef_elts_should_match_3"]
        binding = json.loads((output / f"binding-{row['index']}.json").read_bytes())
        dag = binding["dag"]
        assert dag["inputs"] == [8] * 32 and len(dag["outputs"]) == 16
        assert [pair[1][1] for pair in dag["outputs"]] == [*range(23, 32), *range(7)]
        assert [i for i, pair in enumerate(dag["outputs"]) if pair[0] != pair[1]] == [4, 5, 14]
    elif name == "shuffle-duplane":
        assert rows["v2s32_duplane32"]["composition"] == "choice-value"


def check_permutations():
    # Keep the inputs distinct and swap only the selected half or parity.
    cases = {
        "zip": ("G_ZIP2 %x, %y", [0, 4, 1, 5], [2, 6, 3, 7]),
        "trn": ("G_TRN1 %x, %y", [1, 5, 3, 7], [0, 4, 2, 6]),
        "uzp": ("G_UZP2 %x, %y", [0, 2, 4, 6], [1, 3, 5, 7]),
        "rev": ("G_REV32 %x", [3, 2, 1, 0], [1, 0, 3, 2]),
    }
    paths = Path("before.mir"), Path("after.mir")
    for after, path in enumerate(paths):
        text = '--- |\n  target triple = "aarch64"\n'
        text += "".join(f"  define void @{name}() {{ ret void }}\n" for name in cases)
        text += "...\n"
        for name, (op, old, _) in cases.items():
            mask = ", ".join(map(str, old))
            code = op if after else f"G_SHUFFLE_VECTOR %x, %y, shufflemask({mask})"
            text += f"""---
name: {name}
body: |
  bb.0:
    liveins: $d0, $d1
    %x:_(<4 x i16>) = COPY $d0
    %y:_(<4 x i16>) = COPY $d1
    %r:_(<4 x i16>) = {code}
    $d0 = COPY %r
    RET_ReallyLR implicit $d0
...
"""
        path.write_text(text)
    result = subprocess.run(
        [gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache", "--output", "permutations"],
        stdout=subprocess.PIPE,
    )
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == cases.keys()
    for name, (_, old, new) in cases.items():
        row = rows[name]
        assert row["scope"] == "Function" and row["status"] == "REFUTED", row
        inputs, outputs = row["witness"]
        assert outputs == [[inputs[i], inputs[j]] for i, j in zip(old, new)]
        assert any(x is not None and x != y for x, y in outputs)


def check_controls():
    cases = {
        "wrong_offset": ("G_EXT", 8),
        "wrong_lane": ("G_DUPLANE32", 2),
        "unaligned": ("G_EXT", 9),
        "past_end": ("G_EXT", 16),
        "bad_lane": ("G_DUPLANE32", 4),
        "unknown_offset": ("G_EXT", None),
    }
    paths = Path("old.mir"), Path("new.mir")
    for after, path in enumerate(paths):
        text = '--- |\n  target triple = "aarch64"\n'
        text += "".join(f"  define void @{name}() {{ ret void }}\n" for name in cases)
        text += "...\n"
        for name, (op, index) in cases.items():
            ext = op == "G_EXT"
            mask = "3, 0, 1, 2" if ext else "3, 3, 3, 3"
            code = f"%r:_(<4 x i32>) = G_SHUFFLE_VECTOR %x, %x, shufflemask({mask})"
            if after:
                ty = "i32" if ext else "i64"
                value = "G_IMPLICIT_DEF" if index is None else f"G_CONSTANT {ty} {index}"
                args = "%x, %x" if ext else "%x"
                code = f"%i:_({ty}) = {value}\n    %r:_(<4 x i32>) = {op} {args}, %i"
            text += f"""---
name: {name}
body: |
  bb.0:
    liveins: $q0
    %x:_(<4 x i32>) = COPY $q0
    {code}
    $q0 = COPY %r
    RET_ReallyLR implicit $q0
...
"""
        path.write_text(text)
    result = subprocess.run(
        [gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache", "--output", "controls"],
        stdout=subprocess.PIPE,
    )
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == cases.keys()
    for name in ("wrong_offset", "wrong_lane"):
        row = rows[name]
        assert row["scope"] == "Function" and row["status"] == "REFUTED"
        inputs, outputs = row["witness"]
        old = [3, 0, 1, 2] if name == "wrong_offset" else [3] * 4
        new = [2, 3, 0, 1] if name == "wrong_offset" else [2] * 4
        assert outputs == [[inputs[i], inputs[j]] for i, j in zip(old, new)]
        assert any(x is not None and x != y for x, y in outputs)
    for name in ("unaligned", "past_end", "bad_lane", "unknown_offset"):
        assert rows[name]["status"] == "UNSUPPORTED"
    assert rows["unknown_offset"]["reason"] == "expected constant shuffle control"
    assert rows["bad_lane"]["reason"] == "out-of-range DUPLANE index"
    for name in ("unaligned", "past_end"):
        assert rows[name]["reason"] == "unaligned or out-of-range EXT byte offset"


if sys.argv[1] == "prove":
    check_permutations()
    check_controls()
    for name, count in suites.items():
        check_lowering(name, count)
else:
    for name in (*suites, "permutations", "controls"):
        cmd = [gm, "replay", "--strict", "--evidence", name]
        replay = json.loads(subprocess.check_output(cmd))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
        if name == "permutations":
            assert replay["summary"]["refuted"] == 4
        elif name == "controls":
            assert replay["summary"]["refuted"] == 2 and replay["summary"]["unsupported"] == 4
        else:
            assert replay["summary"]["proven"] == suites[name]
    path = Path("controls/binding-0.json")
    binding = json.loads(path.read_bytes())
    binding["dag"]["outputs"][0][1][1] = 3
    path.write_text(json.dumps(binding))
    bad = subprocess.run(cmd, capture_output=True)
    assert bad.returncode and b"mismatch" in bad.stderr, bad
