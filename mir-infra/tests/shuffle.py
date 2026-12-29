"""Exercise lane choices and poison through the pinned LLVM legalizer."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("shuffle-pass")


def packed(name, after):
    body = [
        "liveins: $vgpr0, $vgpr1",
        "%0:_(<2 x i16>) = COPY $vgpr0",
        "%1:_(<2 x i16>) = COPY $vgpr1",
    ]
    if not after and name in ("existing", "wrong_operand"):
        body += [
            "%2:_(<2 x i16>) = G_FREEZE %1",
            "%12:_(<2 x i16>) = G_SHUFFLE_VECTOR %0, %2, shufflemask(0, 2)",
        ]
    elif not after:
        mask = "undef, 1" if name == "hole" else "0, 2"
        body.append(f"%12:_(<2 x i16>) = G_SHUFFLE_VECTOR %0, %1, shufflemask({mask})")
    elif name == "hole":
        body += [
            "%2:_(i16) = G_IMPLICIT_DEF",
            "%3:_(<2 x i16>) = G_FREEZE %0",
            "%4:_(i32) = G_BITCAST %3(<2 x i16>)",
            "%5:_(i32) = G_CONSTANT i32 16",
            "%6:_(i32) = G_LSHR %4, %5",
            "%7:_(i16) = G_TRUNC %6(i32)",
            "%12:_(<2 x i16>) = G_BUILD_VECTOR %2, %7",
        ]
    else:
        body += [
            "%2:_(<2 x i16>) = G_FREEZE %0",
            "%3:_(<2 x i16>) = "
            + ("COPY" if name == "missing" else "G_FREEZE")
            + " %1",
            "%4:_(i32) = G_BITCAST %2(<2 x i16>)",
            "%5:_(i32) = G_BITCAST %3(<2 x i16>)",
            "%6:_(i32) = G_CONSTANT i32 65535",
            "%7:_(i32) = G_AND %4, %6",
            "%8:_(i32) = G_CONSTANT i32 16",
            "%9:_(i32) = G_SHL %5, %8",
            "%10:_(i32) = G_OR %7, %9",
            "%12:_(<2 x i16>) = G_BITCAST %10(i32)",
        ]
        if name == "wrong_operand":
            body[-2] = "%10:_(i32) = G_OR %7, %8"
    body.append("$vgpr0 = COPY %12")
    return (
        f"---\nname: {name}\nbody: |\n  bb.0:\n    " + "\n    ".join(body) + "\n...\n"
    )


def packed_cases():
    names = ("both", "hole", "missing", "existing", "wrong_operand")
    header = '--- |\n  target triple = "amdgpu8.03-mesa-mesa3d"\n'
    header += "".join(f"  define void @{name}() {{ ret void }}\n" for name in names)
    paths = Path("before.mir"), Path("after.mir")
    for after, path in enumerate(paths):
        path.write_text(
            header + "...\n" + "".join(packed(name, after) for name in names)
        )
    result = subprocess.run(
        [
            gm,
            "diff",
            *paths,
            "--forward",
            "--strict-ci",
            "--no-cache",
            "--output",
            "packed",
        ],
        stdout=subprocess.PIPE,
    )
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == set(names)
    for name, masks in (("both", [1, 4]), ("hole", [0, 2]), ("existing", [1, 0])):
        row = rows[name]
        assert row["status"] == "PROVED" and row["scope"] == "Function", row
        assert (
            row["theorem"] == "programVerified"
            and row["composition"] == "choice-freeze"
        )
        binding = Path("packed", f"binding-{row['index']}.json")
        plan = json.loads(binding.read_text())
        assert plan["freezeMasks"] == masks
        if name == "existing":
            assert plan["sourceFreezes"] == [
                [6, 4, ["in", 2, 16]],
                [7, 8, ["in", 3, 16]],
            ]
    row = rows["wrong_operand"]
    assert row["status"] == "REFUTED" and row["scope"] == "Function", row
    assert row["witness"][1] == [
        ["returns", "fallthrough", [0, 0]],
        ["returns", "fallthrough", [16, 0]],
    ]
    row = rows["missing"]
    assert row["status"] == "REFUTED" and row["scope"] == "Function", row
    (entries, coins), (before, after) = row["witness"]
    # Lane 0 of the second vector is poison. Packing it without a freeze
    # poisons the defined low half from the first vector as well.
    assert entries == [[16, [1048576 + i, 0]] for i in (0, 1, 3)]
    assert len(coins) == 1 and all(c == 0 for c in coins[0])
    assert before == ["returns", "fallthrough", [0, None]]
    assert after == ["returns", "fallthrough", [None, None]]


def replay_packed():
    cmd = [gm, "replay", "--strict", "--evidence", "packed"]
    result = json.loads(subprocess.check_output(cmd))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"]["proven"] == 3 and result["summary"]["refuted"] == 2
    path = Path("packed/binding-0.json")
    binding = json.loads(path.read_bytes())
    binding["freezeMasks"][0] = 2
    path.write_text(json.dumps(binding))
    bad = subprocess.run(cmd, capture_output=True)
    assert bad.returncode and b"mismatch" in bad.stderr, bad


if sys.argv[1] == "prove":
    packed_cases()
    test = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen"
    source = test / "AMDGPU/GlobalISel/legalize-shuffle-vector.mir"
    run = subprocess.run([gm, "pass", source, "--pass", "legalizer", "--strict-ci",
                          "--output", evidence], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    report = json.loads(run.stdout)
    assert report["counts"] == {"PROVED": 10, "REFUTED": 3}
    rows = report["runs"][0]["functions"]
    assert len(rows) == 13
    assert all(row["scope"] == "Function" and row["direction"] == "new_refines_old"
               for row in rows.values())
    holes = rows["shufflevector_v2s32_undef_undef"]
    assert holes["status"] == "PROVED" and holes["composition"] == "choice-value"
    assert (evidence / holes["claim"]).read_text().count(".pick 32 ") == 2
    for name, slot in (("v2s16_0_1", 1), ("v2s16_1_0", 0), ("v3s16_2_0", 0)):
        row = rows["shufflevector_" + name]
        assert row["status"] == "REFUTED"
        inputs, outputs = row["witness"]
        assert inputs[0] is None and inputs[1:] == [0] * (len(inputs) - 1)
        assert outputs[slot] == [0, None]
else:
    replay_packed()
    cmd = [gm, "replay", "--strict", "--evidence", evidence]
    replay = json.loads(subprocess.check_output(cmd))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    path = evidence / "report.json"
    report = json.loads(path.read_text())
    row = report["runs"][0]["functions"]["shufflevector_v2s16_0_1"]
    row["witness"][0][0] = 0
    path.write_text(json.dumps(report))
    bad = subprocess.run(cmd, capture_output=True)
    assert bad.returncode and b"mismatch" in bad.stderr, bad
