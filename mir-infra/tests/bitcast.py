"""Check packing, extension choices and poison on the pinned LLVM legalizer."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("bitcast-pass")
if sys.argv[1] == "prove":
    test = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen"
    source = test / "AMDGPU/GlobalISel/legalize-bitcast.mir"
    run = subprocess.run([gm, "pass", source, "--pass", "legalizer", "--strict-ci",
                          "--output", evidence], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    report = json.loads(run.stdout)
    assert report["counts"] == {"PROVED": 51, "REFUTED": 8, "UNSUPPORTED": 1}
    rows = report["runs"][0]["functions"]
    assert len(rows) == 60
    for row in rows.values():
        if row["status"] != "UNSUPPORTED":
            assert row["scope"] == "Function" and row["direction"] == "new_refines_old"
    for shape in ("v24s8_to_v3s64", "v3s64_to_v24s8", "v2s32_to_v16s4",
                  "p0_to_p1", "p1_to_p0", "p999_to_p0", "p123_to_p999"):
        row = rows["test_bitcast_" + shape]
        assert row["status"] == "PROVED"
        claim = (evidence / row["claim"]).read_text()
        assert "theorem link" in claim and "theorem programVerified" in claim
    for shape, coins in (("v3s8_to_s24", 1), ("v2s8_to_s16", 1),
                         ("v2s64_to_v16s8", 16), ("v4s32_to_v16s8", 16)):
        row = rows["test_bitcast_" + shape]
        assert row["status"] == "PROVED" and row["composition"] == "choice-extension"
        binding = json.loads((evidence / f"binding-{row['index']}.json").read_text())
        assert binding["fixExtensions"] == "paired"
        assert len(binding["dag"]["inputs"]) == len(binding["widths"]) + coins
        claim = (evidence / row["claim"]).read_text()
        assert "planRule planned target" in claim and "target.map coined" in claim
    for shape in ("v2s16_to_v4s8", "v2s16_to_v8s4", "v8s16_to_v16s8"):
        row = rows["test_bitcast_" + shape]
        assert row["status"] == "REFUTED" and row["composition"] == "choice-extension"
        old, new = row["witness"][1]
        assert old[:2] == new[:2] and old[0] == "returns"
        assert len(old[2]) == len(new[2])
        assert any(x == 0 and y is None for x, y in zip(old[2], new[2]))
    inputs, pairs = rows["test_bitcast_v16s8_to_v8s16"]["witness"]
    assert inputs == [None] + [0] * 15
    assert pairs == [[None, None], [0, None]] + [[0, 0]] * 6
    row = rows["test_bitcast_v4s16_to_v8s8"]
    assert row["status"] == "REFUTED" and row["composition"] == "choice-extension"
    old, new = row["witness"][1]
    assert old == ["returns", "S_ENDPGM", [None] * 2 + [0] * 6]
    assert new == ["returns", "S_ENDPGM", [None] * 4 + [0] * 4]
    # The source declares four VGPRs but reads eight. Keep the gap visible.
    assert rows["test_bitcast_v8s4_to_v2s16"]["reason"] == "unbound GPU register"

    before = Path("pointer-before.mir")
    before.write_text("""--- |
  target triple = "amdgpu8.03-mesa-mesa3d"
  define void @swap_pointer() { ret void }
...
---
name: swap_pointer
body: |
  bb.0:
    liveins: $vgpr0_vgpr1, $vgpr2_vgpr3
    %0:_(p999) = COPY $vgpr0_vgpr1
    %1:_(p999) = COPY $vgpr2_vgpr3
    %2:_(p1) = G_BITCAST %0
    $vgpr4_vgpr5 = COPY %2
...
""")
    after = Path("pointer-after.mir")
    after.write_text(before.read_text().replace("G_BITCAST %0", "G_BITCAST %1"))
    run = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci",
                          "--output", "pointer-diff"], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    row = json.loads(run.stdout)["runs"][0]["functions"]["swap_pointer"]
    assert row["scope"] == "Function" and row["status"] == "REFUTED"
    assert row["witness"] == [[0, 1], [[0, 1]]]
else:
    replay = json.loads(subprocess.check_output(
        [gm, "replay", "--strict", "--evidence", "pointer-diff"]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    cmd = [gm, "replay", "--strict", "--evidence", evidence]
    replay = json.loads(subprocess.check_output(cmd))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    path = evidence / "report.json"
    report = json.loads(path.read_text())
    row = report["runs"][0]["functions"]["test_bitcast_v4s16_to_v8s8"]
    row["witness"][1][1][2][2] = 0
    path.write_text(json.dumps(report))
    bad = subprocess.run(cmd, capture_output=True)
    assert bad.returncode and b"mismatch" in bad.stderr, bad
