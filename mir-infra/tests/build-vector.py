"""Check the pinned AMDGPU legalizer and all implicit observation slots."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gm = ".lake/build/bin/gmir"
tests = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel"
cases = {"build-vector": 28, "build-vector-splat": 1, "build-vector-trunc": 5,
         "concat-vectors": 13}


def check(name, *args, code=0):
    proc = subprocess.run([gm, *args, "--strict-ci", "--output", name], capture_output=True)
    assert proc.returncode == code, (name, proc.returncode, proc.stdout, proc.stderr)
    return json.loads(proc.stdout)["runs"]


def legalize(name, count):
    trunc = name == "build-vector-trunc"
    runs = check(name, "pass", tests / f"legalize-{name}.mir", "--pass", "legalizer",
                 code=0)
    assert len(runs) == (5 if trunc else 1)
    assert sum(len(run["functions"]) for run in runs) == count
    for i, run in enumerate(runs):
        directory = Path(name) / f"run-{i}" if trunc else Path(name)
        for function, row in run["functions"].items():
            assert row["scope"] == "Function" and row["direction"] == "new_refines_old"
            assert row["status"] == "PROVED"
            claim = (directory / row["claim"]).read_text()
            assert "theorem link" in claim and "theorem programVerified" in claim
            # Packing two inputs into one word needs their defined values.
            assert ("entryPolicy" in row) == (trunc and i >= 3)
            binding = json.loads((directory / f"binding-{row['index']}.json").read_text())
            for program in binding["programs"]:
                if name != "concat-vectors":
                    assert program["terminal"] == "S_NOP 0 fallthrough"
                outputs = program["observations"]
                assert len(outputs) == len(binding["dag"]["outputs"])
                assert len({loc for _, loc in outputs}) == len(outputs)
                if function in ("legal_v2p0", "legal_v2p999", "legal_v2s256"):
                    assert [width for width, _ in outputs] == [256 if "s256" in function else 64] * 2
                if function.startswith("concat_vectors_v2p"):
                    assert len(outputs) == 4


def unmerge():
    name = "unmerge-values"
    run, = check(name, "pass", tests / "legalize-unmerge-values.mir",
                 "--pass", "legalizer", code=6)
    rows = run["functions"]
    assert len(rows) == 37
    assert rows["test_unmerge_s16_v6s16"]["reason"] == "unbound GPU register"
    for width in (512, 1024):
        half = width // 2
        row = rows[f"test_unmerge_s{half}_s{width}"]
        assert row["scope"] == "Function" and row["status"] == "PROVED"
        assert row["direction"] == "new_refines_old"
        binding = json.loads((Path(name) / f"binding-{row['index']}.json").read_text())
        assert binding["dag"]["inputs"] == [width]
        assert binding["dag"]["nodes"] == [
            ["G_UNMERGE_VALUES", [half, half], [["in", 0, width]]]
        ]
        for program in binding["programs"]:
            assert [w for w, _ in program["observations"]] == [half, half]
        claim = (Path(name) / row["claim"]).read_text()
        assert "theorem link" in claim and "theorem programVerified" in claim
    for bits in (8, 32):
        row = rows[f"test_unmerge_v3s{bits}_v12s{bits}"]
        assert row["scope"] == "Function" and row["status"] == "PROVED"
        assert row["direction"] == "new_refines_old"
        binding = json.loads((Path(name) / f"binding-{row['index']}.json").read_text())
        assert len(binding["dag"]["outputs"]) == 12
        for program in binding.get("effects", binding.get("programs")):
            assert len({loc for _, loc in program["observations"]}) == 12
    for lanes in (2, 4, 12):
        group = "v3s16" if lanes == 12 else "s16"
        row = rows[f"test_unmerge_{group}_v{lanes}s16"]
        # The packed word loses a lane only if the other lane of a live-in is
        # poison. The proof of a choice cannot use the entry contract.
        assert row["status"] == "UNKNOWN" and "witness" not in row, row
        assert row["reason"] == "kernel did not discharge the complete claim"
    for space, width in ((1, 64), (3, 32)):
        for bits in ((4, 8, 16, 32) if space == 1 else (8, 16)):
            row = rows[f"test_unmerge_s{bits}_p{space}"]
            assert row["scope"] == "Function" and row["status"] == "PROVED"
            assert row["direction"] == "new_refines_old"
            claim = (Path(name) / row["claim"]).read_text()
            assert "theorem link" in claim and "theorem programVerified" in claim
            binding = json.loads((Path(name) / f"binding-{row['index']}.json").read_text())
            assert len(binding["dag"]["outputs"]) == width // bits
            for program in binding.get("effects", binding.get("programs")):
                outputs = program["observations"]
                assert len({loc for _, loc in outputs}) == len(outputs) == width // bits


def wide_split():
    def reg(begin, end):
        return "$" + "_".join(f"vgpr{i}" for i in range(begin, end))

    for name, low, high in (("split", 1, 2), ("reversed", 2, 1)):
        Path(f"{name}.mir").write_text(f"""--- |
  target triple = "amdgpu8.03"
  define void @split() {{ ret void }}
...
---
name: split
body: |
  bb.0:
    liveins: {reg(0, 16)}
    %0:_(s512) = COPY {reg(0, 16)}
    %1:_(s256), %2:_(s256) = G_UNMERGE_VALUES %0
    {reg(0, 8)} = COPY %{low}
    {reg(8, 16)} = COPY %{high}
...
""")
    run, = check("wide", "diff", "split.mir", "reversed.mir", "--forward", code=4)
    row = run["functions"]["split"]
    assert row["scope"] == "Function" and row["status"] == "REFUTED"
    assert row["direction"] == "new_refines_old"
    low, high = counterexample(row, [512], 2)
    assert low == high[::-1], row


def diff():
    before = Path("observe.mir")
    text = """--- |
  target triple = "amdgpu8.03"
  define void @observe() { ret void }
...
---
name: observe
body: |
  bb.0:
    liveins: $vgpr0, $vgpr1
    %0:_(s32) = COPY $vgpr0
    %1:_(s32) = COPY $vgpr1
    %2:_(<2 x s32>) = G_BUILD_VECTOR %0, %1
    S_NOP 0, implicit %0, implicit %2
...
"""
    before.write_text(text)
    after = Path("modified.mir")
    for index, change in enumerate(("S_NOP 1, implicit %0, implicit %2",
                   "S_NOP 0, implicit %0, implicit %2, implicit-def $scc",
                   "S_NOP 0, implicit %0\n    S_NOP 0, implicit %0, implicit %2")):
        after.write_text(text.replace("S_NOP 0, implicit %0, implicit %2", change))
        name = f"unsupported-{index}"
        run, = check(name, "diff", before, after, "--forward", code=3)
        assert run["functions"]["observe"]["status"] == "UNSUPPORTED"
    after.write_text(text.replace("G_BUILD_VECTOR %0, %1", "G_BUILD_VECTOR %1, %0"))
    run, = check("swapped", "diff", before, after, "--forward", code=4)
    row = run["functions"]["observe"]
    assert row["scope"] == "Function" and row["status"] == "REFUTED"
    (old, new), first, second = counterexample(row, [32] * 2, 3)
    assert old == new and first == second[::-1], row


if sys.argv[1] == "prove":
    for name, count in cases.items():
        legalize(name, count)
    unmerge()
    wide_split()
    diff()
else:
    for name in [*cases, "unmerge-values", "wide", "swapped"]:
        cmd = [gm, "replay", "--strict", "--evidence", name]
        replay = json.loads(subprocess.check_output(cmd))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    path = Path("swapped/binding-0.json")
    binding = json.loads(path.read_text())
    binding["programs"][0]["observations"].pop()
    path.write_text(json.dumps(binding))
    rejected = subprocess.run(cmd, capture_output=True)
    assert rejected.returncode and b"mismatch" in rejected.stderr, rejected
