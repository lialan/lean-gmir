"""Check fused and separately rounded arithmetic against the ledger and LLVM."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_cases
import float_wide_cases as wide
import region_fixtures

gm = ".lake/build/bin/gmir"
source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel"


def check_pairs():
    cases = {}
    wide.fused(cases)
    wide.uses(cases)
    extra = {}
    wide.functions(extra)
    for name, case in extra.items():
        if name.startswith("fma_") or name in ("flag_fma", "flag_fmad", "untyped_fma", "untyped_fmad"):
            cases[name] = case
    cases = {name: (ids, *float_cases.live(old, new), want)
             for name, (ids, old, new, want) in cases.items()}
    paths = []
    for side in (1, 2):
        path = Path(f"fused-{side}.mir")
        bodies = {name: pair[side] for name, pair in cases.items()}
        path.write_text(float_cases.declared(region_fixtures.module(bodies)))
        paths.append(path)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                             "--output", "fused"], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert len(rows) == 100 and rows.keys() == cases.keys()
    for name, row in rows.items():
        want = cases[name][3]
        if want not in ("PROVED", "REFUTED"):
            assert row["status"] == ("UNKNOWN" if name in wide.OPEN else "UNSUPPORTED"), row
            assert row["reason"]
            continue
        assert row["status"] == want and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
    # The operands and the two sums that the solver found for each format.
    found = {
        "f16": ([0x1, 0x3800, 0x1], 0x1, 0x2),
        "bf16": ([0x1, 0x3f00, 0x1], 0x1, 0x2),
        "f32": ([0x1, 0x40080030, 0xffffff], 0x1000000, 0x1000001),
        "f64": ([0xd00c0000810fd401, 0x800bc00249248925, 0xfda000000005a09],
                0x102560045ec7a4f1, 0x102560045ec7a4f2),
    }
    for ty, width in wide.WIDTH.items():
        inputs, (old, new) = rows["fuse" + ("" if ty == "f32" else "_" + ty)]["witness"]
        assert ([x[1][1] for x in inputs], *old[2], *new[2]) == found[ty], (ty, inputs, old, new)
        assert rows["fma_plus_zero_" + ty]["witness"][0][0][1][1] == 1 << (width - 1)
    old, new = rows["fma_split"]["witness"][1]
    assert old[2][0] == old[2][1] and new[2][0] != new[2][1]
    row = rows["both_opposite"]
    inputs, (old, new) = row["witness"]
    assert [x[1][1] for x in inputs] == [0, 0x7f800001, 0]
    assert old[2] == [0x7fc00000, 0x7fc00000] and new[2] == [0x7fc00000, 0x7f800001]
    binding = json.loads(Path("fused", f"binding-{row['index']}.json").read_bytes())
    for side, program in enumerate(binding["effects"]):
        insts = program["insts"]
        assert len(program["observations"]) == 2
        products = [mi[2] for mi in insts if mi[3] == "G_FMUL"]
        assert len(set(products)) == 1 + side
        assert insts[-2][4][0][2] == products[0]
        assert [mi[4][0][2] for mi in insts if mi[3] == "G_FADD"] == [products[-1]]


def check_pass(width, runs, functions):
    directory = f"mad{width}"
    result = subprocess.run([gm, "pass", source / f"legalize-fmad.s{width}.mir", "--forward",
                             "--strict-ci", "--no-cache", "--output", directory], capture_output=True)
    assert result.returncode == 6, (result.stdout, result.stderr)
    report = json.loads(result.stdout)
    assert len(report["runs"]) == runs and report["summary"]["discovered"] == runs * functions
    for i, run in enumerate(report["runs"]):
        for name, row in run["functions"].items():
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            if "flags" in name or "flush" in name:
                # The flush cases set machine controls without matching IR attributes.
                reason = "unsupported floating-point environment"
                if "flags" in name:
                    reason = "effects or flags"
                assert row["status"] == "UNSUPPORTED" and reason in row["reason"], row
                continue
            binding = json.loads(Path(directory, run["directory"], f"binding-{row['index']}.json").read_bytes())
            old, new = binding["effects"]
            products = [mi[2] for mi in old["insts"] if mi[3] == "G_FMUL"]
            assert len(set(products)) == (len(old["observations"]) if "observations" in old else 1)
            assert products == [mi[4][0][2] for mi in old["insts"] if mi[3] == "G_FADD"]
            if width == 16 and i == 0:
                # GFX6 promotes each operation to f32 and truncates each result.
                assert row["status"] == "UNKNOWN" and row["reason"], row
                assert sum(mi[3] == "G_FPTRUNC" for mi in new["insts"]) == 2 * len(products)
            else:
                assert row["status"] == "PROVED" and row["scope"] == "Function", row
                assert row["theorem"] == "programVerified"


if sys.argv[1] == "prove":
    check_pairs()
    check_pass(16, 4, 9)
    check_pass(32, 6, 10)
    check_pass(64, 4, 4)
else:
    for directory in ("fused", "mad16", "mad32", "mad64"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(directory, "report.json").read_bytes())["summary"]
