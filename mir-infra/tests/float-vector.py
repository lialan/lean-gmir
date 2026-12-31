"""Check lane masks, packed register masks and physical input contracts."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests"))
import float_cases
import float_vector_cases as vectors
import mode_cases

cases = {k: vectors.BITS[k] for k in ("neg_by_register", "neg_v2f16", "abs_v2f16", "neg_v2f16_one_lane")}
for name in ("less_is_greater", "less_or_equal", "nan_test_v2f16", "quiet_test_v2f16",
             "nnan_is_for_one_lane"):
    cases[name] = vectors.BITS[name]
cases["abs_by_register"] = (*vectors.OPEN["abs_by_register"], True)
cases["wrong_high_mask"] = (cases["neg_by_register"][0], vectors.register_masked(32768), False)


def body(lines):
    output = lines[-1].split()[0]
    return [*float_cases.live(lines)[0], f"S_ENDPGM 0, implicit {output}"]


if sys.argv[1] == "prove":
    for side, path in enumerate(("fp-vector-before.mir", "fp-vector-after.mir")):
        Path(path).write_text(mode_cases.moded({k: (body(v[side]), None) for k, v in cases.items()}))
    result = subprocess.run([gm, "diff", "fp-vector-before.mir", "fp-vector-after.mir", "--forward", "--strict-ci",
                             "--no-cache", "--output", "fp-vector"], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == cases.keys()
    for name, row in rows.items():
        assert row["scope"] == "Function" and row["theorem"] == "programVerified" and row["direction"] == "new_refines_old"
        assert row["status"] == ("PROVED" if cases[name][2] else "REFUTED"), row
        if name.endswith("_by_register") or name == "wrong_high_mask":
            assert row["entryPolicy"] == "gmir-entry-v2" and row["widths"] == [16, 16]
            claim = (Path("fp-vector") / row["claim"]).read_text()
            assert "On afterP (GMIR.EntryContract.Holds inputs)" in claim
        else:
            # A counterexample always satisfies the entry contract. These proofs hold for each entry state.
            assert row.get("entryPolicy") == (None if row["status"] == "PROVED" else "gmir-entry-v2"), row
    inputs, (old, new) = rows["quiet_test_v2f16"]["witness"]
    assert inputs == [[16, [1048576, 0]], [16, [1048577, 0x7c01]]]
    assert old[2] == [0, 1] and new[2] == [0, 0]
    inputs, (old, new) = rows["nnan_is_for_one_lane"]["witness"]
    assert inputs == [[32, [1048576, 0x7f800001]], [32, [1048577, 0]]]
    assert old[2] == [0x80000000] and new[2] == [0]
    inputs, (old, new) = rows["wrong_high_mask"]["witness"]
    assert inputs == [[16, [1048576, 0]], [16, [1048577, 0]]]
    assert old[2] == [0x8000, 0x8000] and new[2] == [0x8000, 0]
else:
    directory = Path("fp-vector")
    row = json.loads((directory / "report.json").read_bytes())["runs"][0]["functions"]["wrong_high_mask"]
    path = directory / f"binding-{row['index']}.json"
    original = path.read_bytes()
    binding = json.loads(original)
    assert binding.pop("entryPolicy") == "gmir-entry-v2"
    command = [gm, "replay", "--strict", "--evidence", directory]
    try:
        path.write_text(json.dumps(binding, separators=(",", ":"), sort_keys=True) + "\n")
        bad = subprocess.run(command, capture_output=True, text=True)
        assert bad.returncode and f"mismatched {path.name}" in bad.stderr, bad
    finally:
        path.write_bytes(original)
    result = json.loads(subprocess.check_output(command))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"] == json.loads((directory / "report.json").read_bytes())["summary"]
