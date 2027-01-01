"""Exercise independent output flushes and conversions across mode boundaries."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import mode_cases

gm = ".lake/build/bin/gmir"


def check():
    cases = mode_cases.build()
    names = ("input_sign", "input_positive", "output_preserve", "output_kept",
             "output_sign", "output_choice", "output_merge", "output_split",
             "canonicalize_output", "canonicalize_output_kept", "canonicalize_sign", "trip_f16_flush32",
             "trip_f16_flush", "trip_bf16_flush32", "split_flush32", "dynamic")
    paths = []
    for side in (2, 3):
        path = Path(f"conversion-{side}.mir")
        path.write_text(mode_cases.moded({n: (cases[n][side], cases[n][1]) for n in names}))
        paths.append(path)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                             "--output", "conversion"], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    run, = json.loads(result.stdout)["runs"]
    rows = run["functions"]
    assert rows.keys() == set(names)
    for name, row in rows.items():
        refused = name == "dynamic" or mode_cases.undecided(cases[name][1])
        want = "UNSUPPORTED" if refused else cases[name][4] or "UNKNOWN"
        assert row["status"] == want and row["direction"] == "new_refines_old", (name, row)
        if want in ("PROVED", "REFUTED"):
            assert row["scope"] == "Function" and row["theorem"] == "programVerified"
        else:
            assert row["reason"] == mode_cases.POSITIVE_ZERO if refused else row["reason"], (name, row)
    # The operands are constants. The new side can give only one other value.
    assert [end[2] for end in rows["output_choice"]["witness"][1]] == [[1], [0]]
    for name in ("output_split", "split_flush32"):
        old, new = rows[name]["witness"][1]
        assert len(old[2]) == len(new[2]) == 2
        assert old[2][0] == old[2][1] and new[2][0] != new[2][1]
    # The operand is a constant, and each read has two values. Only their order can change.
    assert sorted(rows["output_split"]["witness"][1][1][2]) == [0, 65536]


if sys.argv[1] == "prove":
    check()
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "conversion"]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"] == json.loads(Path("conversion/report.json").read_bytes())["summary"]
