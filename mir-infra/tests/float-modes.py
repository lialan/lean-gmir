"""Check denormal environments and reads of implicit definitions."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_minmax_cases as modes
from mode_cases import POSITIVE_ZERO, undecided

gm = ".lake/build/bin/gmir"
# One IMPLICIT_DEF register is in several operands. TargetOpcodes.def: each use "may observe a different value". No model of
# G_FMAD has that.
REFUSED = {"fmad_lack_" + name: register for register, names in (("%0", ("split", "one", "fuse", "same")), ("%1", ("factors", "factors_back")))
           for name in names}


def check_modes():
    cases = modes.build()
    paths = []
    for side, text in enumerate(modes.texts(cases)):
        path = Path(f"mode-{side}.mir")
        path.write_text(text)
        paths.append(path)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                             "--output", "modes"], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    run, = json.loads(result.stdout)["runs"]
    rows = run["functions"]
    assert len(rows) == 178 and rows.keys() == cases.keys()
    for name, row in rows.items():
        want = cases[name][3]
        if name in REFUSED:
            reason = f"IMPLICIT_DEF: {REFUSED[name]} depends on a register without a value, and it has more than one use"
            assert (row["status"], row["reason"]) == ("UNSUPPORTED", reason), (name, row)
            continue
        if undecided(cases[name][4]):
            assert (row["status"], row["reason"]) == ("UNSUPPORTED", POSITIVE_ZERO), (name, row)
            assert "environment" not in row, (name, row)
            continue
        if want is None:
            want = "UNKNOWN"
        elif want not in ("PROVED", "REFUTED"):
            want = "UNSUPPORTED"
        assert row["status"] == want and row["direction"] == "new_refines_old", (name, row)
        if want in ("PROVED", "REFUTED"):
            assert row["scope"] == "Function" and row["theorem"] == "programVerified"
        else:
            assert row["reason"]
    assert rows["fminnum_mode_input_only"]["environment"] == {
        "fp32Input": "preservesign", "fp32Output": "ieee",
        "fp64FP16Input": "preservesign", "fp64FP16Output": "ieee"}
    assert rows["mode_f32_base"]["environment"]["fp32Input"] == "ieee"
    assert rows["mode_f32_single"]["environment"]["fp64FP16Input"] == "ieee"
    row = rows["fminnum_mode_input_wrong"]
    assert row["environment"]["fp32Input"] == "preservesign"
    # The operands are constants, the old side can only give 0 or 1, and the new side has no choice. The witness has the value 1.
    assert [end[2] for end in row["witness"][1]] == [[1], [2]]
    assert sum(undecided(c[4]) for c in cases.values()) == 18


if sys.argv[1] == "prove":
    check_modes()
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "modes"]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"] == json.loads(Path("modes/report.json").read_bytes())["summary"]
