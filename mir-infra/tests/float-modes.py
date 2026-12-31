"""Check denormal environments and reads of implicit definitions."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_minmax_cases as modes

gm = ".lake/build/bin/gmir"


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
        if want == modes.LIMIT:
            # Merging two independent reads can reuse the target choice.
            # Splitting one shared read still needs a universal exclusion proof.
            want = "PROVED" if name == "fmad_lack_fuse" else "UNKNOWN"
        elif want is None:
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
    row = rows["fminnum_mode_sign_wrong"]
    assert row["environment"]["fp32Input"] == "positivezero"
    # The operands are constants and the new side has no choice, so there is only one witness.
    assert [end[2] for end in row["witness"][1]] == [[0x80000001], [0x80000000]]
    for name, counts in (("fmad_lack_split", (1, 2)), ("fmad_lack_fuse", (2, 1))):
        binding = json.loads(Path("modes", f"binding-{rows[name]['index']}.json").read_bytes())
        for program, count in zip(binding["effects"], counts, strict=True):
            picks = [mi[2] for mi in program["insts"] if mi[3] == "G_IMPLICIT_DEF"]
            assert len(set(picks)) == len(picks) == count
            mul, add = [mi for mi in program["insts"] if mi[3] in ("G_FMUL", "G_FADD")]
            assert mul[4][0][2] == picks[0] and add[4][1][2] == picks[-1]
            assert (mul[0] == add[0]) == (count == 1)


if sys.argv[1] == "prove":
    check_modes()
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "modes"]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"] == json.loads(Path("modes/report.json").read_bytes())["summary"]
