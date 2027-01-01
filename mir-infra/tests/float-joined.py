"""Check per-instruction reads, per-lane choices, rounding and value flags."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_joined_cases as joined
import float_cases
import mode_cases

gm = ".lake/build/bin/gmir"
# One IMPLICIT_DEF register is in several operands. TargetOpcodes.def: each use "may observe a different value". No model of
# these instructions has that.
REFUSED = {"fmad_same", "fmad_shared_wrong", "lanes_same", "lanes_wrong", "one_read", "one_read_wrong"}


def check():
    cases = {**joined.ARITHMETIC, **joined.SHARED, **joined.EXPANDED, **joined.FLAGS, **joined.INFINITIES,
             "reading": (joined.folded("G_FADD", 1, 1), joined.folded("", 2), None, "ieee|preservesign")}
    paths = []
    for side in (0, 1):
        path = Path(f"joined-{side}.mir")
        path.write_text(mode_cases.moded({
            name: ([*float_cases.live(pair[side])[0], "S_ENDPGM 0, implicit $vgpr0"], pair[3])
            for name, pair in cases.items()}))
        paths.append(path)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                             "--output", "joined"], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    run, = json.loads(result.stdout)["runs"]
    rows = run["functions"]
    assert len(rows) == 27 and rows.keys() == cases.keys()
    for name, row in rows.items():
        assert row["direction"] == "new_refines_old"
        if name == "reading":
            # Flushed inputs give zero. Gradual inputs give two subnormal units.
            assert row["status"] == "UNKNOWN" and row["reason"], row
            continue
        if name in REFUSED:
            assert row["status"] == "UNSUPPORTED", row
            assert row["reason"] == "IMPLICIT_DEF: %0 depends on a register without a value, and it has more than one use", row
            continue
        assert row["status"] == ("PROVED" if cases[name][2] else "REFUTED"), row
        assert row["scope"] == "Function" and row["theorem"] == "programVerified"
    for flag, value in (("nnan", 0x7fc00000), ("ninf", 0x7f800000)):
        old, new = rows["assume_" + flag]["witness"][1]
        assert old[2] == [value] and new[2] == [None]


if sys.argv[1] == "prove":
    check()
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "joined"]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"] == json.loads(Path("joined/report.json").read_bytes())["summary"]
