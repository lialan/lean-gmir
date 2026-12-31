"""Check instruction-local floating promises and shared signed-zero choices."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
from fastmath_cases import CASES
from float_cases import declared, live
from region_fastmath_cases import PAIRS
from region_fixtures import module

gm = ".lake/build/bin/gmir"
directory = Path("flags")
SIGNS = "nsz_two_uses", "nsz_users_equal", "nsz_users_equal_minus"


def prove():
    cases = {name: (old, new, want) for name, (_, old, new, want) in CASES.items()
             if name.startswith(("nnan_", "ninf_", "nsz_"))}
    assert len(cases) == 49
    # The two outputs need different signs of one zero result with nsz. LLVM can change the sign in one use and keep the other use.
    for name in SIGNS:
        assert cases[name][2] == "REFUTED"
        cases[name] = (*cases[name][:2], "UNKNOWN")
    for name, (old, new, want) in PAIRS.items():
        # The old importer discarded comparisons differing only by inert flags.
        cases[name] = (*live(old, new), "REFUTED" if want is False else "PROVED")
    assert len(cases) == 74
    # Three finite operands overflow in the fused operation. Only the
    # rounded result violates ninf, even with independent zero signs.
    def fused(flags):
        return ["%0:_(f32) = G_FCONSTANT float f0x7f7fffff",
                f"%1:_(f32) = {flags} G_FMA %0, %0, %0", "$vgpr0 = COPY %1(f32)"]

    cases["overflow"] = (fused("nsz"), fused("nnan ninf nsz"), "REFUTED")
    cases["drop"] = (fused("nnan ninf nsz"), fused("nsz"), "PROVED")
    cases["unmodeled"] = (fused("nsz"), fused("nnan nsz nofpexcept"), "UNSUPPORTED")
    paths = [Path("old.mir"), Path("new.mir")]
    for side, path in enumerate(paths):
        path.write_text(declared(module({name: pair[side] for name, pair in cases.items()})))
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                             "--output", directory], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == cases.keys()
    for name, row in rows.items():
        assert row["status"] == cases[name][2], (name, row)
        if name == "unmodeled":
            assert row["reason"] == "unsupported G_FMA: instruction flags"
            continue
        if name in SIGNS:
            assert row["reason"].endswith("a zero result with nsz: G_FADD"), (name, row)
            continue
        assert row["scope"] == "Function" and row["direction"] == "new_refines_old"
        assert row["theorem"] == "programVerified"
    # The operands of the first two are constants. The flag of the third can only add poison.
    assert [end[2] for end in rows["overflow"]["witness"][1]] == [[0x7f800000], [None]]
    assert rows["nnan_sum_add"]["witness"][1][1][2] == [None]


def replay():
    command = [gm, "replay", "--strict", "--evidence", directory]
    result = json.loads(subprocess.check_output(command))
    report = json.loads((directory / "report.json").read_bytes())
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"] == report["summary"]
    index = report["runs"][0]["functions"]["overflow"]["index"]
    path = directory / f"binding-{index}.json"
    original = path.read_bytes()
    assert b"G_FMA!nnan!ninf!nsz" in original
    try:
        path.write_bytes(original.replace(b"!nnan!ninf!nsz", b"!nnan!nsz"))
        bad = subprocess.run(command, capture_output=True)
        assert bad.returncode != 0 and f"mismatched {path.name}".encode() in bad.stderr, bad
    finally:
        path.write_bytes(original)


if sys.argv[1] == "prove":
    prove()
else:
    replay()
