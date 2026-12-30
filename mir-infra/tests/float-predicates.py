"""Check sign bits, comparison outcomes and IEEE classes against the MIR ledger."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_arith_cases as arithmetic
import float_cases
import region_fixtures

gm = ".lake/build/bin/gmir"


def add_guard_cases(cases):
    ids, old, new, _ = cases["self_guarded"]

    def reverse(body):
        return body.replace("floatpred(ord)", "floatpred(uno)").replace("%bb.2\nG_BR %bb.1", "%bb.1\nG_BR %bb.2")

    def two_inputs(body):
        return body.replace("COPY $vgpr0", "COPY $vgpr0\n%3:_(f32) = COPY $vgpr1").replace(
            "%2(f32), %2", "%2(f32), %3").replace("floatpred(ord)", "floatpred(oeq)").replace(
            "%9:_(i1) = G_FCMP floatpred(oeq)", "%9:_(i1) = G_FCMP floatpred(ord)")

    def join(body):
        # A NaN can now reach the comparison via bb.1.
        return body.replace("bb.1:\nsuccessors: %bb.3", "bb.1:\nsuccessors: %bb.2").replace(
            "G_BR %bb.3\nbb.2:", "G_BR %bb.2\nbb.2:").replace(
            "%10:_(i32) = G_PHI %7(i32), %bb.1, %8(i32), %bb.2\n$vgpr0 = COPY %10", "$vgpr0 = COPY %8")

    for name, transform, want in (("false_edge", reverse, "PROVED"), ("two_inputs", two_inputs, "PROVED"),
                                  ("join", join, "REFUTED")):
        cases[name] = ids, transform(old), transform(new), want


def check(rows, cases):
    assert rows.keys() == cases.keys()
    for name, row in rows.items():
        assert row["status"] == cases[name][3] and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
        if row["status"] == "REFUTED":
            outputs = row["witness"][1]
            if row.get("composition") == "fp-choice":
                old, new = outputs
            else:
                [(old, new)] = outputs
            assert old != new, row
    for name in ("join", "self_wrong_guard"):
        assert rows[name]["witness"] == [
            [[32, [1048576, 0x7f800001]]],
            [["returns", "S_ENDPGM 0", [0]], ["returns", "S_ENDPGM 0", [1]]],
        ]
    for name, bits in {"class_quiet_bf16": [0x7fc0, 0], "class_quiet_f16": [0x7e00, 0],
                       "unordered_bf16": [0, 0x7f81], "integer_test": [0x80000000, 0]}.items():
        assert [x[1][1] for x in rows[name]["witness"][0]] == bits, rows[name]


if sys.argv[1] == "prove":
    cases = {}
    arithmetic.signs(cases)
    arithmetic.relations(cases)
    arithmetic.classes(cases)
    assert len(cases) == 155
    add_guard_cases(cases)
    cases = {name: (ids, *float_cases.live(old, new), want)
             for name, (ids, old, new, want) in cases.items()}
    assert len(cases) == 158
    paths = []
    for side in (1, 2):
        path = Path(f"predicates-{side}.mir")
        bodies = {name: pair[side] for name, pair in cases.items()}
        path.write_text(float_cases.declared(region_fixtures.module(bodies)))
        paths.append(path)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                             "--output", "predicates"], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    check(json.loads(result.stdout)["runs"][0]["functions"], cases)
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "predicates"]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"] == json.loads(Path("predicates/report.json").read_bytes())["summary"]
