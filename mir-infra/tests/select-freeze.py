"""Check boolean select folds through freeze and arbitrary extension."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gm = ".lake/build/bin/gmir"
source = (Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen"
          / "AArch64/GlobalISel/combine-select.mir")


def body(name, after):
    one = name.startswith("one_")
    code = ["liveins: $x0, $x1, $x2", "%0:_(i64) = COPY $x0",
            "%1:_(i64) = COPY $x1", "%2:_(i64) = COPY $x2"]
    if after:
        arg = "%1"
        if not name.endswith("unprotected"):
            code.append(f"%3:_(i64) = G_FREEZE {'%2' if name == 'bad_operand' else '%1'}")
            arg = "%3"
        code += [f"%4:_(i64) = {'G_OR' if one else 'G_AND'} %0, {arg}",
                 "%5:_(i1) = G_TRUNC %4"]
    else:
        code += ["%3:_(i1) = G_TRUNC %0", "%4:_(i1) = G_TRUNC %1",
                 f"%5:_(i1) = G_SELECT %3, {'%3, %4' if one else '%4, %3'}"]
    code += ["%6:_(i32) = G_ANYEXT %5", "$w0 = COPY %6", "RET_ReallyLR implicit $w0"]
    return f"---\nname: {name}\nbody: |\n  bb.0:\n    " + "\n    ".join(code) + "\n...\n"


if sys.argv[1] == "prove":
    command = next(s[7:] for s in source.read_text().splitlines() if s.startswith("# RUN: "))
    result = subprocess.run([gm, "pass", source, "--run", command, "--strict-ci", "--no-cache",
                             "--output", "select-folds"], stdout=subprocess.PIPE)
    assert result.returncode == 6, result.stdout
    report = json.loads(result.stdout)
    assert report["counts"] == {"PROVED": 32, "UNSUPPORTED": 1}, report
    run = report["runs"][0]
    assert run["unchangedFunctions"] == [
        "multi_use_select_icmp_sle_t_f_t_f_smin_t_f_failed",
        "dont_combine_pointer_type", "dont_combine_pointer_type_select_of_constant"]
    rows = run["functions"]
    # Both sides have this select. No model reads the flag exact on it, so the new side has no verdict.
    flagged = "select_failed_icmp_ugt_t_f_t_f_umax_t_f"
    row = rows.pop(flagged)
    assert row["status"] == "UNSUPPORTED" and row["reason"].startswith("unsupported flag exact on G_SELECT: "), row
    for row in rows.values():
        assert row["status"] == "PROVED" and row["pairCheck"] == "pass", row
        assert row["scope"] == "Function" and row["theorem"] == "programVerified"
        assert row["direction"] == "new_refines_old"
    for name in ("select_cond_0_64_to_shift", "select_cond_101_minus_1_to_or_sext_not_cond_101"):
        region, = rows[name]["regions"]
        assert region["scope"] == "ValueSlice" and region["status"] == "REGION_PROVED", region
    # Without the flag the function has a model.
    plain = Path("select-plain.mir")
    plain.write_text(source.read_text().replace("= exact G_SELECT", "= G_SELECT"))
    plain = json.loads(subprocess.check_output([gm, "pass", plain, "--run", command, "--diff-only", "--output", "select-plain"]))
    index = plain["runs"][0]["functions"][flagged]["index"]
    binding = json.loads(Path("select-plain", f"binding-{index}.json").read_bytes())
    assert binding["entry"] == [[f"X{i}", i] for i in range(5)]
    for program in binding["effects"]:
        instructions = program["insts"][-7:-2]
        assert [inst[3] for inst in instructions] == [
            "G_ICMP:ugt", "G_ZEXT", "G_CONSTANT", "G_ICMP:ne", "G_SELECT"]
        assert [inst[1] for inst in instructions] == [1, 8, 8, 1, 8]
    index = rows["bool_cond_one_false_vector"]["index"]
    binding = json.loads(Path("select-folds", f"binding-{index}.json").read_bytes())
    assert binding["freezeInputs"] == [[6, 4], [7, 5]]

    names = ("guarded", "unprotected", "one_guarded", "one_unprotected", "bad_operand")
    header = '--- |\n  target triple = "aarch64"\n'
    header += "".join(f"  define void @{name}() {{ ret void }}\n" for name in names) + "...\n"
    paths = Path("select-before.mir"), Path("select-after.mir")
    for after, path in enumerate(paths):
        path.write_text(header + "".join(body(name, after) for name in names))
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                             "--output", "guarded-select"], stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    report = json.loads(result.stdout)
    assert report["counts"] == {"PROVED": 2, "REFUTED": 1, "UNKNOWN": 2}, report
    rows = report["runs"][0]["functions"]
    for name in names:
        assert rows[name]["direction"] == "new_refines_old"
    for name in ("guarded", "one_guarded"):
        assert rows[name]["status"] == "PROVED" and rows[name]["scope"] == "Function"
    # The freeze is necessary only if $x1 is poison, and the entry contract
    # excludes that. The proof of a choice cannot use the contract.
    for name in ("unprotected", "one_unprotected"):
        assert rows[name]["status"] == "UNKNOWN" and "witness" not in rows[name], rows[name]
    row = rows["bad_operand"]
    assert row["scope"] == "Function" and row["entryPolicy"] == "gmir-entry-v2"
    assert row["status"] == "REFUTED" and row["basis"] == "function-refutation"
    # Each live-in has a value.
    counterexample(row, [64] * 3, 1)
    assert [reg[1][0] for reg in row["witness"][0][0]] == [1048576, 1048577, 1048578]
else:
    for evidence in ("select-folds", "guarded-select"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", evidence]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(evidence, "report.json").read_bytes())["summary"]

    # The track must still point at the operand of the actual freeze.
    report = json.loads(Path("guarded-select/report.json").read_bytes())
    index = report["runs"][0]["functions"]["guarded"]["index"]
    path = Path("guarded-select", f"binding-{index}.json")
    original = path.read_bytes()
    binding = json.loads(original)
    binding["freezeInputs"][0][1] = 0
    assert binding != json.loads(original)
    path.write_text(json.dumps(binding))
    bad = subprocess.run([gm, "replay", "--strict", "--evidence", "guarded-select"],
                         capture_output=True)
    path.write_bytes(original)
    assert bad.returncode and b"mismatch" in bad.stderr, bad
