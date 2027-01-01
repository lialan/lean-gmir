"""Check byte identity, padding and choice sharing across instruction selection."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
source = root / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel/select-unmerge.mir"
models = Path("register-models")
evidence = Path("register-pass")
expected = Path("register-expected")
corrupt = Path("register-corrupt")


def run(*args, code=0):
    p = subprocess.run([".lake/build/bin/gmir", *args], capture_output=True, text=True,
                       env=dict(os.environ, GMIR_MIR_ENGINE="native"))
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    return json.loads(p.stdout) if code != 2 else p.stderr


def check_pass():
    command = ("llc -O0 -mattr=-fullfp16 -mtriple=aarch64-- "
               "-run-pass=instruction-select -global-isel-abort=1 %s -o -")
    report = run("pass", source, "--pass", "instruction-select", "--run", command,
                 "--output", evidence)
    rows = report["runs"][0]["functions"]
    assert len(rows) == 15
    alias = rows["test_v8s8_unmerge"]
    assert alias["returns"] == ["D0"]
    assert alias["observations"]["physicalWrites"] == [f"B{i}" for i in range(8)]
    assert "byteRefinesWithReturn 64" in (evidence / alias["claim"]).read_text()
    for row in rows.values():
        assert row["status"] == "PROVED" and row["scope"] == "Function", row
        assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
        assert row["semanticProfile"] == "gmir-to-machine-v1"
        assert "Selection.byteRefines" in (evidence / row["claim"]).read_text()
    split = rows["test_vecsplit_2v2s32_v4s32"]
    assert split["returns"] == ["D0"]
    assert split["observations"]["physicalWrites"] == ["D0", "D1"]


def check_expectation():
    report = run("verify", "--mir-checks", source, "--output", expected)
    assert report["runs"][0]["fileCheck"] == "passed"
    assert report["counts"] == {"PROVED": 15}
    assert (expected / "input.mir").read_bytes() == source.read_bytes()
    # Exercise both a missing selected property and an explicit false value.
    text = source.read_text()
    first = text.split("\n...", 1)[0] + "\n...\n"
    wide = next(body for body in text.split("\n---\n") if "test_v8s8_unmerge" in body)
    wrong = Path("corrupt-lane.mir")
    wrong.write_text(first.replace("test_v2s64_unmerge", "swapped")
                     .replace("legalized:", "selected: false\nlegalized:")
                     .replace("DUPi64 [[COPY]], 1", "DUPi64 [[COPY]], 0")
                     + "---\n" + wide.replace("test_v8s8_unmerge", "alias")
                     .replace("DUPi8 [[INSERT_SUBREG]], 1", "DUPi8 [[INSERT_SUBREG]], 0"))
    report = run("verify", "--mir-checks", wrong, "--strict-ci", "--output", corrupt, code=4)
    assert report["runs"][0]["fileCheck"] == "passed"
    assert report["counts"] == {"REFUTED": 2}
    alias = report["runs"][0]["functions"]["alias"]
    assert alias["returns"] == ["D0"] and alias["scope"] == "Function"
    assert alias["witness"][1] == {"first": 1, "second": 1, "expected": 0, "actual": 1}
    row = report["runs"][0]["functions"]["swapped"]
    assert row["comparison"] == "expected_mir_refines_input"
    assert row["status"] == "REFUTED" and row["scope"] == "Function"
    assert row["witness"][0]["inputByte"] == 0
    assert row["witness"][1] == {"first": 8, "second": 8, "expected": 0, "actual": 1}


def check_models():
    files = [root / f"examples/{name}.mir" for name in ("bfm", "umov")]
    umov = files[1].read_text()
    wrong = Path("wrong-umov-lane.mir")
    wrong.write_text(umov.replace("UMOVvi8 %13, 1", "UMOVvi8 %13, 2"))
    # Both low bytes match. The old side returns one G_ANYEXT two times, and the high bytes of the new results differ. This is
    # wrong if the G_ANYEXT has one value. In the other LLVM reading each use can have other high bits, so there is no verdict.
    shared = Path("shared-extension.mir")
    shared.write_text(umov.replace("$w1 = COPY %7(i32)", "$w1 = COPY %6(i32)")
                      .replace("$w1 = COPY %7\n", "$w1 = COPY %0\n"))
    vector = Path("lane-extension.mir")
    vector.write_text("""banks aarch64
bb.0:
liveins: $d0
%a:fpr(<4 x i16>) = COPY $d0
%b:fpr(<4 x i8>) = G_TRUNC %a(<4 x i16>)
%c:fpr(<4 x i16>) = G_ANYEXT %b(<4 x i8>)
$d0 = COPY %c
RET_ReallyLR implicit $d0
=>
bb.0:
liveins: $d0
%a:fpr64 = COPY $d0
$d0 = COPY %a
RET_ReallyLR implicit $d0
""")
    fragment = Path("fragment.mir")
    fragment.write_text("""banks aarch64
bb.0:
liveins: $d0
%v:fpr(<8 x i8>) = COPY $d0
%a:fpr(i16), %b:fpr(i16), %c:fpr(i16), %d:fpr(i16) = G_UNMERGE_VALUES %v
=>
bb.0:
liveins: $d0
%v:fpr64 = COPY $d0
%pad:fpr128 = IMPLICIT_DEF
%q:fpr128 = INSERT_SUBREG %pad, %v, %subreg.dsub
%a:fpr16 = COPY %q.hsub
%b:fpr16 = DUPi16 %q, 1
%c:fpr16 = DUPi16 %q, 2
%d:fpr16 = DUPi16 %q, 3
""")
    duplicate = Path("duplicate-lane.mir")
    duplicate.write_text(fragment.read_text().replace("DUPi16 %q, 3", "DUPi16 %q, 2"))
    dag = run("check", vector)["dag"]
    assert dag["source"] == [1, -1, 3, -2, 5, -3, 7, -4]
    report = run("verify", *files, wrong, shared, vector, fragment, duplicate,
                 "--equiv", "--strict-ci",
                 "--output", models, code=4)
    rows = report["results"]
    assert all(r["replay"] == "ACCEPTED" for r in rows)
    assert [r["scope"] for r in rows] == ["Rewrite"] * 5 + ["ValueSlice"] * 2
    for side in ("forward", "reverse"):
        assert rows[0][side]["returns"] == ["W0"]
        assert rows[1][side]["returns"] == ["W0", "W1", "W2", "W3"]
    for row in rows[5:]:
        for key in ("forward", "reverse"):
            assert row[key]["scope"] == "ValueSlice" and not row[key]["returns"]
            assert row[key]["observations"]["terminalFPRBytes"] == [2] * 4
    assert [r["status"] for r in rows[5:]] == ["PROVED", "REFUTED"]
    rows = rows[:5]
    assert [r["forward"]["status"] for r in rows] == [
        "PROVED", "PROVED", "REFUTED", "UNKNOWN", "PROVED"]
    assert [r["reverse"]["status"] for r in rows] == ["PROVED"] + ["REFUTED"] * 4
    assert rows[1]["reverse"]["witness"][0]["targetChoice"] == 1
    assert rows[2]["forward"]["witness"][0]["inputByte"] == 2
    assert rows[3]["forward"]["reason"].endswith("old G_ANYEXT: the result has high bits without a value, and they have more than one use")
    inputs, conflict = rows[3]["reverse"]["witness"]
    assert inputs["targetChoice"] == 1
    assert conflict == {"first": 1, "second": 1, "expected": 0, "actual": 1}


def replay(row):
    cert = models / row["certificate"]
    result = run("replay", "--strict", "--rewrite", row["file"], cert)
    assert result["status"] == row["status"] and result["replay"] == "ACCEPTED"
    if row["file"] == "shared-extension.mir":
        saved = json.loads(cert.read_bytes())
        # Give the two uses of the G_ANYEXT separate high bytes. Only the reverse direction has a claim.
        saved["reverse"]["binding"]["dag"]["target"][5] = -4
        forged = models / "split.gmir"
        forged.write_text(json.dumps(saved, sort_keys=True, separators=(",", ":"),
                                     ensure_ascii=False) + "\n")
        assert "REPLAY_REJECTED" in run("replay", "--strict", forged, code=2)


if sys.argv[1] == "prove":
    with ThreadPoolExecutor(max_workers=3) as pool:
        checks = pool.submit(check_expectation)
        job = pool.submit(check_pass)
        check_models()
        job.result()
        checks.result()
    for index in range(15):
        binding = f"binding-{index}.json"
        assert (expected / binding).read_bytes() == (evidence / binding).read_bytes()
else:
    rows = json.loads((models / "report.json").read_bytes())["results"]
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs = [pool.submit(run, "replay", "--strict", "--evidence", path)
                for path in (evidence, expected, corrupt)]
        list(pool.map(replay, rows))
        for job in jobs:
            result = job.result()
            assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    endpoint = corrupt / "right.mir"
    endpoint.write_text(endpoint.read_text().replace("selected: true", "selected: false"))
    error = run("replay", "--strict", "--evidence", corrupt, code=2)
    assert "FileCheck endpoint replay mismatch" in error, error
