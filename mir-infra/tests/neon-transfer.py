"""Keep AArch64 NEON bank proofs local, including during strict replay."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
examples = root / "examples"
models = Path("neon-models")
cases = {
    "arm64-neon-v8.1a": (54, {"test_vqrdmlahs_s32": 32, "test_vqrdmlshs_s32": 32}),
    "arm64-vcmp": (24, {"facge_s": 32, "facgt_s": 32, "facge_d": 64, "facgt_d": 64}),
}


def run(*args, code=0):
    p = subprocess.run([".lake/build/bin/gmir", *args], capture_output=True, text=True,
                       env={k: v for k, v in os.environ.items() if k != "GMIR_MIR_ENGINE"})
    assert p.returncode == code, (args, p.returncode, p.stderr[-1200:])
    return json.loads(p.stdout) if code != 2 else p.stderr


def check_pass(name):
    source = root / ".build/llvm/src/llvm/test/CodeGen/AArch64" / (name + ".ll")
    command = ("llc < %s -verify-machineinstrs -mtriple=arm64-eabi -mattr=+rdm "
               "-global-isel -global-isel-abort=1")
    report = run("pass", source, "--pass", "instruction-select", "--run", command,
                 "--output", name)
    count, widths = cases[name]
    assert report["counts"] == {"UNSUPPORTED": count}
    rows = report["runs"][0]["functions"]
    assert {k for k, r in rows.items() if "valueSlice" in r} == widths.keys()
    for key, bits in widths.items():
        row = rows[key]
        assert row["status"] == "UNSUPPORTED" and "claim" not in row
        result = row["valueSlice"]
        assert result["scope"] == "ValueSlice" and result["status"] == "PROVED"
        assert result["direction"] == "new_refines_old"
        assert result["returns"] == ["W0" if bits == 32 else "X0"]
        assert result["observations"] == {
            "lowBits": bits, "statusFlags": False, "sharedFPCR": name == "arm64-vcmp"}
        claim = (Path(name) / result["claim"]).read_text()
        assert f"Selection.bankTransfer {bits} {bits}" in claim
        if key.startswith("test_vqrdml"):
            sub = "true" if "mlsh" in key else "false"
            assert f"Selection.mulHigh {sub} true" in claim


def check_models():
    files = [examples / (name + ".mir") for name in
             ("sqadd-mixed", "uqadd-gpr", "neon-rdm", "neon-facge", "sqadd-gpr")]
    for index, old, new in [(2, "%5, %6, %7", "%6, %5, %7"),
                            (2, "SQRDMLAH", "SQRDMLSH"),
                            (2, "COPY %4", "COPY %5"),
                            (3, "nofpexcept ", ""),
                            (4, "fpr64", "gpr64all"),
                            (4, "COPY %y", "COPY %x"),
                            (4, "%a, %b", "%b, %a"),
                            (4, "SQADD", "UQADD"),
                            (4, "gpr64all", "fpr64"),
                            (4, "%x, %y", "%y, %x"),
                            (4, "%r:_(i64)", "pre nonzero(%x)\n%r:_(i64)")]:
        invalid = Path("wrong-transfer.mir")
        text = files[index].read_text()
        assert old in text
        invalid.write_text(text.replace(old, new))
        assert run("check", invalid, code=3)["status"] == "UNSUPPORTED"
    narrow = Path("narrow-neon.mir")
    narrow.write_text(files[4].read_text().replace("i64", "i32").replace("fpr64", "fpr32")
                      .replace("gpr64", "gpr32").replace("%sum", "%narrow"))
    files.append(narrow.resolve())
    report = run("verify", *files, "--equiv", "--strict-ci", "--output", models)
    assert len(report["results"]) == len(files)
    for row, reg in zip(report["results"][-2:], ("X0", "W0"), strict=True):
        side = row["forward"]
        assert side["returns"] == [reg] and side["entry"] == [reg, reg[0] + "1"]
        assert side["observations"]["lowBits"] == (64 if reg == "X0" else 32)
    for row in report["results"]:
        assert row["scope"] == "ValueSlice" and row["status"] == "PROVED"
        for direction in ("forward", "reverse"):
            side = row[direction]
            assert side["scope"] == "ValueSlice" and side["replay"] == "ACCEPTED"
            assert side["observations"]["statusFlags"] is False


def replay(name):
    result = run("replay", "--strict", "--evidence", name)
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1


def replay_models():
    rows = json.loads((models / "report.json").read_bytes())["results"]
    for row in rows:
        cert = models / row["certificate"]
        result = run("replay", "--strict", "--rewrite", row["file"], cert)
        assert result["scope"] == "ValueSlice" and result["replay"] == "ACCEPTED"
    saved = json.loads(cert.read_bytes())
    saved["forward"]["binding"]["dag"]["opcode"] = "FACGT64"
    forged = models / "wrong-opcode.gmir"
    forged.write_text(json.dumps(saved, sort_keys=True, separators=(",", ":"),
                                 ensure_ascii=False) + "\n")
    assert "REPLAY_REJECTED" in run("replay", "--strict", forged, code=2)


with ThreadPoolExecutor(max_workers=3) as pool:
    prove = sys.argv[1] == "prove"
    job = pool.submit(check_models if prove else replay_models)
    list(pool.map(check_pass if prove else replay, cases))
    job.result()
