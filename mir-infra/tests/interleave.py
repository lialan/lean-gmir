"""Check AArch64 structure stores on real pass endpoints and standalone rewrites."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
source = root / ".build/llvm/src/llvm/test/CodeGen/AArch64/interleaved-accesses.ll"
models = Path("interleave-models")
evidence = Path("interleave-pass")


def run(*args, code=0):
    p = subprocess.run([".lake/build/bin/gmir", *args], capture_output=True, text=True,
                       env=dict(os.environ, GMIR_MIR_ENGINE="native"))
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    return json.loads(p.stdout) if code != 2 else p.stderr


def check_pass():
    stage = "aarch64-prelegalizer-combiner"
    command = ("llc -mtriple=aarch64-linux-gnu -global-isel -global-isel-abort=1 "
               f"--lower-interleaved-accesses=false -stop-after={stage} %s -o -")
    report = run("pass", source, "--pass", stage, "--run", command, "--output", evidence)
    rows = report["runs"][0]["functions"]
    for prefix in ("store_", "store_ptrvec_", "store_undef_mask_"):
        for k in (2, 3, 4):
            row = rows[f"{prefix}factor{k}"]
            assert row["status"] == "PROVED" and row["scope"] == "Function", row
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            assert row["composition"] == "aarch64-neon-interleave"
            assert "AArch64.storeRefines" in (evidence / row["claim"]).read_text()
            dag = json.loads((evidence / f"binding-{row['index']}.json").read_bytes())["dag"]
            assert dag["parts"] == list(range(k))
            assert (None in dag["mask"]) == ("undef" in prefix)
            if "ptrvec" in prefix:
                assert dag["bytes"] == 8 and dag["lanes"] == 2
    # Feed LLVM's actual annotated bodies back through the standalone importer.
    def body(side):
        text = (evidence / f"{side}.mir").read_text().split("name:")[1:]
        function, = (f for f in text if f.split()[0] == "store_factor3")
        return function.split("body:", 1)[1].split("|", 1)[1].split("...", 1)[0]

    dump = Path("interleave-dump.mir")
    text = "interleave aarch64\n" + body("old") + "=>\n" + body("new")
    dump.write_text(text)
    assert run("check", dump)["dag"]["parts"] == [0, 1, 2]
    for old, new in (("0, 4, 8", "0, 4, 12"), ("align 4", "align 1"),
                     ("store (", "volatile store (")):
        assert old in text
        dump.write_text(text.replace(old, new, 1))
        assert run("check", dump, code=3)["status"] == "UNSUPPORTED"


def check_models():
    files = [root / f"examples/st{k}.mir" for k in (2, 3, 4)]
    for mask, name in (("2, 0, 2, 1", "wrong"), ("undef, 0, 3, 1", "choice")):
        path = Path(f"interleave-{name}.mir")
        path.write_text(files[0].read_text().replace("2, 0, 3, 1", mask))
        files.append(path)
    report = run("verify", *files, "--equiv", "--strict-ci", "--output", models, code=4)
    rows = report["results"]
    assert [r["status"] for r in rows] == ["PROVED"] * 3 + ["REFUTED"] * 2
    assert all(r["scope"] == "Rewrite" and r["replay"] == "ACCEPTED" for r in rows)
    wrong, choice = rows[-2:]
    for direction in ("forward", "reverse"):
        assert wrong[direction]["status"] == "REFUTED"
        inputs, byte = wrong[direction]["witness"]
        assert inputs["lanes"] == [0, 0, 1, 0]
        assert byte == {"address": 4104, "shuffle": 1, "intrinsic": 0}
    assert choice["forward"]["status"] == "PROVED"
    assert choice["reverse"]["status"] == "REFUTED"
    assert choice["reverse"]["witness"][0]["shuffleChoice"] == 1


def replay(row):
    cert = models / row["certificate"]
    result = run("replay", "--strict", "--rewrite", row["file"], cert)
    assert result["status"] == row["status"] and result["replay"] == "ACCEPTED"
    if row["file"] == "interleave-wrong.mir":
        saved = json.loads(cert.read_bytes())
        saved["forward"]["binding"]["dag"]["mask"][2] = 3
        forged = models / "forged.gmir"
        forged.write_text(json.dumps(saved, sort_keys=True, separators=(",", ":"),
                                     ensure_ascii=False) + "\n")
        assert "REPLAY_REJECTED" in run("replay", "--strict", forged, code=2)


if sys.argv[1] == "prove":
    with ThreadPoolExecutor(max_workers=2) as pool:
        job = pool.submit(check_pass)
        check_models()
        job.result()
else:
    rows = json.loads((models / "report.json").read_bytes())["results"]
    with ThreadPoolExecutor(max_workers=4) as pool:
        job = pool.submit(run, "replay", "--strict", "--evidence", evidence)
        list(pool.map(replay, rows))
        result = job.result()
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
