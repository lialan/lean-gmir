"""Exercise the original WordSym inputs with only the Lean bridge installed."""
import json
from pathlib import Path
import runpy
import subprocess
import sys

gmir = Path(".lake/build/bin/gmir").resolve()
batch = Path("word-batch")
fixtures = Path(__file__).resolve().parents[2] / "tests/bench_wordsym.py"
texts = dict(runpy.run_path(str(fixtures))["cases"]())
proofs = {
    "eq-v1": ("wordsym-pair", "wordsym-defined"),
    "refine-v1": ("wordsym-refine", "zero-and-left", "zero-and-right", "zero-mul-left",
                  "zero-mul-right", "triple-32", "triple-64"),
    "guard-v1": ("wordsym-guard", "guard-8", "guard-32", "guard-64", "conjunction",
                 "two-guards", "guard-defined", "guard-known"),
}
tags = {name: tag for tag, names in proofs.items() for name in names}
negative = ("missing", "polarity", "wrong-input", "missing-second", "missing-known",
            "missing-defined", "reverse", "different-poison")
paths = [Path(f"word-{name}.mir") for name in (*tags, *negative)]


def run(*args, code=0):
    p = subprocess.run([gmir, *args], capture_output=True, text=True)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    if code == 2:
        assert "REPLAY_REJECTED" in p.stderr, p.stderr
        return
    return json.loads(p.stdout)


def reject(cert, keys, value):
    evidence = json.loads(cert.read_bytes())
    obj = evidence
    for key in keys[:-1]:
        obj = obj[key]
    assert obj[keys[-1]] != value
    obj[keys[-1]] = value
    bad = Path("word-forged.gmir")
    bad.write_text(json.dumps(evidence, sort_keys=True, separators=(",", ":")) + "\n")
    run("replay", "--strict", bad, code=2)


def hex_value(value):
    return "poison" if value is None else f"{value:04x}"


if sys.argv[1] == "prove":
    for path in paths:
        path.write_text(texts[path.stem.removeprefix("word-")])
    report = run("verify", *paths, "--strict-ci", "--output", batch, code=4)
    assert report["libraryChecks"] == 1
    for path, row in zip(paths, report["results"], strict=True):
        name = path.stem.removeprefix("word-")
        cert = json.loads((batch / row["certificate"]).read_bytes())
        assert row["file"] == str(path) and cert["rewrite"] == texts[name]
        assert row["replay"] == "ACCEPTED" and row["direction"] == "new_refines_old"
        if name in tags:
            assert row["status"] == "PROVED" and cert["binding"]["wordSym"] == tags[name], row
            continue
        assert row["status"] == "REFUTED" and row["output"] == int(name == "missing-second"), row
        assert "samples" not in cert["claim"]
        inputs, outputs = row["witness"]
        # A bare hex input leaves all facts unknown in eval. Match the
        # exact known bits of the concrete guarded assignment in Lean.
        guarded = row["assumptions"]["guard"] != ["true"]
        values = [v if isinstance(v, list) else
                  [hex_value(v), hex_value(v ^ 0x1fff), hex_value(v)] if guarded else
                  hex_value(v) for v in inputs]
        if name == "missing-known":
            assert values[0] == ["poison", "1fff", "0000"]
        counter = row["counterexample"]
        assert counter["output"] == row["output"]
        assert counter["witness"] == dict(zip(row["assumptions"]["inputs"], values, strict=True))
        args = Path("word-inputs.json")
        args.write_text(json.dumps(counter["witness"]))
        result = run("eval", path, "--inputs", args)
        assert result["guard"] and not result["refines"]
        assert counter["observed"] == {k: result[k] for k in ("outputs", "guard", "refines")}
        assert result["outputs"] == [[hex_value(v) for v in pair] for pair in outputs]
else:
    rows = json.loads((batch / "report.json").read_bytes())["results"]
    certs = {Path(row["file"]).stem.removeprefix("word-"): batch / row["certificate"] for row in rows}
    for name in ("wordsym-guard", "missing-known", "missing-second"):
        row = run("replay", "--strict", "--rewrite", f"word-{name}.mir", certs[name])
        assert row["replay"] == "ACCEPTED" and row["status"] == ("PROVED" if name in tags else "REFUTED")
    reject(certs["wordsym-guard"], ["binding", "wordSym"], "eq-v1")
    reject(certs["wordsym-refine"], ["model", "sources", "GMIR/WordSymRefineSound.lean"], "0" * 64)
    reject(certs["missing-second"], ["result", "output"], 0)
    reject(certs["missing-known"], ["result", "witness", 0, 0, 1], "0000")
    reject(certs["missing-known"], ["result", "witness", 0, 0, 2], "0001")
    reject(certs["missing-known"], ["result", "witness", 0, 0, 2], "xyz0")
