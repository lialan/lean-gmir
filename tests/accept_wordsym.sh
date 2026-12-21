#!/bin/sh
set -eu
unset GMIR_TEST_LIBRARY_CACHE GMIR_TEST_LIBRARY_CACHE_REPLAY
lake build
export PATH="$PWD/.lake/build/bin:$PATH"
lake env leanchecker GMIR
lake env lean tests/Trust.lean
lake env lean tests/WordSym.lean
lake env lean integration/Context.lean
python3 -S -m unittest discover -s tests -p 'test_cli.py'

out=$(mktemp -d)
export WITH_GUARD="${WITH_GUARD:-0}"
python3 -S - "$out" <<'PY'
from pathlib import Path
import json, os, subprocess, sys

root = Path(sys.argv[1])
examples = Path("examples")
cases = {
    "wordsym-pair": ("eq-v1", "check_sound"),
    "wordsym-defined": ("eq-v1", "check_sound"),
    "wordsym-refine": ("refine-v1", "checkRefine_sound"),
}
if os.getenv("WITH_GUARD") == "1":
    cases["wordsym-guard"] = ("guard-v1", "checkGuard_sound")

def run(*args):
    return subprocess.check_output(["gmir", *args], text=True)

def reply(*args):
    return json.loads(run(*args))

def prove(path, status, tag=None):
    cert = root / (path.stem + ".gmir")
    result = reply("prove", path, "--certificate", cert)
    assert result["status"] == status, result
    again = reply("replay", cert, "--rewrite", path)
    assert again["replay"] == "ACCEPTED" and again["status"] == status, again
    body = json.loads(cert.read_bytes())["body"]
    assert body["rewrite"].encode() == path.read_bytes()
    if tag is not None:
        assert body["proof"] == {"wordSym": tag}, body["proof"]
    return body

paths = []
for name, (tag, theorem) in cases.items():
    path = examples / (name + ".mir")
    paths.append(path)
    prove(path, "PROVED", tag)
    src = run("export-lean", path)
    assert "WordSym." + theorem in src, name
    lean = root / (name.replace("-", "_") + ".lean")
    lean.write_text(src + "\n#check verified\n#print axioms verified\n")
    subprocess.run(["lake", "env", "lean", lean], check=True)

text = (examples / "wordsym-refine.mir").read_text()
inputs, rest = text.split("\n", 1)
lhs, rhs = rest.split("=>")
rev = root / "reverse.mir"
rev.write_text(inputs + "\n" + rhs.strip() + "\n=>\n" + lhs.strip() + "\n")
prove(rev, "REFUTED")
bad = root / "wrong-output.mir"
assert "%g:_(i13) = G_SUB %u, %v" in text
bad.write_text(text.replace("%g:_(i13) = G_SUB %u, %v", "%g:_(i13) = G_SUB %v, %u"))
assert prove(bad, "REFUTED")["proof"]["output"] == 1
if "wordsym-guard" in cases:
    g = (examples / "wordsym-guard.mir").read_text()
    missing = root / "missing-guard.mir"
    missing.write_text(g.replace("pre masks(%x, %y, false)\n", ""))
    prove(missing, "REFUTED")

batch = reply("verify", *paths, bad, paths[0], "--output", root / "batch")
rows = batch["results"]
assert [r["status"] for r in rows] == ["PROVED"] * len(paths) + ["REFUTED", "PROVED"]
assert all(r["replay"] == "ACCEPTED" for r in rows)
# The original Boolean request still recognizes unconditional equality only.
sys.path.insert(0, "integration")
from proof import call, read_rewrite

guarded = (examples / "unknown.mir").read_text().replace("\n", "\npre %x defined\n", 1)
dags = [read_rewrite(path.read_text())[1] for path in paths] + [read_rewrite(guarded)[1]]
tags = [tag for tag, _ in cases.values()] + [None]
assert call("wordSymKind", dags) == tags
for result, tag in zip(call("wordSym", dags), tags, strict=True):
    assert result is (tag == "eq-v1")
print("WordSym acceptance passed", root)
PY
