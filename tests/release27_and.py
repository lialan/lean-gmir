"""Compare the upstream combiner request with its contextual proof and one wrong mask."""
import json
from pathlib import Path
import sys

import batch_d
import region_fixtures as fx
from test_entry_parity import FIELDS, FORWARD, claims, statements

mode, root = sys.argv[1], Path(sys.argv[2])
demo = root / "and"
inputs = demo / "in"
if mode == "prepare":
    before, after = [(inputs / f"{s}.mir").read_text() for s in ("before", "after")]
    old = "    %1:_(s32) = G_CONSTANT i32 15"
    start = after.index("name:            test_and_and\n")
    end = after.index("\n...", start)
    assert after[start:end].count(old) == 1
    wrong = after[:start] + after[start:end].replace(old, old.replace("i32 15", "i32 31")) + after[end:]
    (inputs / "wrong.mir").write_text(wrong)
    jobs = {"wrong": dict(command=["diff", "before.mir", "wrong.mir", "--forward"])}
    for name, target in (("original", after), ("mutant", wrong)):
        fx.offline(inputs / name, dict(base=dict(before=before, after=target)), name="amdgpu-prelegalizer-combiner")
        jobs[name] = dict(command=["offline", "{in}/" + name])
    (inputs / "jobs.json").write_text(json.dumps(jobs))
else:
    assert mode == "compare"
    checked = batch_d.read(inputs, demo / "out", demo / "read")
    assert set(checked) == {"original", "mutant", "wrong"} and all(x["code"] == 0 for x in checked.values())
    for name, job, status in (("original", "historical/out/combine-redundant-and", "PROVED"), ("mutant", "and/out/wrong", "REFUTED")):
        primary, other = root / job / "out", demo / "out" / name / "out"
        x, y = (claims(p)["test_and_and", FORWARD] for p in (primary, other))
        assert x["status"] == status and all(x[k] == y[k] for k in FIELDS), (name, x, y)
        assert statements(primary, x) == statements(other, y)
        here = primary / x["path"]
        if name == "original":
            doc = batch_d.load(here / "composition.json")
            region, = batch_d.load(here / "instances.json")["instances"]
            step, = [s for b in doc["blocks"] for s in b["steps"] if "context" in s]
            assert region["status"] == "REFUTED" and step["context"]["defs"]
            assert doc["contexts"][0]["region"] == step["context"]["region"] == region["regionId"]
        else:
            entry = batch_d.load(here / "refutation.json")["inputs"]["$vgpr0"]
            assert entry & 15 != entry & 31
        print(name, "test_and_and", status, x["semanticKey"], x["sha256"], y["sha256"])
