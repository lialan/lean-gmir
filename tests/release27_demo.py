"""Submit the captured pairs through another entry point. Read both sets only after strict replay."""
import json
from pathlib import Path
import shutil
import sys

import batch_d
import region_fixtures as fx
from test_entry_parity import FIELDS, FORWARD, claims, statements

mode, root = sys.argv[1], Path(sys.argv[2])
demo = root / "demo"
inputs = demo / "in"
# The first command is already in the corresponding batch.
pairs = {
    "a": ("masked_join", "real", "mutant"),
    "b": ("test_add_s96", "real-carry", "mutant-carry"),
    "c": ("v2s16_same_bitcast_lshr16", "upstream", "mutant-upstream"),
}
jobs = {}
if mode == "prepare":
    inputs.mkdir(parents=True, exist_ok=True)
else:
    assert mode == "compare"
    checked = batch_d.read(inputs, demo / "out", demo / "read")

for package, (function, real, mutant) in pairs.items():
    for job, status in ((real, "PROVED"), (mutant, "REFUTED")):
        primary = root / package / "out" / job / "out"
        name = f"{package}-{job}"
        other = demo / "out" / name / "out"
        if mode == "prepare":
            source = root / package / "in" / job
            if job == mutant and package != "b":
                sides = {s: (source / f"{s}.mir").read_text() for s in ("before", "after")}
                stage = "amdgpu-prelegalizer-combiner" if package == "a" else fx.PASS
                fx.offline(inputs / name, dict(base=sides), name=stage)
                jobs[name] = dict(command=["offline", "{in}/" + name])
            else:
                paths = ([source / f"base.{s}.mir" for s in ("before", "after")] if package == "b"
                         else [primary / f"0-{s}.mir" for s in ("base", "head")])
                files = [f"{name}-{s}.mir" for s in ("before", "after")]
                for path, dest in zip(paths, files, strict=True):
                    shutil.copyfile(path, inputs / dest)
                jobs[name] = dict(command=["diff", *files, "--forward"])
        else:
            assert checked[name]["code"] == 0, name
        if mode == "compare":
            x, y = (claims(p)[function, FORWARD] for p in (primary, other))
            assert x["status"] == status and all(x[k] == y[k] for k in FIELDS), (name, x, y)
            assert statements(primary, x) == statements(other, y), name
            print(name, function, status, x["semanticKey"], x["sha256"], y["sha256"])
if mode == "prepare":
    assert len(jobs) == 6
    (inputs / "jobs.json").write_text(json.dumps(jobs))
else:
    assert len(checked) == 6
