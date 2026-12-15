"""Freeze pilot identities, limits and randomized paired solver timings."""
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
TOOL = Path("tools/gisel-rule-synth")
PIN = "a7472983dd51748e8c1a8669f1335991f7c5cd4b"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bench(root):
    sys.path.insert(0, str(root / TOOL))
    from girs import known, smt
    db = json.loads((root / TOOL / "rules.json").read_text())
    db["rules"] = [r for r in db["rules"] if r["id"] == "synth_xor_535a60d9"]
    be = smt.Z3Backend(timeout_ms=10000)
    t = time.monotonic()
    known.refresh(db, be, None)
    if be.calls != 8:
        raise ValueError("missing width")
    print(json.dumps(dict(seconds=time.monotonic() - t, calls=be.calls,
                          rssKiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)))


if __name__ == "__main__":
    if os.environ.get("GIRS_DIFFERENTIAL") != "1":
        sys.exit("legacy solver disabled outside differential tests")
    if len(sys.argv) == 2:
        bench(Path(sys.argv[1]))
        sys.exit()
    import z3
    out = ROOT / ".build"
    patched = ROOT / ".consumer"
    raw = out / "raw"
    if not raw.exists():
        subprocess.run(["git", "clone", "--local", "--no-checkout", patched, raw], check=True)
        subprocess.run(["git", "-C", raw, "checkout", "--detach", PIN], check=True)
    files = [*ROOT.glob("integration/*.patch"), *ROOT.glob("tests/mir/*"),
             patched/TOOL/"rules.json", patched/TOOL/"joint/rules.json",
             out/"plugin/bin/llc", ROOT/"lean-toolchain"]
    cfg = dict(pin=PIN, llvm="37a1706d0eac1774701a0a44d9fb4fa542f56fde", seed=17,
               target="gfx1100", stage="prelegalizer", timeoutMs=10000,
               python=sys.version, z3=z3.get_full_version(), affinity=sorted(os.sched_getaffinity(0)),
               platform=platform.platform(), inputs={str(p.relative_to(ROOT)): digest(p) for p in files},
               clients=[str(p.relative_to(patched)) for p in patched.glob("tools/**/*.py")
                        if "z3" in p.read_text()],
               measurements=[])
    rng = random.Random(cfg["seed"])
    for pair in range(5):
        for tree in rng.sample([patched, raw], 2):
            result = subprocess.check_output([sys.executable, __file__, tree], timeout=90)
            cfg["measurements"].append(dict(pair=pair, tree=tree.name, **json.loads(result)))
    (out/"baseline.json").write_text(json.dumps(cfg, indent=2))
