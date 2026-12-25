"""Build the historical product from the exact trees of the Phase 2.10 comparison."""
import io
import json
from pathlib import Path
import shutil
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / ".build/phase20/baseline"
INDEX = ROOT / "docs/phase210/baseline.json"


def baseline(root, identity=None):
    """The private trunk SHA need not be reachable on main. Its exact product trees are."""
    if identity is None:
        identity = json.loads(INDEX.read_bytes())
    for name, oid in identity["product"].items():
        dest = root / name
        kind = subprocess.check_output(["git", "cat-file", "-t", oid], cwd=ROOT, text=True).strip()
        if kind == "blob":
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(subprocess.check_output(["git", "cat-file", "blob", oid], cwd=ROOT))
        elif kind == "tree":
            archive = subprocess.check_output(["git", "archive", "--format=tar", oid], cwd=ROOT)
            with tarfile.open(fileobj=io.BytesIO(archive)) as files:
                files.extractall(dest, filter="data")
        else:
            raise ValueError(f"{name}: unexpected Git object type {kind} for {oid}")
    subprocess.run(["lake", "build"], cwd=root, check=True)
    shutil.copy2(ROOT / ".github/leanchecker", root / ".lake/build/bin/leanchecker")
    (root / "identity.json").write_text(json.dumps(identity, indent=2) + "\n")


if __name__ == "__main__":
    baseline(BASE)
