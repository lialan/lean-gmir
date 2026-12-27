"""Reconstruct and build the historical products for the profile comparisons."""
import hashlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / ".build/phase20/baseline"
INDEX = ROOT / "docs/phase210/baseline.json"


def object_id(path):
    """Compute a Git blob or tree ID without writing to the index or object database."""
    if path.is_symlink():
        raise ValueError(f"unexpected link in baseline: {path}")
    if path.is_dir():
        kind = "tree"
        entries = []
        # Git compares directory names with a trailing slash.
        for child in sorted(path.iterdir(), key=lambda p: p.name + ("/" if p.is_dir() else "")):
            mode = "40000" if child.is_dir() else "100755" if child.stat().st_mode & 0o100 else "100644"
            entries.append(f"{mode} {child.name}\0".encode() + bytes.fromhex(object_id(child)))
        data = b"".join(entries)
    else:
        kind, data = "blob", path.read_bytes()
    return hashlib.sha1(f"{kind} {len(data)}\0".encode() + data).hexdigest()


def restore(root, identity):
    """Phase 2.11 has private objects. Use only public history and the recorded source delta."""
    # The historical worker invokes python3 -E, ignoring PYTHONDONTWRITEBYTECODE.
    # Remove its bytecode on a second run, keeping every source and tree check intact.
    for name in ("integration", "region-core"):
        source = root / name
        if source.is_symlink():
            raise ValueError(f"unexpected link in baseline: {source}")
        for cache in source.rglob("__pycache__"):
            if cache.is_symlink() or not cache.is_dir():
                continue
            for file in cache.glob("*.pyc"):
                if file.is_file() and not file.is_symlink():
                    file.unlink()
            if not any(cache.iterdir()):
                cache.rmdir()
    archive = subprocess.check_output(["git", "archive", "--format=tar", identity["public"], "--",
                                       *identity["product"]], cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(archive)) as files:
        files.extractall(root, filter="data")
    subprocess.run(["patch", "--batch", "--forward", "--fuzz=0", "-p1", "-i", ROOT / identity["patch"]],
                   cwd=root, check=True)
    for name, expected in identity["product"].items():
        actual = object_id(root / name)
        if actual != expected:
            raise ValueError(f"{identity['trunk']}:{name} expected {expected}, got {actual}")


def baseline(root):
    """Phase 2.10 has all its product trees on main."""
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
    build(root, identity)


def build(root, identity):
    subprocess.run(["lake", "build"], cwd=root, check=True)
    shutil.copy2(ROOT / ".github/leanchecker", root / ".lake/build/bin/leanchecker")
    (root / "identity.json").write_text(json.dumps(identity, indent=2) + "\n")


if __name__ == "__main__":
    baseline(BASE)
