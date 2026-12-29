"""Supply working or committed LLVM includes to the native TableGen frontend."""

import io
import json
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile


COMBINE = "llvm/Target/GlobalISel/Combine.td"


def extract(gmir, llvm, selector, revision=None):
    """Use a local working tree or the exact committed include tree for a PR."""
    with tempfile.TemporaryDirectory() as tmp:
        include = llvm.resolve() / "llvm/include"
        if revision:
            if not re.fullmatch("[0-9a-f]{40}", revision):
                raise ValueError("expected a full LLVM commit SHA")
            archive = subprocess.check_output(
                ["git", "-C", llvm, "archive", f"{revision}:llvm/include", "--", "*.td"],
                timeout=180)
            include = Path(tmp)
            with tarfile.open(fileobj=io.BytesIO(archive)) as files:
                if any(not (f.isfile() or f.isdir()) for f in files):
                    raise ValueError("unexpected non-file in LLVM archive")
                files.extractall(include, filter="data")
        return json.loads(subprocess.check_output(
            [gmir, "extract-combine", include, selector], text=True, timeout=180))
