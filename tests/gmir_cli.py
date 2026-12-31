"""Public gmir commands used by the MIR tests."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

import native_report
import region_fixtures as fx


def gmir(*args, **kw):
    return subprocess.run([str(fx.BIN), *map(str, args)], capture_output=True, text=True, **kw)


def environment(extra):
    env = {k: v for k, v in os.environ.items()
           if k not in ("GMIR_CONCLUSION", "GMIR_TRANSPORT", "GMIR_LEAN_SECONDS", "GMIR_CHUNK_CACHE")}
    return {**env, **extra}


def replay(path):
    """Strict replay through the CLI. Return the exit code, the answer and stderr."""
    run = gmir("replay", "--evidence", path, "--strict", env=environment({}))
    return run.returncode, json.loads(run.stdout) if run.returncode == 0 else None, run.stderr


def compared(root, functions, *flags, module=fx.module, **form):
    """`gmir diff --forward` for name -> (old lines, new lines) in a fresh directory below `root`, and strict replay.

    Return the evidence directory, the rows of the report and the manifests of the replay, by name.
    """
    here = Path(tempfile.mkdtemp(dir=root))
    for k, side in enumerate(("before", "after")):
        (here / (side + ".mir")).write_text(module({n: p[k] for n, p in functions.items()}, **form))
    out = here / "out"
    run = gmir("diff", here / "before.mir", here / "after.mir", "--forward", *flags, "--output", out, env=environment({}))
    native_report.completed(run)
    return out, native_report.functions(out), {x["name"]: x for x in native_report.accepted(out, replay(out))}
