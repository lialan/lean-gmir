"""The bridge may reuse a header but must run each claim with its original budget."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

imports = b"import GMIR\nimport GMIR.Simulation\n"
claim = imports + b"open GMIR\nexample : True := trivial\n"


def check(name, expected, mode="", code=0, source=claim):
    result = subprocess.run([sys.executable, "-I", "-S", "mir-infra/lean_bridge.py", "kernel", "1",
                             "--header", root / name], input=source, capture_output=True,
                            env=dict(os.environ, PATH=f"{root}/bin:{os.environ['PATH']}", ROOT=str(root), MODE=mode))
    assert (result.returncode, result.stdout, result.stderr) == (code, expected, b""), result


if sys.argv[1:] != ["replay"]:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "bin").mkdir()
        (root / "bin/lean").touch()
        (root / "module").touch()
        lake = root / "bin/lake"
        lake.write_text(r'''#!/bin/sh
case "$3" in
  --print-prefix) echo "$ROOT" ;;
  --incr-header-save=*)
    cat > "$ROOT/saved"
    [ "$MODE" = unsupported ] && exit 1
    snap=${3#*=}
    touch "$snap"
    printf '[{"olean":"%s/module"}]' "$ROOT" > "$snap.deps" ;;
  --incr-load=*)
    case "$MODE" in
      broken) echo 'Claim.lean:1:1: warning: interrupted'; exit 139 ;;
      reject) echo 'Claim.lean:4:1: error: unsolved goals'; exit 1 ;;
      timeout) echo MODEL; sleep 5 ;;
      stale) touch "$ROOT/module"; echo STALE ;;
      stale-timeout) touch "$ROOT/module"; echo MODEL; exit 124 ;;
      *) cat "$4" ;;
    esac ;;
  *) echo PLAIN
     case "$MODE" in
       plain-timeout) sleep 5 ;;
       plain-reject) exit 1 ;;
     esac ;;
esac
''')
        lake.chmod(0o700)

        check("first", claim)
        assert (root / "saved").read_bytes() == imports
        for mode in (b"propose none", b"propose (some 1)", b"record 63 0x2"):
            query = imports + b"run_cmd GMIR.Separate." + mode + b"\n" + claim[len(imports):]
            check("first", query, source=query)
        check("first", b"PLAIN\n", source=imports + b"import Lean\nopen GMIR\n")
        check("first", b"PLAIN\n", source=b"import GMIR\n")
        # A plain claim inherits the output streams, even on rejection or timeout.
        check("first", b"PLAIN\n", "plain-reject", 1, source=b"import GMIR\n")
        check("first", b"PLAIN\n", "plain-timeout", 124, source=b"import GMIR\n")
        check("first", b"Claim.lean:4:1: error: unsolved goals\n", "reject", 1)
        check("first", b"MODEL\n", "timeout", 124)
        (root / "module").write_text("rebuilt")
        check("first", b"PLAIN\n")
        check("second", b"PLAIN\n", "stale")
        check("third", b"PLAIN\n", "broken")
        check("fourth", b"PLAIN\n", "unsupported")
        check("fifth", b"", "stale-timeout", 124)
        (root / "incomplete").mkdir()
        check("incomplete", b"PLAIN\n")
