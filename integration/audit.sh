#!/usr/bin/env bash
# Exercise the real research run with file access and process tracing on Linux.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
trace=.build/access.log
rm -f .build/results.json "$trace"
strace --seccomp-bpf -f -s 4096 -e trace=execve,execveat,open,openat,openat2,connect \
  -e inject=connect:error=ENETUNREACH -o "$trace" bash integration/check.sh
python3 -S - "$trace" <<'PY'
from pathlib import Path
import re
import sys

# The solver-free entry check also rejects installed z3 modules and binaries.
solver = re.compile(r'(^|[/"])(lib)?z3([."/\-_]|$)', re.I)
seen = set()
with Path(sys.argv[1]).open(errors="replace") as trace:
    for line in trace:
        if "connect(" in line and "AF_INET" in line:
            raise SystemExit("unexpected network access: " + line)
        if solver.search(line):
            raise SystemExit("unexpected solver access: " + line)
        if "execve(" in line and line.rstrip().endswith("= 0"):
            seen.add(Path(line.split('"')[1]).name)
if not {"gmir","llc","opt","lean","leanchecker"} <= seen:
    raise SystemExit(f"incomplete execution trace: {sorted(seen)}")
print("No Z3 access or Internet connections observed in the traced research run")
PY
