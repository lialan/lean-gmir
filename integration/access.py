"""Check the solver and network boundary in strace -f output."""
from pathlib import Path
import re
import sys


def executables(lines):
    solver = re.compile(r'(^|[/"])(lib)?z3([."/\-_]|$)', re.I)
    seen = set()
    pending = {}
    for line in lines:
        if ("connect(" in line and "AF_INET" in line) or ("z3" in line.lower() and solver.search(line)):
            raise ValueError("unexpected dependency: " + line)
        if "execve" not in line:
            continue
        # Interleaved calls can finish on a separate line. An attempted
        # lookup on PATH only counts once that PID successfully returns.
        pid, call = line.split(maxsplit=1)
        if call.startswith('execve("'):
            name = Path(call.split('"')[1]).name
            if call.rstrip().endswith("<unfinished ...>"):
                pending[pid] = name
        elif call.startswith("<... execve resumed>") and pid in pending:
            name = pending.pop(pid)
        else:
            continue
        if call.rstrip().endswith("= 0"):
            seen.add(name)
    return seen


if __name__ == "__main__":
    with open(sys.argv[1], errors="replace") as trace:
        seen = executables(trace)
    if not set(sys.argv[2:]) <= seen:
        raise SystemExit(f"incomplete execution trace: {sorted(seen)}")
    print("Observed executables:", sorted(seen))
