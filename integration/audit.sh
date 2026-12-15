#!/usr/bin/env bash
# Exercise the real research run with file access and process tracing on Linux.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
trace=.build/access.log
rm -f .build/results.json "$trace"
strace --seccomp-bpf -f -s 4096 -e trace=execve,execveat,open,openat,openat2,connect \
  -e inject=connect:error=ENETUNREACH -o "$trace" bash integration/check.sh
python3 -S integration/access.py "$trace" gmir llc opt lean leanchecker
echo "No Z3 access or Internet connections observed in the traced research run"
