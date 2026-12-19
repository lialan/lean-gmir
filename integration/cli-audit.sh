#!/usr/bin/env bash
# Run the committed CLI without the consumer, site packages, network or user cache.
set -euo pipefail
cd "$(dirname "$0")/.."
audit=$PWD/integration/access.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp"/{home,bin}
ln -s "$(command -v python3)" "$tmp/bin/python3"
tools="$tmp/bin:$(lean --print-prefix)/bin:/usr/bin:/bin"
git clone -q --local --no-hardlinks . "$tmp/src"
cd "$tmp/src"
revision=$(git rev-parse HEAD)
bash integration/cli-package.sh > "$tmp/producer.tar.gz"
env -i HOME="$tmp/home" PATH="$tools" LEAN_NUM_THREADS=2 \
  strace --seccomp-bpf -f -s 1024 -e trace=execve,execveat,open,openat,openat2,connect \
  -e inject=connect:error=ENETUNREACH -o "$tmp/trace" bash -eu <<'RUN'
python3 -S - <<'PY'
import importlib.util
import shutil
if importlib.util.find_spec("z3") or shutil.which("z3"):
    raise SystemExit("Z3 on the CLI path")
PY
lake build
python3 -S -m unittest discover -s tests -p test_cli.py -v
sed 's/8/24/g' examples/xor.mir > examples/xor24.mir
sed 's/i8/<4 x i8>/g' examples/xor.mir > examples/vector-xor.mir
sed 's/3, 0, 5, 3/3, 0, 3, 5/' examples/shuffle.mir > examples/bad-shuffle.mir
sed 's/01??10??/0???10??/' examples/knownbits.mir > examples/weak-knownbits.mir
for name in knownbits weak-knownbits vector-xor bad-shuffle xor weak nan xor24 fold products commute reassociate sign divrem convert amdgcn mulhi vector shuffle ptr scalable; do
  .lake/build/bin/gmir prove "examples/$name.mir" --certificate "../$name.gmir"
done
RUN

# Transfer just the certificates. Remove both the producer and its HOME.
cd - >/dev/null
rm -rf "$tmp/src" "$tmp/home"
mkdir "$tmp/clean"
bash integration/cli-package.sh "$revision" > "$tmp/replay.tar.gz"
cmp "$tmp/producer.tar.gz" "$tmp/replay.tar.gz"
tar -xzf "$tmp/replay.tar.gz" -C "$tmp"
cd "$tmp/lean-gmir"
env -i HOME="$tmp/clean" PATH="$tools" LEAN_NUM_THREADS=2 \
  strace --seccomp-bpf -f -s 1024 -e trace=execve,execveat,open,openat,openat2,connect \
  -e inject=connect:error=ENETUNREACH -o "$tmp/replay.trace" bash -eu <<'RUN'
python3 -S - <<'PY'
import hashlib
import json
from pathlib import Path
import sys
sys.path.insert(0, "integration")
sys.dont_write_bytecode = True
from dependencies import SEARCH, checker_files, digests
files = {str(p): hashlib.sha256(p.read_bytes()).hexdigest()
         for p in Path(".").rglob("*") if p.is_file()}
checker = checker_files()
if files != checker | digests(SEARCH):
    raise SystemExit("package has a file outside the checker and search tables")
for cert in Path("..").glob("*.gmir"):
    if json.loads(cert.read_bytes())["body"]["dependencies"]["files"] != checker:
        raise SystemExit(f"package does not match {cert}")
PY
lake build
cd ..
for cert in *.gmir; do
  lean-gmir/.lake/build/bin/gmir replay "$cert" > "${cert%.gmir}.json"
done
python3 -S - <<'PY'
import json
from pathlib import Path
for name, expected in [("xor","PROVED"), ("weak","REFUTED"), ("nan","REFUTED"),
                       ("xor24","PROVED"),
                       ("fold","PROVED"), ("products","PROVED"), ("commute","PROVED"),
                       ("reassociate","PROVED"), ("amdgcn","PROVED"), ("mulhi","PROVED"),
                       ("knownbits","PROVED"), ("weak-knownbits","REFUTED"),
                       ("vector-xor","PROVED"), ("bad-shuffle","REFUTED"),
                       ("vector","PROVED"), ("shuffle","PROVED"),
                       ("ptr","PROVED"), ("scalable","PROVED"),
                       ("sign","PROVED"), ("divrem","PROVED"), ("convert","PROVED")]:
    result = json.loads(Path(name+".json").read_bytes())
    if result["replay"] != "ACCEPTED" or result["status"] != expected:
        raise SystemExit(result)
PY
RUN

for trace in "$tmp/trace" "$tmp/replay.trace"; do
  python3 -S "$audit" "$trace" gmir leanchecker lean python3
done
echo "Clean proof and counterexample replay passed"
