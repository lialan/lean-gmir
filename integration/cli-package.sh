#!/usr/bin/env bash
# Package only the standalone checker sources from a committed revision. The tables CHECKER and SEARCH of
# integration/dependencies.py in that revision list the files, so a new dependency needs no change here.
set -euo pipefail
cd "$(dirname "$0")/.."
revision=$(git rev-parse --verify "${1:-HEAD}^{commit}")
if ! git cat-file -e "$revision:integration/dependencies.py" 2>/dev/null; then
  echo "$revision has no integration/dependencies.py. Use the integration/cli-package.sh of that revision." >&2
  exit 1
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/tree"
git archive --format=tar "$revision" | tar -x -C "$work/tree"
# git reads a list with NUL separators. Each name is a literal path.
(cd "$work/tree" && python3 -E -s -S -B - > "$work/files") <<'PY'
import sys
sys.path.insert(0, "integration")
from dependencies import CHECKER, SEARCH, expand, ROOT
sys.stdout.write("".join(f"{p.relative_to(ROOT)}\0" for p in expand((*CHECKER, *SEARCH))))
PY
mapfile -d '' -t files < "$work/files"
test "${#files[@]}" -gt 0
git -c tar.umask=0022 --literal-pathspecs archive --format=tar --prefix=lean-gmir/ "$revision" -- "${files[@]}" | gzip -n
