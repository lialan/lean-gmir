#!/usr/bin/env bash
# Package only the standalone checker sources from a committed revision.
set -euo pipefail
cd "$(dirname "$0")/.."
revision=$(git rev-parse --verify "${1:-HEAD}^{commit}")
extra=()
if git cat-file -e "$revision:integration/analysis.py" 2>/dev/null; then
  extra+=(integration/analysis.py integration/opcodes.txt)
fi
if git cat-file -e "$revision:integration/models.py" 2>/dev/null; then
  extra+=(integration/models.py integration/bitwise.py)
fi
if git cat-file -e "$revision:integration/pairs.py" 2>/dev/null; then
  extra+=(integration/{pairs,traps}.py)
fi
if git cat-file -e "$revision:integration/words.py" 2>/dev/null; then
  extra+=(integration/words.py)
fi
if git cat-file -e "$revision:integration/selection.py" 2>/dev/null; then
  extra+=(integration/selection.py integration/policies.py)
fi
if git cat-file -e "$revision:integration/verify.py" 2>/dev/null; then
  extra+=(integration/verify.py)
fi
if git cat-file -e "$revision:integration/live_pr.py" 2>/dev/null; then
  extra+=(integration/live_pr.py)
fi
if git cat-file -e "$revision:integration/live_ir.py" 2>/dev/null; then
  extra+=(integration/{live_ir,live_slices,compilers}.py)
fi
if git cat-file -e "$revision:integration/frozen.py" 2>/dev/null; then
  extra+=(integration/frozen.py)
fi
if git cat-file -e "$revision:integration/library_cache.py" 2>/dev/null; then
  extra+=(integration/library_cache.py)
fi
if git cat-file -e "$revision:integration/dependencies.py" 2>/dev/null; then
  extra+=(integration/{dependencies,offline,region_capture,region_graph,region_replay,region_semantics,regions,target}.py
    integration/region_opcodes.json region-core/{lean,python,schema})
fi
git -c tar.umask=0022 archive --format=tar --prefix=lean-gmir/ "$revision" -- \
  'GMIR/*.lean' GMIR.lean AMDGCN.lean Main.lean lean-toolchain lakefile.toml \
  lake-manifest.json integration/{cli,mir,fixed,proof,worker,gisel,slices,ir,cfg}.py "${extra[@]}" | gzip -n
