#!/bin/sh
# Reconstruct every complete Side/v1 of the original eleven configurations.
# Pass only old and the delta to the isolated checker before comparing bytes.
set -eu
cd "$(dirname "$0")/.."
bin=$(cd "${MIR_BUILD:-../.build/mir}" && pwd)
cd "$1"
mkdir full-sides
count=0
for spec in i8:2 m3:9 slow:9 sink:1 cc:1 fold:8 flags:6 cse:1 undef:1 exit:1 exec:1; do
  name=${spec%:*}
  n=${spec#*:}
  i=0
  while [ "$i" -lt "$n" ]; do
    p="full-sides/$name.$i"
    PATH=/missing "$bin/mir" side "$name.run" "$i" old >"$p.old"
    PATH=/missing "$bin/mir" side "$name.run" "$i" new >"$p.new"
    PATH=/missing "$bin/mir" diff "$p.old" "$p.new" >"$p.delta"
    PATH=/missing "$bin/mir-check" apply "$p.old" "$p.delta" >"$p.rebuilt"
    cmp "$p.rebuilt" "$p.new"
    count=$((count+1))
    i=$((i+1))
  done
  if PATH=/missing "$bin/mir" side "$name.run" "$n" old >/dev/null 2>&1; then exit 1; fi
  echo "$name: $n"
done
test "$count" = 40
echo "Reconstructed all $count complete sides"
