#!/bin/sh
# Run one shard of the isolated suites. Give each suite its own runtime tree
# and continue after a failure, so that one run names every failed suite.
set -eu
cd "$(dirname "$0")/../.."
if [ "${1:-}" = --suite ]; then
  logs=$2
  name=$3
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  start=$(date +%s)
  if sh mir-infra/tests/isolated.sh "$work/tree" "$name" >"$logs/$name.log" 2>&1; then
    result=passed
  else
    result=failed
  fi
  echo "$name $result $(($(date +%s) - start))s" | tee "$logs/$name.$result"
  exit 0
fi
if [ "$#" -ne 3 ]; then
  echo "usage: $0 INDEX COUNT FRESH_LOG_DIRECTORY" >&2
  exit 2
fi
mkdir "$3"
logs=$(cd "$3" && pwd)
# Neighbors in the list have similar cost. Deal them out in turn.
sh mir-infra/tests/isolated.sh --list |
  awk -v index_="$1" -v count="$2" '(NR - 1) % count == index_' >"$logs/suites"
test -s "$logs/suites"
xargs -n 1 -P "${JOBS:-2}" sh mir-infra/tests/shard.sh --suite "$logs" <"$logs/suites"
bad=0
while read -r name; do
  if [ ! -f "$logs/$name.passed" ]; then
    bad=1
    echo "=== $name failed"
    tail -n 60 "$logs/$name.log"
  fi
done <"$logs/suites"
exit "$bad"
