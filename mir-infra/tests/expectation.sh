#!/bin/sh
# Run in the bridge-only installation. Replay must re-extract the endpoint
# and repeat FileCheck without access to alignment search.
set -eu
gm=.lake/build/bin/gmir
case "$1" in
prove)
  input=$(dirname "$0")/expectation.mir
  sed 's/exchange_inputs/renamed/g; /CHECK-NEXT/s/G_ADD/G_SUB/' "$input" >subtract.mir
  "$gm" verify --mir-checks "$input" --strict-ci --output exchange >exchange.json
  grep -q '"fileCheck":"passed"' exchange.json
  grep -q '"comparison":"expected_mir_refines_input"' exchange.json
  grep -q '"PROVED":1' exchange.json
  grep -q '"scope":"Function"' exchange.json
  rc=0
  "$gm" verify --mir-checks subtract.mir --strict-ci --output subtract >subtract.json || rc=$?
  test "$rc" = 4
  grep -q '"REFUTED":1' subtract.json
  grep -q '"renamed":' subtract.json
  grep -q '"scope":"Function"' subtract.json
  grep -Fq '"witness":[[1,0],[[1,4294967295]]]' subtract.json
  runs=$(dirname "$0")/expectation-runs.mir
  rc=0
  "$gm" verify --mir-checks "$runs" --strict-ci --output both >both.json || rc=$?
  test "$rc" = 4
  grep -q '"PROVED":1' both/run-0/report.json
  grep -q '"REFUTED":1' both/run-1/report.json
  grep -q '"scope":"Function"' both/run-1/report.json
  reject() {
    sed "$1" "$input" >invalid.mir
    if "$gm" verify --mir-checks invalid.mir --diff-only >out 2>err; then exit 1; fi
    grep -q "$2" err
  }
  reject '/CHECK-NEXT: S_ENDPGM/d' 'explicit return'
  reject '/CHECK-NEXT: S_ENDPGM/s/Z/Q/' 'undefined FileCheck register'
  reject '/CHECK-NEXT: S_ENDPGM/s/-NEXT//' 'exact live-in anchor'
  reject 's/| FileCheck %s/| FileCheck %s || false/' 'unsupported FileCheck pipeline'
  reject '/CHECK-NEXT.*G_ADD/s/G_ADD/G_ADD {{.*}}/' 'nonliteral FileCheck'
  reject '/CHECK-NEXT: {{/d' 'FileCheck rejected'
  input=$runs
  reject 's/CHECK,ADD/CHECK,CHECK/' 'duplicate FileCheck prefix'
  reject 's/CHECK,ADD/CHECK,/' 'invalid or duplicate FileCheck prefix'
  reject '2s/llc/not llc/' 'expected llc RUN directives'
  ;;
replay)
  for dir in exchange subtract both; do
    "$gm" replay --strict --evidence "$dir" >accepted
    grep -q '"status":"ACCEPTED"' accepted
    grep -q '"libraryChecks":1' accepted
  done
  # Strict replay must recover all directives in source order.
  if "$gm" replay --strict --evidence both/run-0 >out 2>err; then exit 1; fi
  grep -q 'MIR RUN count mismatch' err
  mv both/run-0 first
  mv both/run-1 both/run-0
  mv first both/run-1
  if "$gm" replay --strict --evidence both >out 2>err; then exit 1; fi
  grep -q 'MIR RUN replay mismatch' err
  sed 's/G_SUB/G_ADD/' subtract/right.mir >forged
  mv forged subtract/right.mir
  if "$gm" replay --strict --evidence subtract >out 2>err; then exit 1; fi
  grep -q 'FileCheck endpoint replay mismatch' err
  ;;
*) exit 2 ;;
esac
