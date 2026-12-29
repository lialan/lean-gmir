#!/bin/sh
# Run in the bridge-only installation. Replay must re-extract the endpoint
# and repeat FileCheck without access to alignment search.
set -eu
gm=.lake/build/bin/gmir
case "$1" in
prove)
  input=$(dirname "$0")/expectation.mir
  sed 's/exchange_inputs/renamed/g; /CHECK-NEXT/s/G_ADD/G_SUB/;
       s/-run-pass=regbankselect/--amdgpupostlegalizercombiner-only-enable-rule="simplify_demanded_bits" -run-pass=amdgpu-postlegalizer-combiner/' "$input" >subtract.mir
  "$gm" verify --mir-checks "$input" --strict-ci --output exchange >exchange.json
  grep -q '"fileCheck":"passed"' exchange.json
  grep -q '"comparison":"expected_mir_refines_input"' exchange.json
  grep -q '"PROVED":1' exchange.json
  grep -q '"scope":"Function"' exchange.json
  "$gm" verify --mir-checks "$input" --equiv --strict-ci --output equivalent >equivalent.json
  grep -q '"basis":"two-function-theorems"' equivalent.json
  grep -q '"direction":"both"' equivalent.json
  grep -q '"PROVED":1' equivalent.json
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
  # Check both value outputs and the arbitrary return address.
  clamp=$(dirname "$0")/expectation-return.mir
  "$gm" verify --mir-checks "$clamp" --strict-ci --output clamp >clamp.json
  grep -q '"PROVED":1' clamp.json
  grep -q '"scope":"Function"' clamp.json
  grep -Fq '[["in",1,64],["in",1,64]]' clamp/binding-0.json
  sed '/CHECK-NEXT/s/i32 3$/i32 4/' "$clamp" >changed.mir
  rc=0
  "$gm" verify --mir-checks changed.mir --strict-ci --output changed >changed.json || rc=$?
  test "$rc" = 4
  grep -q '"basis":"function-refutation"' changed.json
  grep -Fq '["returns","S_SETPC_B64_return",[0,3,0]],["returns","S_SETPC_B64_return",[0,4,0]]' changed.json

  # Check both directions of unsigned resizing and the second vector lane.
  pointers=$(dirname "$0")/expectation-pointer.mir
  rc=0
  "$gm" verify --mir-checks "$pointers" --strict-ci --output pointers >pointers.json || rc=$?
  test "$rc" = 4
  grep -q '"PROVED":2' pointers.json
  grep -q '"REFUTED":1' pointers.json
  test "$(grep -o '"REGION_PROVED"' pointers.json | wc -l)" -eq 2
  grep -q '"REGION_REFUTED"' pointers.json
  grep -q '"basis":"function-refutation"' pointers.json
  grep -Fq '"witness":[[],[[7,7],[8,9]]]' pointers.json
  grep -Fq '"terminal":"fallthrough"' pointers/binding-0.json
  grep -Fq '"profile":"aarch64-fixed-vector/v1"' pointers/binding-1.json
  grep -Fq '"G_TRUNC"' pointers/binding-2.json

  # A defined register cannot be replaced by a fresh choice.
  sed 's/liveins: $vgpr0$/liveins: $vgpr0, $sgpr30_sgpr31/; s/return undef /return /' "$clamp" >defined.mir
  "$gm" verify --mir-checks defined.mir --diff-only --output defined >defined.json
  grep -q '"reason":"unsupported return address"' defined/binding-0.json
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
  input=subtract.mir
  reject 's/simplify_demanded_bits/unknown_rule/' 'invalid combiner selector'
  reject 's/amdgpu-postlegalizer-combiner/regbankselect/' 'invalid combiner selector'
  reject 's/simplify_demanded_bits/361/' 'invalid combiner selector'
  reject 's/simplify_demanded_bits/$(false)/' 'invalid combiner selector'
  input=$pointers
  reject '/CHECK-NEXT: RET_ReallyLR/d' 'matching explicit returns'
  reject '/CHECK-NEXT: \$x1/s/\$x1/\$x2/' 'matching explicit returns'
  input=$runs
  reject 's/CHECK-NEXT: /CHECK-DAG: /' 'contiguous CHECK-NEXT'
  reject 's/-global-isel-abort=1/-global-isel-abort=3/' 'unsupported MIR expectation option'
  reject 's/CHECK,ADD/CHECK,CHECK/' 'duplicate FileCheck prefix'
  reject 's/CHECK,ADD/CHECK,/' 'invalid or duplicate FileCheck prefix'
  reject '2s/llc/not llc/' 'expected llc RUN directives'
  ;;
replay)
  for dir in exchange equivalent subtract both clamp changed pointers; do
    "$gm" replay --strict --evidence "$dir" >accepted
    grep -q '"status":"ACCEPTED"' accepted
    grep -q '"libraryChecks":1' accepted
  done
  cp equivalent/claim-0.lean equivalent/reverse-0.lean
  if "$gm" replay --strict --evidence equivalent >out 2>err; then exit 1; fi
  grep -q 'claim rejected' err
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
