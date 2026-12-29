#!/bin/sh
# Run after capture.sh. No Python test runner, interpreter or Lean library.
set -eu
cd "$(dirname "$0")/.."
bin=$(cd "${MIR_BUILD:-../.build/mir}" && pwd)
captures=$(cd "$1" && pwd)
cache=${GMIR_CACHE:-$HOME/.cache/lean-gmir}
pin=37a1706d0eac1774701a0a44d9fb4fa542f56fde
fc=${FILECHECK:-$cache/local-tools/$pin/AArch64-AMDGPU-RISCV-X86-ARM-Mips/FileCheck}
if [ -z "${FILECHECK:-}" ] && [ -x ../.build/llvm/out/bin/FileCheck ]; then
  fc=$PWD/../.build/llvm/out/bin/FileCheck
fi
cd "$captures"
mkdir checked
"$fc" madd-combine.mir --check-prefix=APPLE-FAST <m3.on
"$fc" madd-combine.mir --check-prefix=APPLE-SLOW <slow.on
"$fc" machine-sink-zr.mir <sink.on
"$fc" sink-and-fold-fp32.mir <fold.on
"$fc" peephole-test-after-add.mir <flags.on
tool() {
  cmd=$1
  shift
  PATH=/missing "$bin/$cmd" "$@"
}
for f in *.run; do
  case "$f" in
    file.run)
      tool mir info "$f" >checked/import.json
      grep -q '"imports":9' checked/import.json
      ;;
    *)
      tool mir analyze "$f" >"checked/$f.json"
      echo "$f"
      tool mir-check check "$f" "checked/$f.json"
      ;;
  esac
done
"$fc" regbankselect-load.mir -check-prefixes=GCN,GFX12 <P2444.on
"$fc" known-fpclass-phi.mir <known.on
"$fc" select-phi.mir <select.on
"$fc" inst-select-phi.mir -check-prefix=GCN <inst.on
"$fc" prelegalizercombiner-prop-extends-phi.mir <prop.on
"$fc" legalize-phi.mir <legal-phi.on
"$fc" libcall-disable-tail-calls.ll <libcall.on
"$fc" combine-binop-s64-with-s32-mask.mir <mask64.on
"$fc" combine-urem-pow-2.mir --check-prefix=GCN <urem.on
"$fc" combine-shifts.mir <shifts.on
"$fc" combine-shift-imm-chain-illegal-types.mir <shift-chain.on
"$fc" regbankcombiner-redundant-and.mir <regbank-and.on
"$fc" legalize-load-constant.mir --check-prefix=VI <loads.on
"$fc" legalize-uaddo.mir <overflow.on
"$fc" legalize-umulo.mir --check-prefix=GFX8 <mul-overflow.on
"$fc" legalize-shuffle-vector.mir <shuffle.on
"$fc" finalizebundle.mir <bundle.on
"$fc" machine-outliner-create-lr-livein.mir <P2143.on
"$fc" phi-mir-debugify.mir <debug-phi.on
"$fc" all.mir <strip-debug.on
"$fc" prelegalizercombiner-copy-prop-disabled.mir --check-prefix=DISABLED <copy-off.on
"$fc" prelegalizer-combiner-addo-zero.mir <add-zero.on
"$fc" postlegalizer-lowering-shuf-to-ins.mir <shuffle-ins.on
"$fc" combine-ctlz-cttz-zero-poison-disable-rule.ll --check-prefix=GCN-NOCOMBINE <ctlz-off.on
tool mir dump P2143.run new >checked/outlined.mir
cmp checked/outlined.mir P2143.on
tool mir module P2143.run 0 old >checked/before-module.json
tool mir module P2143.run 0 new >checked/after-module.json
tool mir diff checked/before-module.json checked/after-module.json >checked/module-delta.json
tool mir-check apply checked/before-module.json checked/module-delta.json >checked/rebuilt-module.json
cmp checked/rebuilt-module.json checked/after-module.json
tool mir explain P2491.run 48 new 6 >checked/dependency.json
grep -q '"mi":6,"op":"G_BITCAST","relation":"seed"' checked/dependency.json
grep -q '"mi":7,"op":"G_LOAD","relation":"downstream"' checked/dependency.json
grep -q '"mi":8,"op":"G_STORE","relation":"downstream"' checked/dependency.json
grep -q '"mi":3,"op":".*","relation":"prerequisite"' checked/dependency.json
tool mir side i8.run 1 old >checked/old.json
tool mir side i8.run 1 new >checked/new.json
tool mir diff checked/old.json checked/new.json >checked/delta.json
tool mir-check apply checked/old.json checked/delta.json >checked/rebuilt.json
cmp checked/new.json checked/rebuilt.json
# Prove replay is independent of the search library by staging only the
# checker and copying none of the Semantic or Lean modules.
mkdir checked/isolated
cp "$bin/mir-check" checked/isolated/
PATH=/missing checked/isolated/mir-check check i8.run checked/i8.run.json
if PATH=/missing checked/isolated/mir-check analyze i8.run >/dev/null 2>&1; then exit 1; fi
expect_empty(){
  name=$1 file=$2 count=$3
  shift 3
  rc=0
  tool gmir-native pass "$file" --pass legalizer --strict-ci --output "checked/$name" "$@" >"checked/$name.json" || rc=$?
  test "$rc" -eq 7
  grep -q "\"NO_GMIR_CHANGE\":$count}" "checked/$name.json"
  tool gmir-native replay --strict --evidence "checked/$name"
}
expect_empty newpm binop.ll 12 --run 'llc -enable-new-pm -mtriple=x86_64-linux-gnu -global-isel -verify-machineinstrs < %s'
expect_empty fp fp-bitcast.ll 6
tool gmir-native pass legalize-i8.ll --pass legalizer --diff-only --output checked/i8 >checked/i8.json
tool gmir-native replay --strict --evidence checked/i8
echo 'Independent capture, analysis and replay passed'
