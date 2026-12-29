#!/bin/sh
# Pinned LLVM inputs only. No RUN shell evaluation or Python.
set -eu
cd "$(dirname "$0")/.."
bin=$(cd "${MIR_BUILD:-../.build/mir}" && pwd)
pin=37a1706d0eac1774701a0a44d9fb4fa542f56fde
cache=${GMIR_CACHE:-$HOME/.cache/lean-gmir}
repo=${MIR_LLVM_REPO:-$cache/llvm.git}
dir=${1:?new output directory required}
mkdir "$dir"
cp ../tests/gmir/legalize-i8.ll "$dir/"
cd "$dir"
capture(){
  name=$1 path=$2 passes=$3
  shift 3
  input=${path##*/}
  if test "$name" != i8; then
    git --git-dir="$repo" cat-file blob "$pin:llvm/test/CodeGen/$path" > "$input"
  fi
  PATH=/missing "$bin/mir-llc" "$@" "$input" -o - > "$name.off" 2> "$name.off.err"
  PATH=/missing MIR_CAPTURE="$name.run" MIR_PASSES="$passes" "$bin/mir-llc" "$@" "$input" -o - > "$name.on" 2> "$name.on.err"
  cmp "$name.off" "$name.on"
  cmp "$name.off.err" "$name.on.err"
  case "$name" in
    i8|binop|P2143|debug-phi|strip-debug)
      PATH=/missing MIR_CAPTURE="$name.trace" MIR_PASSES=@trace "$bin/mir-llc" "$@" "$input" -o - > "$name.baseline" 2> "$name.baseline.err"
      cmp "$name.off" "$name.baseline"
      cmp "$name.off.err" "$name.baseline.err"
      PATH=/missing "$bin/mir" events "$name.trace" > "$name.timeline"
      PATH=/missing "$bin/mir" events "$name.run" > "$name.full"
      cmp "$name.timeline" "$name.full"
      ;;
  esac
  echo "$name"
}
if [ "${EXTRA_ONLY:-0}" != 1 ]; then
capture i8 legalize-i8.ll legalizer -mtriple=aarch64 -global-isel -global-isel-abort=1
capture binop X86/GlobalISel/binop.ll legalizer -mtriple=x86_64-linux-gnu -enable-new-pm -global-isel -verify-machineinstrs
capture fentry X86/fentry.mir fentry-insert -mtriple=x86_64-- -passes=fentry-insert
capture cc AArch64/ccmp-look-through-copy.mir aarch64-ccmp -mtriple=aarch64 -passes=aarch64-ccmp -aarch64-stress-ccmp
capture m3 AArch64/madd-combine.mir machine-combiner -mtriple=aarch64-apple-macosx -mcpu=apple-m3 -run-pass=machine-combiner
capture slow AArch64/madd-combine.mir machine-combiner -mtriple=aarch64-apple-macosx -mcpu=apple-m3 -mattr=+shift-madd-slow -run-pass=machine-combiner
capture sink AArch64/machine-sink-zr.mir machine-sink -mtriple=aarch64-none-linux-gnu -run-pass=machine-sink
capture fold AArch64/sink-and-fold-fp32.mir machine-sink -mtriple=aarch64 -run-pass=machine-sink -aarch64-enable-sink-fold=true -verify-machineinstrs
capture flags X86/peephole-test-after-add.mir peephole-opt -mtriple=x86_64-unknown-linux-gnu --run-pass=peephole-opt
capture cse X86/cse-two-preds.mir machine-cse -mtriple=x86_64 --run-pass=machine-cse
capture undef X86/machinelicm-lookthru-undef.mir early-machinelicm -mtriple=x86_64-- -run-pass=early-machinelicm -hoist-const-stores
capture exit X86/twoaddr-mul2.mir two-address-instruction -mtriple=x86_64-unknown -mcpu=haswell -run-pass=two-address-instruction
capture exec AMDGPU/machine-sink-lane-mask.mir machine-sink -mtriple=amdgpu10.31-amd-amdhsa -run-pass=machine-sink --sink-insts-to-avoid-spills=1
capture file AArch64/madd-combine.mir @import -mtriple=aarch64-apple-macosx -mcpu=apple-m3 -run-pass=none

fi
capture P2587b X86/isel-traps.ll legalizer -global-isel -global-isel-abort=1 -mtriple=x86_64-linux-gnu
capture P2563a X86/GlobalISel/fp-bitcast.ll legalizer -mtriple=x86_64-unknown-unknown -global-isel
capture P2563b X86/GlobalISel/fp-bitcast.ll legalizer -mtriple=x86_64-unknown-unknown -global-isel -mattr=+avx
capture P2400 AMDGPU/si-lower-control-flow.mir liveintervals,si-lower-control-flow,si-lower-control-flow -mtriple=amdgpu7.00-amd-amdhsa -run-pass=liveintervals,si-lower-control-flow,si-lower-control-flow
capture P2444 AMDGPU/GlobalISel/regbankselect-load.mir amdgpu-reg-bank-select,amdgpu-reg-bank-legalize -amdgpu-global-isel-new-legality -mtriple=amdgpu12.00-amd-amdhsa -run-pass=amdgpu-reg-bank-select,amdgpu-reg-bank-legalize
capture P2491 AMDGPU/GlobalISel/irtranslator-amdgpu_kernel.ll legalizer -global-isel -mtriple=amdgpu8.03-- -amdgpu-ir-lower-kernel-arguments=0 -stop-after=legalizer
capture P2490 X86/GlobalISel/irtranslator-callingconv.ll ir-translator -O0 -mtriple=i386-linux-gnu -mattr=+sse2 -global-isel -stop-after=ir-translator
capture P2143 AArch64/machine-outliner-create-lr-livein.mir machine-outliner -mtriple=aarch64-apple-darwin -run-pass=machine-outliner -verify-machineinstrs
capture P2470 AArch64/GlobalISel/legalize-exceptions.ll legalizer -O0 -mtriple=aarch64-apple-ios -global-isel -stop-after=legalizer
capture P2473 AArch64/GlobalISel/combine-ctls-debug.ll aarch64-prelegalizer-combiner -mtriple=aarch64 -global-isel -stop-after=aarch64-prelegalizer-combiner
capture P2477 AArch64/GlobalISel/irtranslator-stack-protector-trap-unreachable.ll legalizer -mtriple=aarch64 -global-isel -stop-after=legalizer -trap-unreachable=false
capture P2478 AArch64/GlobalISel/invoke-result-phi.ll legalizer -O0 -mtriple=aarch64 -global-isel=1 -global-isel-abort=1 -stop-after=legalizer
capture P2479 AMDGPU/GlobalISel/load-legalize-range-metadata.ll legalizer -global-isel -mtriple=amdgpu7.01-amd-amdhsa -stop-after=legalizer
capture P2483 RISCV/GlobalISel/irtranslator-inline-asm.ll legalizer -mtriple=riscv32 -O0 -global-isel -stop-after=legalizer
capture libcall AArch64/GlobalISel/libcall-disable-tail-calls.ll legalizer -mtriple=aarch64 -global-isel -global-isel-abort=1
capture bundle AMDGPU/finalizebundle.mir finalizebundle-test -mtriple=amdgpu12.00 -passes=finalizebundle-test
capture loads AMDGPU/GlobalISel/legalize-load-constant.mir legalizer -mtriple=amdgpu8.03-mesa-mesa3d -O0 -run-pass=legalizer -global-isel-abort=0
capture overflow AMDGPU/GlobalISel/legalize-uaddo.mir legalizer -mtriple=amdgpu8.03-mesa-mesa3d -run-pass=legalizer
capture mul-overflow AMDGPU/GlobalISel/legalize-umulo.mir legalizer -mtriple=amdgpu8.03-mesa-mesa3d -O0 -run-pass=legalizer
capture shuffle AMDGPU/GlobalISel/legalize-shuffle-vector.mir legalizer -mtriple=amdgpu8.03-mesa-mesa3d -O0 -run-pass=legalizer
capture shifts AMDGPU/GlobalISel/combine-shifts.mir amdgpu-prelegalizer-combiner -mtriple=amdgpu6.00 -run-pass=amdgpu-prelegalizer-combiner
capture shift-chain AMDGPU/GlobalISel/combine-shift-imm-chain-illegal-types.mir amdgpu-prelegalizer-combiner -mtriple=amdgpu6.00 -run-pass=amdgpu-prelegalizer-combiner
capture regbank-and AMDGPU/GlobalISel/regbankcombiner-redundant-and.mir amdgpu-regbank-combiner -mtriple=amdgpu10.10-amd-mesa3d -run-pass=amdgpu-regbank-combiner
capture mask64 AMDGPU/GlobalISel/combine-binop-s64-with-s32-mask.mir amdgpu-prelegalizer-combiner -mtriple=amdgpu6.00 -run-pass=amdgpu-prelegalizer-combiner
capture urem AMDGPU/GlobalISel/combine-urem-pow-2.mir amdgpu-prelegalizer-combiner -mtriple=amdgpu6.00-mesa-mesa3d -run-pass=amdgpu-prelegalizer-combiner
capture known AMDGPU/GlobalISel/known-fpclass-phi.mir legalizer -mtriple=amdgpu9.00-amd-amdhsa -run-pass=legalizer
capture legal-phi AArch64/GlobalISel/legalize-phi.mir legalizer -O0 -mtriple=aarch64-unknown-unknown -global-isel-abort=0 -run-pass=legalizer
capture prop AArch64/GlobalISel/prelegalizercombiner-prop-extends-phi.mir aarch64-prelegalizer-combiner -mtriple aarch64-apple-darwin -debugify-and-strip-all-safe -run-pass=aarch64-prelegalizer-combiner -global-isel -verify-machineinstrs
capture select AArch64/GlobalISel/select-phi.mir instruction-select -mtriple=aarch64-unknown-unknown -run-pass=instruction-select -global-isel-abort=1
capture inst AMDGPU/GlobalISel/inst-select-phi.mir instruction-select -mtriple=amdgpu6.00 -run-pass=instruction-select
capture debug-phi AArch64/GlobalISel/phi-mir-debugify.mir mir-debugify -debugify-and-strip-all-safe=0 -passes=mir-debugify
capture strip-debug Generic/MIRStripDebug/all.mir mir-strip-debug,mir-debugify,mir-strip-debug -passes=mir-strip-debug,mir-debugify,mir-strip-debug
capture copy-off AArch64/GlobalISel/prelegalizercombiner-copy-prop-disabled.mir aarch64-prelegalizer-combiner -run-pass=aarch64-prelegalizer-combiner -global-isel -aarch64prelegalizercombiner-disable-rule=19
capture add-zero AArch64/GlobalISel/prelegalizer-combiner-addo-zero.mir aarch64-prelegalizer-combiner -mtriple=aarch64 -debugify-and-strip-all-safe -run-pass=aarch64-prelegalizer-combiner -aarch64prelegalizercombiner-only-enable-rule=310,311 -global-isel -verify-machineinstrs
capture shuffle-ins AArch64/GlobalISel/postlegalizer-lowering-shuf-to-ins.mir aarch64-postlegalizer-lowering -mtriple=aarch64 -passes=aarch64-postlegalizer-lowering -aarch64postlegalizerlowering-only-enable-rule=7
capture ctlz-off AMDGPU/GlobalISel/combine-ctlz-cttz-zero-poison-disable-rule.ll amdgpu-prelegalizer-combiner -mtriple=amdgpu9.00-amd-amdhsa -global-isel -amdgpuprelegalizercombiner-disable-rule=321,322 -amdgpupostlegalizercombiner-disable-rule=321,322
