#!/bin/sh
# Pinned LLVM inputs only. No RUN shell evaluation or Python.
set -eu
cd "$(dirname "$0")/.."
bin=`pwd`/../.build/mir
pin=37a1706d0eac1774701a0a44d9fb4fa542f56fde
cache=${GMIR_CACHE:-$HOME/.cache/lean-gmir}
dir=${1:?new output directory required}
mkdir "$dir"
cp ../tests/gmir/legalize-i8.ll "$dir/"
cd "$dir"
sample(){
  name=$1 path=$2 passes=$3
  shift 3
  input=${path##*/}
  if test "$name" != i8; then
    git --git-dir="$cache/llvm.git" cat-file blob "$pin:llvm/test/CodeGen/$path" > "$input"
  fi
  "$bin/mir-llc" "$@" "$input" -o - > "$name.off" 2> "$name.off.err"
  MIR_CAPTURE="$name.run" MIR_PASSES="$passes" "$bin/mir-llc" "$@" "$input" -o - > "$name.on" 2> "$name.on.err"
  cmp "$name.off" "$name.on"
  cmp "$name.off.err" "$name.on.err"
  echo "$name"
}
sample i8 legalize-i8.ll legalizer -mtriple=aarch64 -global-isel -global-isel-abort=1
sample binop X86/GlobalISel/binop.ll legalizer -mtriple=x86_64-linux-gnu -enable-new-pm -global-isel -stop-after=legalizer
sample fentry X86/fentry.mir fentry-insert -mtriple=x86_64-- -passes=fentry-insert
sample cc AArch64/ccmp-look-through-copy.mir aarch64-ccmp -mtriple=aarch64 -passes=aarch64-ccmp -aarch64-stress-ccmp
sample m3 AArch64/madd-combine.mir machine-combiner -mtriple=aarch64-apple-macosx -mcpu=apple-m3 -run-pass=machine-combiner
sample slow AArch64/madd-combine.mir machine-combiner -mtriple=aarch64-apple-macosx -mcpu=apple-m3 -mattr=+shift-madd-slow -run-pass=machine-combiner
sample sink AArch64/machine-sink-zr.mir machine-sink -mtriple=aarch64-none-linux-gnu -run-pass=machine-sink
sample fold AArch64/sink-and-fold-fp32.mir machine-sink -mtriple=aarch64 -run-pass=machine-sink -aarch64-enable-sink-fold=true -verify-machineinstrs
sample flags X86/peephole-test-after-add.mir peephole-opt -mtriple=x86_64-unknown-linux-gnu --run-pass=peephole-opt
sample cse X86/cse-two-preds.mir machine-cse -mtriple=x86_64 --run-pass=machine-cse
sample undef X86/machinelicm-lookthru-undef.mir early-machinelicm -mtriple=x86_64-- -run-pass=early-machinelicm -hoist-const-stores
sample exit X86/twoaddr-mul2.mir two-address-instruction -mtriple=x86_64-unknown -mcpu=haswell -run-pass=two-address-instruction
sample exec AMDGPU/machine-sink-lane-mask.mir machine-sink -mtriple=amdgpu10.31-amd-amdhsa -run-pass=machine-sink --sink-insts-to-avoid-spills=1
sample file AArch64/madd-combine.mir @import -mtriple=aarch64-apple-macosx -mcpu=apple-m3 -run-pass=none

