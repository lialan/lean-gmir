set -eu
cd "$(dirname "$0")/.."
.build/plugin/bin/llc -verify-machineinstrs -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1100 -run-pass=gisel-synth-corpus tests/mir/choices.mir -gisel-synth-corpus-out="$PWD/.build/choices.jsonl" -o /dev/null
.build/plugin/bin/llc -verify-machineinstrs -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1100 -run-pass=gisel-synth-corpus -gisel-synth-corpus-max-depth=3 tests/mir/choices.mir -gisel-synth-corpus-out="$PWD/.build/choices3.jsonl" -o /dev/null
.build/plugin/bin/llc -verify-machineinstrs -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1100 -run-pass=gisel-synth-corpus -gisel-synth-corpus-max-depth=3 tests/mir/shared.mir -gisel-synth-corpus-out="$PWD/.build/shared3.jsonl" -o /dev/null
