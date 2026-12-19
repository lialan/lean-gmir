# Branch snapshots from LLVM 23.1.4

`input.mir` is written by hand. The official `LLVM-23.1.4-Linux-X64` release
wrote the other two files. Its `llc` has the SHA-256
`6b4cfeb36a0f5f444969089a8a469583ddd9b85900a4773c0abf062e1a1c9f3e`.

```
FLAGS="-mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -mattr=+wavefrontsize32 -verify-machineinstrs"
llc $FLAGS -run-pass=none input.mir -o before.mir
llc $FLAGS -run-pass=amdgpu-postlegalizer-combiner input.mir -o after.mir
```
