# Historical load cases

These four files are the captures of the nine historical load cases of Phase 2.8 (28B11 and 28B12), byte for byte. They
come from the local corpus `corpus5`. Do not edit them.

| Directory | LLVM test | Command |
| --- | --- | --- |
| `postlegalizercombiner-and` | `llvm/test/CodeGen/AMDGPU/GlobalISel/postlegalizercombiner-and.mir` | `llc -mtriple=amdgpu9.00-amd-amdhsa -run-pass=amdgpu-postlegalizer-combiner` |
| `combine-sext-inreg` | `llvm/test/CodeGen/AMDGPU/GlobalISel/combine-sext-inreg.mir` | `llc -mtriple=amdgpu6.00-mesa-mesa3d -run-pass=amdgpu-prelegalizer-combiner` |

`before.mir` is the input of the pass, and `after.mir` is its output. The part `memory` of
[coverage.json](../../../../docs/phase26/coverage.json) has the SHA-256 of each file, the identity of the compiler, the
changed functions, the older results and the expected results. `tests/test_memory_registry.py` checks them.
