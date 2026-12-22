# Real Legalizer capture with a chain of carries

`input.mir` is `llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-add.mir` of the LLVM commit
`dad0d102e174a2df80d81c311c09a45d080bfe66`, without changes. The compiler wrote `before.mir`, `after.mir` and `pass.log`
in one capture on 2026-12-22. Nobody edited the files. `SHA256SUMS` has their digests. [identity.json](identity.json) has
the compiler, the flags and the commands. The compiler is the frozen `llc` of [../identity.json](../identity.json).

The trailing spaces are output of the compiler. Do not remove them. The root `.gitattributes` permits them.

## Results

`RealCarry` in `tests/test_integer_flows.py` runs the capture through `gmir offline` and strict replay.

| Functions | Result |
|---|---|
| `test_add_s96` | PROVED for the complete function. The mutant uses the carry of the low word (`%10`) in the high word, in place of `%12`. It is REFUTED |
| `test_add_s24`, `test_add_s33` | PROVED for the complete function |
| `test_add_s32`, `test_add_s16`, `test_add_v2s16`, `test_add_s64` | The Legalizer does not change them |
| `test_add_s7` | No verdict, `nondeterministic-value`: the free bits of a `G_ANYEXT` after arithmetic |
| `test_add_v2s32`, `test_add_v3s16`, `test_add_v4s16` | No verdict, `unmodeled-type` or `unmodeled-opcode`: vectors |
