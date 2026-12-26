# Pre-ISel verification limitations

Stage A freezes inputs and expectations. The first product table, including
the status of earlier proofs and the first semantic blocker for each changed
function, is **CI pending**. Reproduce any row using the [CI recipe](baseline.md)
and its zero-based position in functions.json.xz.

## Capture findings

* RegBankSelect uses the pinned compiler's default mode for each complete
  pass list. The 19 files requesting both `-regbankselect-fast` and
  `-regbankselect-greedy` contribute one comparison per function and pass
  list. The benchmark does not measure both modes separately. For example,
  `regbankselect-implicit-def.mir` has different checks for those modes.
* **Invalid**. The pinned printer emits floating literals the same MIR reader
  rejects with `expected a floating point literal`. The canonicalize case
  `test_splat_SNaN_and_QNaN_padded_with_undef` fails on both sides. The five
  legalize-fpow cases test_fpow_f16, test_fpow_f32, test_fpow_v2f16,
  test_fpow_v2f32 and test_fpow_v3f32 fail on the new side. Preserve all
  seven diagnostics and the original bytes. No replacement constant is used.
* **Noncomparable**. The legalizer or another requested pass left failedISel
  on 57 new sides. In postlegalizer-combiner-unmerge-undef the new body of
  split_unmerge_undef has no instruction, also in history. Six opcode B
  controls deliberately have incompatible machines.
* Two historical capture attempts had no usable pair. The old summary records
  combine-fold-binop-into-select and legalize-trap separately. The pinned
  capture retains their fresh pass boundaries. Prior results never substitute
  for a new run. Recheck combine-shift-imm-chain-shlsat,
  combine-binop-s64-with-s32-mask, postlegalizer-combiner-buildvector-identities,
  postlegalizercombiner-select, combine-shl-from-extend-narrow.prelegal and
  postlegalizer-combiner-trunc-bitcast-buildvector against the baseline.
* D1-fold and D2-fold in the opcode ledger produce UBYTE0 instead of the
  requested byte fold. They remain missed matches. The 21 real P pairs and
  four real companions have separate identities from directed controls.
  Retain original upstream cases even when their intermediate results lack
  observable exits.

## Interpretation

A structurally changed body can be a register renaming or change only dead
code. LLVM acceptance, observable target coverage and formal decision are
separate checks. The index records printed LLTs and physical operands without
inventing types. Unknown effects require refusal. Descriptor-based addressing
needs descriptor layout, bounds and addressing semantics. Approximate math
needs an accuracy contract. Neither gap permits silently dropping an operation.
No search over concrete inputs is used. The named regressions and exact
archive checks replace any sampled comparisons.
