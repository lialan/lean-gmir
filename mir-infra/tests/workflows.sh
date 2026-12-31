#!/bin/sh
# Run the migrated original acceptance cases through the public gmir entry.
set -eu
cd "$(dirname "$0")/../../tests"
export LLC="$PWD/../.build/mir/mir-llc"
export GMIR_MIR_ENGINE=native
export GMIR_LLC="$PWD/../.build/llvm/out/bin/llc"
# Some tests start gmir by its name. Use the executable of this checkout.
bin=$(cd ../.lake/build/bin && pwd)
export PATH="$bin:$PATH"
unset GMIR_TEST_LIBRARY_CACHE GMIR_TEST_LIBRARY_CACHE_REPLAY
# Some cases count the library checks of a command.
export GMIR_LIBRARY_STORE=0
test -x "$LLC"
test -x "$bin/gmir"
if [ "$#" -gt 0 ]; then
  exec python3 -m unittest -v "$@"
fi
(cd .. && lake env lean tests/NegateIntegral.lean)
python3 -m unittest -v \
  test_analysis.Analysis.test_access_size_and_alignment \
  test_analysis.Analysis.test_anonymous_pass_reports \
  test_analysis.Analysis.test_canonical_successors \
  test_analysis.Analysis.test_fp_classes \
  test_analysis.Analysis.test_header_layout \
  test_analysis.Analysis.test_llc \
  test_analysis.Analysis.test_local_poison \
  test_analysis.Analysis.test_new_pm_reports \
  test_analysis.Analysis.test_pointer_layout \
  test_analysis.Analysis.test_printer_import \
  test_analysis.Analysis.test_replay \
  test_analysis.Analysis.test_value_facts \
  test_analysis.Analysis.test_vectors \
  test_region_alignment.Compiler.test_machine_loops test_region_alignment.Compiler.test_long_inputs \
  test_cli.Commands.test_maximum_select \
  test_cli.Commands.test_interleave test_cli.Commands.test_legalizer_limits \
  test_cli.Commands.test_rewrite_counterexamples test_cli.Commands.test_wordsym_guard_witnesses \
  test_cli.Commands.test_wordsym_batch test_cli.Commands.test_wordsym_certificate \
  test_cli.Commands.test_wordsym_refine test_cli.Commands.test_wordsym_guard \
  test_cli.Commands.test_freeze_routing test_cli.Commands.test_split_freeze \
  test_control.NativeBranches \
  test_region_loop_mutants.NativeLoopMutants test_regions.NativeBatch test_region_incremental.NativeIncremental test_memory_kernel.NativeCompute test_native_selected \
  test_region_capture.Directory.test_verdict_follows_the_output test_region_capture.Directory.test_offline_strict_pairing \
  test_region_capture.Directory.test_offline_dump_frames test_region_capture.Directory.test_wrong_digest test_region_capture.Compiler \
  test_region_baseline.RealInputs.test_real_changes test_region_baseline.RealInputs.test_second_return_refuted \
  test_region_compose.Composition.test_the_composer_is_not_trusted \
  test_region_compose.Composition.test_a_certificate_of_another_region_is_rejected \
  test_region_compose.Composition.test_past_the_budget_the_kernel_mode_reports_unknown \
  test_region_compose.Composition.test_live_across_diamonds \
  test_region_compose.Composition.test_a_hundred_diamonds_scale_linearly \
  test_region_compose.Composition.test_straight_line_branch_and_loop_are_proved \
  test_region_compose.Composition.test_strict_replay_checks_the_theorem_again
