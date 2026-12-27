#!/bin/sh
# Run the migrated original acceptance cases through the public gmir entry.
set -eu
cd "$(dirname "$0")/../../tests"
export LLC="$PWD/../.build/mir/mir-llc"
export GMIR_MIR_ENGINE=native
unset GMIR_TEST_LIBRARY_CACHE GMIR_TEST_LIBRARY_CACHE_REPLAY
test -x "$LLC"
python3 -m unittest -v \
  test_region_alignment.Compiler.test_machine_loops test_region_alignment.Compiler.test_long_inputs \
  test_region_loop_mutants.NativeLoopMutants test_regions.NativeBatch test_memory_kernel.NativeCompute test_native_selected \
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
