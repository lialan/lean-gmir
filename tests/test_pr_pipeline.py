"""Local regressions for PR replay, discovery and extraction."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_pr_infra import FILE, MIR, PR, gisel, live_ir, live_pr, test_live_pr
import live_checks
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


class GTests(unittest.TestCase):
    path = "llvm/unittests/CodeGen/GlobalISel/LegalizerTest.cpp"
    basic = "TEST_F(A, B) {\n  EXPECT_EQ(1, 2);\n}\n"
    ok = b"[ RUN      ] A.B\n[       OK ] A.B (0 ms)\n"

    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name)
        self.tool = self.enterContext(patch.object(live_ir, "trusted_tool", return_value={"path": "tool"}))
        self.proc = self.enterContext(patch("live_checks.subprocess.run",
            return_value=subprocess.CompletedProcess([], 0, self.ok, b"")))

    def inspect(self, text, old="", path=None):
        item = dict(test_live_pr.Frontend.change(old, text), filename=path or self.path)
        def apply(report, files, directory):
            report.update(pr=1, patchedTree="rev")
            return files
        with patch.object(gisel, "pr_files", return_value=[item]), \
                patch.object(live_pr, "apply_patch", apply), patch.object(live_pr, "git", return_value=text.encode()):
            return live_pr.inspect("1", self.root, None, "main", tools={})["runs"]

    def passes(self, text, old="", path=None):
        row, = self.inspect(text, old, path)
        self.assertEqual(row["regression"], "PASSED")
        self.assertEqual(row["status"], "SKIPPED")
        self.assertIn("--gtest_filter=A.B", self.proc.call_args.args[0])

    def test_p301_free_test(self):
        self.passes(self.basic.replace("TEST_F", "TEST"))

    def test_p302_call_lowering_unit(self):
        self.passes(self.basic, path=self.path.replace("LegalizerTest", "CallLowering"))

    def test_p303_multiline_argument(self):
        self.passes(self.basic.replace("A, B", "A,\n       B"))

    def test_p304_declaration_trivia(self):
        self.passes(self.basic.replace("TEST_F(A, B)", "  TEST_F ( A /*fixture*/, B )"))

    def test_p305_separate_brace(self):
        self.passes(self.basic.replace(") {", ")\n{"))

    def test_p306_body_only_edit(self):
        self.passes(self.basic, self.basic.replace("1, 2", "1, 1"))

    def test_p307_deleted_assertion(self):
        self.passes(self.basic, self.basic.replace("  EXPECT", "  ASSERT_TRUE(false);\n  EXPECT"))

    def test_p308_raw_string_example(self):
        self.assertFalse(self.inspect('const char *s = R"test(\n' + self.basic + ')test";\n'))

    def test_p309_block_comment_example(self):
        self.assertFalse(self.inspect("/* example\n" + self.basic + "*/\n"))

    def test_p310_nested_body_ownership(self):
        source = self.basic + 'TEST_F(A, C) { }\n'
        source = source.replace("  EXPECT", '  if (f()) { print("}"); }\n  EXPECT')
        self.passes(source, source.replace("1, 2", "1, 0"))

    def test_p311_multiple_hunks_same_case(self):
        text = self.basic.replace("  EXPECT", "  f();\n" + "  g();\n"*12 + "  EXPECT")
        self.passes(text, text.replace("f()", "h()").replace("1, 2", "1, 0"))
        self.proc.assert_called_once()

    def test_p312_amd_fixture_backend(self):
        report = dict(pr=1, patchedTree="a"*40, runs=[])
        item = dict(filename=self.path, patch="+TEST_F(AMDGPUGISelMITest, B) {")
        with patch("compilers.sandbox", return_value=[]), patch("compilers.compiler", return_value=Path(__file__)) as build:
            live_checks.unit_tests(item, report, self.root)
        self.assertEqual(build.call_args.args[1], "AMDGPU")

    def failed(self, stdout):
        self.proc.return_value = subprocess.CompletedProcess([], 0, stdout, b"")
        row, = self.inspect(self.basic)
        self.assertEqual(row["status"], "TOOL_ERROR")
        self.assertNotIn("regression", row)

    def test_p313_unstarted(self):
        self.failed(self.ok.split(b"\n", 1)[1])

    def test_p314_embedded_ok_text(self):
        self.failed(self.ok.replace(b"[       OK", b"diagnostic: [       OK"))

    def test_p315_duplicate_execution(self):
        self.failed(self.ok*2)

    def test_p316_skipped_with_output(self):
        self.failed(self.ok + b"[  SKIPPED ] A.B (0 ms)\n")

    def test_p317_no_timing(self):
        self.proc.return_value = subprocess.CompletedProcess([], 0, self.ok.replace(b" (0 ms)", b""), b"")
        self.passes(self.basic)

    def test_p318_unexpected_case(self):
        self.failed(self.ok + self.ok.replace(b"A.B", b"A.C"))

    def test_p319_inverted_transcript(self):
        self.failed(b"\n".join(reversed(self.ok.splitlines())))

    def test_p320_duplicate_case_log(self):
        a, = self.inspect(self.basic)
        b, = self.inspect(self.basic, path=self.path.replace("Legalizer", "MachineIRBuilder"))
        self.assertNotEqual(a["log"], b["log"])


class MirControl(unittest.TestCase):
    """Reduced from llvm/test/CodeGen at 37a1706d. Only parse expectations."""
    def expect(self, triple, stage, flag):
        target = "-mtriple=" + triple if triple else ""
        def command(opt, passes=stage):
            return f"llc {target} -run-pass={passes} {opt} %s -o - | FileCheck %s"

        run = command(flag)
        self.assertEqual(live_pr.pipeline(run), live_pr.pipeline(command("")))
        self.assertEqual(live_pr.pipeline(run.replace("-run-pass=", "-passes=")), live_pr.pipeline(run))
        self.assertIn("-" + flag.lstrip("-"), gisel.options(run, mir=True, expectation=True))
        for bad in (command(flag + " " + flag), command(flag.partition("=")[0] + "=unexpected"),
                    command(flag, "instruction-select")):
            with self.assertRaises(ValueError):
                gisel.options(bad, mir=True, expectation=True)
        with self.assertRaises(ValueError):
            gisel.options(run, mir=True)
        with self.assertRaises(ValueError):
            gisel.options(f"llc -global-isel {flag} %s")
        if flag.lstrip("-").startswith(("amdgpu-", "aarch64-", "x86-", "riscv-")):
            with self.assertRaises(ValueError):
                live_pr.pipeline(run.replace(target, "-mtriple=mips"))

    def test_p321_aarch64_enable_ptrue_coalescing(self):
        self.expect("aarch64", "aarch64-ptrue-coalesce",
                    "-aarch64-enable-ptrue-coalescing")

    def test_p322_aarch64_enable_subreg_liveness_tracking(self):
        self.expect("aarch64--", "init-undef",
                    "-aarch64-enable-subreg-liveness-tracking=true")

    def test_p323_aarch64_load_store_renaming(self):
        self.expect("arm64-apple-iphoneos", "aarch64-ldst-opt",
                    "-aarch64-load-store-renaming=true")

    def test_p324_aarch64_search_limit(self):
        self.expect("aarch64-none-linux-gnu", "machine-combiner",
                    "-aarch64-search-limit=2")

    def test_p325_aarch64_split_sve_objects(self):
        self.expect("aarch64-none-linux-gnu", "prolog-epilog",
                    "-aarch64-split-sve-objects")

    def test_p326_aarch64_stack_hazard_in_non_streaming(self):
        self.expect("aarch64-none-linux-gnu", "prolog-epilog",
                    "-aarch64-stack-hazard-in-non-streaming")

    def test_p327_aarch64_stack_hazard_size(self):
        self.expect("aarch64-linux-gnu", "greedy",
                    "-aarch64-stack-hazard-size=0")

    def test_p328_aarch64_streaming_hazard_size(self):
        self.expect("aarch64-none-linux-gnu", "prolog-epilog",
                    "-aarch64-streaming-hazard-size=1024")

    def test_p329_aarch64_sve_vector_bits_max(self):
        self.expect("aarch64-unknown-linux", "aarch64-ldst-opt",
                    "-aarch64-sve-vector-bits-max=128")

    def test_p330_aarch64_sve_vector_bits_min(self):
        self.expect("aarch64-unknown-linux", "aarch64-ldst-opt",
                    "-aarch64-sve-vector-bits-min=128")

    def test_p331_acc_max_width(self):
        self.expect("arm64-unknown-unknown", "machine-combiner",
                    "-acc-max-width=2")

    def test_p332_acc_min_depth(self):
        self.expect("arm64-unknown-unknown", "machine-combiner",
                    "-acc-min-depth=100")

    def test_p333_amdgpu_anti_hints(self):
        self.expect("amdgpu9.42-amd-amdhsa", "amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter",
                    "-amdgpu-anti-hints=false")

    def test_p334_amdgpu_anti_hints_for_addr(self):
        self.expect("amdgpu12.50-amd-amdhsa", "amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter,post-RA-hazard-rec,si-insert-waitcnts",
                    "-amdgpu-anti-hints-for-addr=true")

    def test_p335_amdgpu_anti_hints_for_va_vdst(self):
        self.expect("amdgpu12.50-amd-amdhsa", "amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter,post-RA-hazard-rec,si-insert-waitcnts",
                    "-amdgpu-anti-hints-for-va-vdst=true")

    def test_p336_amdgpu_anti_hints_rules(self):
        self.expect("amdgpu9.0a-amd-amdhsa", "amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter,post-RA-hazard-rec",
                    "-amdgpu-anti-hints-rules=mfma-war")

    def test_p337_amdgpu_barrier_signal_wait_latency(self):
        self.expect("amdgpu12.50", "machine-scheduler",
                    "--amdgpu-barrier-signal-wait-latency=0")

    def test_p338_amdgpu_block_carried_latency(self):
        self.expect("amdgpu12.50", "machine-scheduler",
                    "-amdgpu-block-carried-latency=fence")

    def test_p339_amdgpu_disable_unclustered_high_rp_reschedule(self):
        self.expect("amdgpu9.08", "machine-scheduler",
                    "-amdgpu-disable-unclustered-high-rp-reschedule")

    def test_p340_amdgpu_expert_scheduling_mode(self):
        self.expect("amdgpu12.50", "si-insert-waitcnts",
                    "-amdgpu-expert-scheduling-mode")

    def test_p341_amdgpu_igrouplp_exact_solver(self):
        self.expect("amdgpu9.08", "machine-scheduler",
                    "-amdgpu-igrouplp-exact-solver")

    def test_p342_amdgpu_prealloc_sgpr_spill_vgprs(self):
        self.expect("amdgpu9.0a", "si-pre-allocate-wwm-regs",
                    "-amdgpu-prealloc-sgpr-spill-vgprs")

    def test_p343_amdgpu_remove_redundant_endcf(self):
        self.expect("amdgpu6.00", "si-lower-control-flow",
                    "-amdgpu-remove-redundant-endcf")

    def test_p344_amdgpu_rewrite_mfma_form_sched_stage(self):
        self.expect("amdgpu9.50-amd-amdhsa", "machine-scheduler",
                    "-amdgpu-rewrite-mfma-form-sched-stage=true")

    def test_p345_amdgpu_s_branch_bits(self):
        self.expect("amdgpu9.0a-amd-amdhsa", "branch-relaxation",
                    "--amdgpu-s-branch-bits=5")

    def test_p346_amdgpu_sched_strategy(self):
        self.expect("amdgpu12.50", "machine-scheduler",
                    "-amdgpu-sched-strategy=coexec")

    def test_p347_amdgpu_spill_sgpr_to_vgpr(self):
        self.expect("amdgpu9.08-amd-amdhsa", "si-lower-sgpr-spills",
                    "-amdgpu-spill-sgpr-to-vgpr=true")

    def test_p348_amdgpu_spill_vgpr_to_agpr(self):
        self.expect("amdgpu9.50-amd-amdhsa", "prolog-epilog",
                    "-amdgpu-spill-vgpr-to-agpr=0")

    def test_p349_amdgpu_stress_agpr(self):
        self.expect("amdgpu9.50-amd-amdhsa", "machine-scheduler",
                    "-amdgpu-stress-agpr=8")

    def test_p350_amdgpu_stress_vgpr(self):
        self.expect("amdgpu12.00", "machine-scheduler",
                    "-amdgpu-stress-vgpr=18")

    def test_p351_amdgpu_use_amdgpu_trackers(self):
        self.expect("amdgpu9.08", "machine-scheduler",
                    "-amdgpu-use-amdgpu-trackers")

    def test_p352_debug_entry_values(self):
        self.expect("", "none",
                    "-debug-entry-values")

    def test_p353_early_ifcvt_max_region_instrs(self):
        self.expect("aarch64", "early-ifcvt",
                    "-early-ifcvt-max-region-instrs=3")

    def test_p354_emit_call_site_info(self):
        self.expect("x86_64", "none",
                    "-emit-call-site-info")

    def test_p355_enable_early_ifcvt_data_dependent(self):
        self.expect("aarch64", "early-ifcvt",
                    "-enable-early-ifcvt-data-dependent")

    def test_p356_enable_spill_copy_elim(self):
        self.expect("aarch64", "machine-cp",
                    "-enable-spill-copy-elim")

    def test_p357_enable_subreg_liveness(self):
        self.expect("riscv64", "init-undef",
                    "-enable-subreg-liveness")

    def test_p358_enable_tail_merge(self):
        self.expect("x86_64-unknown-linux-gnu", "branch-folder",
                    "-enable-tail-merge")

    def test_p359_fixup_allow_gcptr_in_csr(self):
        self.expect("", "fixup-statepoint-caller-saved",
                    "-fixup-allow-gcptr-in-csr=false")

    def test_p360_force_loop_cold_block(self):
        self.expect("thumbv7em-none-eabi", "block-placement",
                    "-force-loop-cold-block")

    def test_p361_force_streaming(self):
        self.expect("aarch64-linux-gnu", "aarch64-post-coalescer",
                    "-force-streaming")

    def test_p362_hoist_const_stores(self):
        self.expect("x86_64--", "early-machinelicm",
                    "-hoist-const-stores")

    def test_p363_lsr_preferred_addressing_mode(self):
        self.expect("aarch64", "aarch64-ldst-opt",
                    "-lsr-preferred-addressing-mode=preindexed")

    def test_p364_machine_combiner_verify_pattern_order(self):
        self.expect("aarch64-unknown-linux", "machine-combiner",
                    "-machine-combiner-verify-pattern-order=true")

    def test_p365_machine_outliner_reruns(self):
        self.expect("aarch64", "machine-outliner",
                    "-machine-outliner-reruns=0")

    def test_p366_machine_sink_load_instrs_threshold(self):
        self.expect("x86_64", "machine-sink",
                    "-machine-sink-load-instrs-threshold=2")

    def test_p367_mcp_use_is_copy_instr(self):
        self.expect("riscv64", "machine-cp",
                    "-mcp-use-is-copy-instr")

    def test_p368_mir_strip_debugify_only(self):
        self.expect("", "mir-strip-debug",
                    "-mir-strip-debugify-only=0")

    def test_p369_misched(self):
        self.expect("", "machine-scheduler",
                    "-misched=shuffle")

    def test_p370_misched_postra_direction(self):
        self.expect("amdgpu11.00", "postmisched",
                    "-misched-postra-direction=bottomup")

    def test_p371_misched_prera_direction(self):
        self.expect("amdgpu9.42-amd-amdhsa", "machine-scheduler",
                    "--misched-prera-direction=topdown")

    def test_p372_no_phi_elim_live_out_early_exit(self):
        self.expect("amdgpu9.00-amd-amdhsa", "machine-loops,liveintervals,phi-node-elimination",
                    "-no-phi-elim-live-out-early-exit")

    def test_p373_no_stack_coloring(self):
        self.expect("", "stack-coloring",
                    "-no-stack-coloring=false")

    def test_p374_no_stack_slot_sharing(self):
        self.expect("amdgpu7.00-amd-amdhsa", "greedy,virt-reg-rewriter,stack-slot-coloring",
                    "-no-stack-slot-sharing")

    def test_p375_outliner_benefit_threshold(self):
        self.expect("aarch64---", "machine-outliner",
                    "-outliner-benefit-threshold=10")

    def test_p376_outliner_leaf_descendants(self):
        self.expect("aarch64-apple-unknown", "machine-outliner",
                    "-outliner-leaf-descendants=false")

    def test_p377_partial_reg_update_clearance(self):
        self.expect("x86_64-unknown", "break-false-deps",
                    "-partial-reg-update-clearance=1")

    def test_p378_pipeliner_force_ii(self):
        self.expect("amdgpu9.50-amd-amdhsa", "pipeliner",
                    "-pipeliner-force-ii=8")

    def test_p379_pipeliner_force_issue_width(self):
        self.expect("thumbv7m-none-eabi", "pipeliner",
                    "--pipeliner-force-issue-width=10")

    def test_p380_pipeliner_mve_cg(self):
        self.expect("", "pipeliner",
                    "-pipeliner-mve-cg")

    def test_p381_profile_likely_prob(self):
        self.expect("x86_64-unknown-linux-gnu", "block-placement",
                    "-profile-likely-prob=80")

    def test_p382_regalloc_csr_cost_scale(self):
        self.expect("i386", "greedy,virt-reg-rewriter",
                    "-regalloc-csr-cost-scale=100")

    def test_p383_regalloc_fast_tied(self):
        self.expect("aarch64", "regallocfast",
                    "-regalloc-fast-tied")

    def test_p384_riscv_v_vector_bits_min(self):
        self.expect("riscv64", "finalize-isel",
                    "-riscv-v-vector-bits-min=128")

    def test_p385_schedmodel(self):
        self.expect("amdgpu9.42-amd-amdhsa", "machine-scheduler",
                    "--schedmodel=1")

    def test_p386_sink_insts_to_avoid_spills(self):
        self.expect("amdgpu9.08", "machine-sink",
                    "--sink-insts-to-avoid-spills=1")

    def test_p387_stress_early_ifcvt(self):
        self.expect("aarch64", "early-ifcvt",
                    "-stress-early-ifcvt")

    def test_p388_tail_dup_placement_threshold(self):
        self.expect("amdgpu6.00", "block-placement",
                    "-tail-dup-placement-threshold=2")

    def test_p389_tail_dup_pred_size(self):
        self.expect("x86_64-unknown-linux-gnu", "tailduplication",
                    "-tail-dup-pred-size=1")

    def test_p390_tail_dup_size(self):
        self.expect("", "tailduplication",
                    "-tail-dup-size=4")

    def test_p391_tail_dup_succ_size(self):
        self.expect("x86_64-unknown-linux-gnu", "tailduplication",
                    "-tail-dup-succ-size=1")

    def test_p392_tail_predication(self):
        self.expect("thumbv8.1m.main", "arm-low-overhead-loops",
                    "-tail-predication=enabled")

    def test_p393_terminal_rule(self):
        self.expect("aarch64", "register-coalescer",
                    "-terminal-rule=1")

    def test_p394_verify_coalescing(self):
        self.expect("mips64", "register-coalescer",
                    "-verify-coalescing")

    def test_p395_verify_machine_dom_info(self):
        self.expect("thumbv6m-apple-ios", "arm-cp-islands",
                    "--verify-machine-dom-info")

    def test_p396_verify_misched(self):
        self.expect("amdgpu9.08", "machine-scheduler",
                    "-verify-misched")

    def test_p397_verify_regalloc(self):
        self.expect("amdgpu6.00", "greedy",
                    "-verify-regalloc")

    def test_p398_x86_enable_apx_for_relocation(self):
        self.expect("x86_64", "x86-flags-copy-lowering",
                    "-x86-enable-apx-for-relocation=true")

    def test_p399_x86_fixup_leas_search_distance_threshold(self):
        self.expect("x86_64-unknown-linux-gnu", "x86-fixup-leas",
                    "-x86-fixup-leas-search-distance-threshold=5")


class Metadata(unittest.TestCase):
    def fetch(self, entries=None, final=None, **extra):
        entries = [FILE] if entries is None else entries
        header = dict(PR, **extra)
        report = {}
        with patch.object(gisel, "github", side_effect=[header, entries, final or header]):
            gisel.pr_files("7", report)
        return report

    def test_p400_integer_merged(self):
        for value in (1, 0, "false"):
            with self.assertRaises(ValueError):
                self.fetch(merged=value)

    def test_p401_final_boolean_drift(self):
        with self.assertRaises(ValueError):
            self.fetch(merged=False, final=dict(PR, merged=0))

    def test_p402_wrong_number(self):
        with self.assertRaises(ValueError):
            self.fetch(number=9)
        with self.assertRaises(ValueError):
            self.fetch(number=7, final=dict(PR, number=8))

    def test_p403_branch_shape(self):
        for ref in ([], {}, 1, "", "main\n"):
            with self.assertRaises(ValueError):
                self.fetch(base=dict(PR["base"], ref=ref))

    def test_p404_body_shape(self):
        with self.assertRaises(ValueError):
            self.fetch(body=["depends on #3"])
        self.assertNotIn("declaredDependencies", self.fetch(body=None))

    def test_p405_dependency_drift(self):
        with self.assertRaises(ValueError):
            self.fetch(body="depends on #3", final=dict(PR, body="depends on #4"))
        self.fetch(body="old", final=dict(PR, body="new"))

    def test_p406_multiple_dependencies(self):
        data = self.fetch(body="Depends on #2, #3 and #4.\r\nDepends on #3")
        self.assertEqual(data["declaredDependencies"], [2, 3, 4])

    def test_p407_linked_dependency(self):
        data = self.fetch(body="Depends on https://github.com/llvm/llvm-project/pull/43")
        self.assertEqual(data["declaredDependencies"], [43])
        self.assertNotIn("declaredDependencies", self.fetch(body="Depends on other/repo#2"))

    def test_p408_markdown_list(self):
        data = self.fetch(body=" - Depends on: #3\n* DEPENDS ON #9")
        self.assertEqual(data["declaredDependencies"], [3, 9])

    def test_p409_fenced_example(self):
        for fence in ("~~~", chr(96)*3):
            data = self.fetch(body=f"{fence}text\ndepends on #4\n{fence}\ndepends on #5")
            self.assertEqual(data["declaredDependencies"], [5])

    def test_p410_self_reference(self):
        self.assertNotIn("declaredDependencies", self.fetch(body="depends on #7\ndepends on #0"))

    def test_p411_dependency_id_bound(self):
        self.assertNotIn("declaredDependencies", self.fetch(body="depends on #" + "1"*5000))

    def test_p412_non_file_entry(self):
        for status in ("pending", "removed ", "unknown"):
            with self.assertRaises(ValueError):
                self.fetch([dict(FILE, status=status)])

    def test_p413_repo_path(self):
        for path in ("/llvm/f", "./f", "llvm/../f", "llvm/test//f", "a\0b", "a\ud800"):
            with self.assertRaises(ValueError):
                self.fetch([dict(FILE, filename=path)])
        self.fetch([dict(FILE, filename="llvm/a #1\tname")])

    def test_p414_noop_rename(self):
        with self.assertRaises(ValueError):
            self.fetch([dict(FILE, status="renamed", previous_filename=FILE["filename"])])

    def test_p415_forked_rename(self):
        with self.assertRaises(ValueError):
            self.fetch([dict(filename=n, status="renamed", previous_filename="a") for n in ("b", "c")],
                       changed_files=2)

    def test_p416_invalid_previous_path(self):
        with self.assertRaises(ValueError):
            self.fetch([dict(FILE, status="renamed", previous_filename="/a")])

    def test_p417_page_overflow(self):
        header = dict(PR, changed_files=101)
        entries = [dict(FILE, filename=str(i)) for i in range(101)]
        with patch.object(gisel, "github", side_effect=[header, entries, [], header]), self.assertRaises(ValueError):
            gisel.pr_files("7", {})

    def test_p418_interrupted_page(self):
        header = dict(PR, changed_files=101)
        entries = [dict(FILE, filename=str(i)) for i in range(101)]
        with patch.object(gisel, "github", side_effect=[header, entries[:99], entries[99:], header]), \
                self.assertRaises(ValueError):
            gisel.pr_files("7", {})

    def test_p419_previous_implementation_path(self):
        item = dict(FILE, status="renamed", previous_filename="llvm/lib/CodeGen/GlobalISel/IRTranslator.cpp")
        with patch.object(gisel, "github", side_effect=[PR, [item], PR]), \
                patch.object(live_pr, "apply_patch", return_value=[]):
            report = live_pr.inspect("7", None, None, "main")
        self.assertIn(item["previous_filename"], report["files"])


class Replay(unittest.TestCase):
    command = "llc -mtriple=aarch64 -run-pass=aarch64-prelegalizer-combiner %s | FileCheck %s"
    body = ["bb.0:", "RET_ReallyLR"]
    target = dict(triple="aarch64", layout="e")
    pair = dict(main=dict(path="old"), patchedTree=dict(path="new"))

    def compare_dumps(self, command=None, source="", old=None, new=None, check=None):
        run = dict(command=command or self.command, triple="aarch64", functions={"f": {}})
        ok = self.target, {"f": self.body}
        results = [old or ok, new or ok]
        def compare(a, b):
            return dict(status="NO_GMIR_CHANGE" if a == b else "PENDING")
        with patch.object(live_ir, "builds", return_value=self.pair) as builds, \
                patch.object(gisel, "compile_side", side_effect=results) as compile_side:
            live_checks.compare_outputs(dict(pr=5, runs=[]), run, Path("input.mir"), source,
                                        {"f": self.body}, check or compare)
        self.calls = compile_side.call_args_list
        self.build = builds
        return run

    def test_p420_legacy_separated_pass(self):
        self.compare_dumps(self.command.replace("-run-pass=", "-run-pass "))
        self.assertEqual(len(self.calls), 2)
        self.assertIn("-run-pass=aarch64-prelegalizer-combiner", self.calls[0].args[1])

    def test_p421_new_pm_separated_pass(self):
        self.compare_dumps(self.command.replace("-run-pass=", "--passes "))
        self.assertEqual(len(self.calls), 2)
        self.assertIn("-passes=aarch64-prelegalizer-combiner", self.calls[0].args[1])
        self.compare_dumps(self.command.replace("-run-pass=aarch64-prelegalizer-combiner",
            "-passes='require<libcall-lowering-info>,function(machine-function(aarch64-prelegalizer-combiner))'"))
        self.assertFalse(self.calls)

    def test_p422_assertion_spacing(self):
        for directive in ("  # REQUIRES: asserts", "#REQUIRES: asserts", "#\tREQUIRES: asserts"):
            self.compare_dumps(source=directive)
            self.assertTrue(self.build.call_args.kwargs["assertions"])

    def test_p423_assertion_negation(self):
        self.compare_dumps(source="# REQUIRES: !asserts")
        self.assertFalse(self.build.call_args.kwargs["assertions"])

    def test_p424_assertion_bom(self):
        self.compare_dumps(source="\ufeff# REQUIRES: asserts")
        self.assertTrue(self.build.call_args.kwargs["assertions"])

    def test_p425_feature_substring(self):
        self.compare_dumps(source="# REQUIRES: tool-asserts-mode")
        self.assertFalse(self.build.call_args.kwargs["assertions"])

    def test_p426_missing_main_function(self):
        data = self.compare_dumps(old=(self.target, {}))["functions"]["f"]["compilerComparison"]
        self.assertEqual(data["inputToNew"]["status"], "NO_GMIR_CHANGE")
        self.assertNotIn("oldToNew", data)

    def test_p427_missing_patch_function(self):
        data = self.compare_dumps(new=(self.target, {}))["functions"]["f"]["compilerComparison"]
        self.assertEqual(data["inputToOld"]["status"], "NO_GMIR_CHANGE")
        self.assertEqual(data["inputToNew"]["status"], "UNSUPPORTED")

    def test_p428_unusable_stage(self):
        data = self.compare_dumps(new=(self.target, {"f": None}))["functions"]["f"]["compilerComparison"]
        self.assertIn("stage", data["inputToNew"]["reason"])

    def test_p429_unavailable_old_compiler(self):
        row = self.compare_dumps(old=(dict(error="timeout", status="TOOL_ERROR"), {}))
        self.assertEqual(row["status"], "TOOL_ERROR")
        self.assertEqual(row["functions"]["f"]["compilerComparison"]["inputToNew"]["status"], "NO_GMIR_CHANGE")

    def test_p430_malformed_old_output(self):
        row = self.compare_dumps(old=ValueError("bad dump"))
        self.assertEqual(row["functions"]["f"]["compilerComparison"]["inputToNew"]["status"], "NO_GMIR_CHANGE")
        self.assertIn("bad dump", row["main"]["error"])

    def test_p431_collect_both_errors(self):
        row = self.compare_dumps(old=(dict(error="A failure"), {}), new=(dict(error="B failure"), {}))
        self.assertIn("A failure", row["reason"])
        self.assertIn("B failure", row["reason"])

    def test_p432_conflicting_byte_order(self):
        dump = dict(self.target, layout="E"), {"f": self.body}
        with self.assertRaises(ValueError):
            self.compare_dumps(old=dump, new=dump)

    def test_p433_conflicting_pointer_width(self):
        dump = dict(self.target, layout="e-p:32:32"), {"f": self.body}
        with self.assertRaises(ValueError):
            self.compare_dumps(old=dump, new=dump)

    def test_p434_embedded_layout_disagreement(self):
        text = '--- |\n  target datalayout = "e-i64:64"\n...\n'
        with self.assertRaises(ValueError):
            self.compare_dumps(source=text)

    def test_p435_bad_old_comparison(self):
        def compare(a, b):
            if b != self.body:
                raise ValueError("unsupported old data")
            return dict(status="NO_GMIR_CHANGE")
        row = self.compare_dumps(old=(self.target, {"f": ["bad"]}), check=compare)
        c = row["functions"]["f"]["compilerComparison"]
        self.assertEqual(c["inputToNew"]["status"], "NO_GMIR_CHANGE")
        self.assertEqual(c["inputToOld"]["status"], "UNSUPPORTED")

    @real_library_check
    def test_p436_header_replay(self):
        from tests.test_pr_infra import MirSyntax
        text = MirSyntax.source.replace("run-pass=legalizer", "run-pass=aarch64-prelegalizer-combiner")
        report = dict(files=["llvm/include/llvm/CodeGen/GlobalISel/CombinerHelper.h"])
        with patch.object(live_checks, "compare_outputs") as compare:
            list(live_pr.analyze(FILE, text, None, {}, report=report, path=Path("f.mir")))
        compare.assert_called_once()

    def test_p437_unreported_gap(self):
        fn = dict(status="NO_GMIR_CHANGE", compilerComparison=dict(status="UNSUPPORTED", reason="missing"))
        rows = live_pr.collect(dict(runs=[dict(functions={"f": fn})]))
        self.assertEqual(gisel.summary(rows, "test")["unsupported"], 1)

    def test_p438_unchanged_extremum(self):
        body = ["bb.0:", "%3:_(f32) = G_FMAXIMUM %1, %2", "RET_ReallyLR"]
        row = live_pr.local_comparison(body, body, None, {}, "e", "aarch64")
        self.assertEqual(row["status"], "NO_GMIR_CHANGE")


class Diagnostics(unittest.TestCase):
    base = "llc -global-isel=1 -O0 -run-pass=aarch64-O0-prelegalizer-combiner %s -o -"
    legal = ("llc -mtriple=aarch64-- -run-pass=legalizer %s -debug-only=legalizer-info "
             "-verbose-gisel-verify-legalizer-info -mcpu=cortex-a75 -o - 2>&1")
    check = "FileCheck %s --check-prefix=CHECK"
    ok = subprocess.CompletedProcess([], 0, b"MIR", b"")

    def diagnostic(self, llc=None, check=None, *, old=None, output=None, reason=None):
        run = dict(old or {})
        run.update(command=(llc or self.base) + " | " + (check or self.check), status="SKIPPED",
                   reason=reason or ("LegalizerInfo diagnostics only" if llc and "legalizer-info" in llc
                                     else "debug metadata only"))
        report = dict(patchedTree="tree", _tools={"tree": {"FileCheck": {}, "AArch64-assert": {}}})
        with patch.object(live_ir, "trusted_tool", return_value=dict(path="/tool")), \
                patch.object(subprocess, "run", side_effect=output or [self.ok, self.ok]) as invoke:
            live_checks.diagnostic_test(report, run, Path("/tmp/case.mir"))
            self.calls = invoke.call_args_list
        return run

    def accepted(self, llc=None, check=None):
        run = self.diagnostic(llc, check)
        self.assertEqual(run.get("regression"), "PASSED")
        self.assertEqual(self.calls[1].kwargs["input"], b"MIR")
        self.assertNotIn("%s", self.calls[0].args[0])
        self.assertEqual(self.calls[0].args[0].count("/tmp/case.mir"), 1)
        self.assertNotIn("2>&1", self.calls[0].args[0])
        self.assertEqual(self.diagnostic((llc or self.base) + " -extra", check)["status"], "TOOL_ERROR")
        self.assertFalse(self.calls)

    def test_p439_default_prefix(self):
        self.accepted(check="FileCheck %s")

    def test_p440_preceding_prefix(self):
        self.accepted(check="FileCheck -check-prefix=CHECK %s")

    def test_p441_separated_prefix(self):
        self.accepted(check="FileCheck %s --check-prefix CHECK")

    def test_p442_combined_prefixes(self):
        self.accepted(check="FileCheck --check-prefix=ABC %s --check-prefix=DEF")

    def test_p443_unused_prefixes(self):
        self.accepted(check=self.check + " --allow-unused-prefixes")

    def test_p444_variable_scope(self):
        self.accepted(check=self.check + " --enable-var-scope")

    def test_p445_illegal_duplicate(self):
        result = self.diagnostic(check="FileCheck %s --check-prefixes=A,A")
        self.assertEqual(result["status"], "TOOL_ERROR")
        self.assertFalse(self.calls)

    def test_p446_reserved_prefix(self):
        self.assertEqual(self.diagnostic(check="FileCheck %s --check-prefix=RUN")["status"], "TOOL_ERROR")
        self.assertFalse(self.calls)

    def test_p447_output_position(self):
        self.accepted(self.base.replace("%s -o -", "-o - %s"))

    def test_p448_global_selection_spelling(self):
        for switch in ("-global-isel", "--global-isel=true"):
            self.accepted(self.base.replace("-global-isel=1", switch))

    def test_p449_debug_stdin(self):
        self.accepted(self.base.replace("%s", "<%s"))

    def test_p450_assertion_option_order(self):
        self.accepted(self.legal.replace("-mcpu=cortex-a75 ", "").replace("llc ", "llc -mcpu=cortex-a75 "))

    def test_p451_triple_spelling(self):
        self.accepted(self.legal.replace("-mtriple=", "--mtriple "))

    def test_p452_literal_pass_tokens(self):
        self.accepted(self.base.replace("-run-pass=", "-run-pass "))

    def test_p453_explicit_mir_language(self):
        self.accepted(self.base.replace("%s", "-x mir %s"))
        self.assertEqual(self.diagnostic(self.base.replace("%s", "-x ir %s"))["status"], "TOOL_ERROR")

    def test_p454_output_alias(self):
        self.accepted(self.base.replace("-o -", "--o=-"))

    def test_p455_unknown_reason(self):
        row = self.diagnostic(self.legal, reason="something else")
        self.assertEqual(row["status"], "TOOL_ERROR")
        self.assertFalse(self.calls)

    def test_p456_stale_passed_result(self):
        run = self.diagnostic()
        retried = self.diagnostic(self.base + " -extra", old=run)
        self.assertNotIn("regression", retried)
        self.assertNotIn("compiler", retried)

    def test_p457_compiler_exit_context(self):
        failed = subprocess.CompletedProcess([], 1, b"", b"bad argument")
        row = self.diagnostic(output=[failed])
        self.assertIn("bad argument", row["reason"])
        self.assertEqual(len(self.calls), 1)

    def test_p458_ignored_subtarget(self):
        warning = subprocess.CompletedProcess([], 0, b"MIR", b"not a recognized processor")
        row = self.diagnostic(output=[warning, self.ok])
        self.assertEqual(row["status"], "TOOL_ERROR")
        self.assertEqual(len(self.calls), 1)

    def test_p459_signal(self):
        row = self.diagnostic(output=[self.ok, subprocess.CompletedProcess([], -9, b"", b"")])
        self.assertIn("signal 9", row["reason"])

    def test_p460_negative_diagnostic(self):
        old = "# RUN: " + self.legal.replace("llc", "not llc") + " | " + self.check + "\n# DEBUG: old\n"
        new = old.replace("old", "new")
        with patch.object(live_checks, "diagnostic_test") as replay:
            row, = live_pr.analyze(test_live_pr.Frontend.change(old, new), new, None, {},
                                   report={}, path=Path("f.mir"))
        self.assertEqual(row["status"], "SKIPPED")
        replay.assert_not_called()

    def test_p461_debug_comment_boundary(self):
        item = dict(status="modified", patch="+# DEBUGGER-NEXT: important")
        self.assertIsNone(live_checks.non_value(item, "# RUN: " + self.legal))

    def test_p462_indented_dbg_value(self):
        item = dict(status="modified", patch="+    DBG_VALUE\t%1, $noreg, !0, !DIExpression()")
        self.assertEqual(live_checks.non_value(item, ""), "debug metadata only")

    def test_p463_debug_list(self):
        item = dict(status="modified", patch="+    DBG_VALUE_LIST !1, !DIExpression(), %0, %1")
        self.assertEqual(live_checks.non_value(item, ""), "debug metadata only")
        self.assertIsNone(live_checks.non_value(dict(item, patch=item["patch"] + "\n-  G_STORE %1, %2"), ""))


class Inventory(unittest.TestCase):
    def report(self, pr=1, **extra):
        return dict(pr=pr, runs=[], **extra)

    def test_p464_self_base(self):
        report = self.report(base="h", head="h")
        live_checks.link_reports([report])
        self.assertNotIn("basePR", report)

    def test_p465_ambiguous_base(self):
        parent = [self.report(pr=i, head="h") for i in (1, 2)]
        child = self.report(3, base="h")
        live_checks.link_reports([child, *parent])
        self.assertNotIn("basePR", child)
        self.assertEqual(child["basePRs"], [1, 2])

    def test_p466_invalid_metadata_parent(self):
        child = self.report(2, base="h")
        live_checks.link_reports([self.report(head="h", status="TOOL_ERROR", stage="metadata"), child])
        self.assertNotIn("basePR", child)

    def test_p467_relinked_subset(self):
        child = self.report(2, base="h")
        run = dict(input="fixture", file="x")
        child["runs"].append(run)
        parent = self.report(head="h")
        parent["runs"].append(run.copy())
        live_checks.link_reports([parent, child])
        live_checks.link_reports([child])
        self.assertNotIn("basePR", child)
        self.assertNotIn("sharedInputWith", run)

    def inventory(self, comparison):
        r = self.report()
        r["runs"].append(dict(file="x", functions={"f": dict(compilerComparison=comparison)}))
        return live_checks.link_reports([r])

    def test_p468_persistent_invalid_field(self):
        inv = self.inventory(dict(oldDiagnostic="old", newDiagnostic="also invalid"))
        self.assertEqual(inv["oldInvalidFields"], [(1, "x", "f")])

    def test_p469_patched_invalid_field(self):
        inv = self.inventory(dict(newDiagnostic="new"))
        self.assertEqual(inv["newInvalidFields"], [(1, "x", "f")])

    def test_p470_invalid_replacement_not_prevented(self):
        inv = self.inventory(dict(oldDiagnostic="width", newDiagnostic="width",
                                  inputToNew=dict(status="NO_GMIR_CHANGE")))
        self.assertFalse(inv["preventedRewrites"])

    def test_p471_same_outputs(self):
        inv = self.inventory(dict(oldDiagnostic="bad", changed=False, inputToNew=dict(status="NO_GMIR_CHANGE")))
        self.assertFalse(inv["preventedRewrites"])

    def test_p472_stale_prevention(self):
        comparison = dict(oldDiagnostic="old", inputToNew=dict(status="NO_GMIR_CHANGE"))
        self.inventory(comparison)
        comparison["inputToNew"]["status"] = "REFUTED"
        self.inventory(comparison)
        self.assertNotIn("classification", comparison)

    @real_library_check
    def test_p473_failed_replay(self):
        old = dict(forward=dict(status="REFUTED", replay="REJECTED"))
        inv = self.inventory(dict(inputToOld=old, inputToNew=dict(status="NO_GMIR_CHANGE")))
        self.assertFalse(inv["oldRefutations"])
        self.assertFalse(inv["preventedRewrites"])

    def test_p474_unverified_refutation(self):
        old = dict(forward=dict(status="REFUTED"))
        self.assertFalse(self.inventory(dict(inputToOld=old))["oldRefutations"])
        old["forward"]["replay"] = "ACCEPTED"
        self.assertEqual(self.inventory(dict(inputToOld=old))["oldRefutations"], [(1, "x", "f")])

    def test_p475_run_attribution(self):
        r = self.report()
        for cmd in ("old", "other"):
            c = dict(oldDiagnostic="bad", inputToNew=dict(status="NO_GMIR_CHANGE"))
            r["runs"].append(dict(file="x", command=cmd, functions={"f": dict(compilerComparison=c)}))
        inv = live_checks.link_reports([r])
        self.assertEqual(len(inv["preventedRewrites"]), 1)
        self.assertEqual([row["command"] for row in inv["preventedRuns"]], ["old", "other"])


class FieldDiagnostics(unittest.TestCase):
    code = ["%w:_(i32) = G_CONSTANT i32 0", "%r:_(i32) = G_UBFX %x, %s(i32), %w"]

    def check(self, code):
        self.assertIn("zero width", live_checks.invalid_field(code))
        self.assertIsNone(live_checks.invalid_field([s.replace("i32 0", "i32 1") for s in code]))

    def test_p476_scalar_llt(self):
        self.check([s.replace("(i32)", "(s32)") for s in self.code])

    def test_p477_explicit_bank(self):
        self.check([s.replace(":_", ":gpr") for s in self.code])

    def test_p478_copy_chain(self):
        self.check([self.code[0], "%n:_(i32) = COPY %w(i32)", "%sz:_(i32) = COPY %n",
                    self.code[1].replace("%w", "%sz")])

    def test_p479_untyped_register_bank_use(self):
        self.check([self.code[0], self.code[1] + ":_"])

    def test_p480_inline_comment(self):
        self.check([s + " ; MIR" for s in self.code])

    def test_p481_separators(self):
        self.check([self.code[0], self.code[1].replace(", ", ",\t")])

    def test_p482_lost_binding(self):
        self.assertIsNone(live_checks.invalid_field([self.code[0], "%w:_(i32) = COPY $w0", self.code[1]]))

    def test_p483_conflicting_annotation(self):
        self.assertIsNone(live_checks.invalid_field([self.code[0], self.code[1] + "(i64)"]))

    def test_p484_long_constant(self):
        self.assertIsNone(live_checks.invalid_field([self.code[0] + "9"*5000, self.code[1]]))

    def test_p485_register_punctuation(self):
        self.check([s.replace("%w", "%my-width") for s in self.code])

    def test_p486_debug_location(self):
        self.check([s + ", debug-location !23" for s in self.code])


class PassSequences(unittest.TestCase):
    expect = MirControl.expect

    def legacy(self, arch, sequence):
        flags = " ".join("-run-pass=" + name for name in sequence.split(","))
        run = f"llc -mtriple={arch} {flags} %s -o - | FileCheck %s"
        self.assertEqual(live_pr.pipeline(run), live_pr.pipeline(run.replace(flags, "-run-pass=" + sequence)))
        for bad in (run.replace(arch, "riscv32", 1), run.replace(flags, flags + " -run-pass=legalizer")):
            with self.assertRaises(ValueError):
                live_pr.pipeline(bad)
        with self.assertRaises(ValueError):
            gisel.options(run, mir=True)

    def wrapped(self, arch, sequence):
        run = f"llc -mtriple={arch} -passes='{sequence}' %s -o - | FileCheck %s"
        self.assertEqual(live_pr.pipeline(run)[1], arch)
        for bad in (run.replace(arch, "riscv32", 1), run.replace(sequence, sequence + ",extra")):
            with self.assertRaises(ValueError):
                live_pr.pipeline(bad)
        with self.assertRaises(ValueError):
            gisel.options(run, mir=True)

    def test_p487_mark_scratch(self):
        self.legacy("amdgpu12.00", "greedy,amdgpu-mark-last-scratch-load")

    def test_p488_rewrite_virtual(self):
        self.legacy("thumbv7", "greedy,virt-reg-rewriter")

    def test_p489_control_flow(self):
        self.legacy("amdgpu10.30", "liveintervals,si-lower-control-flow")

    def test_p490_pointer_auth(self):
        self.legacy("aarch64", "machine-outliner,aarch64-ptrauth")

    def test_p491_implicit_cleanup(self):
        self.legacy("x86_64", "process-implicit-defs,unreachable-mbb-elimination")

    def test_p492_outline_prologue(self):
        self.legacy("arm64", "prolog-epilog,machine-outliner")

    def test_p493_protect_stack(self):
        self.legacy("thumbv7", "stack-protector,prolog-epilog")

    def test_p494_basic_allocator(self):
        self.legacy("x86_64", "register-coalescer,regallocbasic,virt-reg-rewriter")

    def test_p495_x86_two_address(self):
        self.wrapped("x86_64", "require<live-intervals>,two-address-instruction")

    def test_p496_x86_placement(self):
        self.wrapped("x86_64", "require<profile-summary>,function(machine-function(block-placement))")

    def test_p497_tail_merge(self):
        self.wrapped("aarch64", "require<profile-summary>,function(machine-function(branch-folder<enable-tail-merge>))")

    def test_p498_whole_wave(self):
        self.wrapped("amdgpu9.00", "greedy<wwm>")

    def test_p499_scalar_allocation(self):
        self.wrapped("amdgpu9.00", "greedy<sgpr>")

    def test_p500_vector_allocation(self):
        self.wrapped("amdgpu9.00", "greedy<vgpr>")

    def test_p501_physical_rewrite(self):
        self.wrapped("amdgpu9.00", "greedy<sgpr>,virt-reg-rewriter")

    def test_p502_keep_vregs(self):
        self.wrapped("amdgpu9.0a", "greedy<sgpr>,virt-reg-rewriter<no-clear-vregs>")

    def test_p503_licm(self):
        self.wrapped("x86_64", "require<slot-indexes>,early-machinelicm")

    def test_p504_pre_emit(self):
        self.wrapped("amdgpu9.42", "require<slot-indexes>,si-pre-emit-peephole,require<slot-indexes>")

    def test_p505_machine_verify(self):
        self.wrapped("amdgpu10.10", "machine-function(verify)")

    def test_p506_sink_fold(self):
        self.wrapped("aarch64", "machine-sink<enable-sink-fold>")

    def test_p507_verify_two_address(self):
        for arch in ("x86_64", "aarch64", "amdgpu10.10"):
            cmd = f"llc -mtriple={arch} -passes=two-address-instruction -verify-each %s | FileCheck %s"
            self.assertEqual(live_pr.pipeline(cmd)[1], arch)
            with self.assertRaises(ValueError):
                live_pr.pipeline(cmd.replace("-passes=", "-run-pass="))

    def test_p508_verify_early_ifcvt(self):
        cmd = "llc -mtriple=aarch64 -passes=early-ifcvt -verify-each %s | FileCheck %s"
        self.assertEqual(live_pr.pipeline(cmd)[1], "aarch64")
        with self.assertRaises(ValueError):
            live_pr.pipeline(cmd.replace("aarch64", "mips"))

    def test_p509_late_remat_update_threshold(self):
        self.expect("x86_64", "register-coalescer", "-late-remat-update-threshold=0")

    def test_p510_enable_pipeliner(self):
        self.expect("aarch64", "pipeliner", "-enable-pipeliner")

    def test_p511_pipeliner_enable_copytophi(self):
        self.expect("aarch64", "pipeliner", "-pipeliner-enable-copytophi=1")

    def test_p512_pipeliner_max_mii(self):
        self.expect("amdgpu9.42", "pipeliner", "-pipeliner-max-mii=256")

    def test_p513_amdgpu_lirp_reschedule(self):
        self.expect("amdgpu12.50", "machine-scheduler", "-amdgpu-lirp-reschedule=false")

    def test_p514_misched_only_block(self):
        self.expect("amdgpu9.0a", "machine-scheduler", "-misched-only-block=1")

    def test_p515_misched_cutoff(self):
        self.expect("aarch64", "machine-scheduler", "-misched-cutoff=1")

    def test_p516_precompute_phys_liveness(self):
        self.expect("x86_64", "two-address-instruction", "-precompute-phys-liveness")

    def test_p517_verify_cfiinstrs(self):
        self.expect("x86_64", "cfi-instr-inserter", "-verify-cfiinstrs")

    def test_p518_opt_bisect_limit(self):
        self.expect("aarch64", "postra-machine-sink", "-opt-bisect-limit=0")


class TargetConsistency(unittest.TestCase):
    def pipeline(self, command, embedded="", layout="", stage="legalizer"):
        flags = "-mtriple=" + command if command else ""
        text = (f'target triple = "{embedded}"\n' if embedded else "")
        if layout:
            text += f'target datalayout = "{layout}"'
        return live_pr.pipeline(f"llc {flags} -run-pass={stage} %s | FileCheck %s", text)

    def rejects(self, *args, **kwargs):
        with self.assertRaises(ValueError):
            self.pipeline(*args, **kwargs)

    def test_p519_os_override(self):
        self.pipeline("aarch64-unknown-linux", "aarch64")
        self.rejects("aarch64-unknown-linux", "aarch64-apple-darwin")

    def test_p520_environment_override(self):
        self.pipeline("aarch64-unknown-linux-gnu", "aarch64-unknown-linux")
        self.rejects("aarch64-unknown-linux-gnu", "aarch64-unknown-linux-musl")

    def test_p521_command_abi(self):
        self.pipeline("aarch64 -target-abi=aapcs")
        self.rejects("aarch64 -target-abi=ilp32")

    def test_p522_embedded_ilp32(self):
        self.rejects("", "aarch64-unknown-linux-gnuilp32")

    def test_p523_repeated_abi(self):
        self.rejects("riscv64 -target-abi=lp64 -target-abi=lp64d")

    def test_p524_riscv_abi_width(self):
        for bits, ok, bad in ((32, "ilp32d", "lp64d"), (64, "lp64f", "ilp32f")):
            self.pipeline(f"riscv{bits} -target-abi={ok}")
            self.rejects(f"riscv{bits} -target-abi={bad}")

    def test_p525_mips_abi_width(self):
        flags = "mipsel -mcpu=mips32r2 -target-abi="
        self.pipeline(flags + "o32", stage="instruction-select")
        self.rejects(flags + "n64", stage="instruction-select")

    def test_p526_big_endian_p0(self):
        self.pipeline("aarch64_be", layout="E-p:64:64")
        self.rejects("aarch64_be", layout="E-p:32:32")

    def test_p527_rv64_index(self):
        self.pipeline("riscv64", layout="e-p:64:64")
        self.rejects("riscv64", layout="e-p0:64:64:64:32")

    def test_p528_mips_order(self):
        for arch, good, bad in (("mips", "E", "e"), ("mipsel", "e", "E")):
            self.pipeline(arch, layout=good + "-p:32:32")
            self.rejects(arch, layout=bad + "-p:32:32")

    def test_p529_amdgpu_order(self):
        self.assertFalse(self.pipeline("amdgcn")[2])
        self.rejects("amdgcn", layout="E-p:64:64")

    def test_p530_x86_order(self):
        self.pipeline("i686", layout="e-p:32:32")
        self.rejects("x86_64", layout="E")

    def test_p531_arm_order(self):
        self.pipeline("thumbebv7", layout="E-p:32:32")
        self.rejects("thumbebv7", layout="e-p:32:32")

    def test_p532_selector_then_verifier(self):
        self.assertTrue(self.pipeline("amdgpu9.00", stage="instruction-select,machineverifier")[3])

    def test_p533_selector_after_transform(self):
        self.rejects("aarch64", stage="legalizer,instruction-select")

    def test_p534_unmodeled_selected_pass(self):
        self.rejects("amdgpu9.00", stage="instruction-select,machine-sink")

    def test_p535_pass_as_switch(self):
        self.rejects("aarch64", stage="-verify-machineinstrs")

    def test_p536_separate_pass_pipeline(self):
        run = "llc -mtriple=aarch64 -passes 'require<profile-summary>,function(machine-function(instruction-select))' %s | FileCheck %s"
        self.assertTrue(live_pr.pipeline(run)[3])
        with self.assertRaises(ValueError):
            live_pr.pipeline("llc -run-pass -verify-machineinstrs %s | FileCheck %s")

    def test_p537_disabled_neon_feature_boundary(self):
        self.assertTrue(self.pipeline("arm64 -aarch64-neon-syntax=apple", stage="instruction-select")[3])
        self.rejects("arm64 -mattr=+crypto,-neon", stage="instruction-select")

    def test_p538_x86_abi(self):
        triple = "x86_64-unknown-linux-gnux32"
        self.pipeline(triple, layout="e-p:32:32")
        for layout in ("e-p:64:64", "e-p:32:32-p0:64:64"):
            self.rejects(triple, layout=layout)

    def test_p539_big_endian_alias(self):
        self.assertEqual(self.pipeline("arm64eb", "aarch64_be", "E")[1], "arm64eb")
        self.assertEqual(self.pipeline("arm64", "aarch64")[2], "e")
        self.assertEqual(self.pipeline("aarch64_be")[2], "E")
        self.rejects("arm64eb", "aarch64")
        self.rejects("aarch64_be", "arm64")
        self.rejects("arm64", "aarch64_be")
        self.rejects("aarch64", "arm64eb")

    def test_p540_apple_version_conflict(self):
        self.pipeline("aarch64-apple-macosx13.0", "arm64-apple-macosx")
        self.rejects("aarch64-apple-macosx13.0", "arm64-apple-macosx14.0")


class CompilerProducts(unittest.TestCase):
    revision = "a" * 40

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.logs = self.root / "logs"
        self.logs.mkdir()
        self.binary = self.root / "trees" / self.revision / "AArch64" / "llc"
        self.binary.parent.mkdir(parents=True)
        self.enterContext(patch("compilers.CACHE", self.root))
        self.enterContext(patch("compilers.sandbox", side_effect=lambda: ["box"]))
        self.archive = self.enterContext(patch("compilers.git"))
        self.cmake = self.enterContext(patch("compilers.subprocess.check_output", return_value="/usr/bin/cmake\n"))
        self.payload = b"built"
        self.export_error = False

        def execute(argv, **opts):
            if "cat" in argv:
                if self.export_error:
                    raise subprocess.CalledProcessError(1, argv)
                opts["stdout"].write(self.payload)
            return subprocess.CompletedProcess(argv, 0)
        self.enterContext(patch("compilers.subprocess.run", side_effect=execute))

    def build(self, **kwargs):
        return live_ir.compilers.compiler(self.revision, "AArch64", self.logs, **kwargs)

    def test_p541_truncated_cache(self):
        self.binary.touch(mode=0o700)
        self.assertEqual(self.build().read_bytes(), self.payload)
        self.assertEqual(self.build(), self.binary)
        self.archive.assert_called_once()

    def test_missing_paired_checker_rebuilds_both(self):
        self.binary.write_bytes(b"old")
        self.binary.chmod(0o700)
        self.assertEqual(self.build().read_bytes(), self.payload)
        self.assertEqual(self.binary.with_name("FileCheck").read_bytes(), self.payload)
        self.archive.assert_called_once()

    def test_p542_unusable_permissions(self):
        self.binary.write_bytes(b"broken")
        self.binary.chmod(0o600)
        self.assertTrue(self.build().stat().st_mode & 0o100)

    def test_p543_empty_export(self):
        self.payload = b""
        with self.assertRaisesRegex(ValueError, "empty"):
            self.build()
        self.assertFalse(self.binary.exists())

    def test_p544_cache_directory_collision(self):
        self.binary.mkdir()
        with self.assertRaisesRegex(ValueError, "cache"):
            self.build()
        self.archive.assert_not_called()

    def test_p545_assertion_log(self):
        self.build()
        self.build(assertions=True)
        self.assertEqual(len(list(self.logs.glob("*.log"))), 2)

    def test_p546_gtest_log(self):
        self.build()
        self.build(tests=True)
        self.assertEqual(len(list(self.logs.glob("*.log"))), 2)

    def test_p547_new_log_directory(self):
        self.logs /= "run"
        self.build()
        self.assertEqual(len(list(self.logs.glob("*.log"))), 1)

    def test_p548_export_diagnostic(self):
        self.export_error = True
        with self.assertRaisesRegex(ValueError, r"llc.*\.log"):
            self.build()
        self.assertFalse(self.binary.exists())

    def test_p549_cmake_directory_discovery(self):
        self.cmake.return_value = "/usr/bin\n"
        with self.assertRaisesRegex(ValueError, "CMake"):
            self.build()

    def test_p550_cmake_diagnostic_before_path(self):
        self.cmake.return_value = "CMake Warning: older configuration\n\n/usr/bin/cmake\n"
        self.assertEqual(self.build().read_bytes(), self.payload)


class ToolSelection(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.tool = self.root / "llc"
        self.enterContext(patch("compilers.version", return_value="fixture"))
        self.tool.write_bytes(b"fixture")
        self.tool.chmod(0o700)
        self.debug = self.root / "debug"
        self.debug.write_bytes(b"debug fixture")
        self.debug.chmod(0o700)
        self.targets = {"AArch64": self.entry(self.tool)}
        self.report = dict(main="base", patchedTree="tip",
                           _tools={"base": self.targets, "tip": self.targets})

    def entry(self, path):
        return dict(path=str(path), sha256=gisel.sha(path))

    def pair(self, **kwargs):
        return live_ir.builds(self.report, "AArch64", self.root, **kwargs)

    def test_p551_tool_directory(self):
        self.targets["AArch64"]["path"] = str(self.root)
        with self.assertRaisesRegex(ValueError, "regular file"):
            live_ir.trusted_tool(self.report, "base", "AArch64")

    def test_p552_empty_manifest_binary(self):
        self.tool.write_bytes(b"")
        self.targets["AArch64"] = self.entry(self.tool)
        with self.assertRaisesRegex(ValueError, "empty"):
            self.pair()

    def test_p553_nonexecutable_manifest_binary(self):
        self.tool.chmod(0o600)
        with self.assertRaisesRegex(ValueError, "executable"):
            self.pair()

    def test_p554_attribute_failure_to_side(self):
        self.report["_tools"]["tip"] = {"AArch64": dict(self.entry(self.tool), sha256="bad")}
        with self.assertRaisesRegex(ValueError, "patchedTree.*hash mismatch"):
            self.pair()

    def test_p555_assertion_build_key(self):
        self.targets["AArch64-assert"] = self.entry(self.debug)
        self.assertEqual(self.pair(assertions=True)["main"]["path"], str(self.debug.resolve()))
        self.assertEqual(self.pair()["main"]["path"], str(self.tool.resolve()))

    def test_p556_missing_assertion_build(self):
        with self.assertRaisesRegex(ValueError, "AArch64-assert"):
            self.pair(assertions=True)

    def test_p557_changed_tree(self):
        self.pair()
        self.report["patchedTree"] = "new"
        self.report["_tools"]["new"] = {"AArch64": self.entry(self.debug)}
        self.assertEqual(self.pair()["patchedTree"]["path"], str(self.debug.resolve()))

    def test_p558_failed_old_revision(self):
        self.report["main"] = "unavailable"
        with self.assertRaises(ValueError):
            self.pair()
        self.report["main"] = "base"
        self.assertEqual(self.pair()["main"]["revision"], "base")

    def test_p559_identical_revisions(self):
        self.report["main"] = "tip"
        with patch.object(gisel, "sha", wraps=gisel.sha) as digest:
            pair = self.pair()
            self.assertEqual(pair["main"], pair["patchedTree"])
            digest.assert_called_once()

    def test_p560_cache_execution_mode(self):
        self.pair()
        del self.report["_tools"]
        with patch("compilers.compiler", return_value=self.debug) as build:
            self.assertFalse(self.pair()["main"].get("trustedLocal"))
            self.assertTrue(build.called)


class HistoryInputs(unittest.TestCase):
    path = "llvm/include/llvm/CodeGen/GlobalISel/CombinerHelper.h"
    diff = b"diff --git a/t b/t\nindex 123..456\n@@ -1 +1 @@\n-old\n+new\n"

    def setUp(self):
        from contextlib import nullcontext
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(live_pr, "fetch_lock", nullcontext))
        self.enterContext(patch.object(gisel, "github", return_value={"merge_base_commit": {"sha": "b"*40}}))
        self.enterContext(patch.object(live_pr, "git", side_effect=self.git))
        self.report = dict(pr=1, base="b"*40, head="c"*40, main="a"*40, baseRef="main")
        self.names = None
        self.parent = b"d"*40
        self.tree = b"e"*40
        self.conflict = False
        self.entries = None

    def git(self, *args, **kwargs):
        if "--name-only" in args:
            return self.names if self.names is not None else self.path.encode() + b"\0"
        if "diff" in args:
            return self.diff
        if "apply" in args and self.conflict:
            raise subprocess.CalledProcessError(1, args, stderr=b"failed context")
        if args[0] == "rev-parse":
            return self.parent if args[1].endswith("^1") else self.tree
        if args[0] == "ls-tree":
            return self.entries
        return self.tree if args[0] == "write-tree" else b""

    def apply(self):
        return live_pr.apply_patch(self.report, [dict(filename=self.path, status="modified")], self.root)

    def test_p561_unterminated_name(self):
        self.names = self.path.encode() + b"\0other"
        with self.assertRaises(ValueError):
            self.apply()

    def test_p562_duplicate_names(self):
        self.names = (self.path.encode() + b"\0") * 2
        with self.assertRaises(ValueError):
            self.apply()

    def test_p563_missing_patch_data(self):
        self.diff = b""
        self.report["baseRef"] = "release"
        with self.assertRaisesRegex(ValueError, "empty PR patch"):
            self.apply()
        self.assertNotIn("patchedTree", self.report)

    def test_p564_ambiguous_parent(self):
        self.report["mergeCommit"] = "f"*40
        self.parent += b"\n" + b"a"*40
        with self.assertRaises(ValueError):
            self.apply()

    def test_p565_bad_write_tree(self):
        self.tree = b""
        with self.assertRaises(ValueError):
            self.apply()

    def test_p566_incomplete_tree_entry(self):
        self.path = FILE["filename"]
        self.entries = b"100644 blob deadbeef"
        with self.assertRaises(ValueError):
            self.apply()

    def recover(self, path):
        self.path, self.conflict = path, True
        self.assertTrue(self.apply())
        self.assertEqual(self.report["patchStatus"], "PR_SNAPSHOT")
        self.assertEqual(self.report["main"], "b"*40)
        self.assertEqual(self.report["currentMain"], "a"*40)
        self.assertEqual(self.report["mainConflict"], "failed context")

    def test_p567_header_only_conflict(self):
        self.recover(self.path)

    def test_p568_tablegen_conflict(self):
        self.recover("llvm/utils/TableGen/GlobalISelCombinerEmitter.cpp")

    def test_p569_build_configuration_conflict(self):
        self.recover("llvm/cmake/modules/AddLLVM.cmake")

    def test_p570_unit_fixture_conflict(self):
        self.recover("llvm/unittests/CodeGen/GlobalISel/LegalizerTest.cpp")

    def test_p571_landed_test_resolution(self):
        self.path = FILE["filename"]
        self.entries = b"100644 blob " + b"1"*40 + b"\t" + self.path.encode() + b"\0"
        self.report["mergeCommit"] = "f"*40
        self.apply()
        self.assertEqual(self.report["patchStatus"], "MERGED_HISTORY")
        self.assertEqual(self.report["main"], self.parent.decode())

    def test_p572_truncated_patch_header(self):
        self.diff = b"diff --git a/t b/t"
        with self.assertRaises(ValueError):
            live_pr.patch_changes(["diff"], "base", "tip", [self.path])

    def test_p573_split_type_change(self):
        self.diff = (b"diff --git a/t b/t\ndeleted file mode 120000\n@@ -1 +0,0 @@\n-link\n"
                     b"diff --git a/t b/t\nnew file mode 100644\n@@ -0,0 +1 @@\n+new\n")
        row, = live_pr.patch_changes(["diff"], "base", "tip", [self.path])
        self.assertEqual(row["status"], "added")
        self.assertEqual(live_pr.file_changes(row, "new\n")[0], {1})

    def test_p574_lossy_old_source(self):
        self.diff = self.diff.replace(b"old", b"\xff")
        with self.assertRaises(ValueError):
            live_pr.patch_changes(["diff"], "base", "tip", [FILE["filename"]])

    def test_p575_hunk_header_suffix(self):
        item = dict(patch="@@ -1 +1 @@@\n-A\n+B", additions=1)
        with self.assertRaises(ValueError):
            live_pr.file_changes(item, "B\n")

    def test_p576_old_eof_inside_hunk(self):
        item = dict(patch="@@ -1,2 +1 @@\n-A\n\\ No newline at end of file\n-B\n+C", additions=1)
        with self.assertRaises(ValueError):
            live_pr.file_changes(item, "C\n")

    def test_p577_new_eof_before_addition(self):
        item = dict(patch="@@ -1 +1,2 @@\n-A\n+B\n\\ No newline at end of file\n+C", additions=2)
        with self.assertRaises(ValueError):
            live_pr.file_changes(item, "B\nC")

    def test_p578_eof_with_unchanged_tail(self):
        item = dict(patch="@@ -1 +1 @@\n-A\n\\ No newline at end of file\n+B", additions=1)
        live_pr.file_changes(item, "B\n")
        with self.assertRaises(ValueError):
            live_pr.file_changes(item, "B\nC\n")

    def test_p579_interrupted_repo_init(self):
        with patch.object(live_pr, "REPO", self.root), patch("live_pr.subprocess.run") as init, \
                patch.object(live_pr, "git", side_effect=[b"", b"", b"", b"a"*40]) as git:
            live_pr.current_main()
            init.assert_called_once()
            self.assertTrue(any(call.args[:3] == ("remote", "add", "origin") for call in git.call_args_list))

    def test_p580_invalid_main_revision(self):
        with patch.object(live_pr, "REPO", self.root), patch("live_pr.subprocess.run"), \
                patch.object(live_pr, "git", return_value=b"short"), self.assertRaises(ValueError):
            live_pr.current_main()


class MirReader(unittest.TestCase):
    from tests.test_pr_infra import MirSyntax
    source = MirSyntax.source

    def row(self, text, name="identity"):
        run, = live_pr.analyze(FILE, text, None, {})
        return run.get("functions", {}).get(name, run)

    def same(self, text, name="identity"):
        self.assertEqual(self.row(text, name)["status"], "NO_GMIR_CHANGE")

    def reject(self, text):
        self.assertEqual(self.row(text)["status"], "UNSUPPORTED")

    def test_p581_partial_bank_spacing(self):
        self.same(self.source.replace("%0:_", "%0 : gpr ").replace("]]:_", "]]:gpr"))
        self.reject(self.source.replace("%0:_", "%0 : fpr "))

    def test_p582_quote_in_comment(self):
        for line in ("bb.0:", "    %0:_(i32) = COPY $w0"):
            self.same(self.source.replace(line, line + " ; don't remove \"x\""))
        self.assertEqual(live_pr.mir_instruction('COPY @"a;b"'), 'COPY @"a;b"')

    def test_p583_duplicate_obligations_from_commas(self):
        for comma in (",", " , ", " ,\t"):
            self.assertEqual(self.row(MIR.replace("%x, i32", "%x" + comma + "i32"))["obligation"],
                             self.row(MIR)["obligation"])
        self.assertEqual(live_pr.mir_instruction("G_LOAD %1 :: (a,b)"), "G_LOAD %1 :: (a,b)")

    def test_p584_padded_register_with_type(self):
        self.same(self.source.replace("%0:_", "%000 : _ "))
        self.reject(self.source.replace("%0:_", "%001 : _ "))

    def test_p585_arm64eb_partial_constraint(self):
        text = self.source.replace("aarch64", "arm64eb")
        self.same(text.replace("%0:_", "%0:gpr").replace("]]:_", "]]:gpr"))
        self.reject(text.replace("%0:_", "%0:fpr"))

    def test_p586_invalid_block_number(self):
        self.reject(self.source.replace("bb.0:", "bb.invalid:"))

    def test_p587_invalid_block_alignment(self):
        self.same(self.source.replace("bb.0:", "bb.0 (align 4):"))
        for n in (0, 3):
            self.reject(self.source.replace("bb.0:", f"bb.0 (align {n}):"))

    def test_p588_literal_quoted_label(self):
        for name in ("abc#hi", "abc+hi", "it's", "true"):
            label = "'" + name.replace("'", "''") + "'"
            text = self.source.replace("name: identity", "name: " + label)
            self.same(text, name)
            mismatch = text.replace("LABEL: name: " + label, "LABEL: name: 'other'")
            self.assertEqual(self.row(mismatch, name)["status"], "UNSUPPORTED")

    def test_p589_yaml_escaped_space(self):
        text = self.source.replace("name: identity", r'name: "foo\ bar"', 1)
        self.same(text.replace("LABEL: name: identity", "LABEL: name: foo bar"), "foo bar")

    def test_p590_tagged_anchor(self):
        for tags in ("!!str &fn", "&fn !!str"):
            self.same(self.source.replace("name: identity", "name: " + tags + " identity", 1))
        self.reject(self.source.replace("name: identity", "name: &a &b identity", 1))

    def test_p591_key_anchor(self):
        self.same(self.source.replace("name: identity", "&key name: identity", 1))

    def test_p592_anchored_stage_flag(self):
        self.reject(self.source.replace("body:", "&key selected: true\nbody:"))
        self.reject(self.source.replace("body:", "&key isSSA: false\nbody:"))

    def test_p593_anchored_body(self):
        for anchor in ("&program", "&program !!str", "!!str &program"):
            self.same(self.source.replace("body: |", "body: " + anchor + " |"))

    def test_p594_literal_comment(self):
        self.same(self.source.replace("body: |", "body: |+2# note"))
        self.reject(self.source.replace("body: |", "body: |0# note"))

    def test_p595_missing_yaml_separator(self):
        self.reject(self.source.replace("name: identity", "name:identity", 1))
        self.reject(self.source.replace("body: |", "body:|"))
        self.reject(self.source.replace("body:", "isSSA:true\nbody:"))

    def test_p596_missing_explicit_separator(self):
        self.reject(self.source.replace("name: identity", "? name\n:identity", 1))

    def test_p597_indented_property_after_name(self):
        self.reject(self.source.replace("name: identity", "name: identity\n  selected: true", 1))

    def test_p598_tab_after_explicit_key(self):
        self.same(self.source.replace("name: identity", "?\tname\n:\tidentity", 1))

    def test_p599_document_local_bool_alias(self):
        text = self.source.replace("body:", "selected: &off false\nfailedISel: *off\nbody:")
        self.same(text)
        self.reject(text.replace("&off false", "&off true"))
        self.reject(text.replace("*off", "*undefined"))
        self.reject(text.replace("failedISel:", "tracksRegLiveness: &off true\nfailedISel:"))
        other = self.source.replace("identity", "other").replace("body:", "selected: *off\nbody:")
        with self.assertRaises(ValueError):
            gisel.functions(text + other, "dump")

    def test_p600_multiline_boolean(self):
        self.reject(self.source.replace("body:", "isSSA: true\n  false\nbody:"))
        self.same(self.source.replace("body:", "isSSA:\n  true\nbody:"))
