"""MIR rule selector regressions for pinned LLVM 37a1706d0eac."""
import unittest
from unittest.mock import patch
from pathlib import Path

from tests.test_pr_infra import FILE, MIR, gisel, live_pr, live_ir
import live_checks
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


# Frozen independently of the parser. A case is a named leaf rule, not a
# rule group or a (rule, backend) pair. Keep the numbering stable.
# Each line starts with the TableGen combiner that owns the listed names.
SELECTORS = """
601 AArch64PreLegalizerCombiner AMinusBMinusA AMinusBMinusC AMinusBMinusCMinusC AMinusBPlusBMinusC
605 AArch64PreLegalizerCombiner AMinusBPlusCMinusA AMinusC1MinusC2 AMinusC1PlusC2 AMinusZeroMinusB
609 AArch64PreLegalizerCombiner APlusBMinusAplusC APlusBMinusB APlusBMinusCMinusB APlusBMinusCPlusA
613 AArch64PreLegalizerCombiner APlusC1MinusC2 APlusZeroMinusB BMinusAPlusA C1Minus2MinusC2 C2MinusAPlusC1
618 AArch64PreLegalizerCombiner G_ADD_commute_constant_to_rhs G_AND_commute_constant_to_rhs
620 AArch64PreLegalizerCombiner G_FADD_commute_fp_constant_to_rhs G_FDIV_fneg_fneg G_FMAD_fneg_fneg
623 AArch64PreLegalizerCombiner G_FMAXIMUM_commute_fp_constant_to_rhs G_FMAXNUM_IEEE_commute_fp_constant_to_rhs
625 AArch64PreLegalizerCombiner G_FMAXNUM_commute_fp_constant_to_rhs G_FMA_fneg_fneg
627 AArch64PreLegalizerCombiner G_FMINIMUM_commute_fp_constant_to_rhs G_FMINNUM_IEEE_commute_fp_constant_to_rhs
629 AArch64PreLegalizerCombiner G_FMINNUM_commute_fp_constant_to_rhs G_FMUL_commute_fp_constant_to_rhs
631 AArch64PreLegalizerCombiner G_FMUL_fneg_fneg G_MUL_commute_constant_to_rhs G_OR_commute_constant_to_rhs
634 AArch64PreLegalizerCombiner G_SADDO_commute_constant_to_rhs G_SADDSAT_commute_constant_to_rhs
636 AArch64PreLegalizerCombiner G_SMAX_commute_constant_to_rhs G_SMIN_commute_constant_to_rhs
638 AArch64PreLegalizerCombiner G_SMULFIXSAT_commute_constant_to_rhs G_SMULFIX_commute_constant_to_rhs
640 AArch64PreLegalizerCombiner G_SMULH_commute_constant_to_rhs G_SMULO_commute_constant_to_rhs
642 AArch64PreLegalizerCombiner G_UADDO_commute_constant_to_rhs G_UADDSAT_commute_constant_to_rhs
644 AArch64PreLegalizerCombiner G_UMAX_commute_constant_to_rhs G_UMIN_commute_constant_to_rhs
646 AArch64PreLegalizerCombiner G_UMULFIXSAT_commute_constant_to_rhs G_UMULFIX_commute_constant_to_rhs
648 AArch64PreLegalizerCombiner G_UMULH_commute_constant_to_rhs G_UMULO_commute_constant_to_rhs
650 AArch64PreLegalizerCombiner G_XOR_commute_constant_to_rhs NegSminNeg NegUminNeg NotAPlusNegOne SubSmaxSub
655 AArch64PreLegalizerCombiner SubUmaxSub ZeroMinusAPlusB add_of_vscale add_p2i_to_ptradd add_shift add_sub_reg
661 AArch64PreLegalizerCombiner adde_to_addo_sadde adde_to_addo_ssube adde_to_addo_uadde adde_to_addo_usube
665 AArch64PreLegalizerCombiner and_xor_or_to_and and_xor_or_to_xor_and anyext_of_anyext anyext_of_sext
669 AArch64PreLegalizerCombiner anyext_of_zext anyext_trunc_fold avgceil_s_match avgceil_u_match
673 AArch64PreLegalizerCombiner avgfloor_s_match avgfloor_u_match binop_left_undef_to_zero binop_right_to_zero
677 AArch64PreLegalizerCombiner binop_right_undef_to_undef binop_same_val binop_with_neg bitcast_bitcast_fold
681 AArch64PreLegalizerCombiner bitcast_bitcast_to_bitcast bitfield_extract_from_sext_inreg
683 AArch64PreLegalizerCombiner bitfield_extract_from_shr bitfield_extract_from_shr_and bitreverse_lshr
686 AArch64PreLegalizerCombiner bitreverse_shl buildvector_identity_fold_bv buildvector_identity_fold_bvt
689 AArch64PreLegalizerCombiner buildvector_of_truncate canonicalize_fcmp canonicalize_icmp
692 AArch64PreLegalizerCombiner combine_build_unmerge combine_concat_vector combine_extracted_vector_load
695 AArch64PreLegalizerCombiner combine_fadd_fma_fmul_to_fmad_or_fma combine_fadd_fmul_to_fmad_or_fma
697 AArch64PreLegalizerCombiner combine_fadd_fpext_fma_fmul_to_fmad_or_fma
698 AArch64PreLegalizerCombiner combine_fadd_fpext_fmul_to_fmad_or_fma combine_fsub_fmul_to_fmad_or_fma
700 AArch64PreLegalizerCombiner combine_fsub_fneg_fmul_to_fmad_or_fma combine_fsub_fpext_fmul_to_fmad_or_fma
702 AArch64PreLegalizerCombiner combine_fsub_fpext_fneg_fmul_to_fmad_or_fma combine_insert_vec_elts_build_vector
704 AArch64PreLegalizerCombiner combine_memcpy combine_memcpy_inline combine_memmove combine_memset
708 AArch64PreLegalizerCombiner combine_memset_inline combine_or_of_and combine_shuffle_concat
711 AArch64PreLegalizerCombiner combine_shuffle_disjoint_mask combine_shuffle_undef_rhs combine_shuffle_vector
714 AArch64PreLegalizerCombiner combine_use_vector_truncate commute_shift_add commute_shift_or
717 AArch64PreLegalizerCombiner const_ptradd_to_i2p constant_fold_binop constant_fold_cast_op constant_fold_fabs
721 AArch64PreLegalizerCombiner constant_fold_fceil constant_fold_ffloor constant_fold_flog2 constant_fold_fma
725 AArch64PreLegalizerCombiner constant_fold_fnearbyint constant_fold_fneg constant_fold_fp_binop
728 AArch64PreLegalizerCombiner constant_fold_fpext constant_fold_fptrunc constant_fold_frint
731 AArch64PreLegalizerCombiner constant_fold_fsqrt constant_fold_intrinsic_round
733 AArch64PreLegalizerCombiner constant_fold_intrinsic_roundeven constant_fold_intrinsic_trunc
735 AArch64PreLegalizerCombiner constant_fold_unary_int_op ctlz_to_ctls ctlz_to_ctlz_zero_poison
738 AArch64PreLegalizerCombiner ctlz_zero_poison_to_ctls cttz_to_cttz_zero_poison deinterleave_load
741 AArch64PreLegalizerCombiner div_rem_to_divrem double_icmp_zero_and_combine double_icmp_zero_or_combine
744 AArch64PreLegalizerCombiner emit_bzero erase_undef_store expand_const_fpowi ext_addv_to_udot_addv
748 AArch64PreLegalizerCombiner ext_uaddv_to_uaddlv extend_through_phis extending_loads
751 AArch64PreLegalizerCombiner extract_all_elts_from_build_vector extract_vec_elt_build_vec
753 AArch64PreLegalizerCombiner extract_vec_elt_out_of_bounds extract_vector_element_build_vector
755 AArch64PreLegalizerCombiner extract_vector_element_build_vector_trunc2
756 AArch64PreLegalizerCombiner extract_vector_element_build_vector_trunc3
757 AArch64PreLegalizerCombiner extract_vector_element_build_vector_trunc4
758 AArch64PreLegalizerCombiner extract_vector_element_build_vector_trunc5
759 AArch64PreLegalizerCombiner extract_vector_element_build_vector_trunc6
760 AArch64PreLegalizerCombiner extract_vector_element_build_vector_trunc7
761 AArch64PreLegalizerCombiner extract_vector_element_build_vector_trunc8
762 AArch64PreLegalizerCombiner extract_vector_element_different_indices extract_vector_element_not_const
764 AArch64PreLegalizerCombiner extract_vector_element_shuffle_vector extract_vector_element_undef
766 AArch64PreLegalizerCombiner fabs_fneg_fold fdiv_repeated_divison fneg_fneg_fold fold_binop_into_select_a
770 AArch64PreLegalizerCombiner fold_binop_into_select_b fold_global_offset fptrunc_fpext_fold
773 AArch64PreLegalizerCombiner freeze_of_non_undef_non_poison fsub_to_fneg funnel_shift_from_or_shift
776 AArch64PreLegalizerCombiner funnel_shift_left_zero funnel_shift_or_shift_to_funnel_shift_left
778 AArch64PreLegalizerCombiner funnel_shift_or_shift_to_funnel_shift_right funnel_shift_overshift
780 AArch64PreLegalizerCombiner funnel_shift_right_zero funnel_shift_to_rotate_left funnel_shift_to_rotate_right
783 AArch64PreLegalizerCombiner hoist_logic_op_with_same_opcode_hands i2p_to_p2i_same_size i2p_to_p2i_trunc
786 AArch64PreLegalizerCombiner i2p_to_p2i_zext icmp_redundant_trunc idempotent_prop
789 AArch64PreLegalizerCombiner insert_vec_elt_out_of_bounds insert_vector_element_elt_undef
791 AArch64PreLegalizerCombiner insert_vector_element_extract_vector_element insert_vector_element_idx_undef
793 AArch64PreLegalizerCombiner insert_vector_elt_oob integer_of_truncate interleave_store
796 AArch64PreLegalizerCombiner itof_const_zero_fold_si itof_const_zero_fold_ui lshr_of_trunc_of_lshr
799 AArch64PreLegalizerCombiner match_addos_saddo_dead_carry match_addos_uaddo_dead_carry match_ands
802 AArch64PreLegalizerCombiner match_extract_of_element match_ors match_selects match_subo_no_overflow_ssubo
806 AArch64PreLegalizerCombiner match_subo_no_overflow_usubo merge_of_x_and_undef merge_of_x_and_zero
809 AArch64PreLegalizerCombiner merge_unmerge minmax_nan_ieee_lhs minmax_nan_ieee_rhs minmax_nan_num_lhs
813 AArch64PreLegalizerCombiner minmax_nan_num_rhs mul_by_neg_one mul_of_vscale mul_to_shl mulh_to_lshr
818 AArch64PreLegalizerCombiner narrow_binop_add narrow_binop_and narrow_binop_feeding_and narrow_binop_mul
822 AArch64PreLegalizerCombiner narrow_binop_or narrow_binop_sub narrow_binop_xor neg_and_one_to_sext_inreg
826 AArch64PreLegalizerCombiner nneg_zext or_and_xor_to_or or_and_xor_to_xor_or or_xor_and or_xor_or p2i_to_i2p
832 AArch64PreLegalizerCombiner propagate_undef_all_ops_build_vector propagate_undef_all_ops_shuffle_vector
834 AArch64PreLegalizerCombiner propagate_undef_any_op propagate_undef_shuffle_mask ptr_add_with_zero_scalar
837 AArch64PreLegalizerCombiner ptr_add_with_zero_vector push_add_through_sext push_add_through_zext
840 AArch64PreLegalizerCombiner push_freeze_to_prevent_poison_from_propagating push_mul_through_sext
842 AArch64PreLegalizerCombiner push_mul_through_zext push_sub_through_sext push_sub_through_zext
845 AArch64PreLegalizerCombiner reassoc_comm_binops reduce_shl_of_extend redundant_aext_sext_inreg
848 AArch64PreLegalizerCombiner redundant_aext_unmerge_sext_inreg redundant_and redundant_binop_in_equality
851 AArch64PreLegalizerCombiner redundant_neg_operands_fadd_lhs redundant_neg_operands_fadd_rhs
853 AArch64PreLegalizerCombiner redundant_neg_operands_fsub redundant_or redundant_sext_inreg
856 AArch64PreLegalizerCombiner redundant_zext_sext_inreg redundant_zext_unmerge_sext_inreg
858 AArch64PreLegalizerCombiner right_identity_neg_one_fp right_identity_neg_zero_fp
860 AArch64PreLegalizerCombiner right_identity_neg_zero_fp_nsz right_identity_one_fp right_identity_one_int
863 AArch64PreLegalizerCombiner right_identity_zero same_val_zero sdiv_by_const sdiv_by_pow2 sdiv_to_unsigned
868 AArch64PreLegalizerCombiner select_constant_cmp_false select_constant_cmp_general_false
870 AArch64PreLegalizerCombiner select_constant_cmp_general_true select_constant_cmp_true select_not
873 AArch64PreLegalizerCombiner select_of_anyext select_of_truncate select_of_zext select_same_val_equiv
877 AArch64PreLegalizerCombiner select_same_val_trivial select_to_iminmax select_to_minmax select_undef_cmp
881 AArch64PreLegalizerCombiner select_zero_false select_zero_true sext_inreg_of_sext_inreg
884 AArch64PreLegalizerCombiner sext_inreg_to_zext_inreg sext_of_anyext sext_of_sext sext_trunc
888 AArch64PreLegalizerCombiner shift_immed_chain shift_of_shifted_logic_chain shifts_too_big
891 AArch64PreLegalizerCombiner shl_ashr_to_sext_inreg shl_of_vscale simplify_add_to_sub simplify_neg_minmax
895 AArch64PreLegalizerCombiner simplify_uaddo srem_by_const srem_pow2_to_mask srem_to_unsigned sub_add_neg_lhs
900 AArch64PreLegalizerCombiner sub_add_neg_rhs sub_add_reg_lhs sub_add_reg_rhs sub_minus_one sub_of_mul_const
905 AArch64PreLegalizerCombiner sub_of_vscale sub_one_from_sub sub_to_add trunc_buildvector_fold
909 AArch64PreLegalizerCombiner trunc_lshr_buildvector_fold trunc_shift trunc_ssats trunc_ssatu trunc_usatu
914 AArch64PreLegalizerCombiner truncate_of_anyext truncate_of_sext truncate_of_zext truncusatu_to_fptouisat
918 AArch64PreLegalizerCombiner udiv_by_const udiv_by_pow2 udiv_by_shifted_pow2 unary_undef_to_undef
922 AArch64PreLegalizerCombiner unary_undef_to_zero undef_to_fp_zero undef_to_int_zero undef_to_negative_one
926 AArch64PreLegalizerCombiner unmerge_anyext_build_vector unmerge_cst unmerge_dead_to_trunc unmerge_merge
930 AArch64PreLegalizerCombiner unmerge_undef unmerge_zext_to_zext urem_by_const urem_pow2_to_mask
934 AArch64PreLegalizerCombiner xor_of_and_with_same_reg zext_of_anyext zext_of_zext zext_trunc zext_trunc_fold
939 AArch64PostLegalizerCombiner combine_build_vector_of_bitcast combine_indexed_load combine_indexed_store
942 AArch64PostLegalizerCombiner combine_mul_cmlt combine_shuffle_of_buildvector_to_buildvector
944 AArch64PostLegalizerCombiner combine_shuffle_of_buildvectors_to_buildvector extmultomull
946 AArch64PostLegalizerCombiner extractvecelt_pairwise_add fold_merge_to_zext
948 AArch64PostLegalizerCombiner funnel_shift_from_or_shift_constants_are_legal mul_const or_to_bsp
951 AArch64PostLegalizerCombiner sext_trunc_sextload split_store_zero_128 subaddmulreassoc trunc_or_to_addhn
955 AArch64PostLegalizerCombiner ubfx_sign_bit_to_lshr vashr_to_sshl vlshr_to_ushl
958 AArch64PostLegalizerLowering adjust_icmp_imm build_vector_to_dup build_vector_to_half_dup
961 AArch64PostLegalizerLowering build_vector_to_vector_insert const_build_vector_to_fneg dup ext
965 AArch64PostLegalizerLowering extract_duplane16 extract_duplane32 extract_duplane8 form_duplane
969 AArch64PostLegalizerLowering form_truncstore fullrev insertelt_nonconst lower_mulv2s64 lower_vector_fcmp
974 AArch64PostLegalizerLowering perfect_shuffle rev swap_icmp_operands trn unmerge_duplane16 unmerge_duplane32
980 AArch64PostLegalizerLowering unmerge_duplane8 unmerge_ext_to_unmerge uzp vashr_vlshr_imm
984 AArch64PostLegalizerLowering vector_sext_inreg_to_shift vector_unmerge_lowering zip
987 AMDGPUPreLegalizerCombiner clamp_i64_to_i16 combine_and_s64_with_s32_mask
989 AMDGPUPreLegalizerCombiner combine_fmul_with_select_to_fldexp combine_or_s64_s32
991 AMDGPUPreLegalizerCombiner combine_or_s64_with_s32_mask combine_shuffle_vector_to_build_vector
993 AMDGPUPreLegalizerCombiner fold_fabs_fptrunc foldable_fneg trunc_lshr16_unmerge_bf16
996 AMDGPUPreLegalizerCombiner trunc_lshr16_unmerge_f16 trunc_lshr16_unmerge_i16
998 AMDGPUPostLegalizerCombiner amdgcn_sqrt_of_rcp_to_rsq cvt_f32_ubyteN expand_promoted_fmed3
1001 AMDGPUPostLegalizerCombiner fcmp_select_to_fmin_fmax_legacy fdiv_by_sqrt_to_rsq_f16 fsqrt_of_rcp_to_rsq
1004 AMDGPUPostLegalizerCombiner rcp_of_amdgcn_sqrt_to_rsq rcp_of_fsqrt_to_rsq remove_fcanonicalize
1007 AMDGPUPostLegalizerCombiner sign_extension_in_reg smulu64 uchar_to_float
1010 AMDGPURegBankCombiner canonicalize_zext_ashr canonicalize_zext_lshr canonicalize_zext_shl d16_load
1014 AMDGPURegBankCombiner fmax_ieee_to_minmax3 fmax_to_minmax3 fmaximum_to_minmax3 fmaximumnum_to_minmax3
1018 AMDGPURegBankCombiner fmed3_intrinsic_to_clamp fmin_ieee_to_minmax3 fmin_to_minmax3
1021 AMDGPURegBankCombiner fminimum_to_minmax3 fminimumnum_to_minmax3 fp_minmax_to_clamp fp_minmax_to_med3
1025 AMDGPURegBankCombiner int_minmax_to_med3 smax_to_minmax3 smin_to_minmax3 umax_to_minmax3
1029 AMDGPURegBankCombiner umin_to_minmax3
1030 RISCVPostLegalizerCombiner fold_fp_zero_store
"""


class RuleSelectors(unittest.TestCase):
    def check_selector(self, owner, rule):
        arch, stage, new_stage = STAGES[owner]
        flag = "--" + owner.lower() + "-only-enable-rule=" + rule
        command = f"llc -mtriple={arch} -run-pass={stage} {flag} %s -o - | FileCheck %s"
        expectation = live_pr.pipeline(command)
        self.assertEqual(expectation[1], arch)
        self.assertEqual(live_pr.pipeline(command.replace("-run-pass=" + stage, "-passes=" + new_stage)),
                         expectation)
        # This checks extraction only. The fixture is not a witness that
        # the chosen rule fires, nor is the command executed.
        text = "# RUN: " + command + "\n" + MIR.split("\n", 1)[1]
        if arch == "amdgcn":
            text = text.replace("$w0", "$vgpr0").replace("RET_ReallyLR", "SI_RETURN_TO_EPILOG")
        if arch == "riscv64":
            text = text.replace("$w0", "$x10").replace("RET_ReallyLR", "PseudoRET")
        row, = live_pr.analyze(FILE, text, None, {})
        self.assertIn("obligation", row["functions"]["identity"])
        disable = command.replace("-only-enable-rule", "-disable-rule")
        self.assertEqual(live_pr.pipeline(disable), expectation)
        for bad in (command.replace(arch + " ", "mipsel ", 1),
                    command.replace("-run-pass=" + stage, "-run-pass=legalizer"),
                    command.replace(flag, flag + "_nonexistent"),
                    command.replace(flag, flag + " " + flag)):
            with self.assertRaises(ValueError):
                live_pr.pipeline(bad)
        for line in (command, disable):
            with self.assertRaises(ValueError):
                gisel.options(line, mir=True)


STAGES = {
    "AArch64PreLegalizerCombiner": ("aarch64", "aarch64-prelegalizer-combiner",
                                     "aarch64-prelegalizer-combiner"),
    "AArch64O0PreLegalizerCombiner": ("aarch64", "aarch64-O0-prelegalizer-combiner",
                                       "aarch64-O0-prelegalizer-combiner"),
    "AArch64PostLegalizerCombiner": ("aarch64", "aarch64-postlegalizer-combiner",
                                      "aarch64-postlegalizer-combiner"),
    "AArch64PostLegalizerLowering": ("aarch64", "aarch64-postlegalizer-lowering",
                                      "aarch64-postlegalizer-lowering"),
    "AMDGPUPreLegalizerCombiner": ("amdgcn", "amdgpu-prelegalizer-combiner",
                                    "amdgpu-prelegalizer-combiner"),
    "AMDGPUPostLegalizerCombiner": ("amdgcn", "amdgpu-postlegalizer-combiner",
                                     "amdgpu-postlegalizer-combiner"),
    "AMDGPURegBankCombiner": ("amdgcn", "amdgpu-regbank-combiner",
                               "amdgpu-regbank-combiner"),
    "RISCVPreLegalizerCombiner": ("riscv64", "riscv-prelegalizer-combiner",
                                   "riscv-pre-legalizer-combiner"),
    "RISCVO0PreLegalizerCombiner": ("riscv64", "riscv-O0-prelegalizer-combiner",
                                     "riscv-O0-prelegalizer-combiner"),
    "RISCVPostLegalizerCombiner": ("riscv64", "riscv-postlegalizer-combiner",
                                    "riscv-post-legalizer-combiner"),
    "X86PreLegalizerCombiner": ("x86_64", "x86-prelegalizer-combiner",
                                 "x86-prelegalizer-combiner-pass"),
    "X86PostLegalizerCombiner": ("x86_64", "X86-postlegalizer-combiner",
                                  "x86-postlegalizer-combiner-pass"),
}


def selector_case(owner, rule):
    def test(self):
        self.check_selector(owner, rule)
    return test


for record in SELECTORS.splitlines():
    if record:
        start, combiner, *rules = record.split()
        for number, rule in enumerate(rules, int(start)):
            setattr(RuleSelectors, f"test_p{number}_{rule}", selector_case(combiner, rule))


class RuleScope(unittest.TestCase):
    def test_other_owners_and_managers(self):
        for owner in ("RISCVPreLegalizerCombiner", "RISCVO0PreLegalizerCombiner",
                      "AArch64O0PreLegalizerCombiner", "X86PreLegalizerCombiner", "X86PostLegalizerCombiner"):
            arch, old, new = STAGES[owner]
            for flag, stage in (("-run-pass", old), ("-passes", new)):
                run = (f"llc -mtriple={arch} {flag}={stage} --{owner.lower()}-only-enable-rule "
                       "copy_prop %s | FileCheck %s")
                self.assertEqual(live_pr.pipeline(run)[1], arch)
                for bad in ("foldable_fneg", "0", "1-5", "*", "all_combines", "copy_prop,load_and_mask"):
                    with self.assertRaises(ValueError):
                        live_pr.pipeline(run.replace("copy_prop", bad))
                if old != new:
                    with self.assertRaises(ValueError):
                        live_pr.pipeline(run.replace("=" + stage, "=" + (new if flag == "-run-pass" else old)))

    @real_library_check
    def test_assertions_do_not_enable_rule_replay(self):
        command = ("llc -mtriple=aarch64 -run-pass=aarch64-postlegalizer-combiner "
                   "--aarch64postlegalizercombiner-disable-rule=simplify_demanded_bits %s | FileCheck %s")
        with patch.object(live_ir, "builds") as builds:
            for line in (command, command.replace("disable-rule=simplify_demanded_bits",
                                                  "only-enable-rule=copy_prop")):
                run = dict(command=line, triple="aarch64")
                live_checks.compare_outputs({}, run, Path("test.mir"), "# REQUIRES: asserts", {}, None)
            builds.assert_not_called()
