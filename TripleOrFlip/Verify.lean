/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip

/-!
# Axiom Verification Audit for `TripleOrFlip`

Prints the Lean 4 kernel axioms used by the 210 explicitly queried public
theorems and lemmas of `TripleOrFlip`, the five paper-level theorems of
`TripleOrFlip/PaperDraft3.lean` among them (excluding the compiler-generated
auxiliary equation theorem `TripleOrFlip.preimagesJavaheri.eq_1` and
`TripleOrFlip/Sanity.lean`). A clean audit must show ONLY Lean's standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Basic.lean (57 public theorems)
#print axioms TripleOrFlip.Tk_of_le_one
#print axioms TripleOrFlip.Tk_of_gt_one
#print axioms TripleOrFlip.T_of_le_one
#print axioms TripleOrFlip.T_of_gt_one
#print axioms TripleOrFlip.Tk_pos
#print axioms TripleOrFlip.T_pos
#print axioms TripleOrFlip.Tk_iterate_pos
#print axioms TripleOrFlip.T_iterate_pos
#print axioms TripleOrFlip.TkPos_val
#print axioms TripleOrFlip.TPos_val
#print axioms TripleOrFlip.TkPos_iterate_val
#print axioms TripleOrFlip.TPos_iterate_val
#print axioms TripleOrFlip.rat_num_pos_of_pos
#print axioms TripleOrFlip.rat_num_natAbs_pos
#print axioms TripleOrFlip.rat_num_natAbs_eq
#print axioms TripleOrFlip.rat_eq_div_natAbs
#print axioms TripleOrFlip.rat_le_one_iff_num_le_den
#print axioms TripleOrFlip.rat_gt_one_iff_den_lt_num
#print axioms TripleOrFlip.div_num_natAbs_den_of_coprime
#print axioms TripleOrFlip.div_num_den_of_coprime
#print axioms TripleOrFlip.stepPair_pos_coprime
#print axioms TripleOrFlip.toRat_stepPair
#print axioms TripleOrFlip.Tk_num_den_eq_stepPair
#print axioms TripleOrFlip.height_pos
#print axioms TripleOrFlip.height_div_of_coprime
#print axioms TripleOrFlip.height_eq_one_iff
#print axioms TripleOrFlip.height_Tk_eq_stepPair
#print axioms TripleOrFlip.mem_posRatsLeHeight
#print axioms TripleOrFlip.card_posRatsLeHeight
#print axioms TripleOrFlip.T_one
#print axioms TripleOrFlip.T_three
#print axioms TripleOrFlip.T_half
#print axioms TripleOrFlip.T_three_halves
#print axioms TripleOrFlip.T_two
#print axioms TripleOrFlip.T_fiveCycle_closes
#print axioms TripleOrFlip.fiveCycle_nodup
#print axioms TripleOrFlip.fiveCycle_step_mem
#print axioms TripleOrFlip.sqrt13_gt_three
#print axioms TripleOrFlip.sqrt13_lt_four
#print axioms TripleOrFlip.xStar_pos
#print axioms TripleOrFlip.xStar_lt_one
#print axioms TripleOrFlip.three_mul_xStar_gt_one
#print axioms TripleOrFlip.xStar_quadratic
#print axioms TripleOrFlip.B_real_A_real_xStar
#print axioms TripleOrFlip.T_real_xStar
#print axioms TripleOrFlip.T_real_three_xStar
#print axioms TripleOrFlip.T_real_two_cycle_xStar
#print axioms TripleOrFlip.xStar_multiplier_eq
#print axioms TripleOrFlip.xStar_multiplier_lt_neg_one
#print axioms TripleOrFlip.hasDerivAt_BA_xStar
#print axioms TripleOrFlip.xStar_real_two_cycle
#print axioms TripleOrFlip.hasDerivAt_BA_xStar_lt_neg_one
#print axioms TripleOrFlip.inv_xStar_eq
#print axioms TripleOrFlip.matBA_eigenvector_xStar
#print axioms TripleOrFlip.siblingT_fiveCycle
#print axioms TripleOrFlip.siblingT_fiveCycle_closes
#print axioms TripleOrFlip.siblingFiveCycle_nodup

-- FlipDescent.lean (31 public theorems)
#print axioms TripleOrFlip.B_num_den
#print axioms TripleOrFlip.B_eq_div
#print axioms TripleOrFlip.B_coprime
#print axioms TripleOrFlip.height_of_gt_one
#print axioms TripleOrFlip.height_ge_two_of_gt_one
#print axioms TripleOrFlip.flip_height_descent
#print axioms TripleOrFlip.flip_finite_return
#print axioms TripleOrFlip.no_rational_infinite_flip_orbit
#print axioms TripleOrFlip.sqrt5_gt_two
#print axioms TripleOrFlip.sqrt5_lt_three
#print axioms TripleOrFlip.phi_gt_one
#print axioms TripleOrFlip.phi_lt_two
#print axioms TripleOrFlip.phi_sq
#print axioms TripleOrFlip.B_real_phi
#print axioms TripleOrFlip.B_real_iterate_phi
#print axioms TripleOrFlip.irrational_phi
#print axioms TripleOrFlip.real_infinite_flip_orbit_iff_phi
#print axioms TripleOrFlip.isCanonicalCF_of_tail
#print axioms TripleOrFlip.evalCF_tail_gt_one
#print axioms TripleOrFlip.evalCF_cons_bounds
#print axioms TripleOrFlip.evalCF_injective_of_canonical
#print axioms TripleOrFlip.contFracAux_ne_nil
#print axioms TripleOrFlip.isCanonicalCF_contFracAux
#print axioms TripleOrFlip.evalCF_contFracAux
#print axioms TripleOrFlip.isCanonicalCF_contFrac
#print axioms TripleOrFlip.evalCF_contFrac
#print axioms TripleOrFlip.contFrac_eq_of_canonical
#print axioms TripleOrFlip.flip_cf_head_one
#print axioms TripleOrFlip.flip_cf_two
#print axioms TripleOrFlip.flip_cf_head_ge_two
#print axioms TripleOrFlip.flip_cf_shift

-- NoOneCircuit.lean (21 public theorems)
#print axioms TripleOrFlip.det_matA
#print axioms TripleOrFlip.det_matB
#print axioms TripleOrFlip.matA_pow
#print axioms TripleOrFlip.matB_pow
#print axioms TripleOrFlip.matB_pow_mul_matA_pow
#print axioms TripleOrFlip.trace_matB_pow_mul_matA_pow
#print axioms TripleOrFlip.det_matB_pow_mul_matA_pow
#print axioms TripleOrFlip.int_eigenvalues_of_rat_fixed_point
#print axioms TripleOrFlip.mat_no_rat_fixed_point_Bn_Am
#print axioms TripleOrFlip.A_iterate
#print axioms TripleOrFlip.B_iterate_eq_mobius
#print axioms TripleOrFlip.no_rat_fixed_point_Bn_Am
#print axioms TripleOrFlip.branchOf_eq_A_iff
#print axioms TripleOrFlip.branchOf_eq_B_iff
#print axioms TripleOrFlip.T_iterate_eq_A_iterate
#print axioms TripleOrFlip.T_iterate_eq_B_iterate
#print axioms TripleOrFlip.no_pure_A_cycle
#print axioms TripleOrFlip.no_pure_B_cycle
#print axioms TripleOrFlip.no_one_circuit_cycle
#print axioms TripleOrFlip.cycle_has_two_circuits
#print axioms TripleOrFlip.fiveCycle_is_two_circuit

-- K2Convergence.lean (12 public theorems)
#print axioms TripleOrFlip.T2_of_le_one
#print axioms TripleOrFlip.T2_of_gt_one
#print axioms TripleOrFlip.T2_one
#print axioms TripleOrFlip.T2_two
#print axioms TripleOrFlip.T2_two_cycle_closes
#print axioms TripleOrFlip.T2_iterate_one_mem
#print axioms TripleOrFlip.T2_iterate_one_height_le_two
#print axioms TripleOrFlip.T2_descent_step
#print axioms TripleOrFlip.T2_reaches_one
#print axioms TripleOrFlip.T2_unique_cycle
#print axioms TripleOrFlip.T2_height_bound
#print axioms TripleOrFlip.T2_tightness_249_499

-- NonConjugacy.lean (26 public theorems)
#print axioms TripleOrFlip.preB_gt_one
#print axioms TripleOrFlip.TPos_preB
#print axioms TripleOrFlip.preA_le_one
#print axioms TripleOrFlip.TPos_preA
#print axioms TripleOrFlip.preA_ne_preB
#print axioms TripleOrFlip.mem_preimagesTPos
#print axioms TripleOrFlip.card_preimage_TPos_le_three
#print axioms TripleOrFlip.card_preimage_TPos_gt_three
#print axioms TripleOrFlip.TPos_unique_preimage_of_gt_three
#print axioms TripleOrFlip.T_no_fixed_point
#print axioms TripleOrFlip.TPos_no_fixed_point
#print axioms TripleOrFlip.javaheriPhi_nonneg
#print axioms TripleOrFlip.javaheriPhiNonneg_fixes_zero
#print axioms TripleOrFlip.javaheriThetaNonneg_fixes_zero
#print axioms TripleOrFlip.javaheriPre1_ge_one
#print axioms TripleOrFlip.javaheriPre2_lt_one
#print axioms TripleOrFlip.javaheriPre1_ne_pre2
#print axioms TripleOrFlip.javaheriPhiNonneg_pre1
#print axioms TripleOrFlip.javaheriPhiNonneg_pre2
#print axioms TripleOrFlip.mem_preimagesJavaheri
#print axioms TripleOrFlip.card_preimage_javaheriPhi
#print axioms TripleOrFlip.card_preimage_javaheriTheta
#print axioms TripleOrFlip.not_conjugate_of_two_to_one
#print axioms TripleOrFlip.not_conjugate_of_fixed_point
#print axioms TripleOrFlip.not_conjugate_javaheriPhi
#print axioms TripleOrFlip.not_conjugate_javaheriTheta

-- Conjecture.lean (5 public theorems)
#print axioms TripleOrFlip.mem_fiveCycleFinset_iff
#print axioms TripleOrFlip.T_iterate_one_mem_fiveCycleFinset
#print axioms TripleOrFlip.height_le_three_of_mem_fiveCycleFinset
#print axioms TripleOrFlip.fiveCycleFinset_reaches_one
#print axioms TripleOrFlip.conjecture6_iff_bounded_and_unique_cycle

-- Climber82457.lean (5 public theorems)
#print axioms TripleOrFlip.checkHops4_append
#print axioms TripleOrFlip.climber82457Part1_check
#print axioms TripleOrFlip.climber82457Part1_steps
#print axioms TripleOrFlip.climber82457Part2_check
#print axioms TripleOrFlip.climber82457Part2_steps

-- OrbitCerts.lean (6 public theorems)
#print axioms TripleOrFlip.orbit_1189_1549_p1_ok
#print axioms TripleOrFlip.orbit_1189_1549_p2_ok
#print axioms TripleOrFlip.orbit_40_469_p1_ok
#print axioms TripleOrFlip.orbit_40_469_p2_ok
#print axioms TripleOrFlip.orbit_901_864_p1_ok
#print axioms TripleOrFlip.orbit_901_864_p2_ok

-- Computational.lean (24 public theorems)
#print axioms TripleOrFlip.iterBin_eq
#print axioms TripleOrFlip.maxHeightBin_sound
#print axioms TripleOrFlip.avoidsOneBin_sound
#print axioms TripleOrFlip.allGeFracBin_sound
#print axioms TripleOrFlip.gcd_three_eq
#print axioms TripleOrFlip.stepPair3_eq_stepPair
#print axioms TripleOrFlip.gcd_four_eq
#print axioms TripleOrFlip.stepPair4_eq_stepPair
#print axioms TripleOrFlip.T_iterate_pair
#print axioms TripleOrFlip.T4_iterate_pair
#print axioms TripleOrFlip.mut2_iterate_pair
#print axioms TripleOrFlip.checkOrbit3_sound
#print axioms TripleOrFlip.checkHops3_sound
#print axioms TripleOrFlip.worked_orbit_4_7
#print axioms TripleOrFlip.worked_orbit_2_7
#print axioms TripleOrFlip.worked_orbit_5
#print axioms TripleOrFlip.worked_orbit_1189_1549
#print axioms TripleOrFlip.record_orbit_40_469
#print axioms TripleOrFlip.record_orbit_901_864
#print axioms TripleOrFlip.T4_seven_cycle
#print axioms TripleOrFlip.T4_extra_40_cycle_203_605
#print axioms TripleOrFlip.T4_extra_40_cycle_2216_919
#print axioms TripleOrFlip.T4_record_climber_82_457
#print axioms TripleOrFlip.mut2_extra_26_cycle_25_41

-- CycleChecker.lean (5 public theorems)
#print axioms TripleOrFlip.checkML_of_checkCycles
#print axioms TripleOrFlip.foldDfa_ge_six
#print axioms TripleOrFlip.not_sq_of_between
#print axioms TripleOrFlip.checkCycles_branch
#print axioms TripleOrFlip.checkCycles_sound

-- CycleShard01.lean (1 public theorems)
#print axioms TripleOrFlip.cycleShard01_ok

-- CycleShard02.lean (1 public theorems)
#print axioms TripleOrFlip.cycleShard02_ok

-- CycleShard03.lean (1 public theorems)
#print axioms TripleOrFlip.cycleShard03_ok

-- CycleShard04.lean (1 public theorems)
#print axioms TripleOrFlip.cycleShard04_ok

-- CycleShard05.lean (1 public theorems)
#print axioms TripleOrFlip.cycleShard05_ok

-- CycleShard06.lean (1 public theorems)
#print axioms TripleOrFlip.cycleShard06_ok

-- CycleExclusion.lean (7 public theorems)
#print axioms TripleOrFlip.all_cycle_shards_ok
#print axioms TripleOrFlip.inState_step
#print axioms TripleOrFlip.branchWord_length
#print axioms TripleOrFlip.branchWord_succ
#print axioms TripleOrFlip.inState_foldDfa
#print axioms TripleOrFlip.leafExcluded_contradiction
#print axioms TripleOrFlip.unique_cycle_len_le_20

-- PaperDraft3.lean (5 public theorems)
#print axioms TripleOrFlip.paper_thm1_flip_descent
#print axioms TripleOrFlip.paper_thm2_no_one_circuit
#print axioms TripleOrFlip.paper_thm3_k2_convergence
#print axioms TripleOrFlip.paper_prop4_non_conjugacy
#print axioms TripleOrFlip.paper_prop5_cycles_and_witnesses
