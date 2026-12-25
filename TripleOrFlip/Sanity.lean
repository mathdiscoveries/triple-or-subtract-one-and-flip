/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import TripleOrFlip

import Mathlib.Tactic.NormNum

/-!
# Definition Calibration and Hypothesis-Satisfiability Witnesses for `TripleOrFlip`

Provides affirmative and negative calibration tests for every public definition in
`Challenge.lean`, a boundary-threshold mutant check, and `*_nonvacuous`
witnesses for 32 binder-bearing theorems (28 compared + 4 well-definedness helpers) in
`Challenge.lean`. For `no_one_circuit_cycle` the witness covers the hypotheses preceding the
impossible final `B`-run.
-/

@[expose] public section

namespace TripleOrFlipSanity

open TripleOrFlip

/-! ### Affirmative and negative calibration tests for every exposed definition -/

theorem A_affirm : A (2 / 5) = 6 / 5 := by norm_num [A]
theorem A_neg : A (2 / 5) ≠ 2 / 5 := by norm_num [A]

theorem B_affirm : B 3 = 1 / 2 := by norm_num [B]
theorem B_neg : B 3 ≠ 2 := by norm_num [B]

theorem Tk_affirm : Tk 5 (1 / 2) = 5 / 2 ∧ Tk 5 3 = 1 / 2 := by norm_num [Tk]
theorem Tk_neg : Tk 5 1 ≠ 1 / (1 - 1) := by norm_num [Tk]

theorem T_affirm : T 1 = 3 ∧ T 3 = 1 / 2 ∧ T (1 / 2) = 3 / 2 ∧ T (3 / 2) = 2 ∧ T 2 = 1 :=
  ⟨T_one, T_three, T_half, T_three_halves, T_two⟩
theorem T_neg : T 1 ≠ 0 := by rw [T_one]; norm_num

theorem posRat_affirm : (⟨1, by norm_num⟩ : PosRat).val = 1 := rfl
theorem posRat_neg : (⟨2, by norm_num⟩ : PosRat) ≠ ⟨1, by norm_num⟩ := by
  intro h; have := congrArg Subtype.val h; norm_num at this

theorem tkPos_affirm : (TkPos 3 (by decide) ⟨1, by norm_num⟩).val = 3 := by
  rw [TkPos_val]; norm_num [Tk]
theorem tkPos_neg : TkPos 3 (by decide) ⟨1, by norm_num⟩ ≠ ⟨1, by norm_num⟩ := by
  intro h; have := congrArg Subtype.val h; rw [TkPos_val] at this; norm_num [Tk] at this

theorem tPos_affirm : (TPos ⟨1, by norm_num⟩).val = 3 := by rw [TPos_val, T_one]
theorem tPos_neg : TPos ⟨1, by norm_num⟩ ≠ ⟨1, by norm_num⟩ := TPos_no_fixed_point ⟨1, by norm_num⟩

theorem height_affirm : height (3 / 2) = 3 := by
  have := height_div_of_coprime (p := 3) (q := 2) (by decide) (by decide)
  simpa using this
theorem height_neg : height (3 / 2) ≠ 2 := by
  rw [height_affirm]; decide

theorem posRatsLeHeight_affirm : (1 : ℚ) ∈ posRatsLeHeight 1 := by
  rw [mem_posRatsLeHeight]; exact ⟨by norm_num, by decide⟩
theorem posRatsLeHeight_neg : (2 : ℚ) ∉ posRatsLeHeight 1 := by
  rw [mem_posRatsLeHeight]
  rintro ⟨_, hle⟩
  have h2 : height (2 : ℚ) = 2 := by
    have := height_div_of_coprime (p := 2) (q := 1) (by decide) (by decide)
    simpa using this
  omega

theorem fiveCycle_affirm : fiveCycle.length = 5 := rfl
theorem fiveCycle_neg : (4 : ℚ) ∉ fiveCycle := by
  simp [fiveCycle]; norm_num

theorem aReal_affirm : A_real 2 = 6 := by norm_num [A_real]
theorem aReal_neg : A_real 2 ≠ 2 := by norm_num [A_real]

theorem bReal_affirm : B_real 3 = 1 / 2 := by norm_num [B_real]
theorem bReal_neg : B_real 3 ≠ 3 := by norm_num [B_real]

theorem tReal_affirm : T_real 1 = 3 ∧ T_real 3 = 1 / 2 := by norm_num [T_real]
theorem tReal_neg : T_real 1 ≠ 0 := by norm_num [T_real]

theorem xStar_affirm : 0 < xStar ∧ xStar < 1 ∧ 1 < 3 * xStar :=
  ⟨xStar_pos, xStar_lt_one, three_mul_xStar_gt_one⟩
theorem xStar_neg : xStar ≠ 1 := ne_of_lt xStar_lt_one

theorem siblingT_affirm : siblingT 1 = 2 ∧ siblingT 2 = 1 / 3 := by norm_num [siblingT]
theorem siblingT_neg : siblingT 1 ≠ 3 := by norm_num [siblingT]

theorem siblingFiveCycle_affirm : siblingFiveCycle.length = 5 := rfl
theorem siblingFiveCycle_neg : (3 : ℚ) ∉ siblingFiveCycle := by
  simp [siblingFiveCycle]; norm_num

theorem phi_affirm : 1 < phi ∧ phi < 2 := ⟨phi_gt_one, phi_lt_two⟩
theorem phi_neg : phi ≠ 1 := ne_of_gt phi_gt_one

theorem evalCF_affirm : evalCF [1, 2] = 3 / 2 := by norm_num [evalCF]
theorem evalCF_neg : evalCF [1, 2] ≠ 2 := by norm_num [evalCF]

theorem isCanonicalTail_affirm : IsCanonicalTail [1, 2] := ⟨le_rfl, le_rfl⟩
theorem isCanonicalTail_neg : ¬ IsCanonicalTail [1] := by simp [IsCanonicalTail]

theorem isCanonicalCF_affirm : IsCanonicalCF [0, 2] := by simp [IsCanonicalCF, IsCanonicalTail]
theorem isCanonicalCF_neg : ¬ IsCanonicalCF [] := by simp [IsCanonicalCF]

theorem contFracAux_affirm : contFracAux 3 2 = [1, 2] := by
  rw [contFracAux]; simp; rw [contFracAux]; simp; rw [contFracAux]; simp
theorem contFracAux_neg : contFracAux 3 2 ≠ [1, 1, 1] := by
  rw [contFracAux_affirm]; decide

theorem contFrac_affirm : contFrac (3 / 2) = [1, 2] :=
  contFrac_eq_of_canonical (by norm_num) (by simp [IsCanonicalCF, IsCanonicalTail]) (by norm_num [evalCF])
theorem contFrac_neg : contFrac (3 / 2) ≠ [2] := by
  rw [contFrac_affirm]; decide

theorem matA_affirm : matA 0 0 = 3 ∧ matA 1 1 = 1 := by simp [matA]
theorem matA_neg : matA ≠ matB := by
  intro h
  have := congrArg (fun M => M 0 0) h
  simp [matA, matB] at this

theorem matB_affirm : matB 0 1 = 1 ∧ matB 1 1 = -1 := by simp [matB]
theorem matB_neg : matB 0 0 ≠ 1 := by simp [matB]

theorem branch_affirm : Branch.A = Branch.A := rfl
theorem branch_neg : Branch.A ≠ Branch.B := by decide

theorem branchOf_affirm : branchOf 1 = Branch.A ∧ branchOf 2 = Branch.B := by
  norm_num [branchOf]
theorem branchOf_neg : branchOf 1 ≠ Branch.B := by norm_num [branchOf]

theorem abTransitions_affirm : abTransitions 1 5 = 2 := fiveCycle_is_two_circuit.1
theorem abTransitions_neg : abTransitions 1 5 ≠ 1 := by rw [fiveCycle_is_two_circuit.1]; decide

theorem baTransitions_affirm : baTransitions 1 5 = 2 := fiveCycle_is_two_circuit.2
theorem baTransitions_neg : baTransitions 1 5 ≠ 1 := by rw [fiveCycle_is_two_circuit.2]; decide

theorem t2_affirm : T2 1 = 2 ∧ T2 2 = 1 := ⟨T2_one, T2_two⟩
theorem t2_neg : T2 1 ≠ 3 := by rw [T2_one]; norm_num

theorem nonnegRat_affirm : (⟨0, le_rfl⟩ : NonnegRat).val = 0 := rfl
theorem nonnegRat_neg : (⟨1, by norm_num⟩ : NonnegRat) ≠ ⟨0, le_rfl⟩ := by
  intro h; have := congrArg Subtype.val h; norm_num at this

theorem preB_affirm : (preB ⟨1, by norm_num⟩).val = 2 := by norm_num [preB]
theorem preB_neg : (preB ⟨1, by norm_num⟩).val ≠ 1 := by norm_num [preB]

theorem preA_affirm : (preA ⟨3, by norm_num⟩).val = 1 := by norm_num [preA]
theorem preA_neg : (preA ⟨3, by norm_num⟩).val ≠ 3 := by norm_num [preA]

theorem preimagesTPos_affirm : (preimagesTPos ⟨3, by norm_num⟩).card = 2 := by
  simp only [preimagesTPos, le_rfl, ↓reduceIte]
  exact Finset.card_pair (preA_ne_preB (y := ⟨3, by norm_num⟩) le_rfl)
theorem preimagesTPos_neg : (preimagesTPos ⟨4, by norm_num⟩).card ≠ 2 := by
  have h : ¬ ((4 : ℚ) ≤ 3) := by norm_num
  simp [preimagesTPos, h]

theorem javaheriPhi_affirm : javaheriPhi 3 2 1 = 0 ∧ javaheriPhi 3 2 (1 / 2) = 2 := by
  norm_num [javaheriPhi]
theorem javaheriPhi_neg : javaheriPhi 3 2 1 ≠ 3 := by norm_num [javaheriPhi]

theorem javaheriPhiNonneg_affirm :
    javaheriPhiNonneg 3 2 (by norm_num) (by norm_num) ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ :=
  javaheriPhiNonneg_fixes_zero (by norm_num) (by norm_num)
theorem javaheriPhiNonneg_neg :
    javaheriPhiNonneg 3 2 (by norm_num) (by norm_num) ⟨4, by norm_num⟩ ≠ ⟨0, le_rfl⟩ := by
  intro h
  have := congrArg Subtype.val h
  norm_num [javaheriPhiNonneg, javaheriPhi] at this

theorem javaheriThetaNonneg_affirm : javaheriThetaNonneg ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ :=
  javaheriThetaNonneg_fixes_zero
theorem javaheriThetaNonneg_neg : javaheriThetaNonneg ⟨4, by norm_num⟩ ≠ ⟨0, le_rfl⟩ := by
  intro h
  have := congrArg Subtype.val h
  norm_num [javaheriThetaNonneg, javaheriPhiNonneg, javaheriPhi] at this

theorem javaheriPre1_affirm : (javaheriPre1 3 (by norm_num) ⟨0, le_rfl⟩).val = 1 := by
  norm_num [javaheriPre1]
theorem javaheriPre1_neg : (javaheriPre1 3 (by norm_num) ⟨0, le_rfl⟩).val ≠ 0 := by
  norm_num [javaheriPre1]

theorem javaheriPre2_affirm : (javaheriPre2 2 (by norm_num) ⟨2, by norm_num⟩).val = 1 / 2 := by
  norm_num [javaheriPre2]
theorem javaheriPre2_neg : (javaheriPre2 2 (by norm_num) ⟨2, by norm_num⟩).val ≠ 1 := by
  norm_num [javaheriPre2]

theorem preimagesJavaheri_affirm :
    (preimagesJavaheri 3 2 (by norm_num) (by norm_num) ⟨0, le_rfl⟩).card = 2 := by
  simp only [preimagesJavaheri]
  exact Finset.card_pair (javaheriPre1_ne_pre2 (by norm_num) (by norm_num) ⟨0, le_rfl⟩)
theorem preimagesJavaheri_neg :
    (preimagesJavaheri 3 2 (by norm_num) (by norm_num) ⟨0, le_rfl⟩).card ≠ 1 := by
  rw [preimagesJavaheri_affirm]; decide

theorem fiveCycleFinset_affirm : (1 : ℚ) ∈ fiveCycleFinset ∧ (3 / 2 : ℚ) ∈ fiveCycleFinset := by
  simp [fiveCycleFinset]
theorem fiveCycleFinset_neg : (4 : ℚ) ∉ fiveCycleFinset := by
  simp [fiveCycleFinset]; norm_num

theorem conjecture6_affirm :
    Conjecture6 → ∀ x : PosRat, ∃ t : ℕ, T^[t] x.val = 1 := fun h => h
theorem conjecture6_neg :
    ¬ (Conjecture6 ∧ ∃ x : PosRat, ∀ t : ℕ, T^[t] x.val ≠ 1) := by
  rintro ⟨hconj, x, hne⟩
  obtain ⟨t, ht⟩ := hconj x
  exact hne t ht

theorem t4_affirm : T4 1 = 4 ∧ T4 4 = 1 / 3 := ⟨T4_seven_cycle.1, T4_seven_cycle.2.1⟩
theorem t4_neg : T4 1 ≠ 3 := by rw [T4_seven_cycle.1]; norm_num

theorem mut2_affirm : mut2 1 = 3 ∧ mut2 3 = 1 / 4 := by norm_num [mut2]
theorem mut2_neg : mut2 3 ≠ T 3 := by rw [T_three]; norm_num [mut2]

/-- Negative mutant check: changing the branch threshold from `x ≤ 1` to `x < 1` sends `1` to `0`
instead of `3`, breaking the 5-cycle at the boundary `x = 1`. -/
theorem threshold_mutant_rejected :
    let mutT : ℚ → ℚ := fun x => if x < 1 then 3 * x else 1 / (x - 1)
    mutT 1 ≠ T 1 := by
  dsimp only
  rw [T_one]
  norm_num

/-! ### Hypothesis-satisfiability witnesses for 32 binder-bearing theorems in `Challenge.lean`
(for `no_one_circuit_cycle`, all hypotheses except the final `B`-run) -/

theorem Tk_pos_nonvacuous :
    ∃ (k : ℕ), ∃ (_ : 1 ≤ k), ∃ (x : ℚ), ∃ (_ : 0 < x), True :=
  ⟨3, by decide, 1, by norm_num, trivial⟩

theorem mem_preimagesTPos_nonvacuous : ∃ (_x _y : PosRat), True :=
  ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩, trivial⟩

theorem javaheriPhi_nonneg_nonvacuous :
    ∃ (a b : ℚ), ∃ (_ : 0 < a), ∃ (_ : 0 < b), ∃ (x : ℚ), ∃ (_ : 0 ≤ x), True :=
  ⟨3, 2, by norm_num, by norm_num, 1, by norm_num, trivial⟩

theorem mem_preimagesJavaheri_nonvacuous :
    ∃ (a b : ℚ), ∃ (_ : 0 < a), ∃ (_ : 0 < b), ∃ (_x _y : NonnegRat), True :=
  ⟨3, 2, by norm_num, by norm_num, ⟨0, le_rfl⟩, ⟨0, le_rfl⟩, trivial⟩

theorem B_num_den_nonvacuous : ∃ (x : ℚ), ∃ (_ : 1 < x), True :=
  ⟨2, by norm_num, trivial⟩

theorem B_coprime_nonvacuous : ∃ (x : ℚ), ∃ (_ : 1 < x), True :=
  ⟨2, by norm_num, trivial⟩

theorem flip_height_descent_nonvacuous : ∃ (x : ℚ), ∃ (_ : 1 < x), True :=
  ⟨2, by norm_num, trivial⟩

theorem flip_finite_return_nonvacuous : ∃ (x : ℚ), ∃ (_ : 1 < x), True :=
  ⟨2, by norm_num, trivial⟩

theorem no_rational_infinite_flip_orbit_nonvacuous : ∃ (x : ℚ), ∃ (_ : 1 < x), True :=
  ⟨2, by norm_num, trivial⟩

theorem real_infinite_flip_orbit_iff_phi_nonvacuous : ∃ (x : ℝ), ∃ (_ : 1 < x), True :=
  ⟨2, by norm_num, trivial⟩

theorem isCanonicalCF_contFrac_nonvacuous : ∃ (_x : ℚ), True :=
  ⟨1, trivial⟩

theorem evalCF_contFrac_nonvacuous : ∃ (x : ℚ), ∃ (_ : 0 < x), True :=
  ⟨1, by norm_num, trivial⟩

theorem flip_cf_shift_nonvacuous :
    ∃ (a₀ : ℕ) (tail : List ℕ), ∃ (_ : IsCanonicalCF (a₀ :: tail)), ∃ (_ : 1 < evalCF (a₀ :: tail)), True :=
  ⟨2, [], trivial, by norm_num [evalCF], trivial⟩

theorem matB_pow_nonvacuous : ∃ (n : ℕ), ∃ (_ : 1 ≤ n), True :=
  ⟨1, le_rfl, trivial⟩

theorem trace_matB_pow_mul_matA_pow_nonvacuous : ∃ (_m n : ℕ), ∃ (_ : 1 ≤ n), True :=
  ⟨1, 1, le_rfl, trivial⟩

theorem det_matB_pow_mul_matA_pow_nonvacuous : ∃ (_m _n : ℕ), True :=
  ⟨1, 1, trivial⟩

theorem int_eigenvalues_of_rat_fixed_point_nonvacuous :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℚ),
      ∃ (_ : (M 0 0 : ℚ) * x + (M 0 1 : ℚ) = x * ((M 1 0 : ℚ) * x + (M 1 1 : ℚ))), True :=
  ⟨!![1, 0; 0, 1], 1, by norm_num, trivial⟩

theorem no_rat_fixed_point_Bn_Am_nonvacuous :
    ∃ (m n : ℕ), ∃ (_ : 1 ≤ m), ∃ (_ : 1 ≤ n), ∃ (_x : ℚ), True :=
  ⟨1, 1, le_rfl, le_rfl, 1, trivial⟩

/-- `no_one_circuit_cycle` concludes `False`, so its final hypothesis `hB` is the negated
claim; the remaining hypotheses hold on the 5-cycle with `x = 1`, `m = 1`, `n = 4`. -/
theorem no_one_circuit_cycle_nonvacuous :
    ∃ (x : ℚ) (m n : ℕ), ∃ (_ : 1 ≤ m), ∃ (_ : 1 ≤ n), ∃ (_ : T^[m + n] x = x),
      ∃ (_ : ∀ i < m, T^[i] x ≤ 1), True :=
  ⟨1, 1, 4, le_rfl, by norm_num, T_fiveCycle_closes,
    fun i hi => by
      obtain rfl : i = 0 := by omega
      exact le_rfl,
    trivial⟩

theorem cycle_has_two_circuits_nonvacuous :
    ∃ (x : ℚ), ∃ (_ : 0 < x), ∃ (L : ℕ), ∃ (_ : 1 ≤ L), ∃ (_ : T^[L] x = x), True :=
  ⟨1, by norm_num, 5, by decide, T_fiveCycle_closes, trivial⟩

theorem T2_reaches_one_nonvacuous : ∃ (x : ℚ), ∃ (_ : 0 < x), True :=
  ⟨1, by norm_num, trivial⟩

theorem T2_unique_cycle_nonvacuous :
    ∃ (x : ℚ), ∃ (_ : 0 < x), ∃ (L : ℕ), ∃ (_ : 1 ≤ L), ∃ (_ : T2^[L] x = x), True :=
  ⟨1, by norm_num, 2, by decide, T2_two_cycle_closes, trivial⟩

theorem T2_height_bound_nonvacuous :
    ∃ (x : ℚ), ∃ (_ : 0 < x), ∃ (_ : x ≠ 1), ∃ (_t : ℕ), True :=
  ⟨2, by norm_num, by norm_num, 0, trivial⟩

theorem card_preimage_TPos_le_three_nonvacuous : ∃ (y : PosRat), ∃ (_ : y.val ≤ 3), True :=
  ⟨⟨1, by norm_num⟩, by norm_num, trivial⟩

theorem card_preimage_TPos_gt_three_nonvacuous : ∃ (y : PosRat), ∃ (_ : 3 < y.val), True :=
  ⟨⟨4, by norm_num⟩, by norm_num, trivial⟩

theorem T_no_fixed_point_nonvacuous : ∃ (x : ℚ), ∃ (_ : 0 < x), True :=
  ⟨1, by norm_num, trivial⟩

theorem javaheriPhiNonneg_fixes_zero_nonvacuous :
    ∃ (a b : ℚ), ∃ (_ : 0 < a), ∃ (_ : 0 < b), True :=
  ⟨3, 2, by norm_num, by norm_num, trivial⟩

theorem card_preimage_javaheriPhi_nonvacuous :
    ∃ (a b : ℚ), ∃ (_ : 0 < a), ∃ (_ : 0 < b), ∃ (_y : NonnegRat), True :=
  ⟨3, 2, by norm_num, by norm_num, ⟨0, le_rfl⟩, trivial⟩

theorem not_conjugate_javaheriPhi_nonvacuous :
    ∃ (a b : ℚ), ∃ (_ : 0 < a), ∃ (_ : 0 < b), True :=
  ⟨3, 2, by norm_num, by norm_num, trivial⟩

theorem card_preimage_javaheriTheta_nonvacuous : ∃ (_y : NonnegRat), True :=
  ⟨⟨0, le_rfl⟩, trivial⟩

theorem card_posRatsLeHeight_nonvacuous : ∃ (H : ℕ), ∃ (_ : 1 ≤ H), True :=
  ⟨1, le_rfl, trivial⟩

theorem unique_cycle_len_le_20_nonvacuous :
    ∃ (x : ℚ), ∃ (_ : 0 < x), ∃ (L : ℕ), ∃ (_ : 1 ≤ L), ∃ (_ : L ≤ 20), ∃ (_ : T^[L] x = x), True :=
  ⟨1, by norm_num, 5, by decide, by decide, T_fiveCycle_closes, trivial⟩

end TripleOrFlipSanity
