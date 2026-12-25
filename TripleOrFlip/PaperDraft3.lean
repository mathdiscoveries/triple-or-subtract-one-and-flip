/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.Basic
public import TripleOrFlip.FlipDescent
public import TripleOrFlip.NoOneCircuit
public import TripleOrFlip.K2Convergence
public import TripleOrFlip.NonConjugacy
public import TripleOrFlip.Conjecture
public import TripleOrFlip.Climber82457
public import TripleOrFlip.OrbitCerts
public import TripleOrFlip.Computational
public import TripleOrFlip.CycleChecker
public import TripleOrFlip.CycleShard01
public import TripleOrFlip.CycleShard02
public import TripleOrFlip.CycleShard03
public import TripleOrFlip.CycleShard04
public import TripleOrFlip.CycleShard05
public import TripleOrFlip.CycleShard06
public import TripleOrFlip.CycleExclusion


/-!
# Draft 3 Headline Theorem and Proposition Bundles for `TripleOrFlip`

Pure-kernel, 100% additive 1-to-1 theorem bundles aligning Draft 3 Theorems 1--3 and
Propositions 4--5 with the `TripleOrFlip` library (`0 sorry`, `0 native_decide`, `0 set_option`, standard 3 axioms
only). `TripleOrFlip/Verify.lean` lists the audited declarations.
-/

@[expose] public section

namespace TripleOrFlip

open scoped BigOperators

/-- **Draft 3 Theorem 1 (Flip Height Descent, Continued-Fraction Shift, and Finite Return):**
exact 1-to-1 conjunction of all three parts of Theorem 1 (`thm:flip-descent`). -/
theorem paper_thm1_flip_descent :
    (∀ {x : ℚ}, 1 < x →
      (B x).num.natAbs = x.den ∧
      (B x).den = x.num.natAbs - x.den ∧
      Nat.Coprime x.den (x.num.natAbs - x.den) ∧
      height (B x) = max x.den (x.num.natAbs - x.den) ∧
      height (B x) ≤ height x - 1 ∧
      height (B x) < height x) ∧
    (∀ {x : ℚ}, 1 < x →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ height x - 1 ∧
        0 < B^[k] x ∧ B^[k] x ≤ 1 ∧
        (∀ j < k, 1 < B^[j] x) ∧
        (∀ j ≤ k, T^[j] x = B^[j] x)) ∧
    (∀ {x : ℚ}, 1 < x → ¬ (∀ n : ℕ, 1 < B^[n] x)) ∧
    Irrational phi ∧
    (∀ {x : ℝ}, 1 < x → ((∀ n : ℕ, 1 < B_real^[n] x) ↔ x = phi)) ∧
    (∀ {x : ℚ}, 0 < x → IsCanonicalCF (contFrac x) ∧ evalCF (contFrac x) = x) ∧
    (∀ {a₀ : ℕ} {tail : List ℕ},
      IsCanonicalCF (a₀ :: tail) → 1 < evalCF (a₀ :: tail) →
      1 ≤ a₀ ∧
      (a₀ = 1 → tail ≠ [] ∧ IsCanonicalCF tail ∧
        B (evalCF (a₀ :: tail)) = evalCF tail ∧ contFrac (B (evalCF (a₀ :: tail))) = tail) ∧
      (evalCF (a₀ :: tail) = 2 → a₀ = 2 ∧ tail = [] ∧
        B (evalCF (a₀ :: tail)) = evalCF [1] ∧ contFrac (B (evalCF (a₀ :: tail))) = [1]) ∧
      (2 ≤ a₀ → evalCF (a₀ :: tail) ≠ 2 →
        IsCanonicalCF (0 :: (a₀ - 1) :: tail) ∧
        B (evalCF (a₀ :: tail)) = evalCF (0 :: (a₀ - 1) :: tail) ∧
        0 < B (evalCF (a₀ :: tail)) ∧ B (evalCF (a₀ :: tail)) < 1 ∧
        contFrac (B (evalCF (a₀ :: tail))) = 0 :: (a₀ - 1) :: tail)) := by
  refine ⟨fun hx => ?_, fun hx => flip_finite_return hx,
    fun hx => no_rational_infinite_flip_orbit hx, irrational_phi,
    fun hx => real_infinite_flip_orbit_iff_phi hx,
    fun hx => ⟨isCanonicalCF_contFrac _, evalCF_contFrac hx⟩,
    fun hcan hgt => flip_cf_shift hcan hgt⟩
  obtain ⟨hn, hd⟩ := B_num_den hx
  obtain ⟨hH, hle, hlt⟩ := flip_height_descent hx
  exact ⟨hn, hd, B_coprime hx, hH, hle, hlt⟩

/-- **Draft 3 Theorem 2 (Non-Existence of Rational One-Circuit Cycles):**
exact 1-to-1 conjunction of the Fibonacci matrix power identity, integer-eigenvalue bound,
exclusion of rational `B^n ∘ A^m` fixed points for `m, n ≥ 1` and of 1-circuits, the `≥ 2`
alternating-runs lower bound on every positive rational cycle of `T`, and the 2-circuit witness
for the 5-cycle. -/
theorem paper_thm2_no_one_circuit :
    (∀ {n : ℕ}, 1 ≤ n →
      matB ^ n = (-1 : ℤ) ^ n •
        !![(Nat.fib (n - 1) : ℤ), -(Nat.fib n : ℤ);
           -(Nat.fib n : ℤ), (Nat.fib (n + 1) : ℤ)]) ∧
    (∀ (m : ℕ) {n : ℕ}, 1 ≤ n →
      Matrix.trace (matB ^ n * matA ^ m) =
        (-1 : ℤ) ^ n * ((3 : ℤ) ^ m * (Nat.fib (n - 1) : ℤ) + (Nat.fib (n + 1) : ℤ)) ∧
      Matrix.det (matB ^ n * matA ^ m) = (-1 : ℤ) ^ n * (3 : ℤ) ^ m) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℚ),
      (M 0 0 : ℚ) * x + (M 0 1 : ℚ) = x * ((M 1 0 : ℚ) * x + (M 1 1 : ℚ)) →
      Matrix.det M ≠ 0 → |Matrix.trace M| ≤ |Matrix.det M| + 1) ∧
    (∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → ∀ x : ℚ, B^[n] (A^[m] x) ≠ x) ∧
    (∀ {x : ℚ} {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      T^[m + n] x = x →
      (∀ i < m, T^[i] x ≤ 1) →
      (∀ j < n, 1 < T^[m + j] x) → False) ∧
    (∀ {x : ℚ}, 0 < x → ∀ {L : ℕ}, 1 ≤ L → T^[L] x = x →
      2 ≤ abTransitions x L ∧ 2 ≤ baTransitions x L) ∧
    (abTransitions 1 5 = 2 ∧ baTransitions 1 5 = 2) :=
  ⟨fun hn => matB_pow hn,
   fun m _ hn => ⟨trace_matB_pow_mul_matA_pow m hn, det_matB_pow_mul_matA_pow m _⟩,
   fun M x hfix hdet => (int_eigenvalues_of_rat_fixed_point M x hfix).2.2 hdet,
   fun hm hn x => no_rat_fixed_point_Bn_Am hm hn x,
   fun hm hn hcyc hA hB => no_one_circuit_cycle hm hn hcyc hA hB,
   fun hx _ hL hcyc => cycle_has_two_circuits hx hL hcyc,
   fiveCycle_is_two_circuit⟩

/-- **Draft 3 Theorem 3 (Complete Global Convergence and Height Bound for `T_2`):**
exact 1-to-1 conjunction of every positive rational reaching `1`, uniqueness of the 2-cycle
`1 → 2 → 1` on positive rationals, the orbit height bound `H(T_2^t(x)) ≤ 2 H(x) - 2`
(`x > 0`, `x ≠ 1`), and its sharpness witness `249/499`. -/
theorem paper_thm3_k2_convergence :
    (∀ {x : ℚ}, 0 < x → ∃ t : ℕ, T2^[t] x = 1) ∧
    (T2 1 = 2 ∧ T2 2 = 1 ∧ T2^[2] 1 = 1) ∧
    (∀ {x : ℚ}, 0 < x → ∀ {L : ℕ}, 1 ≤ L → T2^[L] x = x → x = 1 ∨ x = 2) ∧
    (∀ {x : ℚ}, 0 < x → x ≠ 1 → ∀ t : ℕ, height (T2^[t] x) ≤ 2 * height x - 2) ∧
    (T2 (249 / 499) = 498 / 499 ∧
      T2 (498 / 499) = 996 / 499 ∧
      height (249 / 499) = 499 ∧
      height (T2^[2] (249 / 499)) = 996 ∧
      height (T2^[2] (249 / 499)) = 2 * height (249 / 499) - 2) :=
  ⟨fun hx => T2_reaches_one hx,
   ⟨T2_one, T2_two, T2_two_cycle_closes⟩,
   fun hx _ hL hcyc => T2_unique_cycle hx hL hcyc,
   fun hx hne => T2_height_bound hx hne,
   T2_tightness_249_499⟩

/-- **Draft 3 Proposition 4 (In-Degree Asymmetry and Non-Conjugacy to Javaheri's Map):**
exact 1-to-1 conjunction of in-degree `2` on `(0, 3]` and `1` on `(3, ∞)`, absence of positive
rational fixed points for `T`, everywhere `2`-to-`1` and fixed-point-`0` properties of
Javaheri's `φ_{a,b}` and `θ`, and non-existence of any conjugating bijection
`PosRat ≃ NonnegRat`. -/
theorem paper_prop4_non_conjugacy :
    (∀ {y : PosRat}, y.val ≤ 3 → Fintype.card {x : PosRat // TPos x = y} = 2) ∧
    (∀ {y : PosRat}, 3 < y.val → Fintype.card {x : PosRat // TPos x = y} = 1) ∧
    (∀ {x : ℚ}, 0 < x → T x ≠ x) ∧
    (∀ {a b : ℚ} (ha : 0 < a) (hb : 0 < b),
      javaheriPhiNonneg a b ha hb ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ ∧
      (∀ y : NonnegRat, Fintype.card {x : NonnegRat // javaheriPhiNonneg a b ha hb x = y} = 2) ∧
      ¬ ∃ Φ : PosRat ≃ NonnegRat, ∀ x : PosRat, Φ (TPos x) = javaheriPhiNonneg a b ha hb (Φ x)) ∧
    (javaheriThetaNonneg ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ ∧
      (∀ y : NonnegRat, Fintype.card {x : NonnegRat // javaheriThetaNonneg x = y} = 2) ∧
      ¬ ∃ Φ : PosRat ≃ NonnegRat, ∀ x : PosRat, Φ (TPos x) = javaheriThetaNonneg (Φ x)) :=
  ⟨fun hy => card_preimage_TPos_le_three hy,
   fun hy => card_preimage_TPos_gt_three hy,
   fun hx => T_no_fixed_point hx,
   fun ha hb =>
     ⟨javaheriPhiNonneg_fixes_zero ha hb,
      fun y => card_preimage_javaheriPhi ha hb y,
      not_conjugate_javaheriPhi ha hb⟩,
   ⟨javaheriThetaNonneg_fixes_zero,
    fun y => card_preimage_javaheriTheta y,
    not_conjugate_javaheriTheta⟩⟩

/-- **Draft 3 Proposition 5 (Pure-Kernel Cycle Exclusion `L ≤ 20`, Structural Witnesses, and
Exact Orbits):** exact 1-to-1 pure-kernel conjunction certifying the 5-cycle and height-ball
count `2 * ∑ φ(h) - 1` (`H ≥ 1`), the repelling real 2-cycle `x* = (1 + √13)/6` with derivative
`-(7 + √13)/6 < -1` and eigenvector identity, the sibling map 5-cycle, Conjecture 6's
equivalence with bounded heights and cycle uniqueness on positive rationals, pure-kernel
cycle uniqueness on positive rationals for all `1 ≤ L ≤ 20`, worked `T` orbits (`4/7`,
`2/7`, `5`, `1189/1549`), sharp-edge `k = 3` records (`40/469`, `901/864`), `T_4`
witnesses (7-cycle, the 40-step returns at `203/605`, the 14th iterate of `50/83`, and at
`2216/919`, and 34-digit climber `82/457`), and the 26-step return of the `mut2`
negative-mutation control. -/
theorem paper_prop5_cycles_and_witnesses :
    (T 1 = 3 ∧ T 3 = 1 / 2 ∧ T (1 / 2) = 3 / 2 ∧ T (3 / 2) = 2 ∧ T 2 = 1 ∧
      T^[5] 1 = 1 ∧ fiveCycle.Nodup) ∧
    (∀ {H : ℕ}, 1 ≤ H →
      (posRatsLeHeight H).card = 2 * (∑ h ∈ Finset.Icc 1 H, Nat.totient h) - 1) ∧
    (0 < xStar ∧ xStar < 1 ∧ 1 < 3 * xStar ∧
      T_real xStar = 3 * xStar ∧ T_real (3 * xStar) = xStar ∧ T_real^[2] xStar = xStar ∧
      HasDerivAt (fun x : ℝ => B_real (A_real x)) (-(7 + Real.sqrt 13) / 6) xStar ∧
      -(7 + Real.sqrt 13) / 6 < -1 ∧
      Matrix.mulVec !![(0 : ℝ), 1; 3, -1] ![xStar, 1] = (1 / xStar) • ![xStar, 1]) ∧
    (siblingT 1 = 2 ∧ siblingT 2 = 1 / 3 ∧ siblingT (1 / 3) = 2 / 3 ∧
      siblingT (2 / 3) = 4 / 3 ∧ siblingT (4 / 3) = 1 ∧
      siblingT^[5] 1 = 1 ∧ siblingFiveCycle.Nodup) ∧
    (Conjecture6 ↔
      (∀ x : PosRat, ∃ M : ℕ, ∀ t : ℕ, height (T^[t] x.val) ≤ M) ∧
      (∀ x : PosRat, ∀ n : ℕ, 0 < n → T^[n] x.val = x.val → x.val ∈ fiveCycleFinset)) ∧
    (∀ {x : ℚ}, 0 < x → ∀ {L : ℕ}, 1 ≤ L → L ≤ 20 → T^[L] x = x → x ∈ fiveCycleFinset) ∧
    (T^[6] (4 / 7) = 1 ∧ (∀ i ≤ 6, height (T^[i] (4 / 7)) ≤ 12) ∧
      height (T^[1] (4 / 7)) = 12 ∧
      ((Finset.range 6).filter (fun i => T^[i] (4 / 7) ≤ 1 ∧ 3 ∣ (T^[i] (4 / 7)).den)).card = 1) ∧
    (T^[9] (2 / 7) = 1 ∧ (∀ i ≤ 9, height (T^[i] (2 / 7)) ≤ 21) ∧
      height (T^[4] (2 / 7)) = 21 ∧
      ((Finset.range 9).filter (fun i => T^[i] (2 / 7) ≤ 1 ∧ 3 ∣ (T^[i] (2 / 7)).den)).card = 2) ∧
    (T^[17] 5 = 1 ∧ (∀ i ≤ 17, height (T^[i] 5) ≤ 24) ∧
      height (T^[11] 5) = 24 ∧
      ((Finset.range 17).filter (fun i => T^[i] 5 ≤ 1 ∧ 3 ∣ (T^[i] 5).den)).card = 2) ∧
    (contFrac (1189 / 1549) = [0, 1, 3, 3, 3, 3, 3, 3] ∧
      T^[103] (1189 / 1549) = 1 ∧
      (∀ i ≤ 103, height (T^[i] (1189 / 1549)) ≤ 2433927) ∧
      height (T^[51] (1189 / 1549)) = 2433927 ∧
      ((Finset.range 103).filter (fun i =>
        T^[i] (1189 / 1549) ≤ 1 ∧ 3 ∣ (T^[i] (1189 / 1549)).den)).card = 10) ∧
    (T^[134] (40 / 469) = 1 ∧ (∀ i ≤ 134, height (T^[i] (40 / 469)) ≤ 202929) ∧
      height (T^[43] (40 / 469)) = 202929) ∧
    (T^[181] (901 / 864) = 1 ∧ (∀ i ≤ 181, height (T^[i] (901 / 864)) ≤ 8952) ∧
      height (T^[87] (901 / 864)) = 8952) ∧
    (T4 1 = 4 ∧ T4 4 = 1 / 3 ∧ T4 (1 / 3) = 4 / 3 ∧ T4 (4 / 3) = 3 ∧
      T4 3 = 1 / 2 ∧ T4 (1 / 2) = 2 ∧ T4 2 = 1 ∧ T4^[7] 1 = 1 ∧
      ([1, 4, 1 / 3, 4 / 3, 3, 1 / 2, 2] : List ℚ).Nodup) ∧
    (T4^[40] (203 / 605) = 203 / 605 ∧ (∀ t : ℕ, T4^[t] (203 / 605) ≠ 1) ∧
      (∀ t : ℕ, 203 / 605 ≤ T4^[t] (203 / 605)) ∧
      (∀ t : ℕ, height (T4^[t] (203 / 605)) ≤ 1012) ∧ T4^[14] (50 / 83) = 203 / 605) ∧
    (T4^[40] (2216 / 919) = 2216 / 919 ∧ (∀ t : ℕ, T4^[t] (2216 / 919) ≠ 1) ∧
      (∀ t : ℕ, 1109 / 3309 ≤ T4^[t] (2216 / 919)) ∧
      (∀ t : ℕ, height (T4^[t] (2216 / 919)) ≤ 11236)) ∧
    (height (T4^[5943] (82 / 457)) = 5931884444394170888628060627757172 ∧
      T4^[12084] (82 / 457) = 1) ∧
    (mut2^[2] (25 / 41) = 41 / 68 ∧ mut2^[26] (41 / 68) = 41 / 68 ∧
      mut2^[18] (41 / 68) = 28 / 327 ∧ (∀ t : ℕ, 28 / 327 ≤ mut2^[t] (41 / 68)) ∧
      (∀ t : ℕ, mut2^[t] (25 / 41) ≠ 1)) :=
  ⟨⟨T_one, T_three, T_half, T_three_halves, T_two, T_fiveCycle_closes, fiveCycle_nodup⟩,
   fun hH => card_posRatsLeHeight hH,
   ⟨xStar_pos, xStar_lt_one, three_mul_xStar_gt_one, T_real_xStar, T_real_three_xStar,
    T_real_two_cycle_xStar, hasDerivAt_BA_xStar, xStar_multiplier_lt_neg_one, matBA_eigenvector_xStar⟩,
   ⟨siblingT_fiveCycle.1, siblingT_fiveCycle.2.1, siblingT_fiveCycle.2.2.1,
    siblingT_fiveCycle.2.2.2.1, siblingT_fiveCycle.2.2.2.2,
    siblingT_fiveCycle_closes, siblingFiveCycle_nodup⟩,
   conjecture6_iff_bounded_and_unique_cycle,
   fun hx _ hL1 hL20 hcyc => unique_cycle_len_le_20 hx hL1 hL20 hcyc,
   worked_orbit_4_7,
   worked_orbit_2_7,
   worked_orbit_5,
   worked_orbit_1189_1549,
   record_orbit_40_469,
   record_orbit_901_864,
   T4_seven_cycle,
   T4_extra_40_cycle_203_605,
   T4_extra_40_cycle_2216_919,
   T4_record_climber_82_457,
   mut2_extra_26_cycle_25_41⟩

end TripleOrFlip
