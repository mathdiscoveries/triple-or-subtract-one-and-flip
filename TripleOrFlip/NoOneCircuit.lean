/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.Basic
public import TripleOrFlip.FlipDescent
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Theorem 2: Non-Existence of Rational One-Circuit Cycles

Formalizes Theorem 2 (`thm_no_one_circuit`) in full:
- Integer projective matrices `matA = [[3, 0], [0, 1]]` and `matB = [[0, 1], [1, -1]]`.
- Exact Fibonacci power formula `matB ^ n = (-1)^n • [[F_{n-1}, -F_n], [-F_n, F_{n+1}]]`
  for all `n ≥ 1`, and exact trace/determinant of `matB ^ n * matA ^ m`.
- Integer-eigenvalue theorem: any `2 × 2` integer matrix `M` with `det M ≠ 0` admitting a
  rational projective fixed point has square discriminant `tr(M)^2 - 4 det(M)`, integer
  eigenvalues `λ₁, λ₂`, and `|tr(M)| ≤ |det(M)| + 1`.
- Complete exclusion of rational fixed points of `B^[n] ∘ A^[m]` for all `m, n ≥ 1` and all
  `x : ℚ` (Case `n ≥ 2`: `|tr M| ≥ 3^m + 2 > 3^m + 1`; Case `n = 1`: `u(u + 1) = 3^m`
  contradicts parity).
- On positive rationals, `T` has no pure-`A`, pure-`B`, or 1-circuit cycle. Every positive
  rational periodic orbit has at least two `A → B` and two `B → A` transitions, hence at least
  two maximal runs of each branch.
-/

@[expose] public section

namespace TripleOrFlip

/-! ### Projective integer matrices and Fibonacci power identity -/

/-- Projective integer matrix for `A(x) = 3x`. -/
def matA : Matrix (Fin 2) (Fin 2) ℤ := !![3, 0; 0, 1]

/-- Projective integer matrix for `B(x) = 1/(x - 1)`. -/
def matB : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -1]

/-- Rational Möbius action of a `2 × 2` integer matrix. -/
def mobius (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℚ) : ℚ :=
  ((M 0 0 : ℚ) * x + (M 0 1 : ℚ)) / ((M 1 0 : ℚ) * x + (M 1 1 : ℚ))

theorem det_matA : Matrix.det matA = 3 := by
  simp [matA, Matrix.det_fin_two]

theorem det_matB : Matrix.det matB = -1 := by
  simp [matB, Matrix.det_fin_two]

theorem matA_pow (m : ℕ) : matA ^ m = !![(3 : ℤ) ^ m, 0; 0, 1] := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matA, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

/-- Exact Fibonacci formula for `matB ^ n` (`n ≥ 1`):
`matB ^ n = (-1)^n • [[F_{n-1}, -F_n], [-F_n, F_{n+1}]]`. -/
theorem matB_pow {n : ℕ} (hn : 1 ≤ n) :
    matB ^ n = (-1 : ℤ) ^ n •
      !![(Nat.fib (n - 1) : ℤ), -(Nat.fib n : ℤ);
         -(Nat.fib n : ℤ), (Nat.fib (n + 1) : ℤ)] := by
  induction n, hn using Nat.le_induction with
  | base =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matB]
  | succ k hk ih =>
    rw [pow_succ', ih, Matrix.mul_smul]
    have hfib1 : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      simpa using Nat.fib_add_two (n := m)
    have hfib2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) :=
      Nat.fib_add_two (n := k)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matB, pow_succ, hfib1, hfib2] <;> ring

/-- Exact entries of `M = matB ^ n * matA ^ m` for `n ≥ 1`. -/
theorem matB_pow_mul_matA_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    matB ^ n * matA ^ m = (-1 : ℤ) ^ n •
      !![(3 : ℤ) ^ m * (Nat.fib (n - 1) : ℤ), -(Nat.fib n : ℤ);
         -(3 : ℤ) ^ m * (Nat.fib n : ℤ), (Nat.fib (n + 1) : ℤ)] := by
  rw [matB_pow hn, matA_pow m, Matrix.smul_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;> ring

theorem trace_matB_pow_mul_matA_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Matrix.trace (matB ^ n * matA ^ m) =
      (-1 : ℤ) ^ n * ((3 : ℤ) ^ m * (Nat.fib (n - 1) : ℤ) + (Nat.fib (n + 1) : ℤ)) := by
  rw [matB_pow_mul_matA_pow m hn]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

theorem det_matB_pow_mul_matA_pow (m n : ℕ) :
    Matrix.det (matB ^ n * matA ^ m) = (-1 : ℤ) ^ n * (3 : ℤ) ^ m := by
  rw [Matrix.det_mul, Matrix.det_pow, Matrix.det_pow, det_matB, det_matA]

/-! ### Integer-eigenvalue bound for `2 × 2` integer matrices with a rational fixed point -/

/-- If a `2 × 2` integer matrix `M` has a rational projective fixed point
`(a * x + b) = x * (c * x + d)`, then its discriminant `tr(M)^2 - 4 det(M)` is a perfect
integer square, `M` has integer eigenvalues `λ₁, λ₂`, and when `det M ≠ 0`,
`|tr(M)| ≤ |det(M)| + 1`. -/
theorem int_eigenvalues_of_rat_fixed_point (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℚ)
    (hfix : (M 0 0 : ℚ) * x + (M 0 1 : ℚ) = x * ((M 1 0 : ℚ) * x + (M 1 1 : ℚ))) :
    (∃ r : ℤ, r ^ 2 = (Matrix.trace M) ^ 2 - 4 * Matrix.det M) ∧
    (∃ lam1 lam2 : ℤ, lam1 + lam2 = Matrix.trace M ∧ lam1 * lam2 = Matrix.det M) ∧
    (Matrix.det M ≠ 0 → |Matrix.trace M| ≤ |Matrix.det M| + 1) := by
  set a : ℤ := M 0 0
  set b : ℤ := M 0 1
  set c : ℤ := M 1 0
  set d : ℤ := M 1 1
  have htr : Matrix.trace M = a + d := by
    simp [a, d, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hdet : Matrix.det M = a * d - b * c := by
    simp [a, b, c, d, Matrix.det_fin_two]
  set p : ℤ := x.num
  set q : ℤ := (x.den : ℤ)
  have hqpos : (0 : ℤ) < q := Nat.cast_pos.mpr x.den_pos
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
  have hx : x = (p : ℚ) / (q : ℚ) := (Rat.num_div_den x).symm
  have hquadQ : (c : ℚ) * (p : ℚ) ^ 2 + ((d : ℚ) - (a : ℚ)) * (p : ℚ) * (q : ℚ) -
      (b : ℚ) * (q : ℚ) ^ 2 = 0 := by
    rw [hx] at hfix
    field_simp at hfix
    linarith
  have hquad : c * p ^ 2 + (d - a) * p * q - b * q ^ 2 = 0 := by
    exact_mod_cast hquadQ
  set s : ℤ := 2 * c * p + (d - a) * q
  set Δ : ℤ := (a + d) ^ 2 - 4 * (a * d - b * c)
  have hsq : s ^ 2 = Δ * q ^ 2 := by
    have h1 : s ^ 2 - Δ * q ^ 2 = 4 * c * (c * p ^ 2 + (d - a) * p * q - b * q ^ 2) := by
      simp only [s, Δ]; ring
    rw [hquad, mul_zero] at h1
    linarith
  have hdvd_sq : q ^ 2 ∣ s ^ 2 := ⟨Δ, by linarith⟩
  have hdvd_nat : x.den ^ 2 ∣ s.natAbs ^ 2 := by
    have hcast : ((x.den ^ 2 : ℕ) : ℤ) ∣ ((s.natAbs ^ 2 : ℕ) : ℤ) := by
      simpa [q, sq, Int.natAbs_mul_self] using hdvd_sq
    exact Int.ofNat_dvd.mp hcast
  have hdvd_n : x.den ∣ s.natAbs := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd_nat
  have hdvd : q ∣ s := by
    have h1 : q ∣ (s.natAbs : ℤ) := Int.ofNat_dvd.mpr hdvd_n
    exact (Int.dvd_natAbs).mp h1
  obtain ⟨r, hr⟩ := hdvd
  have hr2 : r ^ 2 = Δ := by
    have hmul : q ^ 2 * r ^ 2 = q ^ 2 * Δ := by
      calc q ^ 2 * r ^ 2 = (q * r) ^ 2 := by ring
        _ = s ^ 2 := by rw [← hr]
        _ = Δ * q ^ 2 := hsq
        _ = q ^ 2 * Δ := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hqpos)) hmul
  have hdisc : r ^ 2 = (Matrix.trace M) ^ 2 - 4 * Matrix.det M := by
    rw [htr, hdet]; exact hr2
  have hpar : (2 : ℤ) ∣ (a + d + r) := by
    have hev : (a + d + r) * (a + d - r) = 4 * (a * d - b * c) := by
      have : (a + d) ^ 2 - r ^ 2 = 4 * (a * d - b * c) := by
        rw [hr2]; simp only [Δ]; ring
      linarith
    have h2 : (2 : ℤ) ∣ (a + d + r) * (a + d - r) := ⟨2 * (a * d - b * c), by linarith⟩
    have hdiff : (a + d + r) - (a + d - r) = 2 * r := by ring
    rcases Int.even_or_odd (a + d + r) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by linarith⟩
    · exfalso
      have hodd2 : (a + d - r) = 2 * (k - r) + 1 := by linarith
      have hmul : (a + d + r) * (a + d - r) = 2 * (2 * k * (k - r) + k + (k - r)) + 1 := by
        rw [hk, hodd2]; ring
      omega
  obtain ⟨lam1, hlam1⟩ := hpar
  set lam2 : ℤ := (a + d) - lam1
  have hsum : lam1 + lam2 = Matrix.trace M := by
    rw [htr]; simp only [lam2]; ring
  have hprod : lam1 * lam2 = Matrix.det M := by
    rw [hdet]
    have h1 : 2 * lam1 = a + d + r := by linarith
    have h2 : 2 * lam2 = a + d - r := by simp only [lam2]; linarith
    have h4 : 4 * (lam1 * lam2) = 4 * (a * d - b * c) := by
      calc 4 * (lam1 * lam2) = (2 * lam1) * (2 * lam2) := by ring
        _ = (a + d + r) * (a + d - r) := by rw [h1, h2]
        _ = (a + d) ^ 2 - r ^ 2 := by ring
        _ = 4 * (a * d - b * c) := by rw [hr2]; simp only [Δ]; ring
    linarith
  refine ⟨⟨r, hdisc⟩, ⟨lam1, lam2, hsum, hprod⟩, ?_⟩
  intro hdet_ne
  have h1ne : lam1 ≠ 0 := fun h => hdet_ne (by rw [← hprod, h, zero_mul])
  have h2ne : lam2 ≠ 0 := fun h => hdet_ne (by rw [← hprod, h, mul_zero])
  have h1ge : (1 : ℤ) ≤ |lam1| := by
    have := abs_pos.mpr h1ne; omega
  have h2ge : (1 : ℤ) ≤ |lam2| := by
    have := abs_pos.mpr h2ne; omega
  have hnonneg : 0 ≤ (|lam1| - 1) * (|lam2| - 1) :=
    mul_nonneg (sub_nonneg.mpr h1ge) (sub_nonneg.mpr h2ge)
  have htri : |lam1 + lam2| ≤ |lam1| + |lam2| := abs_add_le lam1 lam2
  have habs_prod : |lam1 * lam2| = |lam1| * |lam2| := abs_mul lam1 lam2
  rw [← hsum, ← hprod, habs_prod]
  nlinarith

/-! ### Exclusion of `B^n ∘ A^m` rational fixed points -/

theorem mat_no_rat_fixed_point_Bn_Am {m n : ℕ} (_hm : 1 ≤ m) (hn : 1 ≤ n) (x : ℚ) :
    let M := matB ^ n * matA ^ m
    (M 0 0 : ℚ) * x + (M 0 1 : ℚ) ≠ x * ((M 1 0 : ℚ) * x + (M 1 1 : ℚ)) := by
  intro M hfix
  obtain ⟨⟨r, hr⟩, _, hbd⟩ := int_eigenvalues_of_rat_fixed_point M x hfix
  have htr : Matrix.trace M =
      (-1 : ℤ) ^ n * ((3 : ℤ) ^ m * (Nat.fib (n - 1) : ℤ) + (Nat.fib (n + 1) : ℤ)) :=
    trace_matB_pow_mul_matA_pow m hn
  have hdet : Matrix.det M = (-1 : ℤ) ^ n * (3 : ℤ) ^ m :=
    det_matB_pow_mul_matA_pow m n
  have hdet_ne : Matrix.det M ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero n (by decide)) (pow_ne_zero m (by decide))
  by_cases hn2 : 2 ≤ n
  · -- Case 1: n ≥ 2 -> |tr M| ≥ 3^m + 2 > 3^m + 1 = |det M| + 1
    have htr_le := hbd hdet_ne
    have hF1 : 1 ≤ Nat.fib (n - 1) := by
      have h0 : 1 ≤ Nat.fib 1 := by decide
      exact le_trans h0 (Nat.fib_mono (show 1 ≤ n - 1 by omega))
    have hF3 : 2 ≤ Nat.fib (n + 1) := by
      have h0 : 2 ≤ Nat.fib 3 := by decide
      exact le_trans h0 (Nat.fib_mono (show 3 ≤ n + 1 by omega))
    have h3pos : (0 : ℤ) < (3 : ℤ) ^ m := by positivity
    have htr_nonneg : (0 : ℤ) ≤ (3 : ℤ) ^ m * (Nat.fib (n - 1) : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      positivity
    have habs_sgn : |(-1 : ℤ) ^ n| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have habs_tr : |Matrix.trace M| = (3 : ℤ) ^ m * (Nat.fib (n - 1) : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      rw [htr, abs_mul, habs_sgn, one_mul, abs_of_nonneg htr_nonneg]
    have habs_det : |Matrix.det M| = (3 : ℤ) ^ m := by
      rw [hdet, abs_mul, habs_sgn, one_mul, abs_of_pos h3pos]
    rw [habs_tr, habs_det] at htr_le
    have hF1Z : (1 : ℤ) ≤ (Nat.fib (n - 1) : ℤ) := by exact_mod_cast hF1
    have hF3Z : (2 : ℤ) ≤ (Nat.fib (n + 1) : ℤ) := by exact_mod_cast hF3
    nlinarith
  · -- Case 2: n = 1 -> r^2 = 1 + 4 * 3^m -> u(u + 1) = 3^m, parity contradiction
    have hn1 : n = 1 := by omega
    subst hn1
    have htr1 : Matrix.trace M = -1 := by
      rw [htr]; norm_num
    have hdet1 : Matrix.det M = -(3 : ℤ) ^ m := by
      rw [hdet]; ring
    rw [htr1, hdet1] at hr
    norm_num at hr
    have hr_nat : r.natAbs ^ 2 = 1 + 4 * 3 ^ m := by
      have hcast : ((r.natAbs ^ 2 : ℕ) : ℤ) = ((1 + 4 * 3 ^ m : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, hr]
      exact_mod_cast hcast
    have hodd_r : r.natAbs % 2 = 1 := by
      by_contra h
      have hev : r.natAbs % 2 = 0 := by omega
      have hmod : (r.natAbs ^ 2) % 2 = 0 := by
        rw [sq, Nat.mul_mod, hev]
      rw [hr_nat] at hmod
      omega
    set u : ℕ := r.natAbs / 2
    have hr_eq : r.natAbs = 2 * u + 1 := by omega
    have hu_mul : u * (u + 1) = 3 ^ m := by
      rw [hr_eq] at hr_nat
      have : 4 * (u * (u + 1)) + 1 = 1 + 4 * 3 ^ m := by linarith
      omega
    have heven_lhs : 2 ∣ u * (u + 1) := by
      rcases Nat.even_or_odd u with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (u + 1), by rw [hk]; ring⟩
      · exact ⟨u * (k + 1), by rw [hk]; ring⟩
    have hodd_rhs : ¬ 2 ∣ 3 ^ m := by
      intro hdvd
      have hp : Nat.Prime 2 := Nat.prime_two
      have h23 : 2 ∣ 3 := hp.dvd_of_dvd_pow hdvd
      omega
    rw [hu_mul] at heven_lhs
    exact hodd_rhs heven_lhs

theorem A_iterate (m : ℕ) (x : ℚ) : A^[m] x = (3 : ℚ) ^ m * x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, A, pow_succ]
    ring

private theorem B_iterate_le_zero {y : ℚ} (hy : y ≤ 0) (k : ℕ) : B^[k] y ≤ 0 := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold B
    have hneg : B^[k] y - 1 < 0 := by linarith
    exact le_of_lt (div_neg_of_pos_of_neg zero_lt_one hneg)

private theorem B_iterate_one_le_zero {k : ℕ} (hk : 1 ≤ k) : B^[k] 1 ≤ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [Function.iterate_succ_apply]
  have hB1 : B 1 = 0 := by simp [B]
  rw [hB1]
  exact B_iterate_le_zero le_rfl j

/-- Along a non-pole trajectory of `B`, `B^[n] y` equals the Möbius action of `matB ^ n`. -/
theorem B_iterate_eq_mobius (n : ℕ) (y : ℚ) (hnp : ∀ j < n, B^[j] y ≠ 1) :
    ((matB ^ n) 1 0 : ℚ) * y + ((matB ^ n) 1 1 : ℚ) ≠ 0 ∧
    B^[n] y = mobius (matB ^ n) y := by
  induction n with
  | zero =>
    simp [mobius]
  | succ n ih =>
    have hnp' : ∀ j < n, B^[j] y ≠ 1 := fun j hj => hnp j (Nat.lt_succ_of_lt hj)
    obtain ⟨hv, hBn⟩ := ih hnp'
    have hne1 : B^[n] y ≠ 1 := hnp n (Nat.lt_succ_self n)
    set M := matB ^ n
    set u : ℚ := (M 0 0 : ℚ) * y + (M 0 1 : ℚ)
    set v : ℚ := (M 1 0 : ℚ) * y + (M 1 1 : ℚ)
    have huv : B^[n] y = u / v := hBn
    have huv_ne : u - v ≠ 0 := by
      intro h0
      apply hne1
      rw [huv, div_eq_one_iff_eq hv]
      linarith
    have hrow0 : ((matB ^ (n + 1)) 0 0 : ℚ) * y + ((matB ^ (n + 1)) 0 1 : ℚ) = v := by
      rw [pow_succ']
      simp only [matB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, M, v]
      push_cast; ring
    have hrow1 : ((matB ^ (n + 1)) 1 0 : ℚ) * y + ((matB ^ (n + 1)) 1 1 : ℚ) = u - v := by
      rw [pow_succ']
      simp only [matB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, M, u, v]
      push_cast; ring
    refine ⟨by rw [hrow1]; exact huv_ne, ?_⟩
    rw [Function.iterate_succ_apply', huv, mobius, hrow0, hrow1, B]
    field_simp

/-- Theorem 2 (exact fixed-point form): for all `m, n ≥ 1` and ALL `x : ℚ`
(not even needing `x > 0`), `B^[n] (A^[m] x) ≠ x`. -/
theorem no_rat_fixed_point_Bn_Am {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x : ℚ) :
    B^[n] (A^[m] x) ≠ x := by
  intro hfix
  by_cases hpole : ∃ j < n, B^[j] (A^[m] x) = 1
  · rcases hpole with ⟨j, hjn, hj1⟩
    have hsplit : B^[n] (A^[m] x) = B^[n - j] (B^[j] (A^[m] x)) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hjn)]
    have hx_le : x ≤ 0 := by
      rw [← hfix, hsplit, hj1]
      exact B_iterate_one_le_zero (by omega)
    have hAm_le : A^[m] x ≤ 0 := by
      rw [A_iterate]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hx_le
    have hBj_le : B^[j] (A^[m] x) ≤ 0 := B_iterate_le_zero hAm_le j
    linarith
  · push Not at hpole
    obtain ⟨hden, hmob⟩ := B_iterate_eq_mobius n (A^[m] x) hpole
    rw [A_iterate] at hden hmob hfix
    have hEq : x = mobius (matB ^ n) ((3 : ℚ) ^ m * x) := hfix.symm.trans hmob
    set M := matB ^ n * matA ^ m
    have hM00 : (M 0 0 : ℚ) = ((matB ^ n) 0 0 : ℚ) * (3 : ℚ) ^ m := by
      simp [M, matA_pow, Matrix.mul_apply, Fin.sum_univ_two]
    have hM01 : (M 0 1 : ℚ) = ((matB ^ n) 0 1 : ℚ) := by
      simp [M, matA_pow, Matrix.mul_apply, Fin.sum_univ_two]
    have hM10 : (M 1 0 : ℚ) = ((matB ^ n) 1 0 : ℚ) * (3 : ℚ) ^ m := by
      simp [M, matA_pow, Matrix.mul_apply, Fin.sum_univ_two]
    have hM11 : (M 1 1 : ℚ) = ((matB ^ n) 1 1 : ℚ) := by
      simp [M, matA_pow, Matrix.mul_apply, Fin.sum_univ_two]
    have hnum_eq : (M 0 0 : ℚ) * x + (M 0 1 : ℚ) =
        ((matB ^ n) 0 0 : ℚ) * ((3 : ℚ) ^ m * x) + ((matB ^ n) 0 1 : ℚ) := by
      rw [hM00, hM01]; ring
    have hden_eq : (M 1 0 : ℚ) * x + (M 1 1 : ℚ) =
        ((matB ^ n) 1 0 : ℚ) * ((3 : ℚ) ^ m * x) + ((matB ^ n) 1 1 : ℚ) := by
      rw [hM10, hM11]; ring
    have hMfix : (M 0 0 : ℚ) * x + (M 0 1 : ℚ) = x * ((M 1 0 : ℚ) * x + (M 1 1 : ℚ)) := by
      rw [hnum_eq, hden_eq]
      unfold mobius at hEq
      have hmul := (eq_div_iff hden).mp hEq
      linarith
    exact mat_no_rat_fixed_point_Bn_Am hm hn x hMfix

/-! ### Full dynamical corollary: cyclic itineraries and ≥ 2 circuits -/

/-- Branch taken by `T` at a point: `.A` (`x ≤ 1`) or `.B` (`x > 1`). -/
inductive Branch : Type where
  | A : Branch
  | B : Branch
  deriving DecidableEq, Repr, BEq

/-- The branch taken by `T` at `x : ℚ`. -/
def branchOf (x : ℚ) : Branch :=
  if x ≤ 1 then .A else .B

theorem branchOf_eq_A_iff (x : ℚ) : branchOf x = .A ↔ x ≤ 1 := by
  unfold branchOf; split_ifs with h <;> simp [h]

theorem branchOf_eq_B_iff (x : ℚ) : branchOf x = .B ↔ 1 < x := by
  unfold branchOf
  split_ifs with h
  · simp [not_lt.mpr h]
  · simp [lt_of_not_ge h]

theorem T_iterate_eq_A_iterate {x : ℚ} {m : ℕ} (hA : ∀ i < m, T^[i] x ≤ 1) :
    T^[m] x = A^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hprev : T^[m] x = A^[m] x := ih (fun i hi => hA i (Nat.lt_succ_of_lt hi))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      T_of_le_one (hA m (Nat.lt_succ_self m)), hprev]

theorem T_iterate_eq_B_iterate {x : ℚ} {n : ℕ} (hB : ∀ j < n, 1 < T^[j] x) :
    T^[n] x = B^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : T^[n] x = B^[n] x := ih (fun j hj => hB j (Nat.lt_succ_of_lt hj))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      T_of_gt_one (hB n (Nat.lt_succ_self n)), hprev]

/-- No positive rational cycle of `T` consists purely of `A` steps. -/
theorem no_pure_A_cycle {x : ℚ} (hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hcyc : T^[L] x = x) :
    ∃ i < L, branchOf (T^[i] x) = .B := by
  by_contra h
  push Not at h
  have hA : ∀ i < L, T^[i] x ≤ 1 := by
    intro i hi
    have hne := h i hi
    cases hb : branchOf (T^[i] x) with
    | A => exact (branchOf_eq_A_iff _).mp hb
    | B => exact absurd hb hne
  have hT : T^[L] x = (3 : ℚ) ^ L * x := by
    rw [T_iterate_eq_A_iterate hA, A_iterate]
  rw [hcyc] at hT
  have hpow : (1 : ℚ) < (3 : ℚ) ^ L := by
    have : (3 : ℚ) ^ 1 ≤ (3 : ℚ) ^ L := pow_le_pow_right₀ (by norm_num) hL
    linarith
  nlinarith

/-- No positive rational cycle of `T` consists purely of `B` steps. -/
theorem no_pure_B_cycle {x : ℚ} (_hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hcyc : T^[L] x = x) :
    ∃ i < L, branchOf (T^[i] x) = .A := by
  by_contra h
  push Not at h
  have hB : ∀ i < L, 1 < T^[i] x := by
    intro i hi
    have hne := h i hi
    cases hb : branchOf (T^[i] x) with
    | A => exact absurd hb hne
    | B => exact (branchOf_eq_B_iff _).mp hb
  have hdesc : ∀ k ≤ L, 1 ≤ k → height (T^[k] x) < height x := by
    intro k hkL hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      have hx1 : 1 < x := by simpa using hB 0 (by omega)
      rw [Function.iterate_one, T_of_gt_one hx1]
      exact (flip_height_descent hx1).2.2
    | succ k hk1 ih =>
      have hstep_gt : 1 < T^[k] x := hB k (by omega)
      have hlt1 : height (T^[k + 1] x) < height (T^[k] x) := by
        rw [Function.iterate_succ_apply', T_of_gt_one hstep_gt]
        exact (flip_height_descent hstep_gt).2.2
      exact lt_trans hlt1 (ih (by omega))
  have hlt := hdesc L le_rfl hL
  rw [hcyc] at hlt
  exact lt_irrefl _ hlt

/-- No rational cycle of `T` is a 1-circuit (`m` consecutive `A` steps then `n` consecutive `B` steps). -/
theorem no_one_circuit_cycle {x : ℚ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcyc : T^[m + n] x = x)
    (hA : ∀ i < m, T^[i] x ≤ 1)
    (hB : ∀ j < n, 1 < T^[m + j] x) : False := by
  have h1 : T^[m] x = A^[m] x := T_iterate_eq_A_iterate hA
  have hB' : ∀ j < n, 1 < T^[j] (T^[m] x) := by
    intro j hj
    rw [← Function.iterate_add_apply, add_comm]
    exact hB j hj
  have h2 : T^[n] (T^[m] x) = B^[n] (T^[m] x) := T_iterate_eq_B_iterate hB'
  have h3 : B^[n] (A^[m] x) = x := by
    rw [← h1, ← h2, ← Function.iterate_add_apply, add_comm]
    exact hcyc
  exact no_rat_fixed_point_Bn_Am hm hn x h3

/-- Number of `A → B` transitions around a periodic orbit of length `L` starting at `x`. -/
def abTransitions (x : ℚ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun i =>
    branchOf (T^[i] x) = .A ∧ branchOf (T^[(i + 1) % L] x) = .B)).card

/-- Number of `B → A` transitions around a periodic orbit of length `L` starting at `x`. -/
def baTransitions (x : ℚ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun i =>
    branchOf (T^[i] x) = .B ∧ branchOf (T^[(i + 1) % L] x) = .A)).card

private theorem iterate_mod_eq {x : ℚ} {L : ℕ} (_hL : 0 < L) (hcyc : T^[L] x = x) (k : ℕ) :
    T^[k] x = T^[k % L] x := by
  have hdiv : k = k % L + L * (k / L) := by
    have := Nat.div_add_mod k L; omega
  conv_lhs => rw [hdiv, Function.iterate_add_apply]
  have hmul : ∀ q, T^[L * q] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
  rw [hmul]

private theorem exists_transition_between {f : ℕ → Branch} {a b : ℕ}
    (hab : a < b) (ha : f a = .A) (hb : f b = .B) :
    ∃ k, a ≤ k ∧ k < b ∧ f k = .A ∧ f (k + 1) = .B := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases hfb : f b with
    | A => exact ⟨b, by omega, Nat.lt_succ_self b, hfb, hb⟩
    | B =>
      have hab' : a < b := by
        by_contra hle
        have : a = b := by omega
        subst this; rw [ha] at hfb; exact Branch.noConfusion hfb
      obtain ⟨k, h1, h2, h3, h4⟩ := ih hab' hfb
      exact ⟨k, h1, Nat.lt_succ_of_lt h2, h3, h4⟩

private theorem exists_ba_transition_between {f : ℕ → Branch} {a b : ℕ}
    (hab : a < b) (ha : f a = .B) (hb : f b = .A) :
    ∃ k, a ≤ k ∧ k < b ∧ f k = .B ∧ f (k + 1) = .A := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases hfb : f b with
    | B => exact ⟨b, by omega, Nat.lt_succ_self b, hfb, hb⟩
    | A =>
      have hab' : a < b := by
        by_contra hle
        have : a = b := by omega
        subst this; rw [ha] at hfb; exact Branch.noConfusion hfb
      obtain ⟨k, h1, h2, h3, h4⟩ := ih hab' hfb
      exact ⟨k, h1, Nat.lt_succ_of_lt h2, h3, h4⟩

private theorem abTransitions_shift {x : ℚ} {L : ℕ} (hL : 0 < L) (hcyc : T^[L] x = x) (s : ℕ) :
    abTransitions (T^[s] x) L = abTransitions x L := by
  unfold abTransitions
  apply Finset.card_bij (fun i _ => (i + s) % L)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.mod_lt _ hL, ?_, ?_⟩
    · rw [← iterate_mod_eq hL hcyc (i + s), Function.iterate_add_apply]
      exact hi.2.1
    · have h1 : ((i + s) % L + 1) % L = ((i + 1) % L + s) % L := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; omega
      rw [h1, ← iterate_mod_eq hL hcyc ((i + 1) % L + s), Function.iterate_add_apply]
      exact hi.2.2
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hmod : i % L = j % L := by
      have : (i + s) % L = (j + s) % L := hij
      have hsub : ((i + s) + (L - s % L)) % L = ((j + s) + (L - s % L)) % L := by
        rw [Nat.add_mod, this, ← Nat.add_mod]
      have hlt : s % L < L := Nat.mod_lt s hL
      have hdiv := Nat.div_add_mod s L
      have hS : s + (L - s % L) = L * (s / L + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      have hs1 : (i + s + (L - s % L)) % L = i % L := by
        rw [Nat.add_assoc, hS, Nat.add_mul_mod_self_left]
      have hs2 : (j + s + (L - s % L)) % L = j % L := by
        rw [Nat.add_assoc, hS, Nat.add_mul_mod_self_left]
      rw [hs1, hs2] at hsub
      exact hsub
    rw [Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hj.1] at hmod
    exact hmod
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    set i := (b + (L - s % L)) % L
    have hiL : i < L := Nat.mod_lt _ hL
    have his : (i + s) % L = b := by
      have hlt : s % L < L := Nat.mod_lt s hL
      have hdiv := Nat.div_add_mod s L
      have hS : (L - s % L) + s = L * (s / L + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [Nat.mod_add_mod, Nat.add_assoc, hS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb.1]
    refine ⟨i, ?_, his⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hiL, ?_, ?_⟩
    · rw [← Function.iterate_add_apply, iterate_mod_eq hL hcyc (i + s), his]
      exact hb.2.1
    · have h1 : ((i + 1) % L + s) % L = (b + 1) % L := by
        rw [Nat.mod_add_mod]
        have : (i + 1 + s) % L = ((i + s) + 1) % L := by congr 1; ring
        rw [this, ← Nat.mod_add_mod, his]
      rw [← Function.iterate_add_apply, iterate_mod_eq hL hcyc ((i + 1) % L + s), h1]
      exact hb.2.2

private theorem baTransitions_shift {x : ℚ} {L : ℕ} (hL : 0 < L) (hcyc : T^[L] x = x) (s : ℕ) :
    baTransitions (T^[s] x) L = baTransitions x L := by
  unfold baTransitions
  apply Finset.card_bij (fun i _ => (i + s) % L)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.mod_lt _ hL, ?_, ?_⟩
    · rw [← iterate_mod_eq hL hcyc (i + s), Function.iterate_add_apply]
      exact hi.2.1
    · have h1 : ((i + s) % L + 1) % L = ((i + 1) % L + s) % L := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; omega
      rw [h1, ← iterate_mod_eq hL hcyc ((i + 1) % L + s), Function.iterate_add_apply]
      exact hi.2.2
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hmod : i % L = j % L := by
      have : (i + s) % L = (j + s) % L := hij
      have hsub : ((i + s) + (L - s % L)) % L = ((j + s) + (L - s % L)) % L := by
        rw [Nat.add_mod, this, ← Nat.add_mod]
      have hlt : s % L < L := Nat.mod_lt s hL
      have hdiv := Nat.div_add_mod s L
      have hS : s + (L - s % L) = L * (s / L + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      have hs1 : (i + s + (L - s % L)) % L = i % L := by
        rw [Nat.add_assoc, hS, Nat.add_mul_mod_self_left]
      have hs2 : (j + s + (L - s % L)) % L = j % L := by
        rw [Nat.add_assoc, hS, Nat.add_mul_mod_self_left]
      rw [hs1, hs2] at hsub
      exact hsub
    rw [Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hj.1] at hmod
    exact hmod
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    set i := (b + (L - s % L)) % L
    have hiL : i < L := Nat.mod_lt _ hL
    have his : (i + s) % L = b := by
      have hlt : s % L < L := Nat.mod_lt s hL
      have hdiv := Nat.div_add_mod s L
      have hS : (L - s % L) + s = L * (s / L + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [Nat.mod_add_mod, Nat.add_assoc, hS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb.1]
    refine ⟨i, ?_, his⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hiL, ?_, ?_⟩
    · rw [← Function.iterate_add_apply, iterate_mod_eq hL hcyc (i + s), his]
      exact hb.2.1
    · have h1 : ((i + 1) % L + s) % L = (b + 1) % L := by
        rw [Nat.mod_add_mod]
        have : (i + 1 + s) % L = ((i + s) + 1) % L := by congr 1; ring
        rw [this, ← Nat.mod_add_mod, his]
      rw [← Function.iterate_add_apply, iterate_mod_eq hL hcyc ((i + 1) % L + s), h1]
      exact hb.2.2

/-- Theorem 2 (full dynamical corollary): every positive rational cycle of `T` has at least two
maximal runs of triplings (`A`) and two maximal runs of flips (`B`), i.e., at least two
`A → B` transitions and at least two `B → A` transitions around the cycle. -/
theorem cycle_has_two_circuits {x : ℚ} (hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hcyc : T^[L] x = x) :
    2 ≤ abTransitions x L ∧ 2 ≤ baTransitions x L := by
  have hLpos : 0 < L := hL
  obtain ⟨iA, hiA, hbrA⟩ := no_pure_B_cycle hx hL hcyc
  obtain ⟨iB, hiB, hbrB⟩ := no_pure_A_cycle hx hL hcyc
  -- Find a B -> A transition on the cycle
  have hex_ba : ∃ j < L, branchOf (T^[j] x) = .B ∧ branchOf (T^[(j + 1) % L] x) = .A := by
    by_cases hlt : iB < iA
    · obtain ⟨k, _, hk, hkB, hkA⟩ :=
        exists_ba_transition_between (f := fun t => branchOf (T^[t] x)) hlt hbrB hbrA
      have hk1 : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt (by omega)
      exact ⟨k, by omega, hkB, by rw [hk1]; exact hkA⟩
    · have hlt' : iB < iA + L := by omega
      have hbrA' : branchOf (T^[iA + L] x) = .A := by
        rw [Function.iterate_add_apply, hcyc]; exact hbrA
      obtain ⟨k, _, hk, hkB, hkA⟩ :=
        exists_ba_transition_between (f := fun t => branchOf (T^[t] x)) hlt' hbrB hbrA'
      refine ⟨k % L, Nat.mod_lt _ hLpos, ?_, ?_⟩
      · rw [← iterate_mod_eq hLpos hcyc k]; exact hkB
      · have hmod : (k % L + 1) % L = (k + 1) % L := by
          rw [Nat.mod_add_mod]
        rw [hmod, ← iterate_mod_eq hLpos hcyc (k + 1)]; exact hkA
  obtain ⟨j0, hj0L, hj0B, hj0A⟩ := hex_ba
  -- Rotate cycle to start at y = T^[(j0 + 1) % L] x, which has branch A at 0 and B at L - 1
  set y : ℚ := T^[(j0 + 1) % L] x
  have hy_pos : 0 < y := T_iterate_pos hx _
  have hy_cyc : T^[L] y = y := by
    dsimp only [y]
    rw [← Function.iterate_add_apply, add_comm L, Function.iterate_add_apply, hcyc]
  have hy0 : branchOf (T^[0] y) = .A := by simpa [y] using hj0A
  have hyLast : branchOf (T^[L - 1] y) = .B := by
    have hidx : ((L - 1) + (j0 + 1) % L) % L = j0 := by
      have h1 : (L - 1 + (j0 + 1) % L) % L = (L - 1 + (j0 + 1)) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have : L - 1 + (j0 + 1) = j0 + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj0L]
    dsimp only [y]
    rw [← Function.iterate_add_apply, iterate_mod_eq hLpos hcyc, hidx]
    exact hj0B
  have hLge2 : 2 ≤ L := by
    by_contra h
    have hL1 : L = 1 := by omega
    subst hL1
    simp only [Nat.sub_self] at hyLast
    rw [hy0] at hyLast
    exact Branch.noConfusion hyLast
  -- Let m be the least index < L with branch B
  have hexB : ∃ t, t < L ∧ branchOf (T^[t] y) = .B := ⟨L - 1, by omega, hyLast⟩
  classical
  set m := Nat.find hexB
  have hm_spec : m < L ∧ branchOf (T^[m] y) = .B := Nat.find_spec hexB
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have := hm_spec.2
    rw [hm0, hy0] at this
    exact Branch.noConfusion this
  have hA_prefix : ∀ i < m, branchOf (T^[i] y) = .A := by
    intro i hi
    cases hb : branchOf (T^[i] y) with
    | A => rfl
    | B => exact absurd ⟨lt_trans hi hm_spec.1, hb⟩ (Nat.find_min hexB hi)
  -- There must exist some k with m ≤ k < L and branch A (otherwise 1-circuit!)
  have hex_after : ∃ k, m ≤ k ∧ k < L ∧ branchOf (T^[k] y) = .A := by
    by_contra hall
    push Not at hall
    have hA_le : ∀ i < m, T^[i] y ≤ 1 := fun i hi => (branchOf_eq_A_iff _).mp (hA_prefix i hi)
    have hB_gt : ∀ j < L - m, 1 < T^[m + j] y := by
      intro j hj
      have hne := hall (m + j) (by omega) (by omega)
      cases hb : branchOf (T^[m + j] y) with
      | A => exact absurd hb hne
      | B => exact (branchOf_eq_B_iff _).mp hb
    have hmn : m + (L - m) = L := Nat.add_sub_of_le (le_of_lt hm_spec.1)
    exact no_one_circuit_cycle hm_pos (by omega : 1 ≤ L - m) (hmn.symm ▸ hy_cyc) hA_le hB_gt
  obtain ⟨kA, hkAm, hkAL, hkAbr⟩ := hex_after
  have hkA_lt : kA < L - 1 := by
    by_contra hge
    have heq : kA = L - 1 := by omega
    rw [heq, hyLast] at hkAbr
    exact Branch.noConfusion hkAbr
  -- First A->B transition at m - 1; second A->B transition between kA and L - 1
  obtain ⟨k2, hk2_ge, hk2_lt, hk2A, hk2B⟩ :=
    exists_transition_between (f := fun t => branchOf (T^[t] y)) hkA_lt hkAbr hyLast
  -- First B->A transition at L - 1; second B->A transition between m and kA
  have hm_lt_kA : m < kA := by
    by_contra hle
    have : kA = m := by omega
    rw [this, hm_spec.2] at hkAbr
    exact Branch.noConfusion hkAbr
  obtain ⟨j2, hj2_ge, hj2_lt, hj2B, hj2A⟩ :=
    exists_ba_transition_between (f := fun t => branchOf (T^[t] y)) hm_lt_kA hm_spec.2 hkAbr
  -- Translate counts back from y to x
  rw [← abTransitions_shift hLpos hcyc ((j0 + 1) % L),
    ← baTransitions_shift hLpos hcyc ((j0 + 1) % L)]
  constructor
  · -- At least 2 distinct elements in the A -> B filter: m - 1 and k2
    have hmem1 : m - 1 ∈ (Finset.range L).filter (fun i =>
        branchOf (T^[i] y) = .A ∧ branchOf (T^[(i + 1) % L] y) = .B) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      have hadd : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      rw [hadd, Nat.mod_eq_of_lt hm_spec.1]
      exact ⟨by omega, hA_prefix (m - 1) (by omega), hm_spec.2⟩
    have hmem2 : k2 ∈ (Finset.range L).filter (fun i =>
        branchOf (T^[i] y) = .A ∧ branchOf (T^[(i + 1) % L] y) = .B) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [Nat.mod_eq_of_lt (by omega : k2 + 1 < L)]
      exact ⟨by omega, hk2A, hk2B⟩
    have hne : m - 1 ≠ k2 := by omega
    have hsub : ({m - 1, k2} : Finset ℕ) ⊆ (Finset.range L).filter (fun i =>
        branchOf (T^[i] y) = .A ∧ branchOf (T^[(i + 1) % L] y) = .B) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard
    exact hcard
  · -- At least 2 distinct elements in the B -> A filter: j2 and L - 1
    have hmem1 : j2 ∈ (Finset.range L).filter (fun i =>
        branchOf (T^[i] y) = .B ∧ branchOf (T^[(i + 1) % L] y) = .A) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [Nat.mod_eq_of_lt (by omega : j2 + 1 < L)]
      exact ⟨by omega, hj2B, hj2A⟩
    have hmem2 : L - 1 ∈ (Finset.range L).filter (fun i =>
        branchOf (T^[i] y) = .B ∧ branchOf (T^[(i + 1) % L] y) = .A) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      have hadd : (L - 1 + 1) % L = 0 := by
        rw [Nat.sub_add_cancel hLpos, Nat.mod_self]
      rw [hadd]
      exact ⟨by omega, hyLast, hy0⟩
    have hne : j2 ≠ L - 1 := by omega
    have hsub : ({j2, L - 1} : Finset ℕ) ⊆ (Finset.range L).filter (fun i =>
        branchOf (T^[i] y) = .B ∧ branchOf (T^[(i + 1) % L] y) = .A) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard
    exact hcard

/-- The 5-cycle `1 → 3 → 1/2 → 3/2 → 2 → 1` is a 2-circuit (attaining equality in Theorem 2). -/
theorem fiveCycle_is_two_circuit : abTransitions 1 5 = 2 ∧ baTransitions 1 5 = 2 := by
  have h0 : branchOf (T^[0] 1) = .A := by norm_num [branchOf]
  have h1 : branchOf (T^[1] 1) = .B := by simp only [Function.iterate_one, T_one]; norm_num [branchOf]
  have h2 : branchOf (T^[2] 1) = .A := by
    have : T^[2] 1 = 1 / 2 := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, T_one, T_three]
    rw [this]; norm_num [branchOf]
  have h3 : branchOf (T^[3] 1) = .B := by
    have : T^[3] 1 = 3 / 2 := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, T_one, T_three, T_half]
    rw [this]; norm_num [branchOf]
  have h4 : branchOf (T^[4] 1) = .B := by
    have : T^[4] 1 = 2 := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, T_one, T_three, T_half, T_three_halves]
    rw [this]; norm_num [branchOf]
  have hrange : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  constructor
  · have hset : (Finset.range 5).filter (fun i =>
        branchOf (T^[i] 1) = .A ∧ branchOf (T^[(i + 1) % 5] 1) = .B) = {0, 2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hA, hB⟩
        interval_cases i
        · left; rfl
        · rw [h1] at hA; exact Branch.noConfusion hA
        · right; rfl
        · rw [h3] at hA; exact Branch.noConfusion hA
        · rw [h4] at hA; exact Branch.noConfusion hA
      · rintro (rfl | rfl)
        · exact ⟨by decide, h0, h1⟩
        · exact ⟨by decide, h2, h3⟩
    unfold abTransitions
    rw [hset]; decide
  · have hset : (Finset.range 5).filter (fun i =>
        branchOf (T^[i] 1) = .B ∧ branchOf (T^[(i + 1) % 5] 1) = .A) = {1, 4} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hB, hA⟩
        interval_cases i
        · rw [h0] at hB; exact Branch.noConfusion hB
        · left; rfl
        · rw [h2] at hB; exact Branch.noConfusion hB
        · rw [h4] at hA; exact Branch.noConfusion hA
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨by decide, h1, h2⟩
        · exact ⟨by decide, h4, h0⟩
    unfold baTransitions
    rw [hset]; decide

end TripleOrFlip
