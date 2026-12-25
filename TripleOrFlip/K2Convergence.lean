/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.Basic
public import TripleOrFlip.FlipDescent

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.Ring

/-!
# Theorem 3: Complete Global Convergence and Height Bound for `T_2`

Formalizes Theorem 3 (`thm_k2_convergence`) in full:
- For the companion multiplier-2 map `T2 := Tk 2`, every positive rational `x > 0` reaches `1`
  in finitely many steps (`∃ t, T2^[t] x = 1`).
- The 2-cycle `1 → 2 → 1` is the unique periodic orbit of `T2` on `ℚ_{>0}`.
- For every `x > 0` with `x ≠ 1`, the entire orbit satisfies `∀ t, height (T2^[t] x) ≤ 2 * height x - 2`.
- Tightness witness: `249/499 → 498/499 → 996/499` attains `height = 996 = 2 * 499 - 2`.
-/

@[expose] public section

namespace TripleOrFlip

/-- The companion multiplier-2 map `T_2(x) = 2x` (`x ≤ 1`), `1/(x - 1)` (`x > 1`). -/
abbrev T2 (x : ℚ) : ℚ := Tk 2 x

theorem T2_of_le_one {x : ℚ} (hx : x ≤ 1) : T2 x = 2 * x := by
  simpa [T2] using Tk_of_le_one 2 hx

theorem T2_of_gt_one {x : ℚ} (hx : 1 < x) : T2 x = B x := by
  simpa [T2, B] using Tk_of_gt_one 2 hx

theorem T2_one : T2 1 = 2 := by norm_num [T2, Tk]
theorem T2_two : T2 2 = 1 := by norm_num [T2, Tk]
theorem T2_two_cycle_closes : T2^[2] 1 = 1 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    T2_one, T2_two]

theorem T2_iterate_one_mem (t : ℕ) : T2^[t] 1 = 1 ∨ T2^[t] 1 = 2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · right; rw [h]; exact T2_one
    · left; rw [h]; exact T2_two

theorem T2_iterate_one_height_le_two (t : ℕ) : height (T2^[t] 1) ≤ 2 := by
  rcases T2_iterate_one_mem t with h | h <;> rw [h]
  · have h1 : height (1 : ℚ) = 1 := by
      have := height_div_of_coprime (p := 1) (q := 1) (by decide) (by decide)
      simpa using this
    omega
  · have h2 : height (2 : ℚ) = 2 := by
      have := height_div_of_coprime (p := 2) (q := 1) (by decide) (by decide)
      simpa using this
    omega

private theorem T2_double_iterate {p q : ℕ} (_hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hodd : ¬ 2 ∣ q) {j : ℕ}
    (hlt : ∀ i < j, 2 ^ i * p ≤ q) :
    ∀ i ≤ j,
      T2^[i] ((p : ℚ) / (q : ℚ)) = ((2 ^ i * p : ℕ) : ℚ) / (q : ℚ) ∧
      Nat.Coprime (2 ^ i * p) q := by
  have h2q : Nat.Coprime 2 q := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
  intro i hi
  induction i with
  | zero =>
    exact ⟨by simp, by simpa using hcop⟩
  | succ i ih =>
    obtain ⟨hval, _⟩ := ih (by omega)
    have hcop_next : Nat.Coprime (2 ^ (i + 1) * p) q :=
      (h2q.pow_left (i + 1)).mul_left hcop
    refine ⟨?_, hcop_next⟩
    rw [Function.iterate_succ_apply', hval]
    have hle_nat : 2 ^ i * p ≤ q := hlt i (by omega)
    have hle_rat : ((2 ^ i * p : ℕ) : ℚ) / (q : ℚ) ≤ 1 :=
      (div_le_one (by exact_mod_cast hq)).mpr (by exact_mod_cast hle_nat)
    rw [T2_of_le_one hle_rat]
    push_cast [pow_succ]
    ring

/-- Core descent step for `T_2`: every `x > 0` with `x ≠ 1` reaches an iterate of strictly
smaller height while keeping every intermediate height `≤ 2 * height x - 2`. -/
theorem T2_descent_step {x : ℚ} (hx : 0 < x) (hne1 : x ≠ 1) :
    ∃ s : ℕ, 1 ≤ s ∧ height (T2^[s] x) < height x ∧
      ∀ t ≤ s, height (T2^[t] x) ≤ 2 * height x - 2 := by
  have hge2 : 2 ≤ height x := by
    have h1 := height_pos hx
    have hne : height x ≠ 1 := fun h => hne1 ((height_eq_one_iff hx).mp h)
    omega
  by_cases hgt : 1 < x
  · -- Case 1: x > 1 -> one flip drops height strictly
    refine ⟨1, le_rfl, ?_, ?_⟩
    · rw [Function.iterate_one, T2_of_gt_one hgt]
      exact (flip_height_descent hgt).2.2
    · intro t ht
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl
      · simp; omega
      · rw [Function.iterate_one, T2_of_gt_one hgt]
        have := (flip_height_descent hgt).2.1
        omega
  · -- x < 1 (since x ≤ 1 and x ≠ 1)
    have hlt1 : x < 1 := lt_of_le_of_ne (le_of_not_gt hgt) hne1
    set p : ℕ := x.num.natAbs
    set q : ℕ := x.den
    have hp : 0 < p := rat_num_natAbs_pos hx
    have hq : 0 < q := x.den_pos
    have hcop : Nat.Coprime p q := x.reduced
    have hp_lt_q : p < q := by
      have hle : p ≤ q := (rat_le_one_iff_num_le_den hx).mp (le_of_lt hlt1)
      by_contra hge
      have heq : p = q := by omega
      have hx1 : x = 1 := by
        rw [← rat_eq_div_natAbs hx]
        change (p : ℚ) / (q : ℚ) = 1
        rw [heq]
        exact div_self (by exact_mod_cast (Nat.ne_of_gt hq))
      exact hne1 hx1
    have hH : height x = q := by
      unfold height; exact max_eq_right (le_of_lt hp_lt_q)
    by_cases heven : 2 ∣ q
    · -- Case 2: x < 1 with q even -> doubling cancels factor 2 from denominator
      have hstep : stepPair 2 p q = (p, q / 2) := by
        have hgcd : Nat.gcd 2 q = 2 := Nat.gcd_eq_left heven
        simp [stepPair, le_of_lt hp_lt_q, hgcd]
      have hH_next : height (T2 x) = max p (q / 2) := by
        rw [height_Tk_eq_stepPair (k := 2) (by decide) hx]
        change heightPair (stepPair 2 p q).1 (stepPair 2 p q).2 = _
        rw [hstep]; rfl
      refine ⟨1, le_rfl, ?_, ?_⟩
      · rw [Function.iterate_one, hH_next, hH]; omega
      · intro t ht
        have : t = 0 ∨ t = 1 := by omega
        rcases this with rfl | rfl
        · simp; omega
        · rw [Function.iterate_one, hH_next, hH]; omega
    · -- Case 3: x < 1 with q odd -> double j times past 1, then apply two flips
      have hq_ge3 : 3 ≤ q := by
        have : q ≠ 2 := fun h => heven (by rw [h])
        omega
      have hex : ∃ n : ℕ, q ≤ 2 ^ n * p := by
        refine ⟨q, ?_⟩
        have h1 : q < 2 ^ q := Nat.lt_two_pow_self
        have h2 : 2 ^ q ≤ 2 ^ q * p := Nat.le_mul_of_pos_right _ hp
        omega
      classical
      set j := Nat.find hex
      have hj_ge : q ≤ 2 ^ j * p := Nat.find_spec hex
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        rw [hj0] at hj_ge; simp at hj_ge; omega
      have hj_prev : 2 ^ (j - 1) * p < q := by
        have hmin := Nat.find_min hex (show j - 1 < j by omega)
        omega
      have hj_strict : q < 2 ^ j * p := by
        by_contra hle
        have heq : q = 2 ^ j * p := by omega
        have hdvd : 2 ∣ 2 ^ j * p := by
          obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, (Nat.sub_add_cancel hj_pos).symm⟩
          rw [hj', pow_succ']
          exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) p
        exact heven (heq ▸ hdvd)
      have hj_upper : 2 ^ j * p ≤ 2 * q - 2 := by
        have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
          obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, (Nat.sub_add_cancel hj_pos).symm⟩
          rw [hj', Nat.add_sub_cancel, pow_succ']
        have hmul : 2 ^ j * p = 2 * (2 ^ (j - 1) * p) := by rw [hpow, mul_assoc]
        omega
      have hlt_all : ∀ i < j, 2 ^ i * p ≤ q := fun i hi =>
        le_of_lt (lt_of_not_ge (Nat.find_min hex hi))
      have hdouble := T2_double_iterate hp hq hcop heven hlt_all
      have hx_eq : (p : ℚ) / (q : ℚ) = x := rat_eq_div_natAbs hx
      -- Establish y1 = T2^[j] x, y2 = T2^[j+1] x, y3 = T2^[j+2] x
      obtain ⟨hy1_eq, hy1_cop⟩ := hdouble j le_rfl
      rw [hx_eq] at hy1_eq
      have hy1_gt : 1 < T2^[j] x := by
        rw [hy1_eq]
        exact (one_lt_div (by exact_mod_cast hq)).mpr (by exact_mod_cast hj_strict)
      have hy1_nd := div_num_natAbs_den_of_coprime hq hy1_cop
      rw [← hy1_eq] at hy1_nd
      have hy1_H : height (T2^[j] x) = 2 ^ j * p := by
        rw [height, hy1_nd.1, hy1_nd.2]; exact max_eq_left (le_of_lt hj_strict)
      set r : ℕ := 2 ^ j * p - q
      have hr_pos : 1 ≤ r := by omega
      have hr_lt : r < q := by omega
      have hy2_step : T2^[j + 1] x = B (T2^[j] x) := by
        rw [Function.iterate_succ_apply', T2_of_gt_one hy1_gt]
      have hy2_nd : (T2^[j + 1] x).num.natAbs = q ∧ (T2^[j + 1] x).den = r := by
        rw [hy2_step]
        have := B_num_den hy1_gt
        rw [hy1_nd.1, hy1_nd.2] at this
        exact this
      have hy2_pos : 0 < T2^[j + 1] x := Tk_iterate_pos (k := 2) (by decide) hx (j + 1)
      have hy2_gt : 1 < T2^[j + 1] x := by
        rw [rat_gt_one_iff_den_lt_num hy2_pos, hy2_nd.1, hy2_nd.2]; exact hr_lt
      have hy2_H : height (T2^[j + 1] x) = q := by
        rw [height, hy2_nd.1, hy2_nd.2]; exact max_eq_left (le_of_lt hr_lt)
      have hy3_step : T2^[j + 2] x = B (T2^[j + 1] x) := by
        rw [Function.iterate_succ_apply', T2_of_gt_one hy2_gt]
      have hy3_H : height (T2^[j + 2] x) ≤ q - 1 := by
        rw [hy3_step]
        have hdesc := (flip_height_descent hy2_gt).2.1
        rw [hy2_H] at hdesc
        exact hdesc
      refine ⟨j + 2, by omega, ?_, ?_⟩
      · rw [hH]; omega
      · intro t ht
        rw [hH]
        by_cases htj : t < j
        · obtain ⟨ht_eq, ht_cop⟩ := hdouble t (le_of_lt htj)
          rw [hx_eq] at ht_eq
          have ht_le : 2 ^ t * p ≤ q := hlt_all t htj
          have ht_H : height (T2^[t] x) = q := by
            rw [ht_eq, height_div_of_coprime hq ht_cop]
            exact max_eq_right ht_le
          omega
        · have hcases : t = j ∨ t = j + 1 ∨ t = j + 2 := by omega
          rcases hcases with rfl | rfl | rfl
          · rw [hy1_H]; exact hj_upper
          · rw [hy2_H]; omega
          · omega

/-- Theorem 3 (global convergence): every positive rational reaches `1` under `T_2`. -/
theorem T2_reaches_one {x : ℚ} (hx : 0 < x) : ∃ t : ℕ, T2^[t] x = 1 := by
  induction hH : height x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hx1 : x = 1
    · exact ⟨0, by simpa using hx1⟩
    · obtain ⟨s, _, hlt, _⟩ := T2_descent_step hx hx1
      rw [hH] at hlt
      have hypos : 0 < T2^[s] x := Tk_iterate_pos (k := 2) (by decide) hx s
      obtain ⟨t', ht'⟩ := ih (height (T2^[s] x)) hlt hypos rfl
      refine ⟨t' + s, ?_⟩
      rw [Function.iterate_add_apply, ht']

/-- Theorem 3 (unique periodic orbit): `1 → 2 → 1` is the unique rational cycle of `T_2` on `ℚ_{>0}`. -/
theorem T2_unique_cycle {x : ℚ} (hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hcyc : T2^[L] x = x) :
    x = 1 ∨ x = 2 := by
  obtain ⟨t, ht⟩ := T2_reaches_one hx
  have hmul : ∀ k : ℕ, T2^[L * k] x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
  have hge : t ≤ L * t := Nat.le_mul_of_pos_left t hL
  have hsplit : L * t = (L * t - t) + t := (Nat.sub_add_cancel hge).symm
  have hx_eq : x = T2^[L * t - t] 1 := by
    calc x = T2^[L * t] x := (hmul t).symm
      _ = T2^[(L * t - t) + t] x := by rw [← hsplit]
      _ = T2^[L * t - t] (T2^[t] x) := Function.iterate_add_apply _ _ _ _
      _ = T2^[L * t - t] 1 := by rw [ht]
  rw [hx_eq]
  exact T2_iterate_one_mem _

/-- Theorem 3 (global orbit height bound): for every `x > 0` with `x ≠ 1`,
`∀ t : ℕ, height (T2^[t] x) ≤ 2 * height x - 2`. -/
theorem T2_height_bound {x : ℚ} (hx : 0 < x) (hne1 : x ≠ 1) :
    ∀ t : ℕ, height (T2^[t] x) ≤ 2 * height x - 2 := by
  induction hH : height x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have hge2 : 2 ≤ n := by
      have h1 := height_pos hx
      have hne : height x ≠ 1 := fun h => hne1 ((height_eq_one_iff hx).mp h)
      omega
    obtain ⟨s, _, hlt, hprefix⟩ := T2_descent_step hx hne1
    rw [hH] at hlt hprefix
    intro t
    by_cases hts : t ≤ s
    · exact hprefix t hts
    · set y := T2^[s] x
      have hypos : 0 < y := Tk_iterate_pos (k := 2) (by decide) hx s
      have hsplit : T2^[t] x = T2^[t - s] y := by
        have : t = (t - s) + s := by omega
        conv_lhs => rw [this, Function.iterate_add_apply]
      rw [hsplit]
      by_cases hy1 : y = 1
      · rw [hy1]
        have := T2_iterate_one_height_le_two (t - s)
        omega
      · have htail := ih (height y) hlt hypos hy1 rfl (t - s)
        omega

/-- Tightness witness for Theorem 3: `249/499 → 498/499 → 996/499` attains
`height = 996 = 2 * height (249/499) - 2`. -/
theorem T2_tightness_249_499 :
    T2 (249 / 499) = 498 / 499 ∧
    T2 (498 / 499) = 996 / 499 ∧
    height (249 / 499) = 499 ∧
    height (T2^[2] (249 / 499)) = 996 ∧
    height (T2^[2] (249 / 499)) = 2 * height (249 / 499) - 2 := by
  have hstep1 : T2 (249 / 499) = 498 / 499 := by norm_num [T2, Tk]
  have hstep2 : T2 (498 / 499) = 996 / 499 := by norm_num [T2, Tk]
  have h2 : T2^[2] (249 / 499) = 996 / 499 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      hstep1, hstep2]
  have hh0 : height ((249 : ℚ) / 499) = 499 := by
    have := height_div_of_coprime (p := 249) (q := 499) (by decide) (by decide)
    simpa using this
  have hh2 : height ((996 : ℚ) / 499) = 996 := by
    have := height_div_of_coprime (p := 996) (q := 499) (by decide) (by decide)
    simpa using this
  rw [h2, hh0, hh2]
  exact ⟨hstep1, hstep2, rfl, rfl, rfl⟩

end TripleOrFlip
