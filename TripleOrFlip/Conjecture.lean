/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.Basic

import Mathlib.Tactic.NormNum

/-!
# Conjecture 6: Global Convergence of `T` and Its Equivalent Characterization

States the unsettled open Conjecture 6 (`Conjecture6`, strictly as a `Prop`, NOT an axiom
and NOT claimed proved):
  every positive rational `x : PosRat` reaches `1` under `T`.

Proves the exact equivalence stated in Conjecture 6 of the paper:
  `(∀ x : PosRat, ∃ t : ℕ, T^[t] x.val = 1)`
  iff
  `(∀ x : PosRat, ∃ M : ℕ, ∀ t : ℕ, height (T^[t] x.val) ≤ M) ∧`
  `(∀ x : PosRat, ∀ n : ℕ, 0 < n → T^[n] x.val = x.val → x.val ∈ fiveCycleFinset)`.
-/

@[expose] public section

namespace TripleOrFlip

/-- The canonical 5-cycle as a `Finset ℚ`: `{1, 3, 1/2, 3/2, 2}`. -/
def fiveCycleFinset : Finset ℚ := {1, 3, 1 / 2, 3 / 2, 2}

theorem mem_fiveCycleFinset_iff {x : ℚ} :
    x ∈ fiveCycleFinset ↔ x ∈ fiveCycle := by
  simp [fiveCycleFinset, fiveCycle]

theorem T_iterate_one_mem_fiveCycleFinset (t : ℕ) :
    T^[t] 1 ∈ fiveCycleFinset := by
  rw [mem_fiveCycleFinset_iff]
  induction t with
  | zero => simp [fiveCycle]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact fiveCycle_step_mem ih

theorem height_le_three_of_mem_fiveCycleFinset {x : ℚ} (hx : x ∈ fiveCycleFinset) :
    height x ≤ 3 := by
  simp only [fiveCycleFinset, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have := height_div_of_coprime (p := 1) (q := 1) (by decide) (by decide); norm_num at this; omega
  · have := height_div_of_coprime (p := 3) (q := 1) (by decide) (by decide); norm_num at this; omega
  · have := height_div_of_coprime (p := 1) (q := 2) (by decide) (by decide); norm_num at this; omega
  · have := height_div_of_coprime (p := 3) (q := 2) (by decide) (by decide); norm_num at this; omega
  · have := height_div_of_coprime (p := 2) (q := 1) (by decide) (by decide); norm_num at this; omega

theorem fiveCycleFinset_reaches_one {x : ℚ} (hx : x ∈ fiveCycleFinset) :
    ∃ k : ℕ, T^[k] x = 1 := by
  simp only [fiveCycleFinset, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨4, by simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, T_three, T_half, T_three_halves, T_two]⟩
  · exact ⟨3, by simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, T_half, T_three_halves, T_two]⟩
  · exact ⟨2, by simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, T_three_halves, T_two]⟩
  · exact ⟨1, by simp only [Function.iterate_one, T_two]⟩

/-- Open Conjecture 6 (unsettled; stated as a `Prop` only):
every positive rational reaches `1` under `T` (and hence enters the 5-cycle
`1 → 3 → 1/2 → 3/2 → 2 → 1`). -/
def Conjecture6 : Prop :=
  ∀ x : PosRat, ∃ t : ℕ, T^[t] x.val = 1

/-- Equivalent dynamical formulation of Conjecture 6:
each positive rational orbit has bounded height, and every positive rational periodic point
belongs to `{1, 3, 1/2, 3/2, 2}`. -/
theorem conjecture6_iff_bounded_and_unique_cycle :
    Conjecture6 ↔
      (∀ x : PosRat, ∃ M : ℕ, ∀ t : ℕ, height (T^[t] x.val) ≤ M) ∧
      (∀ x : PosRat, ∀ n : ℕ, 0 < n → T^[n] x.val = x.val → x.val ∈ fiveCycleFinset) := by
  constructor
  · intro hconj
    refine ⟨?_, ?_⟩
    · intro x
      obtain ⟨t, ht⟩ := hconj x
      let M := max 3 ((Finset.range (t + 1)).sup (fun i => height (T^[i] x.val)))
      refine ⟨M, fun k => ?_⟩
      by_cases hkt : k ≤ t
      · have hmem : k ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
        have hle : height (T^[k] x.val) ≤ (Finset.range (t + 1)).sup (fun i => height (T^[i] x.val)) :=
          Finset.le_sup (f := fun i => height (T^[i] x.val)) hmem
        exact le_trans hle (le_max_right _ _)
      · have hsplit : k = (k - t) + t := by omega
        rw [hsplit, Function.iterate_add_apply, ht]
        exact le_trans (height_le_three_of_mem_fiveCycleFinset (T_iterate_one_mem_fiveCycleFinset _))
          (le_max_left _ _)
    · intro x n hn hcyc
      obtain ⟨t, ht⟩ := hconj x
      have hmul : ∀ k : ℕ, T^[n * k] x.val = x.val := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
      have hge : t ≤ n * t := Nat.le_mul_of_pos_left t hn
      have hsplit : n * t = (n * t - t) + t := (Nat.sub_add_cancel hge).symm
      have hx_eq : x.val = T^[n * t - t] 1 := by
        calc x.val = T^[n * t] x.val := (hmul t).symm
          _ = T^[(n * t - t) + t] x.val := by rw [← hsplit]
          _ = T^[n * t - t] (T^[t] x.val) := Function.iterate_add_apply _ _ _ _
          _ = T^[n * t - t] 1 := by rw [ht]
      rw [hx_eq]
      exact T_iterate_one_mem_fiveCycleFinset _
  · rintro ⟨hbdd, hcyc⟩ x
    obtain ⟨M, hM⟩ := hbdd x
    let S := posRatsLeHeight M
    have hmaps : ∀ i ∈ Finset.range (S.card + 1), T^[i] x.val ∈ S := by
      intro i _
      exact mem_posRatsLeHeight.mpr ⟨T_iterate_pos x.property i, hM i⟩
    have hlt : S.card < (Finset.range (S.card + 1)).card := by
      rw [Finset.card_range]; omega
    obtain ⟨a, _, b, _, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    have hpair : ∃ i j : ℕ, i < j ∧ T^[i] x.val = T^[j] x.val := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨a, b, h, heq⟩
      · exact ⟨b, a, h, heq.symm⟩
    obtain ⟨i, j, hij, hij_eq⟩ := hpair
    let y : PosRat := ⟨T^[i] x.val, T_iterate_pos x.property i⟩
    have hy_cyc : T^[j - i] y.val = y.val := by
      simp only [y, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij)]
      exact hij_eq.symm
    have hy_mem : y.val ∈ fiveCycleFinset := hcyc y (j - i) (by omega) hy_cyc
    obtain ⟨k, hk⟩ := fiveCycleFinset_reaches_one hy_mem
    refine ⟨k + i, ?_⟩
    rw [Function.iterate_add_apply]
    exact hk

end TripleOrFlip
