/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Core Definitions for the Triple-or-Subtract-One-and-Flip Map

Defines the one-parameter family `Tk k : ℚ → ℚ` (`k * x` for `x ≤ 1`, `1 / (x - 1)` for `x > 1`),
the main map `T := Tk 3`, the reduced-pair step `stepPair` with coprimality preservation and exact
agreement with `Tk`, rational height `height`, for `H ≥ 1` the exact count
`2 * ∑_{h=1}^H φ(h) - 1` of positive rationals of height `≤ H`, the closed 5-cycle
`1 → 3 → 1/2 → 3/2 → 2 → 1`, the repelling real 2-cycle
`xStar = (1 + √13) / 6` with its derivative and eigenvector identity, and the sibling map
`x ↦ 2x` (`x ≤ 1`), `1/(3x - 3)` (`x > 1`) with its 5-cycle `1 → 2 → 1/3 → 2/3 → 4/3 → 1`.
-/

@[expose] public section

namespace TripleOrFlip

open scoped BigOperators

/-! ### Core maps on `ℚ` and `PosRat` -/

/-- Branch `A` for `T`: tripling `x ↦ 3x`. -/
def A (x : ℚ) : ℚ := 3 * x

/-- Branch `B`: subtract one and invert, `x ↦ 1 / (x - 1)`. -/
def B (x : ℚ) : ℚ := 1 / (x - 1)

/-- One-parameter family `T_k : ℚ → ℚ`: `k * x` if `x ≤ 1`, else `1 / (x - 1)`. -/
def Tk (k : ℕ) (x : ℚ) : ℚ :=
  if x ≤ 1 then (k : ℚ) * x else 1 / (x - 1)

/-- The triple-or-subtract-one-and-flip map `T := T_3`. -/
def T (x : ℚ) : ℚ := Tk 3 x

/-- Positive rational numbers `ℚ_{>0}`. -/
abbrev PosRat : Type := {x : ℚ // 0 < x}

theorem Tk_of_le_one (k : ℕ) {x : ℚ} (hx : x ≤ 1) : Tk k x = (k : ℚ) * x := by
  simp [Tk, hx]

theorem Tk_of_gt_one (k : ℕ) {x : ℚ} (hx : 1 < x) : Tk k x = 1 / (x - 1) := by
  simp [Tk, not_le.mpr hx]

theorem T_of_le_one {x : ℚ} (hx : x ≤ 1) : T x = A x := by
  simp [T, A, Tk, hx]

theorem T_of_gt_one {x : ℚ} (hx : 1 < x) : T x = B x := by
  simp [T, B, Tk, not_le.mpr hx]

theorem Tk_pos {k : ℕ} (hk : 1 ≤ k) {x : ℚ} (hx : 0 < x) : 0 < Tk k x := by
  unfold Tk
  split_ifs with h
  · have hk' : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    exact mul_pos hk' hx
  · have hgt : 1 < x := lt_of_not_ge h
    exact one_div_pos.mpr (sub_pos.mpr hgt)

theorem T_pos {x : ℚ} (hx : 0 < x) : 0 < T x :=
  Tk_pos (by decide) hx

theorem Tk_iterate_pos {k : ℕ} (hk : 1 ≤ k) {x : ℚ} (hx : 0 < x) (n : ℕ) :
    0 < (Tk k)^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Tk_pos hk ih

theorem T_iterate_pos {x : ℚ} (hx : 0 < x) (n : ℕ) : 0 < T^[n] x :=
  Tk_iterate_pos (by decide) hx n

/-- `Tk` restricted to `PosRat` (for `k ≥ 1`). -/
def TkPos (k : ℕ) (hk : 1 ≤ k) (x : PosRat) : PosRat :=
  ⟨Tk k x.1, Tk_pos hk x.2⟩

/-- `T` restricted to `PosRat`. -/
def TPos (x : PosRat) : PosRat :=
  TkPos 3 (id (α := 1 ≤ 3) (Nat.le_succ_of_le (Nat.le_succ_of_le Nat.le.refl))) x

theorem TkPos_val (k : ℕ) (hk : 1 ≤ k) (x : PosRat) :
    (TkPos k hk x).val = Tk k x.val := rfl

theorem TPos_val (x : PosRat) : (TPos x).val = T x.val := rfl

theorem TkPos_iterate_val (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (x : PosRat) :
    ((TkPos k hk)^[n] x).val = (Tk k)^[n] x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (TkPos k hk x)

theorem TPos_iterate_val (n : ℕ) (x : PosRat) :
    (TPos^[n] x).val = T^[n] x.val :=
  TkPos_iterate_val 3 (by decide) n x

/-! ### Reduced-pair representation and exact agreement with `Tk` -/

/-- Reduced-pair step for `T_k`: `((k/g)*p, q/g)` (`g = gcd(k, q)`) if `p ≤ q`, else `(q, p - q)`. -/
def stepPair (k p q : ℕ) : ℕ × ℕ :=
  if p ≤ q then
    let g := Nat.gcd k q
    ((k / g) * p, q / g)
  else
    (q, p - q)

/-- Rational height `H(x) = max(|num(x)|, den(x))`. -/
def height (x : ℚ) : ℕ := max x.num.natAbs x.den

/-- Height of a reduced pair `(p, q)`. -/
def heightPair (p q : ℕ) : ℕ := max p q

theorem rat_num_pos_of_pos {x : ℚ} (hx : 0 < x) : 0 < x.num :=
  Rat.num_pos.mpr hx

theorem rat_num_natAbs_pos {x : ℚ} (hx : 0 < x) : 0 < x.num.natAbs := by
  have h := rat_num_pos_of_pos hx
  omega

theorem rat_num_natAbs_eq {x : ℚ} (hx : 0 < x) : (x.num.natAbs : ℤ) = x.num :=
  Int.natAbs_of_nonneg (le_of_lt (rat_num_pos_of_pos hx))

theorem rat_eq_div_natAbs {x : ℚ} (hx : 0 < x) :
    ((x.num.natAbs : ℚ) / (x.den : ℚ)) = x := by
  have h1 : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
    rw [← Int.cast_natCast, rat_num_natAbs_eq hx]
  rw [h1]
  exact Rat.num_div_den x

theorem rat_le_one_iff_num_le_den {x : ℚ} (hx : 0 < x) :
    x ≤ 1 ↔ x.num.natAbs ≤ x.den := by
  conv_lhs => rw [← rat_eq_div_natAbs hx]
  have hq : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  rw [div_le_one hq]
  exact_mod_cast Iff.rfl

theorem rat_gt_one_iff_den_lt_num {x : ℚ} (hx : 0 < x) :
    1 < x ↔ x.den < x.num.natAbs := by
  rw [← not_le, rat_le_one_iff_num_le_den hx, not_le]

theorem div_num_natAbs_den_of_coprime {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    (((p : ℚ) / (q : ℚ)).num.natAbs = p) ∧ (((p : ℚ) / (q : ℚ)).den = q) := by
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hr_nonneg : 0 ≤ r := div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)
  have hrnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nonneg
  have hrnum_eq : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hrnum_nonneg
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hdenQ : (r.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt r.den_pos)
  have hmulQ : (r.num.natAbs : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
    have hr1 : (r.num.natAbs : ℚ) / (r.den : ℚ) = r := by
      rw [← Int.cast_natCast, hrnum_eq]; exact Rat.num_div_den r
    have hr2 : (r.num.natAbs : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := hr1
    field_simp at hr2
    linarith
  have hmul : r.num.natAbs * q = p * r.den := by exact_mod_cast hmulQ
  have hq_dvd_den : q ∣ r.den := by
    have hd : q ∣ p * r.den := ⟨r.num.natAbs, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left hd
  have hden_dvd_q : r.den ∣ q := by
    have hd : r.den ∣ r.num.natAbs * q := ⟨p, by linarith⟩
    exact r.reduced.symm.dvd_of_dvd_mul_left hd
  have hden_eq : r.den = q := Nat.dvd_antisymm hden_dvd_q hq_dvd_den
  have hnum_eq : r.num.natAbs = p := by
    rw [hden_eq] at hmul
    exact Nat.eq_of_mul_eq_mul_right hq hmul
  exact ⟨hnum_eq, hden_eq⟩

theorem div_num_den_of_coprime {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    (((p : ℚ) / (q : ℚ)).num = (p : ℤ)) ∧ (((p : ℚ) / (q : ℚ)).den = q) := by
  obtain ⟨hn, hd⟩ := div_num_natAbs_den_of_coprime hq hcop
  have hr_nonneg : (0 : ℚ) ≤ (p : ℚ) / (q : ℚ) :=
    div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)
  have hnum_nonneg : 0 ≤ ((p : ℚ) / (q : ℚ)).num := Rat.num_nonneg.mpr hr_nonneg
  refine ⟨?_, hd⟩
  rw [← Int.natAbs_of_nonneg hnum_nonneg, hn]

theorem stepPair_pos_coprime {k p q : ℕ} (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) :
    0 < (stepPair k p q).1 ∧ 0 < (stepPair k p q).2 ∧
      Nat.Coprime (stepPair k p q).1 (stepPair k p q).2 := by
  unfold stepPair
  split_ifs with hle
  · set g := Nat.gcd k q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hgk : g ∣ k := Nat.gcd_dvd_left k q
    have hgq : g ∣ q := Nat.gcd_dvd_right k q
    have hkg_pos : 0 < k / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgk) hg_pos
    have hqg_pos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hq hgq) hg_pos
    have hcop_kq : Nat.Coprime (k / g) (q / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hcop_pq : Nat.Coprime p (q / g) := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hgq)
    exact ⟨Nat.mul_pos hkg_pos hp, hqg_pos, hcop_kq.mul_left hcop_pq⟩
  · have hlt : q < p := lt_of_not_ge hle
    have hsub : 0 < p - q := Nat.sub_pos_of_lt hlt
    have hcop_sub : Nat.Coprime q (p - q) := by
      have h1 : Nat.Coprime (p - q) q := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have := Nat.gcd_sub_self_left (le_of_lt hlt)
        rw [this, ← Nat.coprime_iff_gcd_eq_one]
        exact hcop
      exact h1.symm
    exact ⟨hq, hsub, hcop_sub⟩

theorem toRat_stepPair {k p q : ℕ} (hk : 1 ≤ k) (_hp : 0 < p) (hq : 0 < q) :
    ((stepPair k p q).1 : ℚ) / ((stepPair k p q).2 : ℚ) = Tk k ((p : ℚ) / (q : ℚ)) := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hqQ_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  unfold stepPair Tk
  by_cases hle : p ≤ q
  · have hleQ : (p : ℚ) / (q : ℚ) ≤ 1 := (div_le_one hqQ_pos).mpr (by exact_mod_cast hle)
    simp only [hle, ↓reduceIte, hleQ]
    set g := Nat.gcd k q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q (by omega)
    have hgk : g ∣ k := Nat.gcd_dvd_left k q
    have hgq : g ∣ q := Nat.gcd_dvd_right k q
    have hqg_pos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hq hgq) hg_pos
    have hqgQ : ((q / g : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hqg_pos)
    have hk_eq : ((k / g : ℕ) : ℚ) * (g : ℚ) = (k : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hgk
    have hq_eq : ((q / g : ℕ) : ℚ) * (g : ℚ) = (q : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hgq
    push_cast
    field_simp
    calc
      ((k / g : ℕ) : ℚ) * (q : ℚ)
          = ((k / g : ℕ) : ℚ) * (((q / g : ℕ) : ℚ) * (g : ℚ)) := by rw [hq_eq]
      _ = ((q / g : ℕ) : ℚ) * (((k / g : ℕ) : ℚ) * (g : ℚ)) := by ring
      _ = ((q / g : ℕ) : ℚ) * (k : ℚ) := by rw [hk_eq]
  · have hlt : q < p := lt_of_not_ge hle
    have hgtQ : ¬ ((p : ℚ) / (q : ℚ) ≤ 1) := by
      rw [div_le_one hqQ_pos, not_le]
      exact_mod_cast hlt
    simp only [hle, ↓reduceIte, hgtQ]
    have hsubQ : ((p - q : ℕ) : ℚ) = (p : ℚ) - (q : ℚ) := Nat.cast_sub (le_of_lt hlt)
    have hsub_ne : (p : ℚ) - (q : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hlt))
    rw [hsubQ]
    field_simp

theorem Tk_num_den_eq_stepPair {k : ℕ} (hk : 1 ≤ k) {x : ℚ} (hx : 0 < x) :
    (Tk k x).num.natAbs = (stepPair k x.num.natAbs x.den).1 ∧
    (Tk k x).den = (stepPair k x.num.natAbs x.den).2 := by
  have hp : 0 < x.num.natAbs := rat_num_natAbs_pos hx
  have hq : 0 < x.den := x.den_pos
  have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
  obtain ⟨_, hq', hcop'⟩ := stepPair_pos_coprime hk hp hq hcop
  have hrat : Tk k x = ((stepPair k x.num.natAbs x.den).1 : ℚ) / ((stepPair k x.num.natAbs x.den).2 : ℚ) := by
    rw [toRat_stepPair hk hp hq, rat_eq_div_natAbs hx]
  rw [hrat]
  exact div_num_natAbs_den_of_coprime hq' hcop'

/-! ### Rational height properties and exact census count -/

theorem height_pos {x : ℚ} (_hx : 0 < x) : 1 ≤ height x := by
  unfold height
  exact le_trans x.den_pos (le_max_right _ _)

theorem height_div_of_coprime {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    height ((p : ℚ) / (q : ℚ)) = max p q := by
  obtain ⟨hn, hd⟩ := div_num_natAbs_den_of_coprime hq hcop
  simp [height, hn, hd]

theorem height_eq_one_iff {x : ℚ} (hx : 0 < x) : height x = 1 ↔ x = 1 := by
  constructor
  · intro h
    have hp : 0 < x.num.natAbs := rat_num_natAbs_pos hx
    have hq : 0 < x.den := x.den_pos
    have hp1 : x.num.natAbs ≤ 1 := h ▸ le_max_left _ _
    have hq1 : x.den ≤ 1 := h ▸ le_max_right _ _
    have hpeq : x.num.natAbs = 1 := by omega
    have hqeq : x.den = 1 := by omega
    rw [← rat_eq_div_natAbs hx, hpeq, hqeq]
    norm_num
  · rintro rfl
    rfl

theorem height_Tk_eq_stepPair {k : ℕ} (hk : 1 ≤ k) {x : ℚ} (hx : 0 < x) :
    height (Tk k x) = heightPair (stepPair k x.num.natAbs x.den).1 (stepPair k x.num.natAbs x.den).2 := by
  obtain ⟨hn, hd⟩ := Tk_num_den_eq_stepPair hk hx
  simp [height, heightPair, hn, hd]

/-- The finite set of all positive rationals of height at most `H`. -/
def posRatsLeHeight (H : ℕ) : Finset ℚ :=
  (((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun pq => Nat.Coprime pq.1 pq.2)).image
    (fun pq => (pq.1 : ℚ) / (pq.2 : ℚ))

theorem mem_posRatsLeHeight {H : ℕ} {x : ℚ} :
    x ∈ posRatsLeHeight H ↔ 0 < x ∧ height x ≤ H := by
  unfold posRatsLeHeight
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨⟨⟨hp1, hpH⟩, ⟨hq1, hqH⟩⟩, hcop⟩, rfl⟩
    refine ⟨div_pos (by exact_mod_cast hp1) (by exact_mod_cast hq1), ?_⟩
    rw [height_div_of_coprime hq1 hcop]
    exact max_le hpH hqH
  · rintro ⟨hx, hH⟩
    refine ⟨x.num.natAbs, x.den, ⟨⟨⟨rat_num_natAbs_pos hx, le_trans (le_max_left _ _) hH⟩,
      ⟨x.den_pos, le_trans (le_max_right _ _) hH⟩⟩, x.reduced⟩, rat_eq_div_natAbs hx⟩

/-- Exact count of positive rationals of height `= h` (for `h ≥ 2`): `2 * φ(h)`. -/
private theorem card_posRats_exact_height {h : ℕ} (hh : 2 ≤ h) :
    ((posRatsLeHeight h) \ (posRatsLeHeight (h - 1))).card = 2 * Nat.totient h := by
  set F : Finset ℕ := (Finset.Ico 1 h).filter (Nat.Coprime h)
  set Slt : Finset ℚ := F.image (fun a : ℕ => (a : ℚ) / (h : ℚ))
  set Sgt : Finset ℚ := F.image (fun a : ℕ => (h : ℚ) / (a : ℚ))
  have hS : (posRatsLeHeight h) \ (posRatsLeHeight (h - 1)) = Slt ∪ Sgt := by
    ext x
    simp only [Finset.mem_sdiff, mem_posRatsLeHeight, Finset.mem_union, Slt, Sgt, F,
      Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hx, hle⟩, hnot⟩
      have hheq : height x = h := by
        by_contra hne
        have : height x ≤ h - 1 := by omega
        exact hnot ⟨hx, this⟩
      have hp_pos : 0 < x.num.natAbs := rat_num_natAbs_pos hx
      have hq_pos : 0 < x.den := x.den_pos
      have hne_pq : x.num.natAbs ≠ x.den := by
        intro heq
        have h1 : x.den = 1 := by
          have hc : Nat.Coprime x.den x.den := heq ▸ x.reduced
          have hgcd : Nat.gcd x.den x.den = 1 := hc.gcd_eq_one
          rw [Nat.gcd_self] at hgcd
          exact hgcd
        have : height x = 1 := by simp [height, heq, h1]
        omega
      rcases max_choice x.num.natAbs x.den with hmax | hmax
      · right
        have hp : x.num.natAbs = h := hmax.symm.trans hheq
        have hq_lt : x.den < h := by
          have : x.den ≤ h := hheq ▸ le_max_right _ _
          omega
        refine ⟨x.den, ⟨⟨hq_pos, hq_lt⟩, ?_⟩, ?_⟩
        · rw [← hp]; exact x.reduced
        · rw [← hp]; exact rat_eq_div_natAbs hx
      · left
        have hq : x.den = h := hmax.symm.trans hheq
        have hp_lt : x.num.natAbs < h := by
          have : x.num.natAbs ≤ h := hheq ▸ le_max_left _ _
          omega
        refine ⟨x.num.natAbs, ⟨⟨hp_pos, hp_lt⟩, ?_⟩, ?_⟩
        · rw [← hq]; exact x.reduced.symm
        · rw [← hq]; exact rat_eq_div_natAbs hx
    · rintro (⟨a, ⟨⟨ha1, hah⟩, hcop⟩, rfl⟩ | ⟨a, ⟨⟨ha1, hah⟩, hcop⟩, rfl⟩)
      · have hhpos : 0 < h := by omega
        have hx : (0 : ℚ) < (a : ℚ) / (h : ℚ) := div_pos (by exact_mod_cast ha1) (by exact_mod_cast hhpos)
        have hht : height ((a : ℚ) / (h : ℚ)) = h := by
          rw [height_div_of_coprime hhpos hcop.symm]; omega
        refine ⟨⟨hx, hht.le⟩, ?_⟩
        rintro ⟨_, hle⟩; omega
      · have hhpos : 0 < h := by omega
        have hx : (0 : ℚ) < (h : ℚ) / (a : ℚ) := div_pos (by exact_mod_cast hhpos) (by exact_mod_cast ha1)
        have hht : height ((h : ℚ) / (a : ℚ)) = h := by
          rw [height_div_of_coprime ha1 hcop]; omega
        refine ⟨⟨hx, hht.le⟩, ?_⟩
        rintro ⟨_, hle⟩; omega
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Slt, Sgt, F, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
    rcases hx1 with ⟨a, ⟨⟨_, hah⟩, _⟩, rfl⟩
    rcases hx2 with ⟨b, ⟨⟨hb1, hbh⟩, _⟩, hEq⟩
    have hlt1 : (a : ℚ) / (h : ℚ) < 1 := (div_lt_one (by exact_mod_cast (by omega : 0 < h))).mpr (by exact_mod_cast hah)
    have hgt1 : 1 < (h : ℚ) / (b : ℚ) := (one_lt_div (by exact_mod_cast hb1)).mpr (by exact_mod_cast hbh)
    linarith
  have hinj1 : Set.InjOn (fun a : ℕ => (a : ℚ) / (h : ℚ)) (F : Set ℕ) := by
    intro a _ b _ hab
    have hh0 : (h : ℚ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have : (a : ℚ) = (b : ℚ) := (div_left_inj' hh0).mp hab
    exact_mod_cast this
  have hinj2 : Set.InjOn (fun a : ℕ => (h : ℚ) / (a : ℚ)) (F : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_Ico] at ha hb
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hh0 : (h : ℚ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    field_simp at hab
    exact_mod_cast hab.symm
  have hphi : F.card = Nat.totient h := by
    rw [Nat.totient]
    congr 1
    ext a
    simp only [F, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hah⟩, hcop⟩; exact ⟨hah, hcop⟩
    · rintro ⟨hah, hcop⟩
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [Nat.coprime_zero_right] at hcop
        omega
      exact ⟨⟨ha1, hah⟩, hcop⟩
  rw [hS, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2, hphi]
  omega

/-- Exact count of positive rationals of height at most `H` (for `H ≥ 1`):
`2 * ∑_{h=1}^H φ(h) - 1`. -/
theorem card_posRatsLeHeight {H : ℕ} (hH : 1 ≤ H) :
    (posRatsLeHeight H).card = 2 * (∑ h ∈ Finset.Icc 1 H, Nat.totient h) - 1 := by
  induction H, hH using Nat.le_induction with
  | base =>
    have h1 : posRatsLeHeight 1 = {1} := by
      ext x
      rw [mem_posRatsLeHeight, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hle⟩
        have hge := height_pos hx
        exact (height_eq_one_iff hx).mp (by omega)
      · rintro rfl
        exact ⟨by norm_num, by decide⟩
    rw [h1]
    simp
  | succ k hk ih =>
    have hsub : posRatsLeHeight k ⊆ posRatsLeHeight (k + 1) := by
      intro x hx
      rw [mem_posRatsLeHeight] at hx ⊢
      exact ⟨hx.1, le_trans hx.2 (Nat.le_succ k)⟩
    have hcard : (posRatsLeHeight (k + 1)).card =
        (posRatsLeHeight k).card + ((posRatsLeHeight (k + 1)) \ (posRatsLeHeight k)).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hsub]
    have hdiff := card_posRats_exact_height (h := k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hdiff
    have hsum : ∑ h ∈ Finset.Icc 1 (k + 1), Nat.totient h =
        (∑ h ∈ Finset.Icc 1 k, Nat.totient h) + Nat.totient (k + 1) := by
      have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert hmem, add_comm]
    have hsum_pos : 1 ≤ ∑ h ∈ Finset.Icc 1 k, Nat.totient h := by
      have h1mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
      have := Finset.single_le_sum (f := Nat.totient) (fun _ _ => Nat.zero_le _) h1mem
      simpa using this
    rw [hcard, ih, hdiff, hsum]
    omega

/-! ### Closed 5-cycle `1 → 3 → 1/2 → 3/2 → 2 → 1` -/

theorem T_one : T 1 = 3 := by norm_num [T, Tk]
theorem T_three : T 3 = 1 / 2 := by norm_num [T, Tk]
theorem T_half : T (1 / 2) = 3 / 2 := by norm_num [T, Tk]
theorem T_three_halves : T (3 / 2) = 2 := by norm_num [T, Tk]
theorem T_two : T 2 = 1 := by norm_num [T, Tk]

/-- The canonical 5-cycle list `[1, 3, 1/2, 3/2, 2]`. -/
def fiveCycle : List ℚ := [1, 3, 1 / 2, 3 / 2, 2]

theorem T_fiveCycle_closes : T^[5] 1 = 1 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    T_one, T_three, T_half, T_three_halves, T_two]

theorem fiveCycle_nodup : fiveCycle.Nodup := by
  simp only [fiveCycle, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true]
  norm_num

theorem fiveCycle_step_mem {x : ℚ} (hx : x ∈ fiveCycle) : T x ∈ fiveCycle := by
  simp only [fiveCycle, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [T_one]; right; left; rfl
  · rw [T_three]; right; right; left; rfl
  · rw [T_half]; right; right; right; left; rfl
  · rw [T_three_halves]; right; right; right; right; rfl
  · rw [T_two]; left; rfl

/-! ### Unstable real 2-cycle `xStar = (1 + √13) / 6` -/

/-- Branch `A` on `ℝ`. -/
def A_real (x : ℝ) : ℝ := 3 * x

/-- Branch `B` on `ℝ`. -/
noncomputable def B_real (x : ℝ) : ℝ := 1 / (x - 1)

/-- The map `T` extended to `ℝ`. -/
noncomputable def T_real (x : ℝ) : ℝ :=
  if x ≤ 1 then 3 * x else 1 / (x - 1)

/-- The repelling 2-cycle point `x* = (1 + √13) / 6`. -/
noncomputable def xStar : ℝ := (1 + Real.sqrt 13) / 6

theorem sqrt13_gt_three : (3 : ℝ) < Real.sqrt 13 := by
  have h : (3 : ℝ) = Real.sqrt 9 := by norm_num
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt13_lt_four : Real.sqrt 13 < 4 := by
  have h : (4 : ℝ) = Real.sqrt 16 := by norm_num
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem xStar_pos : 0 < xStar := by
  unfold xStar
  have := sqrt13_gt_three
  linarith

theorem xStar_lt_one : xStar < 1 := by
  unfold xStar
  have := sqrt13_lt_four
  linarith

theorem three_mul_xStar_gt_one : 1 < 3 * xStar := by
  unfold xStar
  have := sqrt13_gt_three
  linarith

theorem xStar_quadratic : 3 * xStar ^ 2 - xStar - 1 = 0 := by
  unfold xStar
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem B_real_A_real_xStar : B_real (A_real xStar) = xStar := by
  unfold B_real A_real
  have hne : 3 * xStar - 1 ≠ 0 := by linarith [three_mul_xStar_gt_one]
  rw [div_eq_iff hne]
  linarith [xStar_quadratic]

theorem T_real_xStar : T_real xStar = 3 * xStar := by
  simp [T_real, le_of_lt xStar_lt_one]

theorem T_real_three_xStar : T_real (3 * xStar) = xStar := by
  simp only [T_real, not_le.mpr three_mul_xStar_gt_one, ↓reduceIte]
  exact B_real_A_real_xStar

theorem T_real_two_cycle_xStar : T_real^[2] xStar = xStar := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [T_real_xStar, T_real_three_xStar]

theorem xStar_multiplier_eq :
    -(3 : ℝ) * xStar ^ 2 = -(7 + Real.sqrt 13) / 6 := by
  unfold xStar
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem xStar_multiplier_lt_neg_one : -(7 + Real.sqrt 13) / 6 < -1 := by
  have := sqrt13_gt_three
  linarith

theorem hasDerivAt_BA_xStar :
    HasDerivAt (fun x : ℝ => B_real (A_real x)) (-(7 + Real.sqrt 13) / 6) xStar := by
  have hmul3 : HasDerivAt (fun x : ℝ => 3 * x) 3 xStar := by
    simpa using (hasDerivAt_id xStar).const_mul (3 : ℝ)
  have hlin : HasDerivAt (fun x : ℝ => 3 * x - 1) 3 xStar := by
    have h := HasDerivAt.sub hmul3 (hasDerivAt_const xStar (1 : ℝ))
    rw [sub_zero] at h
    exact h
  have hne : 3 * xStar - 1 ≠ 0 := by linarith [three_mul_xStar_gt_one]
  have hinv : HasDerivAt (fun x : ℝ => (3 * x - 1)⁻¹) (-(3 : ℝ) / (3 * xStar - 1) ^ 2) xStar :=
    hlin.inv hne
  have hval : -(3 : ℝ) / (3 * xStar - 1) ^ 2 = -(7 + Real.sqrt 13) / 6 := by
    have hprod : (3 * xStar - 1) * xStar = 1 := by linarith [xStar_quadratic]
    have hsq : (3 * xStar - 1) ^ 2 * xStar ^ 2 = 1 := by
      calc (3 * xStar - 1) ^ 2 * xStar ^ 2
          = ((3 * xStar - 1) * xStar) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hprod]
        _ = 1 := one_pow 2
    have hne2 : (3 * xStar - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    rw [← xStar_multiplier_eq, div_eq_iff hne2]
    nlinarith
  have hfun : (fun x : ℝ => B_real (A_real x)) = (fun x : ℝ => (3 * x - 1)⁻¹) := by
    funext x
    simp [B_real, A_real, one_div]
  rw [hfun, ← hval]
  exact hinv

/-- Proposition 5(1): `xStar ∈ (0, 1)`, `3 * xStar > 1`, and `xStar ↔ 3 * xStar` is a
real 2-cycle of `T_real`. -/
theorem xStar_real_two_cycle :
    0 < xStar ∧ xStar < 1 ∧ 1 < 3 * xStar ∧
      T_real xStar = 3 * xStar ∧ T_real (3 * xStar) = xStar :=
  ⟨xStar_pos, xStar_lt_one, three_mul_xStar_gt_one, T_real_xStar, T_real_three_xStar⟩

/-- Proposition 5(1): `(B ∘ A)'(xStar) = -(7 + √13) / 6 < -1`, so the real 2-cycle is
repelling. -/
theorem hasDerivAt_BA_xStar_lt_neg_one :
    HasDerivAt (fun x : ℝ => B_real (A_real x)) (-(7 + Real.sqrt 13) / 6) xStar ∧
      -(7 + Real.sqrt 13) / 6 < -1 :=
  ⟨hasDerivAt_BA_xStar, xStar_multiplier_lt_neg_one⟩

theorem inv_xStar_eq : 1 / xStar = (Real.sqrt 13 - 1) / 2 := by
  have hx : xStar ≠ 0 := ne_of_gt xStar_pos
  rw [div_eq_iff hx]
  unfold xStar
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Eigenvector identity `[[0, 1], [3, -1]] * [x*, 1]^T = (1 / x*) • [x*, 1]^T`. -/
theorem matBA_eigenvector_xStar :
    Matrix.mulVec !![(0 : ℝ), 1; 3, -1] ![xStar, 1] = (1 / xStar) • ![xStar, 1] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hx : xStar ≠ 0 := ne_of_gt xStar_pos
    field_simp
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hx : xStar ≠ 0 := ne_of_gt xStar_pos
    field_simp
    linarith [xStar_quadratic]

/-! ### Sibling map `2x` (`x ≤ 1`), `1/(3x - 3)` (`x > 1`) and its 5-cycle -/

/-- Sibling piecewise Möbius map: `2x` for `x ≤ 1`, `1/(3x - 3)` for `x > 1`. -/
def siblingT (x : ℚ) : ℚ :=
  if x ≤ 1 then 2 * x else 1 / (3 * x - 3)

/-- The 5-cycle `[1, 2, 1/3, 2/3, 4/3]` of `siblingT`. -/
def siblingFiveCycle : List ℚ := [1, 2, 1 / 3, 2 / 3, 4 / 3]

theorem siblingT_fiveCycle :
    siblingT 1 = 2 ∧
    siblingT 2 = 1 / 3 ∧
    siblingT (1 / 3) = 2 / 3 ∧
    siblingT (2 / 3) = 4 / 3 ∧
    siblingT (4 / 3) = 1 := by
  norm_num [siblingT]

theorem siblingT_fiveCycle_closes : siblingT^[5] 1 = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := siblingT_fiveCycle
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    h1, h2, h3, h4, h5]

theorem siblingFiveCycle_nodup : siblingFiveCycle.Nodup := by
  simp only [siblingFiveCycle, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true]
  norm_num

end TripleOrFlip
