/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.Basic
public import TripleOrFlip.FlipDescent
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Proposition 4: In-Degree Asymmetry and Non-Conjugacy to Javaheri's Map

Formalizes Proposition 4 (`prop_non_conjugacy`) in full:
- Exact preimage characterization and cardinality for `TPos` on `PosRat`:
  `Fintype.card {x : PosRat // TPos x = y} = 2` for `y ≤ 3` (explicitly `{y/3, 1 + 1/y}`),
  and `Fintype.card {x : PosRat // TPos x = y} = 1` for `y > 3` (explicitly `{1 + 1/y}`).
- `T` has no fixed point in `ℚ_{>0}` (via irrationality of `φ`).
- Javaheri's rational map `θ` and two-parameter family `φ_{a,b}` (`a, b > 0`) on
  `NonnegRat := {x : ℚ // 0 ≤ x}` are everywhere 2-to-1 and fix `0`.
- No bijection `Φ : PosRat ≃ NonnegRat` (nor any bijection to any everywhere 2-to-1 map or
  any map with a fixed point) conjugates `TPos` to `θ` or any `φ_{a,b}`.
-/

@[expose] public section

namespace TripleOrFlip

/-- Nonnegative rational numbers `ℚ_{≥0}`. -/
abbrev NonnegRat : Type := {x : ℚ // 0 ≤ x}

/-! ### Exact preimages of `T` on `PosRat` -/

/-- The unique `B`-preimage `1 + 1/y` of any `y : PosRat`. -/
def preB (y : PosRat) : PosRat :=
  ⟨1 + 1 / y.val, id (α := 0 < 1 + 1 / y.val) (add_pos zero_lt_one (one_div_pos.mpr y.property))⟩

/-- The `A`-preimage `y / 3` of `y : PosRat`. -/
def preA (y : PosRat) : PosRat :=
  ⟨y.val / 3, id (α := 0 < y.val / 3) (div_pos y.property (Nat.cast_pos.mpr (Nat.succ_pos 2)))⟩

theorem preB_gt_one (y : PosRat) : 1 < (preB y).val := by
  simp only [preB]
  have hy : 0 < y.val := y.property
  have : 0 < 1 / y.val := one_div_pos.mpr hy
  linarith

theorem TPos_preB (y : PosRat) : TPos (preB y) = y := by
  apply Subtype.ext
  rw [TPos_val, T_of_gt_one (preB_gt_one y)]
  simp only [preB, B]
  have hy : y.val ≠ 0 := ne_of_gt y.property
  field_simp
  ring

theorem preA_le_one {y : PosRat} (hy : y.val ≤ 3) : (preA y).val ≤ 1 := by
  simp only [preA]; linarith

theorem TPos_preA {y : PosRat} (hy : y.val ≤ 3) : TPos (preA y) = y := by
  apply Subtype.ext
  rw [TPos_val, T_of_le_one (preA_le_one hy)]
  simp only [preA, A]
  ring

theorem preA_ne_preB {y : PosRat} (hy : y.val ≤ 3) : preA y ≠ preB y := by
  intro heq
  have h1 : (preA y).val ≤ 1 := preA_le_one hy
  have h2 : 1 < (preB y).val := preB_gt_one y
  rw [heq] at h1
  linarith

/-- Explicit finite set of preimages of `y : PosRat` under `TPos`. -/
def preimagesTPos (y : PosRat) : Finset PosRat :=
  if y.val ≤ 3 then {preA y, preB y} else {preB y}

theorem mem_preimagesTPos (x y : PosRat) : x ∈ preimagesTPos y ↔ TPos x = y := by
  have hpreB_gt : 1 < (preB y).val := by
    simp only [preB]
    have : 0 < 1 / y.val := one_div_pos.mpr y.property
    linarith
  have hTPos_preB : TPos (preB y) = y := by
    apply Subtype.ext
    change Tk 3 (preB y).val = y.val
    simp only [Tk, not_le.mpr hpreB_gt, ↓reduceIte]
    simp only [preB]
    have hy : y.val ≠ 0 := ne_of_gt y.property
    field_simp
    ring
  unfold preimagesTPos
  split_ifs with hy
  · rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · apply Subtype.ext
        change Tk 3 (preA y).val = y.val
        have hle : (preA y).val ≤ 1 := by simp only [preA]; linarith
        simp only [Tk, hle, ↓reduceIte]
        simp only [preA]
        norm_num; ring
      · exact hTPos_preB
    · intro hT
      have hTval : Tk 3 x.val = y.val := congrArg Subtype.val hT
      by_cases hx1 : x.val ≤ 1
      · left
        simp only [Tk, hx1, ↓reduceIte] at hTval
        norm_num at hTval
        apply Subtype.ext
        simp only [preA]; linarith
      · right
        have hgt : 1 < x.val := lt_of_not_ge hx1
        simp only [Tk, not_le.mpr hgt, ↓reduceIte] at hTval
        apply Subtype.ext
        simp only [preB]
        have hxne : x.val - 1 ≠ 0 := by linarith
        have hyne : y.val ≠ 0 := ne_of_gt y.property
        have hmul : 1 = y.val * (x.val - 1) := (div_eq_iff hxne).mp hTval
        field_simp
        linarith
  · rw [Finset.mem_singleton]
    have hgt3 : 3 < y.val := lt_of_not_ge hy
    constructor
    · rintro rfl; exact hTPos_preB
    · intro hT
      have hTval : Tk 3 x.val = y.val := congrArg Subtype.val hT
      by_cases hx1 : x.val ≤ 1
      · simp only [Tk, hx1, ↓reduceIte] at hTval
        norm_num at hTval
        linarith
      · have hgt : 1 < x.val := lt_of_not_ge hx1
        simp only [Tk, not_le.mpr hgt, ↓reduceIte] at hTval
        apply Subtype.ext
        simp only [preB]
        have hxne : x.val - 1 ≠ 0 := by linarith
        have hyne : y.val ≠ 0 := ne_of_gt y.property
        have hmul : 1 = y.val * (x.val - 1) := (div_eq_iff hxne).mp hTval
        field_simp
        linarith

instance instFintypePreimageTPos (y : PosRat) : Fintype {x : PosRat // TPos x = y} :=
  Fintype.ofFinset (preimagesTPos y) (fun x => mem_preimagesTPos x y)

/-- Proposition 4(1): exact in-degree of `TPos` is `2` for `y ≤ 3` and `1` for `y > 3`. -/
theorem card_preimage_TPos_le_three {y : PosRat} (hy : y.val ≤ 3) :
    Fintype.card {x : PosRat // TPos x = y} = 2 := by
  rw [Fintype.card_of_subtype (preimagesTPos y) (fun x => mem_preimagesTPos x y)]
  simp only [preimagesTPos, hy, ↓reduceIte, Finset.card_pair (preA_ne_preB hy)]

theorem card_preimage_TPos_gt_three {y : PosRat} (hy : 3 < y.val) :
    Fintype.card {x : PosRat // TPos x = y} = 1 := by
  rw [Fintype.card_of_subtype (preimagesTPos y) (fun x => mem_preimagesTPos x y)]
  simp only [preimagesTPos, not_le.mpr hy, ↓reduceIte, Finset.card_singleton]

theorem TPos_unique_preimage_of_gt_three {y : PosRat} (hy : 3 < y.val)
    {x₁ x₂ : PosRat} (h1 : TPos x₁ = y) (h2 : TPos x₂ = y) : x₁ = x₂ := by
  have hm1 := (mem_preimagesTPos x₁ y).mpr h1
  have hm2 := (mem_preimagesTPos x₂ y).mpr h2
  simp only [preimagesTPos, not_le.mpr hy, ↓reduceIte, Finset.mem_singleton] at hm1 hm2
  exact hm1.trans hm2.symm

/-! ### Non-existence of rational fixed points of `T` on `ℚ_{>0}` -/

/-- Proposition 4(2): `T` has no fixed point in `ℚ_{>0}`. -/
theorem T_no_fixed_point {x : ℚ} (hx : 0 < x) : T x ≠ x := by
  intro hfix
  by_cases hle : x ≤ 1
  · rw [T_of_le_one hle, A] at hfix
    linarith
  · have hgt : 1 < x := lt_of_not_ge hle
    rw [T_of_gt_one hgt, B] at hfix
    have hxne : x - 1 ≠ 0 := by linarith
    have hmul : 1 = x * (x - 1) := (div_eq_iff hxne).mp hfix
    have hquad : ((x : ℝ)) ^ 2 - (x : ℝ) - 1 = 0 := by
      have hq : x ^ 2 - x - 1 = 0 := by linarith
      exact_mod_cast hq
    have hgtR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hgt
    have hphi_eq : (x : ℝ) = phi := by
      have hfact : ((x : ℝ) - phi) * ((x : ℝ) + phi - 1) = 0 := by
        have hsq := phi_sq
        nlinarith
      rcases mul_eq_zero.mp hfact with h1 | h2
      · linarith
      · linarith [phi_gt_one]
    exact irrational_phi ⟨x, hphi_eq⟩

theorem TPos_no_fixed_point (x : PosRat) : TPos x ≠ x := by
  intro h
  exact T_no_fixed_point x.property (congrArg Subtype.val h)

/-! ### Javaheri's map `θ` and two-parameter family `φ_{a,b}` on `NonnegRat` -/

/-- Javaheri's two-parameter rational map `φ_{a,b}` (`a, b > 0`):
`(x - 1) / a` for `x ≥ 1` and `b * x / (1 - x)` for `0 ≤ x < 1`. -/
def javaheriPhi (a b x : ℚ) : ℚ :=
  if 1 ≤ x then (x - 1) / a else (b * x) / (1 - x)

/-- Javaheri's (2012) map `θ = φ_{3,2}`: `(x - 1) / 3` for `x ≥ 1`, `2x / (1 - x)` for `0 ≤ x < 1`. -/
def javaheriTheta (x : ℚ) : ℚ :=
  javaheriPhi 3 2 x

theorem javaheriPhi_nonneg {a b : ℚ} (ha : 0 < a) (hb : 0 < b) {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ javaheriPhi a b x := by
  unfold javaheriPhi
  split_ifs with h
  · exact div_nonneg (sub_nonneg.mpr h) (le_of_lt ha)
  · have hlt : x < 1 := lt_of_not_ge h
    exact div_nonneg (mul_nonneg (le_of_lt hb) hx) (le_of_lt (sub_pos.mpr hlt))

/-- `φ_{a,b}` restricted to `NonnegRat`. -/
def javaheriPhiNonneg (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (x : NonnegRat) : NonnegRat :=
  ⟨javaheriPhi a b x.val, javaheriPhi_nonneg ha hb x.property⟩

/-- `θ = φ_{3,2}` restricted to `NonnegRat`. -/
abbrev javaheriThetaNonneg : NonnegRat → NonnegRat :=
  javaheriPhiNonneg 3 2 (id (α := (0 : ℚ) < 3) (Nat.cast_pos.mpr (Nat.succ_pos 2)))
    (id (α := (0 : ℚ) < 2) (Nat.cast_pos.mpr (Nat.succ_pos 1)))

theorem javaheriPhiNonneg_fixes_zero {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    javaheriPhiNonneg a b ha hb ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
  apply Subtype.ext
  simp [javaheriPhiNonneg, javaheriPhi]

theorem javaheriThetaNonneg_fixes_zero :
    javaheriThetaNonneg ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ :=
  javaheriPhiNonneg_fixes_zero (by norm_num) (by norm_num)

/-- First inverse branch of `φ_{a,b}`: `y ↦ a * y + 1 ∈ [1, ∞)`. -/
def javaheriPre1 (a : ℚ) (ha : 0 < a) (y : NonnegRat) : NonnegRat :=
  ⟨a * y.val + 1, id (α := 0 ≤ a * y.val + 1) (add_nonneg (mul_nonneg (le_of_lt ha) y.property) zero_le_one)⟩

/-- Second inverse branch of `φ_{a,b}`: `y ↦ y / (y + b) ∈ [0, 1)`. -/
def javaheriPre2 (b : ℚ) (hb : 0 < b) (y : NonnegRat) : NonnegRat :=
  ⟨y.val / (y.val + b), div_nonneg y.property (add_nonneg y.property (le_of_lt hb))⟩

theorem javaheriPre1_ge_one {a : ℚ} (ha : 0 < a) (y : NonnegRat) :
    1 ≤ (javaheriPre1 a ha y).val := by
  simp only [javaheriPre1]
  have := y.property
  nlinarith

theorem javaheriPre2_lt_one {b : ℚ} (hb : 0 < b) (y : NonnegRat) :
    (javaheriPre2 b hb y).val < 1 := by
  simp only [javaheriPre2]
  have hden : 0 < y.val + b := by have := y.property; linarith
  exact (div_lt_one hden).mpr (by linarith)

theorem javaheriPre1_ne_pre2 {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (y : NonnegRat) :
    javaheriPre1 a ha y ≠ javaheriPre2 b hb y := by
  intro h
  have h1 := javaheriPre1_ge_one ha y
  have h2 := javaheriPre2_lt_one hb y
  rw [h] at h1
  linarith

theorem javaheriPhiNonneg_pre1 {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (y : NonnegRat) :
    javaheriPhiNonneg a b ha hb (javaheriPre1 a ha y) = y := by
  apply Subtype.ext
  have hge : 1 ≤ (javaheriPre1 a ha y).val := javaheriPre1_ge_one ha y
  simp only [javaheriPhiNonneg, javaheriPhi, hge, ↓reduceIte]
  simp only [javaheriPre1]
  have ha0 : a ≠ 0 := ne_of_gt ha
  field_simp
  ring

theorem javaheriPhiNonneg_pre2 {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (y : NonnegRat) :
    javaheriPhiNonneg a b ha hb (javaheriPre2 b hb y) = y := by
  apply Subtype.ext
  have hlt : ¬ (1 ≤ (javaheriPre2 b hb y).val) := not_le.mpr (javaheriPre2_lt_one hb y)
  simp only [javaheriPhiNonneg, javaheriPhi, hlt, ↓reduceIte]
  simp only [javaheriPre2]
  have hden : y.val + b ≠ 0 := by have := y.property; linarith
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hsub : 1 - y.val / (y.val + b) = b / (y.val + b) := by
    field_simp; ring
  rw [hsub]
  field_simp

/-- Explicit 2-element preimage set of `y` under `φ_{a,b}`. -/
def preimagesJavaheri (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (y : NonnegRat) : Finset NonnegRat :=
  {javaheriPre1 a ha y, javaheriPre2 b hb y}

theorem mem_preimagesJavaheri {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (x y : NonnegRat) :
    x ∈ preimagesJavaheri a b ha hb y ↔ javaheriPhiNonneg a b ha hb x = y := by
  unfold preimagesJavaheri
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · apply Subtype.ext
      have hge : 1 ≤ (javaheriPre1 a ha y).val := by simp only [javaheriPre1]; have := y.property; nlinarith
      simp only [javaheriPhiNonneg, javaheriPhi, hge, ↓reduceIte]
      simp only [javaheriPre1]
      have ha0 : a ≠ 0 := ne_of_gt ha
      field_simp; ring
    · apply Subtype.ext
      have hden : 0 < y.val + b := by have := y.property; linarith
      have hlt : ¬ (1 ≤ (javaheriPre2 b hb y).val) :=
        not_le.mpr ((div_lt_one hden).mpr (by linarith))
      simp only [javaheriPhiNonneg, javaheriPhi, hlt, ↓reduceIte]
      simp only [javaheriPre2]
      have hden0 : y.val + b ≠ 0 := ne_of_gt hden
      have hb0 : b ≠ 0 := ne_of_gt hb
      have hsub : 1 - y.val / (y.val + b) = b / (y.val + b) := by field_simp; ring
      rw [hsub]; field_simp
  · intro h
    have hval : javaheriPhi a b x.val = y.val := congrArg Subtype.val h
    unfold javaheriPhi at hval
    split_ifs at hval with hx1
    · left
      apply Subtype.ext
      simp only [javaheriPre1]
      have ha0 : a ≠ 0 := ne_of_gt ha
      have hmul := (div_eq_iff ha0).mp hval
      linarith
    · right
      apply Subtype.ext
      simp only [javaheriPre2]
      have hlt : x.val < 1 := lt_of_not_ge hx1
      have hsub : 1 - x.val ≠ 0 := by linarith
      have hden : y.val + b ≠ 0 := by have := y.property; linarith
      have hmul := (div_eq_iff hsub).mp hval
      rw [eq_div_iff hden]
      linarith

instance instFintypePreimageJavaheri (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (y : NonnegRat) :
    Fintype {x : NonnegRat // javaheriPhiNonneg a b ha hb x = y} :=
  Fintype.ofFinset (preimagesJavaheri a b ha hb y) (fun x => mem_preimagesJavaheri ha hb x y)

/-- Every `φ_{a,b}` (`a, b > 0`) is everywhere 2-to-1 on `ℚ_{≥0}`. -/
theorem card_preimage_javaheriPhi {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (y : NonnegRat) :
    Fintype.card {x : NonnegRat // javaheriPhiNonneg a b ha hb x = y} = 2 := by
  rw [Fintype.card_of_subtype (preimagesJavaheri a b ha hb y) (fun x => mem_preimagesJavaheri ha hb x y)]
  exact Finset.card_pair (javaheriPre1_ne_pre2 ha hb y)

theorem card_preimage_javaheriTheta (y : NonnegRat) :
    Fintype.card {x : NonnegRat // javaheriThetaNonneg x = y} = 2 :=
  card_preimage_javaheriPhi (a := 3) (b := 2) (by norm_num) (by norm_num) y

/-! ### Non-conjugacy theorems -/

/-- No bijection conjugates `TPos` to any everywhere ≥2-to-1 map `g : α → α`. -/
theorem not_conjugate_of_two_to_one {α : Type*} (g : α → α)
    (h2 : ∀ z : α, ∃ u₁ u₂ : α, u₁ ≠ u₂ ∧ g u₁ = z ∧ g u₂ = z) :
    ¬ ∃ Φ : PosRat ≃ α, ∀ x : PosRat, Φ (TPos x) = g (Φ x) := by
  rintro ⟨Φ, hconj⟩
  let y : PosRat := ⟨4, by norm_num⟩
  obtain ⟨u₁, u₂, hne, hg1, hg2⟩ := h2 (Φ y)
  let x₁ : PosRat := Φ.symm u₁
  let x₂ : PosRat := Φ.symm u₂
  have hT1 : TPos x₁ = y := Φ.injective (by
    rw [hconj x₁]; simpa [x₁] using hg1)
  have hT2 : TPos x₂ = y := Φ.injective (by
    rw [hconj x₂]; simpa [x₂] using hg2)
  have hxeq : x₁ = x₂ := TPos_unique_preimage_of_gt_three (y := y) (by norm_num) hT1 hT2
  exact hne (by simpa [x₁, x₂] using congrArg Φ hxeq)

/-- No bijection conjugates `TPos` to any map `g : α → α` having a fixed point. -/
theorem not_conjugate_of_fixed_point {α : Type*} (g : α → α) (hfix : ∃ z : α, g z = z) :
    ¬ ∃ Φ : PosRat ≃ α, ∀ x : PosRat, Φ (TPos x) = g (Φ x) := by
  rintro ⟨Φ, hconj⟩
  obtain ⟨z, hz⟩ := hfix
  let x : PosRat := Φ.symm z
  have hTx : TPos x = x := Φ.injective (by
    rw [hconj x]; simpa [x] using hz)
  exact TPos_no_fixed_point x hTx

/-- Proposition 4(4): no bijection `PosRat ≃ NonnegRat` conjugates `T` to any `φ_{a,b}` (`a, b > 0`). -/
theorem not_conjugate_javaheriPhi {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    ¬ ∃ Φ : PosRat ≃ NonnegRat, ∀ x : PosRat, Φ (TPos x) = javaheriPhiNonneg a b ha hb (Φ x) :=
  not_conjugate_of_two_to_one (javaheriPhiNonneg a b ha hb) fun z =>
    ⟨javaheriPre1 a ha z, javaheriPre2 b hb z,
      javaheriPre1_ne_pre2 ha hb z,
      javaheriPhiNonneg_pre1 ha hb z,
      javaheriPhiNonneg_pre2 ha hb z⟩

/-- Proposition 4(4), specialization to Javaheri's map `θ = φ_{3,2}`. -/
theorem not_conjugate_javaheriTheta :
    ¬ ∃ Φ : PosRat ≃ NonnegRat, ∀ x : PosRat, Φ (TPos x) = javaheriThetaNonneg (Φ x) :=
  not_conjugate_javaheriPhi (by norm_num) (by norm_num)

end TripleOrFlip
