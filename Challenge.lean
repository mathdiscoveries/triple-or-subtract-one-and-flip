/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Palomar Challenge: Structural Bounds and Evidence for the Triple-or-Subtract-One-and-Flip Map

Statement-first specification for the 63 compared declarations of `TripleOrFlip`. Together they
support the 5 proved main results of version 3, which `TripleOrFlip/PaperDraft3.lean` states as
one theorem each (`paper_*`):
- Theorem 1 (`B_num_den`, `B_coprime`, `flip_height_descent`, `flip_finite_return`,
  `no_rational_infinite_flip_orbit`, `irrational_phi`, `real_infinite_flip_orbit_iff_phi`,
  `isCanonicalCF_contFrac`, `evalCF_contFrac`, `flip_cf_shift`): lowest-terms flip descent,
  finite return to `(0, 1]`, irrationality and real uniqueness of the golden ratio `phi`,
  and exact canonical continued-fraction shift under `B`.
- Theorem 2 (`matB_pow`, `trace_matB_pow_mul_matA_pow`, `det_matB_pow_mul_matA_pow`,
  `int_eigenvalues_of_rat_fixed_point`, `no_rat_fixed_point_Bn_Am`, `no_one_circuit_cycle`,
  `cycle_has_two_circuits`, `fiveCycle_is_two_circuit`): Fibonacci matrix power law,
  integer-eigenvalue bound, exclusion of rational `B^n ∘ A^m` fixed points for
  `m, n ≥ 1`, hence no rational 1-circuit cycle of `T`, and at least two transitions in each
  direction on every positive rational cycle of `T` (attained by the 5-cycle).
- Theorem 3 (`T2_reaches_one`, `T2_one`, `T2_two`, `T2_two_cycle_closes`, `T2_unique_cycle`,
  `T2_height_bound`, `T2_tightness_249_499`): every positive rational reaches `1` under
  `T_2`, whose unique positive rational cycle is `1 → 2 → 1`. For positive rational starts
  `x ≠ 1`, the sharp orbit height bound is `2 * height x - 2`, attained from `249/499`.
- Proposition 4 (`card_preimage_TPos_le_three`, `card_preimage_TPos_gt_three`,
  `T_no_fixed_point`, `javaheriPhiNonneg_fixes_zero`, `card_preimage_javaheriPhi`,
  `not_conjugate_javaheriPhi`, `javaheriThetaNonneg_fixes_zero`,
  `card_preimage_javaheriTheta`, `not_conjugate_javaheriTheta`): in-degree asymmetry and
  absence of fixed points of `T` on positive rationals, and non-conjugacy to Javaheri's
  `φ_{a,b}` and `θ`.
- Proposition 5 (`T_one`, `T_three`, `T_half`, `T_three_halves`, `T_two`,
  `T_fiveCycle_closes`, `fiveCycle_nodup`, `card_posRatsLeHeight`, `xStar_real_two_cycle`,
  `T_real_two_cycle_xStar`, `hasDerivAt_BA_xStar`, `hasDerivAt_BA_xStar_lt_neg_one`,
  `matBA_eigenvector_xStar`,
  `siblingT_fiveCycle`, `siblingT_fiveCycle_closes`,
  `siblingFiveCycle_nodup`, `conjecture6_iff_bounded_and_unique_cycle`,
  `unique_cycle_len_le_20`, `worked_orbit_4_7`, `worked_orbit_2_7`, `worked_orbit_5`,
  `worked_orbit_1189_1549`, `record_orbit_40_469`, `record_orbit_901_864`,
  `T4_seven_cycle`, `T4_extra_40_cycle_203_605`, `T4_extra_40_cycle_2216_919`,
  `T4_record_climber_82_457`, `mut2_extra_26_cycle_25_41`): pure-kernel cycle uniqueness
  on positive rationals through length `1 ≤ L ≤ 20`, structural witnesses, worked and record
  orbits, `T_4` witnesses, and the `mut2` negative-mutation control.

The 63 compared theorem bodies carry intentional `sorry` specification placeholders (plus
4 proved helper lemmas required inside subtype/Fintype definitions); the complete
zero-`sorry`, zero-`native_decide` proofs live in `Solution.lean` and the `TripleOrFlip`
library. Open Conjecture 6 is stated faithfully as a `Prop` (`Conjecture6`) without being
claimed proved.
-/

@[expose] public section

namespace TripleOrFlip

open scoped BigOperators

/-! ### Core maps, subtypes, height, cycles, and continued fractions -/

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

/-- Helper positivity lemma guaranteeing well-definedness of `TkPos`. -/
theorem Tk_pos {k : ℕ} (hk : 1 ≤ k) {x : ℚ} (hx : 0 < x) : 0 < Tk k x := by
  unfold Tk
  split_ifs with h
  · have hk' : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    exact mul_pos hk' hx
  · have hgt : 1 < x := lt_of_not_ge h
    exact one_div_pos.mpr (sub_pos.mpr hgt)

/-- `Tk` restricted to `PosRat` (for `k ≥ 1`). -/
def TkPos (k : ℕ) (hk : 1 ≤ k) (x : PosRat) : PosRat :=
  ⟨Tk k x.1, Tk_pos hk x.2⟩

/-- `T` restricted to `PosRat`. -/
def TPos (x : PosRat) : PosRat :=
  TkPos 3 (id (α := 1 ≤ 3) (Nat.le_succ_of_le (Nat.le_succ_of_le Nat.le.refl))) x

/-- Rational height `H(x) = max(|num(x)|, den(x))`. -/
def height (x : ℚ) : ℕ := max x.num.natAbs x.den

/-- The finite set of all positive rationals of height at most `H`. -/
def posRatsLeHeight (H : ℕ) : Finset ℚ :=
  (((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun pq => Nat.Coprime pq.1 pq.2)).image
    (fun pq => (pq.1 : ℚ) / (pq.2 : ℚ))

/-- The canonical 5-cycle list `[1, 3, 1/2, 3/2, 2]`. -/
def fiveCycle : List ℚ := [1, 3, 1 / 2, 3 / 2, 2]

/-- Branch `A` on `ℝ`. -/
def A_real (x : ℝ) : ℝ := 3 * x

/-- Branch `B` on `ℝ`. -/
noncomputable def B_real (x : ℝ) : ℝ := 1 / (x - 1)

/-- The map `T` extended to `ℝ`. -/
noncomputable def T_real (x : ℝ) : ℝ :=
  if x ≤ 1 then 3 * x else 1 / (x - 1)

/-- The repelling 2-cycle point `x* = (1 + √13) / 6`. -/
noncomputable def xStar : ℝ := (1 + Real.sqrt 13) / 6

/-- Sibling piecewise Möbius map: `2x` for `x ≤ 1`, `1/(3x - 3)` for `x > 1`. -/
def siblingT (x : ℚ) : ℚ :=
  if x ≤ 1 then 2 * x else 1 / (3 * x - 3)

/-- The 5-cycle `[1, 2, 1/3, 2/3, 4/3]` of `siblingT`. -/
def siblingFiveCycle : List ℚ := [1, 2, 1 / 3, 2 / 3, 4 / 3]

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Evaluate a finite simple continued fraction `[a₀; a₁, ..., aᵣ]` as a rational number. -/
def evalCF : List ℕ → ℚ
  | [] => 0
  | [a] => (a : ℚ)
  | a :: b :: rest => (a : ℚ) + 1 / evalCF (b :: rest)

/-- Canonical tail condition for `[a₁, ..., aᵣ]`: every term is `≥ 1` and the final term is `≥ 2`. -/
def IsCanonicalTail : List ℕ → Prop
  | [] => True
  | [a] => 2 ≤ a
  | a :: b :: rest => 1 ≤ a ∧ IsCanonicalTail (b :: rest)

/-- Canonical finite simple continued fraction: nonempty, all terms after `a₀` are `≥ 1`,
and the final term is `≥ 2` whenever length `≥ 2`. -/
def IsCanonicalCF : List ℕ → Prop
  | [] => False
  | [_] => True
  | _ :: b :: rest => IsCanonicalTail (b :: rest)

/-- Computable Euclidean simple continued fraction of `p / q`. -/
def contFracAux (p q : ℕ) : List ℕ :=
  if _hq : q = 0 then []
  else (p / q) :: contFracAux q (p % q)
termination_by q
decreasing_by exact Nat.mod_lt p (Nat.pos_of_ne_zero ‹q ≠ 0›)

/-- Canonical simple continued fraction of a nonnegative rational `x`. -/
def contFrac (x : ℚ) : List ℕ :=
  contFracAux x.num.natAbs x.den

/-- Projective integer matrix for `A(x) = 3x`. -/
def matA : Matrix (Fin 2) (Fin 2) ℤ := !![3, 0; 0, 1]

/-- Projective integer matrix for `B(x) = 1/(x - 1)`. -/
def matB : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -1]

/-- Branch taken by `T` at a point: `.A` (`x ≤ 1`) or `.B` (`x > 1`). -/
inductive Branch : Type where
  | A : Branch
  | B : Branch
  deriving DecidableEq, Repr, BEq

/-- The branch taken by `T` at `x : ℚ`. -/
def branchOf (x : ℚ) : Branch :=
  if x ≤ 1 then .A else .B

/-- Number of `A → B` transitions around a periodic orbit of length `L` starting at `x`. -/
def abTransitions (x : ℚ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun i =>
    branchOf (T^[i] x) = .A ∧ branchOf (T^[(i + 1) % L] x) = .B)).card

/-- Number of `B → A` transitions around a periodic orbit of length `L` starting at `x`. -/
def baTransitions (x : ℚ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun i =>
    branchOf (T^[i] x) = .B ∧ branchOf (T^[(i + 1) % L] x) = .A)).card

/-- The companion multiplier-2 map `T_2(x) = 2x` (`x ≤ 1`), `1/(x - 1)` (`x > 1`). -/
abbrev T2 (x : ℚ) : ℚ := Tk 2 x

/-- Nonnegative rational numbers `ℚ_{≥0}`. -/
abbrev NonnegRat : Type := {x : ℚ // 0 ≤ x}

/-- The unique `B`-preimage `1 + 1/y` of any `y : PosRat`. -/
def preB (y : PosRat) : PosRat :=
  ⟨1 + 1 / y.val, id (α := 0 < 1 + 1 / y.val) (add_pos zero_lt_one (one_div_pos.mpr y.property))⟩

/-- The `A`-preimage `y / 3` of `y : PosRat`. -/
def preA (y : PosRat) : PosRat :=
  ⟨y.val / 3, id (α := 0 < y.val / 3) (div_pos y.property (Nat.cast_pos.mpr (Nat.succ_pos 2)))⟩

/-- Explicit finite set of preimages of `y : PosRat` under `TPos`. -/
def preimagesTPos (y : PosRat) : Finset PosRat :=
  if y.val ≤ 3 then {preA y, preB y} else {preB y}

/-- Helper membership characterization required by `instFintypePreimageTPos`. -/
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

/-- Javaheri's two-parameter rational map `φ_{a,b}` (`a, b > 0`):
`(x - 1) / a` for `x ≥ 1` and `b * x / (1 - x)` for `0 ≤ x < 1`. -/
def javaheriPhi (a b x : ℚ) : ℚ :=
  if 1 ≤ x then (x - 1) / a else (b * x) / (1 - x)

/-- Helper nonnegativity lemma guaranteeing well-definedness of `javaheriPhiNonneg`. -/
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

/-- First inverse branch of `φ_{a,b}`: `y ↦ a * y + 1 ∈ [1, ∞)`. -/
def javaheriPre1 (a : ℚ) (ha : 0 < a) (y : NonnegRat) : NonnegRat :=
  ⟨a * y.val + 1, id (α := 0 ≤ a * y.val + 1) (add_nonneg (mul_nonneg (le_of_lt ha) y.property) zero_le_one)⟩

/-- Second inverse branch of `φ_{a,b}`: `y ↦ y / (y + b) ∈ [0, 1)`. -/
def javaheriPre2 (b : ℚ) (hb : 0 < b) (y : NonnegRat) : NonnegRat :=
  ⟨y.val / (y.val + b), div_nonneg y.property (add_nonneg y.property (le_of_lt hb))⟩

/-- Explicit 2-element preimage set of `y` under `φ_{a,b}`. -/
def preimagesJavaheri (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (y : NonnegRat) : Finset NonnegRat :=
  {javaheriPre1 a ha y, javaheriPre2 b hb y}

/-- Helper membership characterization required by `instFintypePreimageJavaheri`. -/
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

/-- The canonical 5-cycle as a `Finset ℚ`: `{1, 3, 1/2, 3/2, 2}`. -/
def fiveCycleFinset : Finset ℚ := {1, 3, 1 / 2, 3 / 2, 2}

/-- Open Conjecture 6 (unsettled; stated as a `Prop` only):
every positive rational reaches `1` under `T` (and hence enters the 5-cycle
`1 → 3 → 1/2 → 3/2 → 2 → 1`). -/
def Conjecture6 : Prop :=
  ∀ x : PosRat, ∃ t : ℕ, T^[t] x.val = 1

/-- Companion multiplier-4 map `T_4 := Tk 4`. -/
abbrev T4 (x : ℚ) : ℚ := Tk 4 x

/-- Negative-mutation control map: `3x` if `x ≤ 1`, `1 / (2x - 2)` if `x > 1`. -/
def mut2 (x : ℚ) : ℚ :=
  if x ≤ 1 then 3 * x else 1 / (2 * x - 2)

/-! ### Theorem 1: Flip Height Descent, Continued-Fraction Shift, and Finite Return -/

theorem B_num_den {x : ℚ} (hx : 1 < x) :
    (B x).num.natAbs = x.den ∧ (B x).den = x.num.natAbs - x.den := by
  sorry

theorem B_coprime {x : ℚ} (hx : 1 < x) :
    Nat.Coprime x.den (x.num.natAbs - x.den) := by
  sorry

theorem flip_height_descent {x : ℚ} (hx : 1 < x) :
    height (B x) = max x.den (x.num.natAbs - x.den) ∧
    height (B x) ≤ height x - 1 ∧
    height (B x) < height x := by
  sorry

theorem flip_finite_return {x : ℚ} (hx : 1 < x) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ height x - 1 ∧
      0 < B^[k] x ∧ B^[k] x ≤ 1 ∧
      (∀ j < k, 1 < B^[j] x) ∧
      (∀ j ≤ k, T^[j] x = B^[j] x) := by
  sorry

theorem no_rational_infinite_flip_orbit {x : ℚ} (hx : 1 < x) :
    ¬ (∀ n : ℕ, 1 < B^[n] x) := by
  sorry

theorem irrational_phi : Irrational phi := by
  sorry

theorem real_infinite_flip_orbit_iff_phi {x : ℝ} (hx : 1 < x) :
    (∀ n : ℕ, 1 < B_real^[n] x) ↔ x = phi := by
  sorry

theorem isCanonicalCF_contFrac (x : ℚ) : IsCanonicalCF (contFrac x) := by
  sorry

theorem evalCF_contFrac {x : ℚ} (hx : 0 < x) : evalCF (contFrac x) = x := by
  sorry

theorem flip_cf_shift {a₀ : ℕ} {tail : List ℕ}
    (hcan : IsCanonicalCF (a₀ :: tail)) (hgt : 1 < evalCF (a₀ :: tail)) :
    1 ≤ a₀ ∧
    (a₀ = 1 → tail ≠ [] ∧ IsCanonicalCF tail ∧
      B (evalCF (a₀ :: tail)) = evalCF tail ∧ contFrac (B (evalCF (a₀ :: tail))) = tail) ∧
    (evalCF (a₀ :: tail) = 2 → a₀ = 2 ∧ tail = [] ∧
      B (evalCF (a₀ :: tail)) = evalCF [1] ∧ contFrac (B (evalCF (a₀ :: tail))) = [1]) ∧
    (2 ≤ a₀ → evalCF (a₀ :: tail) ≠ 2 →
      IsCanonicalCF (0 :: (a₀ - 1) :: tail) ∧
      B (evalCF (a₀ :: tail)) = evalCF (0 :: (a₀ - 1) :: tail) ∧
      0 < B (evalCF (a₀ :: tail)) ∧ B (evalCF (a₀ :: tail)) < 1 ∧
      contFrac (B (evalCF (a₀ :: tail))) = 0 :: (a₀ - 1) :: tail) := by
  sorry

/-! ### Theorem 2: Non-Existence of Rational One-Circuit Cycles -/

theorem matB_pow {n : ℕ} (hn : 1 ≤ n) :
    matB ^ n = (-1 : ℤ) ^ n •
      !![(Nat.fib (n - 1) : ℤ), -(Nat.fib n : ℤ);
         -(Nat.fib n : ℤ), (Nat.fib (n + 1) : ℤ)] := by
  sorry

theorem trace_matB_pow_mul_matA_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Matrix.trace (matB ^ n * matA ^ m) =
      (-1 : ℤ) ^ n * ((3 : ℤ) ^ m * (Nat.fib (n - 1) : ℤ) + (Nat.fib (n + 1) : ℤ)) := by
  sorry

theorem det_matB_pow_mul_matA_pow (m n : ℕ) :
    Matrix.det (matB ^ n * matA ^ m) = (-1 : ℤ) ^ n * (3 : ℤ) ^ m := by
  sorry

theorem int_eigenvalues_of_rat_fixed_point (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℚ)
    (hfix : (M 0 0 : ℚ) * x + (M 0 1 : ℚ) = x * ((M 1 0 : ℚ) * x + (M 1 1 : ℚ))) :
    (∃ r : ℤ, r ^ 2 = (Matrix.trace M) ^ 2 - 4 * Matrix.det M) ∧
    (∃ lam1 lam2 : ℤ, lam1 + lam2 = Matrix.trace M ∧ lam1 * lam2 = Matrix.det M) ∧
    (Matrix.det M ≠ 0 → |Matrix.trace M| ≤ |Matrix.det M| + 1) := by
  sorry

theorem no_rat_fixed_point_Bn_Am {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x : ℚ) :
    B^[n] (A^[m] x) ≠ x := by
  sorry

theorem no_one_circuit_cycle {x : ℚ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcyc : T^[m + n] x = x)
    (hA : ∀ i < m, T^[i] x ≤ 1)
    (hB : ∀ j < n, 1 < T^[m + j] x) : False := by
  sorry

theorem cycle_has_two_circuits {x : ℚ} (hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hcyc : T^[L] x = x) :
    2 ≤ abTransitions x L ∧ 2 ≤ baTransitions x L := by
  sorry

theorem fiveCycle_is_two_circuit : abTransitions 1 5 = 2 ∧ baTransitions 1 5 = 2 := by
  sorry

/-! ### Theorem 3: Complete Global Convergence and Height Bound for `T_2` -/

theorem T2_reaches_one {x : ℚ} (hx : 0 < x) : ∃ t : ℕ, T2^[t] x = 1 := by
  sorry

theorem T2_one : T2 1 = 2 := by
  sorry

theorem T2_two : T2 2 = 1 := by
  sorry

theorem T2_two_cycle_closes : T2^[2] 1 = 1 := by
  sorry

theorem T2_unique_cycle {x : ℚ} (hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hcyc : T2^[L] x = x) :
    x = 1 ∨ x = 2 := by
  sorry

theorem T2_height_bound {x : ℚ} (hx : 0 < x) (hne1 : x ≠ 1) :
    ∀ t : ℕ, height (T2^[t] x) ≤ 2 * height x - 2 := by
  sorry

theorem T2_tightness_249_499 :
    T2 (249 / 499) = 498 / 499 ∧
    T2 (498 / 499) = 996 / 499 ∧
    height (249 / 499) = 499 ∧
    height (T2^[2] (249 / 499)) = 996 ∧
    height (T2^[2] (249 / 499)) = 2 * height (249 / 499) - 2 := by
  sorry

/-! ### Proposition 4: In-Degree Asymmetry and Non-Conjugacy to Javaheri's Map -/

theorem card_preimage_TPos_le_three {y : PosRat} (hy : y.val ≤ 3) :
    Fintype.card {x : PosRat // TPos x = y} = 2 := by
  sorry

theorem card_preimage_TPos_gt_three {y : PosRat} (hy : 3 < y.val) :
    Fintype.card {x : PosRat // TPos x = y} = 1 := by
  sorry

theorem T_no_fixed_point {x : ℚ} (hx : 0 < x) : T x ≠ x := by
  sorry

theorem javaheriPhiNonneg_fixes_zero {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    javaheriPhiNonneg a b ha hb ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
  sorry

theorem card_preimage_javaheriPhi {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (y : NonnegRat) :
    Fintype.card {x : NonnegRat // javaheriPhiNonneg a b ha hb x = y} = 2 := by
  sorry

theorem not_conjugate_javaheriPhi {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    ¬ ∃ Φ : PosRat ≃ NonnegRat, ∀ x : PosRat, Φ (TPos x) = javaheriPhiNonneg a b ha hb (Φ x) := by
  sorry

theorem javaheriThetaNonneg_fixes_zero :
    javaheriThetaNonneg ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
  sorry

theorem card_preimage_javaheriTheta (y : NonnegRat) :
    Fintype.card {x : NonnegRat // javaheriThetaNonneg x = y} = 2 := by
  sorry

theorem not_conjugate_javaheriTheta :
    ¬ ∃ Φ : PosRat ≃ NonnegRat, ∀ x : PosRat, Φ (TPos x) = javaheriThetaNonneg (Φ x) := by
  sorry

/-! ### Proposition 5: Pure-Kernel Cycle Exclusion (`L ≤ 20`), Structural Witnesses, and Exact Orbits -/

theorem T_one : T 1 = 3 := by
  sorry

theorem T_three : T 3 = 1 / 2 := by
  sorry

theorem T_half : T (1 / 2) = 3 / 2 := by
  sorry

theorem T_three_halves : T (3 / 2) = 2 := by
  sorry

theorem T_two : T 2 = 1 := by
  sorry

theorem T_fiveCycle_closes : T^[5] 1 = 1 := by
  sorry

theorem fiveCycle_nodup : fiveCycle.Nodup := by
  sorry

theorem card_posRatsLeHeight {H : ℕ} (hH : 1 ≤ H) :
    (posRatsLeHeight H).card = 2 * (∑ h ∈ Finset.Icc 1 H, Nat.totient h) - 1 := by
  sorry

theorem xStar_real_two_cycle :
    0 < xStar ∧ xStar < 1 ∧ 1 < 3 * xStar ∧
      T_real xStar = 3 * xStar ∧ T_real (3 * xStar) = xStar := by
  sorry

theorem T_real_two_cycle_xStar : T_real^[2] xStar = xStar := by
  sorry

theorem hasDerivAt_BA_xStar :
    HasDerivAt (fun x : ℝ => B_real (A_real x)) (-(7 + Real.sqrt 13) / 6) xStar := by
  sorry

theorem hasDerivAt_BA_xStar_lt_neg_one :
    HasDerivAt (fun x : ℝ => B_real (A_real x)) (-(7 + Real.sqrt 13) / 6) xStar ∧
      -(7 + Real.sqrt 13) / 6 < -1 := by
  sorry

theorem matBA_eigenvector_xStar :
    Matrix.mulVec !![(0 : ℝ), 1; 3, -1] ![xStar, 1] = (1 / xStar) • ![xStar, 1] := by
  sorry

theorem siblingT_fiveCycle :
    siblingT 1 = 2 ∧
    siblingT 2 = 1 / 3 ∧
    siblingT (1 / 3) = 2 / 3 ∧
    siblingT (2 / 3) = 4 / 3 ∧
    siblingT (4 / 3) = 1 := by
  sorry

theorem siblingT_fiveCycle_closes : siblingT^[5] 1 = 1 := by
  sorry

theorem siblingFiveCycle_nodup : siblingFiveCycle.Nodup := by
  sorry

theorem conjecture6_iff_bounded_and_unique_cycle :
    Conjecture6 ↔
      (∀ x : PosRat, ∃ M : ℕ, ∀ t : ℕ, height (T^[t] x.val) ≤ M) ∧
      (∀ x : PosRat, ∀ n : ℕ, 0 < n → T^[n] x.val = x.val → x.val ∈ fiveCycleFinset) := by
  sorry

theorem unique_cycle_len_le_20 {x : ℚ} (hx : 0 < x) {L : ℕ} (hL1 : 1 ≤ L) (hL20 : L ≤ 20)
    (hcyc : T^[L] x = x) : x ∈ fiveCycleFinset := by
  sorry

theorem worked_orbit_4_7 :
    T^[6] (4 / 7) = 1 ∧
    (∀ i ≤ 6, height (T^[i] (4 / 7)) ≤ 12) ∧
    height (T^[1] (4 / 7)) = 12 ∧
    ((Finset.range 6).filter (fun i => T^[i] (4 / 7) ≤ 1 ∧ 3 ∣ (T^[i] (4 / 7)).den)).card = 1 := by
  sorry

theorem worked_orbit_2_7 :
    T^[9] (2 / 7) = 1 ∧
    (∀ i ≤ 9, height (T^[i] (2 / 7)) ≤ 21) ∧
    height (T^[4] (2 / 7)) = 21 ∧
    ((Finset.range 9).filter (fun i => T^[i] (2 / 7) ≤ 1 ∧ 3 ∣ (T^[i] (2 / 7)).den)).card = 2 := by
  sorry

theorem worked_orbit_5 :
    T^[17] 5 = 1 ∧
    (∀ i ≤ 17, height (T^[i] 5) ≤ 24) ∧
    height (T^[11] 5) = 24 ∧
    ((Finset.range 17).filter (fun i => T^[i] 5 ≤ 1 ∧ 3 ∣ (T^[i] 5).den)).card = 2 := by
  sorry

theorem worked_orbit_1189_1549 :
    contFrac (1189 / 1549) = [0, 1, 3, 3, 3, 3, 3, 3] ∧
    T^[103] (1189 / 1549) = 1 ∧
    (∀ i ≤ 103, height (T^[i] (1189 / 1549)) ≤ 2433927) ∧
    height (T^[51] (1189 / 1549)) = 2433927 ∧
    ((Finset.range 103).filter (fun i =>
      T^[i] (1189 / 1549) ≤ 1 ∧ 3 ∣ (T^[i] (1189 / 1549)).den)).card = 10 := by
  sorry

theorem record_orbit_40_469 :
    T^[134] (40 / 469) = 1 ∧
    (∀ i ≤ 134, height (T^[i] (40 / 469)) ≤ 202929) ∧
    height (T^[43] (40 / 469)) = 202929 := by
  sorry

theorem record_orbit_901_864 :
    T^[181] (901 / 864) = 1 ∧
    (∀ i ≤ 181, height (T^[i] (901 / 864)) ≤ 8952) ∧
    height (T^[87] (901 / 864)) = 8952 := by
  sorry

theorem T4_seven_cycle :
    T4 1 = 4 ∧ T4 4 = 1 / 3 ∧ T4 (1 / 3) = 4 / 3 ∧ T4 (4 / 3) = 3 ∧
    T4 3 = 1 / 2 ∧ T4 (1 / 2) = 2 ∧ T4 2 = 1 ∧ T4^[7] 1 = 1 ∧
    ([1, 4, 1 / 3, 4 / 3, 3, 1 / 2, 2] : List ℚ).Nodup := by
  sorry

theorem T4_extra_40_cycle_203_605 :
    T4^[40] (203 / 605) = 203 / 605 ∧
    (∀ t : ℕ, T4^[t] (203 / 605) ≠ 1) ∧
    (∀ t : ℕ, 203 / 605 ≤ T4^[t] (203 / 605)) ∧
    (∀ t : ℕ, height (T4^[t] (203 / 605)) ≤ 1012) ∧
    T4^[14] (50 / 83) = 203 / 605 := by
  sorry

theorem T4_extra_40_cycle_2216_919 :
    T4^[40] (2216 / 919) = 2216 / 919 ∧
    (∀ t : ℕ, T4^[t] (2216 / 919) ≠ 1) ∧
    (∀ t : ℕ, 1109 / 3309 ≤ T4^[t] (2216 / 919)) ∧
    (∀ t : ℕ, height (T4^[t] (2216 / 919)) ≤ 11236) := by
  sorry

theorem T4_record_climber_82_457 :
    height (T4^[5943] (82 / 457)) = 5931884444394170888628060627757172 ∧
    T4^[12084] (82 / 457) = 1 := by
  sorry

theorem mut2_extra_26_cycle_25_41 :
    mut2^[2] (25 / 41) = 41 / 68 ∧
    mut2^[26] (41 / 68) = 41 / 68 ∧
    mut2^[18] (41 / 68) = 28 / 327 ∧
    (∀ t : ℕ, 28 / 327 ≤ mut2^[t] (41 / 68)) ∧
    (∀ t : ℕ, mut2^[t] (25 / 41) ≠ 1) := by
  sorry

end TripleOrFlip
