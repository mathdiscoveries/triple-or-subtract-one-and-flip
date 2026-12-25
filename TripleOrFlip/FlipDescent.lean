/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Flip Height Descent, Continued-Fraction Shift, and Finite Return

Formalizes all three parts of Theorem 1 (`thm_flip_descent`):
1. For every `x : ℚ` with `1 < x`, `B x = q / (p - q)` in lowest terms and
   `height (B x) = max q (p - q) ≤ height x - 1 < height x`.
2. Every rational orbit starting at `x > 1` enters `(0, 1]` after at most `height x - 1`
   consecutive applications of `B` (so no rational orbit stays in `(1, ∞)` forever).
   On `ℝ`, the unique point `x > 1` whose `B_real`-orbit remains in `(1, ∞)` forever is the
   golden ratio `phi = (1 + √5) / 2`, which is irrational (`Irrational phi`).
3. Canonical finite simple continued fractions `evalCF` / `contFrac` satisfy uniqueness and
   the exact three-case shift under `B`:
   - `a₀ = 1` (`tail ≠ []`): `B [1; a₁, ..., aᵣ] = [a₁; a₂, ..., aᵣ]` (canonical),
   - `x = 2 = [2]`: `B [2] = [1] = 1`,
   - `a₀ ≥ 2` and `x ≠ 2`: `B [a₀; a₁, ..., aᵣ] = [0; a₀ - 1, a₁, ..., aᵣ] ∈ (0, 1)` (canonical).
-/

@[expose] public section

namespace TripleOrFlip

/-! ### Part 1: Exact lowest-terms form and strict height descent under `B` -/

theorem B_num_den {x : ℚ} (hx : 1 < x) :
    (B x).num.natAbs = x.den ∧ (B x).den = x.num.natAbs - x.den := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hlt : x.den < x.num.natAbs := (rat_gt_one_iff_den_lt_num hxpos).mp hx
  have hTB : T x = B x := T_of_gt_one hx
  have hpair := Tk_num_den_eq_stepPair (k := 3) (by decide) hxpos
  change (T x).num.natAbs = _ ∧ (T x).den = _ at hpair
  rw [hTB] at hpair
  simpa [stepPair, not_le.mpr hlt] using hpair

theorem B_eq_div {x : ℚ} (hx : 1 < x) :
    B x = (x.den : ℚ) / ((x.num.natAbs - x.den : ℕ) : ℚ) := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hBpos : 0 < B x := by
    rw [← T_of_gt_one hx]
    exact T_pos hxpos
  obtain ⟨hn, hd⟩ := B_num_den hx
  rw [← rat_eq_div_natAbs hBpos, hn, hd]

theorem B_coprime {x : ℚ} (hx : 1 < x) :
    Nat.Coprime x.den (x.num.natAbs - x.den) := by
  obtain ⟨hn, hd⟩ := B_num_den hx
  rw [← hd, ← hn]
  exact (B x).reduced

theorem height_of_gt_one {x : ℚ} (hx : 1 < x) :
    height x = x.num.natAbs := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hlt : x.den < x.num.natAbs := (rat_gt_one_iff_den_lt_num hxpos).mp hx
  unfold height
  exact max_eq_left (le_of_lt hlt)

theorem height_ge_two_of_gt_one {x : ℚ} (hx : 1 < x) :
    2 ≤ height x := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hlt : x.den < x.num.natAbs := (rat_gt_one_iff_den_lt_num hxpos).mp hx
  have hq : 0 < x.den := x.den_pos
  rw [height_of_gt_one hx]
  omega

/-- Theorem 1(1): `height (B x) = max q (p - q) ≤ height x - 1 < height x`. -/
theorem flip_height_descent {x : ℚ} (hx : 1 < x) :
    height (B x) = max x.den (x.num.natAbs - x.den) ∧
    height (B x) ≤ height x - 1 ∧
    height (B x) < height x := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hlt : x.den < x.num.natAbs := (rat_gt_one_iff_den_lt_num hxpos).mp hx
  have hq : 0 < x.den := x.den_pos
  obtain ⟨hn, hd⟩ := B_num_den hx
  have hB : height (B x) = max x.den (x.num.natAbs - x.den) := by
    simp [height, hn, hd]
  have hxH : height x = x.num.natAbs := height_of_gt_one hx
  refine ⟨hB, ?_, ?_⟩
  · rw [hB, hxH]; omega
  · rw [hB, hxH]; omega

/-! ### Part 2a: Rational finite return to `(0, 1]` in at most `H(x) - 1` flips -/

/-- Theorem 1(2), rational part: every `x : ℚ` with `1 < x` enters `(0, 1]` after at most
`height x - 1` consecutive flips, agreeing with `T` along the entire flip run. -/
theorem flip_finite_return {x : ℚ} (hx : 1 < x) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ height x - 1 ∧
      0 < B^[k] x ∧ B^[k] x ≤ 1 ∧
      (∀ j < k, 1 < B^[j] x) ∧
      (∀ j ≤ k, T^[j] x = B^[j] x) := by
  induction hH : height x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have hge2 : 2 ≤ n := hH ▸ height_ge_two_of_gt_one hx
    have hBpos : 0 < B x := one_div_pos.mpr (sub_pos.mpr hx)
    by_cases hle : B x ≤ 1
    · refine ⟨1, le_rfl, by omega, by simpa using hBpos, by simpa using hle, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hx
      · intro j hj
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · rfl
        · simp [T_of_gt_one hx]
    · have hBgt : 1 < B x := lt_of_not_ge hle
      obtain ⟨_, hdesc_le, hdesc_lt⟩ := flip_height_descent hx
      rw [hH] at hdesc_le hdesc_lt
      obtain ⟨k', hk'1, hk'le, hpos', hle', hgt', hTB'⟩ := ih (height (B x)) hdesc_lt hBgt rfl
      refine ⟨k' + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]; exact hpos'
      · rw [Function.iterate_succ_apply]; exact hle'
      · intro j hj
        cases j with
        | zero => simpa using hx
        | succ j' =>
          rw [Function.iterate_succ_apply]
          exact hgt' j' (by omega)
      · intro j hj
        cases j with
        | zero => rfl
        | succ j' =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_of_gt_one hx]
          exact hTB' j' (by omega)

/-- Corollary: no rational orbit remains in `(1, ∞)` forever under `B`. -/
theorem no_rational_infinite_flip_orbit {x : ℚ} (hx : 1 < x) :
    ¬ (∀ n : ℕ, 1 < B^[n] x) := by
  intro hall
  obtain ⟨k, _, _, _, hle, _, _⟩ := flip_finite_return hx
  exact not_lt_of_ge hle (hall k)

/-! ### Part 2b: Real uniqueness of the golden ratio `φ = (1 + √5) / 2` -/

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) = Real.sqrt 4 := by norm_num
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h : (3 : ℝ) = Real.sqrt 9 := by norm_num
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem phi_gt_one : 1 < phi := by
  unfold phi; linarith [sqrt5_gt_two]

theorem phi_lt_two : phi < 2 := by
  unfold phi; linarith [sqrt5_lt_three]

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem B_real_phi : B_real phi = phi := by
  unfold B_real
  have hne : phi - 1 ≠ 0 := by linarith [phi_gt_one]
  rw [div_eq_iff hne]
  linarith [phi_sq]

theorem B_real_iterate_phi (n : ℕ) : B_real^[n] phi = phi := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, B_real_phi]

theorem irrational_phi : Irrational phi := by
  have h5 : Irrational (Real.sqrt 5) := by
    have hp : Nat.Prime 5 := by decide
    simpa using hp.irrational_sqrt
  intro ⟨q, hq⟩
  apply h5
  refine ⟨2 * q - 1, ?_⟩
  push_cast
  unfold phi at hq
  linarith

private theorem real_flip_step_contract {y : ℝ} (hy : 1 < y) (hBy : 1 < B_real y) :
    |y - phi| * phi ≤ |B_real y - phi| := by
  have hy1 : y - 1 ≠ 0 := by linarith
  have hBy_pos : 0 < B_real y := lt_trans zero_lt_one hBy
  have hphi_pos : 0 < phi := lt_trans zero_lt_one phi_gt_one
  have hy_eq : y = 1 + 1 / B_real y := by
    unfold B_real
    field_simp
    ring
  have hphi_eq : phi = 1 + 1 / phi := by
    have hne : phi ≠ 0 := ne_of_gt hphi_pos
    field_simp
    linarith [phi_sq]
  have hdiff : y - phi = (phi - B_real y) / (B_real y * phi) := by
    have hBy0 : B_real y ≠ 0 := ne_of_gt hBy_pos
    have hphi0 : phi ≠ 0 := ne_of_gt hphi_pos
    calc y - phi = (1 + 1 / B_real y) - (1 + 1 / phi) := by linarith [hy_eq, hphi_eq]
      _ = (phi - B_real y) / (B_real y * phi) := by field_simp; ring
  have hprod_pos : 0 < B_real y * phi := mul_pos hBy_pos hphi_pos
  have habs : |y - phi| = |B_real y - phi| / (B_real y * phi) := by
    rw [hdiff, abs_div, abs_sub_comm, abs_of_pos hprod_pos]
  rw [habs]
  have hmul : |B_real y - phi| / (B_real y * phi) * phi = |B_real y - phi| / B_real y := by
    have hphi0 : phi ≠ 0 := ne_of_gt hphi_pos
    have hBy0 : B_real y ≠ 0 := ne_of_gt hBy_pos
    field_simp
  rw [hmul]
  exact div_le_self (abs_nonneg _) (le_of_lt hBy)

private theorem real_flip_lt_two_of_next_gt_one {y : ℝ} (hy : 1 < y) (hBy : 1 < B_real y) :
    y < 2 := by
  unfold B_real at hBy
  have hpos : 0 < y - 1 := sub_pos.mpr hy
  rw [lt_div_iff₀ hpos] at hBy
  linarith

/-- Theorem 1(2), real uniqueness: for `x : ℝ` with `1 < x`, the `B_real`-orbit stays in
`(1, ∞)` forever if and only if `x = φ = (1 + √5) / 2`. -/
theorem real_infinite_flip_orbit_iff_phi {x : ℝ} (hx : 1 < x) :
    (∀ n : ℕ, 1 < B_real^[n] x) ↔ x = phi := by
  constructor
  · intro hall
    have hpow : ∀ n : ℕ, |x - phi| * phi ^ n ≤ |B_real^[n] x - phi| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hnext : 1 < B_real (B_real^[n] x) := by
          rw [← Function.iterate_succ_apply' B_real n x]; exact hall (n + 1)
        have hstep := real_flip_step_contract (hall n) hnext
        rw [Function.iterate_succ_apply' B_real n x]
        calc |x - phi| * phi ^ (n + 1)
            = (|x - phi| * phi ^ n) * phi := by ring
          _ ≤ |B_real^[n] x - phi| * phi :=
              mul_le_mul_of_nonneg_right ih (le_of_lt (lt_trans zero_lt_one phi_gt_one))
          _ ≤ |B_real (B_real^[n] x) - phi| := hstep
    have hbd : ∀ n : ℕ, |x - phi| * phi ^ n ≤ 1 := by
      intro n
      have hgt := hall n
      have hnext : 1 < B_real (B_real^[n] x) := by
        rw [← Function.iterate_succ_apply' B_real n x]; exact hall (n + 1)
      have hlt2 := real_flip_lt_two_of_next_gt_one hgt hnext
      have hdist : |B_real^[n] x - phi| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [phi_gt_one, phi_lt_two]
      exact le_trans (hpow n) hdist
    have hzero : |x - phi| = 0 := by
      by_contra hne
      have hdpos : 0 < |x - phi| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have hbern : ∀ n : ℕ, (1 : ℝ) + (n : ℝ) * (phi - 1) ≤ phi ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h1 : 0 ≤ phi - 1 := sub_nonneg.mpr (le_of_lt phi_gt_one)
          have h2 : 0 ≤ (n : ℝ) * (phi - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
          have hmul : (1 + (n : ℝ) * (phi - 1)) * phi ≤ phi ^ n * phi :=
            mul_le_mul_of_nonneg_right ih (le_of_lt (lt_trans zero_lt_one phi_gt_one))
          rw [pow_succ, Nat.cast_succ]
          nlinarith
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (|x - phi| * (phi - 1)))
      have hsubpos : 0 < phi - 1 := sub_pos.mpr phi_gt_one
      have hdenpos : 0 < |x - phi| * (phi - 1) := mul_pos hdpos hsubpos
      have h1 : 1 < (N : ℝ) * (|x - phi| * (phi - 1)) := (div_lt_iff₀ hdenpos).mp hN
      have h2 : |x - phi| * (1 + (N : ℝ) * (phi - 1)) ≤ |x - phi| * phi ^ N :=
        mul_le_mul_of_nonneg_left (hbern N) (le_of_lt hdpos)
      have h3 := hbd N
      nlinarith
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  · rintro rfl n
    rw [B_real_iterate_phi]
    exact phi_gt_one

/-! ### Part 3: Canonical finite simple continued fractions and exact shift under `B` -/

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

theorem isCanonicalCF_of_tail : ∀ {l : List ℕ}, l ≠ [] → IsCanonicalTail l → IsCanonicalCF l
  | [], h, _ => absurd rfl h
  | [_], _, _ => trivial
  | _ :: _ :: _, _, ht => ht.2

theorem evalCF_tail_gt_one : ∀ {l : List ℕ}, l ≠ [] → IsCanonicalTail l → 1 < evalCF l
  | [], h, _ => absurd rfl h
  | [a], _, ht => by
    simp only [evalCF]
    have : 2 ≤ a := ht
    exact_mod_cast (by omega : 1 < a)
  | a :: b :: rest, _, ht => by
    simp only [evalCF]
    have hrec : 1 < evalCF (b :: rest) :=
      evalCF_tail_gt_one (List.cons_ne_nil _ _) ht.2
    have hinv : 0 < 1 / evalCF (b :: rest) := one_div_pos.mpr (lt_trans zero_lt_one hrec)
    have ha : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ht.1
    linarith

theorem evalCF_cons_bounds {a b : ℕ} {rest : List ℕ} (ht : IsCanonicalTail (b :: rest)) :
    (a : ℚ) < evalCF (a :: b :: rest) ∧ evalCF (a :: b :: rest) < (a : ℚ) + 1 := by
  have hgt : 1 < evalCF (b :: rest) := evalCF_tail_gt_one (List.cons_ne_nil _ _) ht
  have hpos : 0 < 1 / evalCF (b :: rest) := one_div_pos.mpr (lt_trans zero_lt_one hgt)
  have hlt1 : 1 / evalCF (b :: rest) < 1 := (div_lt_one (lt_trans zero_lt_one hgt)).mpr hgt
  simp only [evalCF]
  exact ⟨by linarith, by linarith⟩

/-- Uniqueness of canonical finite simple continued fractions. -/
theorem evalCF_injective_of_canonical :
    ∀ {l₁ l₂ : List ℕ}, IsCanonicalCF l₁ → IsCanonicalCF l₂ → evalCF l₁ = evalCF l₂ → l₁ = l₂
  | [], _, h1, _, _ => False.elim h1
  | _, [], _, h2, _ => False.elim h2
  | [a₁], [a₂], _, _, heq => by
    simp only [evalCF] at heq
    have : a₁ = a₂ := by exact_mod_cast heq
    rw [this]
  | [a₁], a₂ :: b₂ :: r₂, _, h2, heq => by
    obtain ⟨hlo, hhi⟩ := evalCF_cons_bounds (a := a₂) h2
    have heq' : (a₁ : ℚ) = evalCF (a₂ :: b₂ :: r₂) := heq
    rw [← heq'] at hlo hhi
    have hlo' : a₂ < a₁ := by exact_mod_cast hlo
    have hhi' : a₁ < a₂ + 1 := by exact_mod_cast hhi
    omega
  | a₁ :: b₁ :: r₁, [a₂], h1, _, heq => by
    obtain ⟨hlo, hhi⟩ := evalCF_cons_bounds (a := a₁) h1
    have heq' : evalCF (a₁ :: b₁ :: r₁) = (a₂ : ℚ) := heq
    rw [heq'] at hlo hhi
    have hlo' : a₁ < a₂ := by exact_mod_cast hlo
    have hhi' : a₂ < a₁ + 1 := by exact_mod_cast hhi
    omega
  | a₁ :: b₁ :: r₁, a₂ :: b₂ :: r₂, h1, h2, heq => by
    obtain ⟨hlo1, hhi1⟩ := evalCF_cons_bounds (a := a₁) h1
    obtain ⟨hlo2, hhi2⟩ := evalCF_cons_bounds (a := a₂) h2
    have ha1 : a₁ < a₂ + 1 := by
      have : (a₁ : ℚ) < (a₂ : ℚ) + 1 := lt_trans hlo1 (heq ▸ hhi2)
      exact_mod_cast this
    have ha2 : a₂ < a₁ + 1 := by
      have : (a₂ : ℚ) < (a₁ : ℚ) + 1 := lt_trans hlo2 (heq.symm ▸ hhi1)
      exact_mod_cast this
    have ha : a₁ = a₂ := by omega
    subst ha
    simp only [evalCF, add_right_inj, one_div, inv_inj] at heq
    have htail := evalCF_injective_of_canonical
      (isCanonicalCF_of_tail (List.cons_ne_nil _ _) h1)
      (isCanonicalCF_of_tail (List.cons_ne_nil _ _) h2) heq
    rw [htail]

/-- Computable Euclidean simple continued fraction of `p / q`. -/
def contFracAux (p q : ℕ) : List ℕ :=
  if _hq : q = 0 then []
  else (p / q) :: contFracAux q (p % q)
termination_by q
decreasing_by exact Nat.mod_lt p (Nat.pos_of_ne_zero ‹q ≠ 0›)

/-- Canonical simple continued fraction of a nonnegative rational `x`. -/
def contFrac (x : ℚ) : List ℕ :=
  contFracAux x.num.natAbs x.den

theorem contFracAux_ne_nil {p q : ℕ} (hq : 0 < q) : contFracAux p q ≠ [] := by
  rw [contFracAux]
  simp only [Nat.ne_of_gt hq, ↓reduceDIte]
  exact List.cons_ne_nil _ _

private theorem isCanonicalTail_contFracAux :
    ∀ (q p : ℕ), 0 < q → q < p → IsCanonicalTail (contFracAux p q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hq hqp
    rw [contFracAux]
    simp only [Nat.ne_of_gt hq, ↓reduceDIte]
    by_cases hrem : p % q = 0
    · rw [hrem, contFracAux]
      simp only [↓reduceDIte]
      change 2 ≤ p / q
      have hmul : q * (p / q) = p := by
        have := Nat.div_add_mod p q
        omega
      nlinarith
    · have hrpos : 0 < p % q := Nat.pos_of_ne_zero hrem
      have hrlt : p % q < q := Nat.mod_lt p hq
      have hne : contFracAux q (p % q) ≠ [] := contFracAux_ne_nil hrpos
      have htail : IsCanonicalTail (contFracAux q (p % q)) := ih (p % q) hrlt q hrpos hrlt
      cases hcf : contFracAux q (p % q) with
      | nil => exact absurd hcf hne
      | cons b rest =>
        rw [hcf] at htail
        refine ⟨?_, htail⟩
        exact Nat.div_pos (le_of_lt hqp) hq

theorem isCanonicalCF_contFracAux {p q : ℕ} (hq : 0 < q) :
    IsCanonicalCF (contFracAux p q) := by
  rw [contFracAux]
  simp only [Nat.ne_of_gt hq, ↓reduceDIte]
  by_cases hrem : p % q = 0
  · rw [hrem, contFracAux]; simp only [↓reduceDIte]; trivial
  · have hrpos : 0 < p % q := Nat.pos_of_ne_zero hrem
    have hrlt : p % q < q := Nat.mod_lt p hq
    have hne : contFracAux q (p % q) ≠ [] := contFracAux_ne_nil hrpos
    have htail : IsCanonicalTail (contFracAux q (p % q)) :=
      isCanonicalTail_contFracAux (p % q) q hrpos hrlt
    cases hcf : contFracAux q (p % q) with
    | nil => exact absurd hcf hne
    | cons b rest =>
      rw [hcf] at htail
      exact htail

theorem evalCF_contFracAux :
    ∀ (q p : ℕ), 0 < q → evalCF (contFracAux p q) = (p : ℚ) / (q : ℚ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hq
    rw [contFracAux]
    simp only [Nat.ne_of_gt hq, ↓reduceDIte]
    have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    by_cases hrem : p % q = 0
    · rw [hrem, contFracAux]; simp only [↓reduceDIte, evalCF]
      have hmul : q * (p / q) = p := by
        have := Nat.div_add_mod p q
        omega
      rw [eq_div_iff hqQ]
      exact_mod_cast (mul_comm (p / q) q ▸ hmul)
    · have hrpos : 0 < p % q := Nat.pos_of_ne_zero hrem
      have hrlt : p % q < q := Nat.mod_lt p hq
      have hne : contFracAux q (p % q) ≠ [] := contFracAux_ne_nil hrpos
      have hrec : evalCF (contFracAux q (p % q)) = (q : ℚ) / ((p % q : ℕ) : ℚ) :=
        ih (p % q) hrlt q hrpos
      cases hcf : contFracAux q (p % q) with
      | nil => exact absurd hcf hne
      | cons b rest =>
        rw [hcf] at hrec
        simp only [evalCF, hrec]
        have hrQ : ((p % q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hrem
        have hdivmod : (q : ℚ) * ((p / q : ℕ) : ℚ) + ((p % q : ℕ) : ℚ) = (p : ℚ) := by
          exact_mod_cast Nat.div_add_mod p q
        field_simp
        linarith

theorem isCanonicalCF_contFrac (x : ℚ) : IsCanonicalCF (contFrac x) :=
  isCanonicalCF_contFracAux x.den_pos

theorem evalCF_contFrac {x : ℚ} (hx : 0 < x) : evalCF (contFrac x) = x := by
  unfold contFrac
  rw [evalCF_contFracAux x.den x.num.natAbs x.den_pos]
  exact rat_eq_div_natAbs hx

theorem contFrac_eq_of_canonical {x : ℚ} (hx : 0 < x) {l : List ℕ}
    (hcan : IsCanonicalCF l) (heval : evalCF l = x) : contFrac x = l :=
  evalCF_injective_of_canonical (isCanonicalCF_contFrac x) hcan
    ((evalCF_contFrac hx).trans heval.symm)

/-- Theorem 1(3), Case 1 (`a₀ = 1`): `B([1; a₁, ..., aᵣ]) = [a₁; a₂, ..., aᵣ]` (canonical). -/
theorem flip_cf_head_one {a₀ : ℕ} {tail : List ℕ}
    (hcan : IsCanonicalCF (a₀ :: tail)) (hgt : 1 < evalCF (a₀ :: tail)) (ha0 : a₀ = 1) :
    tail ≠ [] ∧ IsCanonicalCF tail ∧
      B (evalCF (a₀ :: tail)) = evalCF tail ∧
      contFrac (B (evalCF (a₀ :: tail))) = tail := by
  subst ha0
  cases tail with
  | nil =>
    simp only [evalCF] at hgt
    norm_num at hgt
  | cons b rest =>
    have htail : IsCanonicalTail (b :: rest) := hcan
    have hcan' : IsCanonicalCF (b :: rest) :=
      isCanonicalCF_of_tail (List.cons_ne_nil _ _) htail
    have hgt' : 1 < evalCF (b :: rest) := evalCF_tail_gt_one (List.cons_ne_nil _ _) htail
    have hpos' : 0 < evalCF (b :: rest) := lt_trans zero_lt_one hgt'
    have hB : B (evalCF (1 :: b :: rest)) = evalCF (b :: rest) := by
      simp only [B, evalCF, Nat.cast_one, add_sub_cancel_left, one_div, inv_inv]
    refine ⟨List.cons_ne_nil _ _, hcan', hB, ?_⟩
    rw [hB]
    exact contFrac_eq_of_canonical hpos' hcan' rfl

/-- Theorem 1(3), Case 2 (`x = 2 = [2]`): `B([2]) = [1] = 1`. -/
theorem flip_cf_two :
    evalCF [2] = 2 ∧ B (evalCF [2]) = evalCF [1] ∧
      IsCanonicalCF [1] ∧ contFrac (B 2) = [1] := by
  refine ⟨by norm_num [evalCF], by norm_num [evalCF, B], trivial, ?_⟩
  exact contFrac_eq_of_canonical (by norm_num [B]) trivial (by norm_num [evalCF, B])

/-- Theorem 1(3), Case 3 (`a₀ ≥ 2` and `x ≠ 2`):
`B([a₀; a₁, ..., aᵣ]) = [0; a₀ - 1, a₁, ..., aᵣ] ∈ (0, 1)` in canonical form. -/
theorem flip_cf_head_ge_two {a₀ : ℕ} {tail : List ℕ}
    (hcan : IsCanonicalCF (a₀ :: tail)) (ha0 : 2 ≤ a₀) (hne2 : evalCF (a₀ :: tail) ≠ 2) :
    IsCanonicalCF (0 :: (a₀ - 1) :: tail) ∧
      B (evalCF (a₀ :: tail)) = evalCF (0 :: (a₀ - 1) :: tail) ∧
      0 < B (evalCF (a₀ :: tail)) ∧ B (evalCF (a₀ :: tail)) < 1 ∧
      contFrac (B (evalCF (a₀ :: tail))) = 0 :: (a₀ - 1) :: tail := by
  have hcast : ((a₀ - 1 : ℕ) : ℚ) = (a₀ : ℚ) - 1 := Nat.cast_sub (by omega)
  cases tail with
  | nil =>
    have ha3 : 3 ≤ a₀ := by
      simp only [evalCF] at hne2
      have : a₀ ≠ 2 := fun h => hne2 (by subst h; norm_num)
      omega
    have hcan' : IsCanonicalCF [0, a₀ - 1] := by
      change 2 ≤ a₀ - 1; omega
    have hB : B (evalCF [a₀]) = evalCF [0, a₀ - 1] := by
      simp only [B, evalCF, Nat.cast_zero, zero_add, hcast]
    have hpos : 0 < B (evalCF [a₀]) := by
      rw [hB]; simp only [evalCF, Nat.cast_zero, zero_add]
      exact one_div_pos.mpr (by exact_mod_cast (by omega : 0 < a₀ - 1))
    have hlt1 : B (evalCF [a₀]) < 1 := by
      rw [hB]; simp only [evalCF, Nat.cast_zero, zero_add]
      exact (div_lt_one (by exact_mod_cast (by omega : 0 < a₀ - 1))).mpr
        (by exact_mod_cast (by omega : 1 < a₀ - 1))
    refine ⟨hcan', hB, hpos, hlt1, ?_⟩
    rw [hB]
    exact contFrac_eq_of_canonical (hB ▸ hpos) hcan' rfl
  | cons b rest =>
    have htail : IsCanonicalTail (b :: rest) := hcan
    have hcan' : IsCanonicalCF (0 :: (a₀ - 1) :: b :: rest) :=
      ⟨by omega, htail⟩
    have hB : B (evalCF (a₀ :: b :: rest)) = evalCF (0 :: (a₀ - 1) :: b :: rest) := by
      simp only [B, evalCF, Nat.cast_zero, zero_add, hcast]
      ring_nf
    have htail' : IsCanonicalTail ((a₀ - 1) :: b :: rest) := ⟨by omega, htail⟩
    have hgt1 : 1 < evalCF ((a₀ - 1) :: b :: rest) :=
      evalCF_tail_gt_one (List.cons_ne_nil _ _) htail'
    have hpos : 0 < B (evalCF (a₀ :: b :: rest)) := by
      rw [hB]; simp only [evalCF, Nat.cast_zero, zero_add]
      exact one_div_pos.mpr (lt_trans zero_lt_one hgt1)
    have hlt1 : B (evalCF (a₀ :: b :: rest)) < 1 := by
      rw [hB]; simp only [evalCF, Nat.cast_zero, zero_add]
      exact (div_lt_one (lt_trans zero_lt_one hgt1)).mpr hgt1
    refine ⟨hcan', hB, hpos, hlt1, ?_⟩
    rw [hB]
    exact contFrac_eq_of_canonical (hB ▸ hpos) hcan' rfl

/-- Unified Theorem 1(3): for any canonical continued fraction `a₀ :: tail` representing `x > 1`,
`a₀ ≥ 1` and `B x` satisfies the exact three-case canonical shift. -/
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
  have ha1 : 1 ≤ a₀ := by
    by_contra h0
    have ha0 : a₀ = 0 := by omega
    subst ha0
    cases tail with
    | nil => simp only [evalCF] at hgt; norm_num at hgt
    | cons b rest =>
      have ⟨_, hhi⟩ := evalCF_cons_bounds (a := 0) hcan
      norm_num at hhi
      linarith
  refine ⟨ha1, fun h1 => flip_cf_head_one hcan hgt h1, ?_, fun h2 hne => flip_cf_head_ge_two hcan h2 hne⟩
  intro heq2
  have hlist : a₀ :: tail = [2] :=
    evalCF_injective_of_canonical hcan trivial (heq2.trans (by norm_num [evalCF] : (2 : ℚ) = evalCF [2]))
  rcases List.cons.inj hlist with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, by norm_num [evalCF, B], flip_cf_two.2.2.2⟩

end TripleOrFlip
