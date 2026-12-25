/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.Basic
public import TripleOrFlip.FlipDescent
public import TripleOrFlip.Climber82457
public import TripleOrFlip.OrbitCerts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proposition 5(3) & Exact Orbit Witnesses (`Computational.lean`)

Pure-kernel verification (`0 sorry`, `0 native_decide`, `0 set_option`) of individual witness
orbit statistics for the worked orbits, externally computed sharp-edge record candidates, and
negative-mutation control in Proposition 5 and Section 4,
using `WellFounded.fix`-free reduced-pair steps (`% 2`, `% 3`, `% 4` only) and logarithmic-depth
binary divide-and-conquer evaluation (`iterBin`, `maxHeightBin`, `cancelsBin3`):
- Worked orbits of `T`: `4/7` (6 steps, peak 12 at step 1, 1 cancellation), `2/7` (9 steps,
  peak 21 at step 4, 2 cancellations), `5` (17 steps, peak 24 at step 11, 2 cancellations),
  and `1189/1549` (103 steps, peak 2,433,927 at step 51, 10 cancellations, canonical CF
  `[0, 1, 3, 3, 3, 3, 3, 3]`).
- Witness orbits for externally computed sharp-edge `k = 3` record candidates: `40/469` (134
  steps, peak 202,929 at step 43) and `901/864` (181 steps, peak 8,952 at step 87); Lean
  certifies these individual witness orbit statistics, while record-holder status over
  `H ≤ 500` / `H ≤ 1000` is externally computed.
- Companion `k = 4` (`T4 := Tk 4`):
  - 7-cycle through `1` (`[1, 4, 1/3, 4/3, 3, 1/2, 2]`),
  - Return to `203/605` after 40 steps (avoids `1`, minimum `203/605`, height at most `1,012`;
    the 14th iterate from `50/83` is `203/605`),
  - Return to `2216/919` after 40 steps (avoids `1`, values at least `1109/3309`, heights at most `11,236`),
  - Climber witness `82/457` (externally classified record climber; Lean certifies attainment of
    the 34-digit height `5931884444394170888628060627757172` at step 5,943 and arrival at `1`
    at step 12,084, not maximality over intervening heights).
- Negative-mutation control `mut2` (`3x` for `x ≤ 1`, `1/(2x - 2)` for `x > 1`):
  `25/41` reaches `41/68` at step 2, which returns after 26 steps; the orbit avoids `1` and has minimum `28/327`.
- For these three orbits Lean proves the return, not that 40, 40 and 26 are least periods; the companion Python script checks that.
-/

@[expose] public section

namespace TripleOrFlip

/-- Companion multiplier-4 map `T_4 := Tk 4`. -/
abbrev T4 (x : ℚ) : ℚ := Tk 4 x

/-- Negative-mutation control map: `3x` if `x ≤ 1`, `1 / (2x - 2)` if `x > 1`. -/
def mut2 (x : ℚ) : ℚ :=
  if x ≤ 1 then 3 * x else 1 / (2 * x - 2)

/-! ### Fast `WellFounded.fix`-free reduced-pair step functions -/

/-- Fast reduced-pair step for `T = T_3` (uses `% 3` only, zero `Nat.gcd`). -/
def stepPair3 (pq : ℕ × ℕ) : ℕ × ℕ :=
  if pq.1 ≤ pq.2 then
    if pq.2 % 3 == 0 then (pq.1, pq.2 / 3) else (3 * pq.1, pq.2)
  else
    (pq.2, pq.1 - pq.2)

/-- Fast reduced-pair step for `T_4` (uses `% 4` and `% 2` only, zero `Nat.gcd`). -/
def stepPair4 (pq : ℕ × ℕ) : ℕ × ℕ :=
  if pq.1 ≤ pq.2 then
    if pq.2 % 4 == 0 then (pq.1, pq.2 / 4)
    else if pq.2 % 2 == 0 then (2 * pq.1, pq.2 / 2)
    else (4 * pq.1, pq.2)
  else
    (pq.2, pq.1 - pq.2)

/-- Fast reduced-pair step for `mut2` (`3x` if `x ≤ 1`, `1/(2x - 2)` if `x > 1`). -/
def stepPairMut2 (pq : ℕ × ℕ) : ℕ × ℕ :=
  if pq.1 ≤ pq.2 then
    if pq.2 % 3 == 0 then (pq.1, pq.2 / 3) else (3 * pq.1, pq.2)
  else
    if pq.2 % 2 == 0 then (pq.2 / 2, pq.1 - pq.2) else (pq.2, 2 * (pq.1 - pq.2))

/-! ### Logarithmic-depth divide-and-conquer orbit evaluators -/

/-- Binary divide-and-conquer evaluator returning `f^[n] pq` (recursion depth `≤ fuel`,
exact whenever `n ≤ 2 ^ fuel`). -/
def iterBin (f : ℕ × ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | _, 0, pq => pq
  | _, 1, pq => f pq
  | 0, _, pq => pq
  | fuel + 1, n + 2, pq =>
    let half := (n + 2) / 2
    let mid := iterBin f fuel half pq
    iterBin f fuel (n + 2 - half) mid

/-- Binary divide-and-conquer evaluator for `n ≤ 2 ^ fuel`, returning
`(f^[n] pq, max_{0 ≤ i ≤ n} heightPair (f^[i] pq))`. -/
def maxHeightBin (f : ℕ × ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ → (ℕ × ℕ) × ℕ
  | _, 0, pq => (pq, heightPair pq.1 pq.2)
  | _, 1, pq =>
    let pq' := f pq
    (pq', max (heightPair pq.1 pq.2) (heightPair pq'.1 pq'.2))
  | 0, _, pq => (pq, heightPair pq.1 pq.2)
  | fuel + 1, n + 2, pq =>
    let half := (n + 2) / 2
    let r1 := maxHeightBin f fuel half pq
    let r2 := maxHeightBin f fuel (n + 2 - half) r1.1
    (r2.1, max r1.2 r2.2)

/-- Binary divide-and-conquer counter for `n ≤ 2 ^ fuel`, returning
`(stepPair3^[n] pq, #{i < n | p_i ≤ q_i ∧ q_i % 3 = 0})`. -/
def cancelsBin3 : ℕ → ℕ → ℕ × ℕ → (ℕ × ℕ) × ℕ
  | _, 0, pq => (pq, 0)
  | _, 1, pq =>
    (stepPair3 pq, if pq.1 ≤ pq.2 && pq.2 % 3 == 0 then 1 else 0)
  | 0, _, pq => (pq, 0)
  | fuel + 1, n + 2, pq =>
    let half := (n + 2) / 2
    let r1 := cancelsBin3 fuel half pq
    let r2 := cancelsBin3 fuel (n + 2 - half) r1.1
    (r2.1, r1.2 + r2.2)

/-- Binary divide-and-conquer check that `f^[i] pq ≠ (1, 1)` for all `i < n`. -/
def avoidsOneBin (f : ℕ × ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ → (ℕ × ℕ) × Bool
  | _, 0, pq => (pq, true)
  | _, 1, pq => (f pq, !(pq.1 == 1 && pq.2 == 1))
  | 0, _, pq => (pq, false)
  | fuel + 1, n + 2, pq =>
    let half := (n + 2) / 2
    let r1 := avoidsOneBin f fuel half pq
    let r2 := avoidsOneBin f fuel (n + 2 - half) r1.1
    (r2.1, r1.2 && r2.2)

/-- Binary divide-and-conquer check that `p0 * q_i ≤ p_i * q0` for all `i < n`. -/
def allGeFracBin (f : ℕ × ℕ → ℕ × ℕ) (p0 q0 : ℕ) : ℕ → ℕ → ℕ × ℕ → (ℕ × ℕ) × Bool
  | _, 0, pq => (pq, true)
  | _, 1, pq => (f pq, decide (p0 * pq.2 ≤ pq.1 * q0))
  | 0, _, pq => (pq, false)
  | fuel + 1, n + 2, pq =>
    let half := (n + 2) / 2
    let r1 := allGeFracBin f p0 q0 fuel half pq
    let r2 := allGeFracBin f p0 q0 fuel (n + 2 - half) r1.1
    (r2.1, r1.2 && r2.2)

/-! ### Soundness of logarithmic-depth evaluators -/

theorem iterBin_eq (f : ℕ × ℕ → ℕ × ℕ) :
    ∀ (fuel n : ℕ) (pq : ℕ × ℕ), n ≤ 2 ^ fuel → iterBin f fuel n pq = f^[n] pq := by
  intro fuel
  induction fuel with
  | zero =>
    intro n pq hn
    have : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases this with rfl | rfl <;> rfl
  | succ fuel ih =>
    intro n pq hn
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [iterBin]
      set half := (m + 2) / 2
      have h1 : half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have h2 : m + 2 - half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [ih half pq h1, ih (m + 2 - half) (f^[half] pq) h2, ← Function.iterate_add_apply]
      congr 1; omega

theorem maxHeightBin_sound (f : ℕ × ℕ → ℕ × ℕ) :
    ∀ (fuel n : ℕ) (pq : ℕ × ℕ), n ≤ 2 ^ fuel →
      (maxHeightBin f fuel n pq).1 = f^[n] pq ∧
      ∀ i ≤ n, heightPair (f^[i] pq).1 (f^[i] pq).2 ≤ (maxHeightBin f fuel n pq).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro n pq hn
    have : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases this with rfl | rfl
    · refine ⟨rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      simp [hi0, maxHeightBin]
    · refine ⟨rfl, fun i hi => ?_⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  | succ fuel ih =>
    intro n pq hn
    match n with
    | 0 =>
      refine ⟨rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      simp [hi0, maxHeightBin]
    | 1 =>
      refine ⟨rfl, fun i hi => ?_⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    | m + 2 =>
      simp only [maxHeightBin]
      set half := (m + 2) / 2
      have h1 : half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have h2 : m + 2 - half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      obtain ⟨he1, hm1⟩ := ih half pq h1
      obtain ⟨he2, hm2⟩ := ih (m + 2 - half) (maxHeightBin f fuel half pq).1 h2
      constructor
      · rw [he2, he1, ← Function.iterate_add_apply]; congr 1; omega
      · intro i hi
        by_cases hih : i ≤ half
        · exact le_trans (hm1 i hih) (le_max_left _ _)
        · have hsub : i = (i - half) + half := by omega
          have hle2 := hm2 (i - half) (by omega)
          have hiter : f^[i - half] (maxHeightBin f fuel half pq).1 = f^[i] pq := by
            rw [he1, ← Function.iterate_add_apply, ← hsub]
          rw [hiter] at hle2
          exact le_trans hle2 (le_max_right _ _)

theorem avoidsOneBin_sound (f : ℕ × ℕ → ℕ × ℕ) :
    ∀ (fuel n : ℕ) (pq : ℕ × ℕ), n ≤ 2 ^ fuel →
      (avoidsOneBin f fuel n pq).1 = f^[n] pq ∧
      ((avoidsOneBin f fuel n pq).2 = true → ∀ i < n, f^[i] pq ≠ (1, 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n pq hn
    have : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases this with rfl | rfl
    · exact ⟨rfl, fun _ _ hi => by omega⟩
    · refine ⟨rfl, fun h i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      intro heq
      simp only [Function.iterate_zero, id_eq] at heq
      rw [heq] at h
      exact Bool.noConfusion h
  | succ fuel ih =>
    intro n pq hn
    match n with
    | 0 => exact ⟨rfl, fun _ _ hi => by omega⟩
    | 1 =>
      refine ⟨rfl, fun h i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      intro heq
      simp only [Function.iterate_zero, id_eq] at heq
      rw [heq] at h
      exact Bool.noConfusion h
    | m + 2 =>
      simp only [avoidsOneBin]
      set half := (m + 2) / 2
      have h1 : half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have h2 : m + 2 - half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      obtain ⟨he1, ha1⟩ := ih half pq h1
      obtain ⟨he2, ha2⟩ := ih (m + 2 - half) (avoidsOneBin f fuel half pq).1 h2
      constructor
      · rw [he2, he1, ← Function.iterate_add_apply]; congr 1; omega
      · intro hand i hi
        simp only [Bool.and_eq_true] at hand
        by_cases hih : i < half
        · exact ha1 hand.1 i hih
        · have hsub : i = (i - half) + half := by omega
          have hne := ha2 hand.2 (i - half) (by omega)
          rw [he1, ← Function.iterate_add_apply, ← hsub] at hne
          exact hne

theorem allGeFracBin_sound (f : ℕ × ℕ → ℕ × ℕ) (p0 q0 : ℕ) :
    ∀ (fuel n : ℕ) (pq : ℕ × ℕ), n ≤ 2 ^ fuel →
      (allGeFracBin f p0 q0 fuel n pq).1 = f^[n] pq ∧
      ((allGeFracBin f p0 q0 fuel n pq).2 = true →
        ∀ i < n, p0 * (f^[i] pq).2 ≤ (f^[i] pq).1 * q0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n pq hn
    have : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases this with rfl | rfl
    · exact ⟨rfl, fun _ _ hi => by omega⟩
    · refine ⟨rfl, fun h i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using of_decide_eq_true h
  | succ fuel ih =>
    intro n pq hn
    match n with
    | 0 => exact ⟨rfl, fun _ _ hi => by omega⟩
    | 1 =>
      refine ⟨rfl, fun h i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using of_decide_eq_true h
    | m + 2 =>
      simp only [allGeFracBin]
      set half := (m + 2) / 2
      have h1 : half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have h2 : m + 2 - half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      obtain ⟨he1, ha1⟩ := ih half pq h1
      obtain ⟨he2, ha2⟩ := ih (m + 2 - half) (allGeFracBin f p0 q0 fuel half pq).1 h2
      constructor
      · rw [he2, he1, ← Function.iterate_add_apply]; congr 1; omega
      · intro hand i hi
        simp only [Bool.and_eq_true] at hand
        by_cases hih : i < half
        · exact ha1 hand.1 i hih
        · have hsub : i = (i - half) + half := by omega
          have hle := ha2 hand.2 (i - half) (by omega)
          rw [he1, ← Function.iterate_add_apply, ← hsub] at hle
          exact hle

/-! ### Exact equivalence between fast pair steps and `ℚ` maps -/

theorem gcd_three_eq (q : ℕ) : Nat.gcd 3 q = if q % 3 = 0 then 3 else 1 := by
  by_cases h : q % 3 = 0
  · simp only [h, ↓reduceIte]
    exact Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero h)
  · simp only [h, ↓reduceIte]
    have hndvd : ¬ 3 ∣ q := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hndvd).gcd_eq_one

theorem stepPair3_eq_stepPair (pq : ℕ × ℕ) : stepPair3 pq = stepPair 3 pq.1 pq.2 := by
  unfold stepPair3 stepPair
  by_cases hle : pq.1 ≤ pq.2
  · simp only [hle, ↓reduceIte]
    rw [gcd_three_eq]
    by_cases h3 : pq.2 % 3 = 0
    · simp [h3]
    · simp [h3]
  · simp only [hle, ↓reduceIte]

theorem gcd_four_eq (q : ℕ) :
    Nat.gcd 4 q = if q % 4 = 0 then 4 else if q % 2 = 0 then 2 else 1 := by
  have hrec : Nat.gcd 4 q = Nat.gcd (q % 4) 4 := Nat.gcd_rec 4 q
  rw [hrec]
  have hlt : q % 4 < 4 := Nat.mod_lt q (by decide)
  have hmod2 : q % 2 = (q % 4) % 2 := by omega
  rw [hmod2]
  interval_cases (q % 4) <;> decide

theorem stepPair4_eq_stepPair (pq : ℕ × ℕ) : stepPair4 pq = stepPair 4 pq.1 pq.2 := by
  unfold stepPair4 stepPair
  by_cases hle : pq.1 ≤ pq.2
  · simp only [hle, ↓reduceIte]
    rw [gcd_four_eq]
    by_cases h4 : pq.2 % 4 = 0
    · simp [h4]
    · by_cases h2 : pq.2 % 2 = 0
      · simp [h4, h2]
      · simp [h4, h2]
  · simp only [hle, ↓reduceIte]

theorem T_iterate_pair {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (n : ℕ) :
    let pq := stepPair3^[n] (p, q)
    0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
      T^[n] ((p : ℚ) / (q : ℚ)) = (pq.1 : ℚ) / (pq.2 : ℚ) ∧
      (T^[n] ((p : ℚ) / (q : ℚ))).num.natAbs = pq.1 ∧
      (T^[n] ((p : ℚ) / (q : ℚ))).den = pq.2 ∧
      height (T^[n] ((p : ℚ) / (q : ℚ))) = heightPair pq.1 pq.2 := by
  induction n generalizing p q with
  | zero =>
    obtain ⟨hn, hd⟩ := div_num_natAbs_den_of_coprime hq hcop
    exact ⟨hp, hq, hcop, rfl, hn, hd, height_div_of_coprime hq hcop⟩
  | succ n ih =>
    have hstep := stepPair3_eq_stepPair (p, q)
    obtain ⟨hp', hq', hcop'⟩ := stepPair_pos_coprime (k := 3) (by decide) hp hq hcop
    rw [← hstep] at hp' hq' hcop'
    have hrat : T ((p : ℚ) / (q : ℚ)) = ((stepPair3 (p, q)).1 : ℚ) / ((stepPair3 (p, q)).2 : ℚ) := by
      rw [hstep]; exact (toRat_stepPair (k := 3) (by decide) hp hq).symm
    simp only [Function.iterate_succ_apply, hrat]
    exact ih hp' hq' hcop'

theorem T4_iterate_pair {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (n : ℕ) :
    let pq := stepPair4^[n] (p, q)
    0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
      T4^[n] ((p : ℚ) / (q : ℚ)) = (pq.1 : ℚ) / (pq.2 : ℚ) ∧
      height (T4^[n] ((p : ℚ) / (q : ℚ))) = heightPair pq.1 pq.2 := by
  induction n generalizing p q with
  | zero =>
    exact ⟨hp, hq, hcop, rfl, height_div_of_coprime hq hcop⟩
  | succ n ih =>
    have hstep := stepPair4_eq_stepPair (p, q)
    obtain ⟨hp', hq', hcop'⟩ := stepPair_pos_coprime (k := 4) (by decide) hp hq hcop
    rw [← hstep] at hp' hq' hcop'
    have hrat : T4 ((p : ℚ) / (q : ℚ)) = ((stepPair4 (p, q)).1 : ℚ) / ((stepPair4 (p, q)).2 : ℚ) := by
      rw [hstep]; exact (toRat_stepPair (k := 4) (by decide) hp hq).symm
    simp only [Function.iterate_succ_apply, hrat]
    exact ih hp' hq' hcop'

private theorem stepPairMut2_pos_coprime_rat {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) :
    0 < (stepPairMut2 (p, q)).1 ∧ 0 < (stepPairMut2 (p, q)).2 ∧
      Nat.Coprime (stepPairMut2 (p, q)).1 (stepPairMut2 (p, q)).2 ∧
      mut2 ((p : ℚ) / (q : ℚ)) = ((stepPairMut2 (p, q)).1 : ℚ) / ((stepPairMut2 (p, q)).2 : ℚ) := by
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  by_cases hle : p ≤ q
  · have hleQ : (p : ℚ) / (q : ℚ) ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hle)
    have hmut : mut2 ((p : ℚ) / (q : ℚ)) = T ((p : ℚ) / (q : ℚ)) := by
      simp [mut2, T, Tk, hleQ]
    have hpair : stepPairMut2 (p, q) = stepPair3 (p, q) := by
      simp [stepPairMut2, stepPair3, hle]
    rw [hmut, hpair, stepPair3_eq_stepPair]
    obtain ⟨h1, h2, h3⟩ := stepPair_pos_coprime (k := 3) (by decide) hp hq hcop
    exact ⟨h1, h2, h3, (toRat_stepPair (k := 3) (by decide) hp hq).symm⟩
  · have hlt : q < p := lt_of_not_ge hle
    have hgtQ : ¬ ((p : ℚ) / (q : ℚ) ≤ 1) := by
      rw [div_le_one hqpos, not_le]; exact_mod_cast hlt
    have hcop_sub : Nat.Coprime q (p - q) := by
      have h1 : Nat.Coprime (p - q) q := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_sub_self_left (le_of_lt hlt),
          ← Nat.coprime_iff_gcd_eq_one]
        exact hcop
      exact h1.symm
    have hsubQ : ((p - q : ℕ) : ℚ) = (p : ℚ) - (q : ℚ) := Nat.cast_sub (le_of_lt hlt)
    have hsub_ne : (p : ℚ) - (q : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hlt))
    have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    by_cases h2 : q % 2 = 0
    · have hpair : stepPairMut2 (p, q) = (q / 2, p - q) := by
        simp [stepPairMut2, hle, h2]
      rw [hpair]
      have hdvd2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero h2
      have hq2_pos : 0 < q / 2 := Nat.div_pos (Nat.le_of_dvd hq hdvd2) (by decide)
      have hcop' : Nat.Coprime (q / 2) (p - q) :=
        hcop_sub.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd2)
      refine ⟨hq2_pos, Nat.sub_pos_of_lt hlt, hcop', ?_⟩
      simp only [mut2, hgtQ, ↓reduceIte]
      have hq2Q : ((q / 2 : ℕ) : ℚ) * 2 = (q : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd2
      rw [hsubQ]
      field_simp
      linarith
    · have hpair : stepPairMut2 (p, q) = (q, 2 * (p - q)) := by
        simp [stepPairMut2, hle, h2]
      rw [hpair]
      have hndvd2 : ¬ 2 ∣ q := fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
      have hcop2 : Nat.Coprime q 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hndvd2).symm
      have hcop' : Nat.Coprime q (2 * (p - q)) := hcop2.mul_right hcop_sub
      refine ⟨hq, by omega, hcop', ?_⟩
      simp only [mut2, hgtQ, ↓reduceIte]
      push_cast [hsubQ]
      field_simp

theorem mut2_iterate_pair {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (n : ℕ) :
    let pq := stepPairMut2^[n] (p, q)
    0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
      mut2^[n] ((p : ℚ) / (q : ℚ)) = (pq.1 : ℚ) / (pq.2 : ℚ) := by
  induction n generalizing p q with
  | zero => exact ⟨hp, hq, hcop, rfl⟩
  | succ n ih =>
    obtain ⟨hp', hq', hcop', hrat⟩ := stepPairMut2_pos_coprime_rat hp hq hcop
    simp only [Function.iterate_succ_apply, hrat]
    exact ih hp' hq' hcop'

private theorem cancelsBin3_one_card {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) :
    (if p ≤ q && q % 3 == 0 then 1 else 0) =
      ((Finset.range 1).filter (fun i =>
        T^[i] ((p : ℚ) / (q : ℚ)) ≤ 1 ∧ 3 ∣ (T^[i] ((p : ℚ) / (q : ℚ))).den)).card := by
  have hpos : (0 : ℚ) < (p : ℚ) / (q : ℚ) := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  have hnd := div_num_natAbs_den_of_coprime hq hcop
  have hcond : (p ≤ q ∧ q % 3 = 0) ↔
      (T^[0] ((p : ℚ) / (q : ℚ)) ≤ 1 ∧ 3 ∣ (T^[0] ((p : ℚ) / (q : ℚ))).den) := by
    simp only [Function.iterate_zero, id_eq, rat_le_one_iff_num_le_den hpos, hnd.1, hnd.2,
      Nat.dvd_iff_mod_eq_zero]
  rw [Finset.range_one, Finset.filter_singleton]
  by_cases hc : p ≤ q ∧ q % 3 = 0
  · have hP : (p : ℚ) / (q : ℚ) ≤ 1 ∧ 3 ∣ ((p : ℚ) / (q : ℚ)).den := by simpa using hcond.mp hc
    have hb : (decide (p ≤ q) && (q % 3 == 0)) = true := by simp [hc.1, hc.2]
    simp [hb, hP]
  · have hP : ¬ ((p : ℚ) / (q : ℚ) ≤ 1 ∧ 3 ∣ ((p : ℚ) / (q : ℚ)).den) := by
      intro h; exact hc (hcond.mpr (by simpa using h))
    have hb : (decide (p ≤ q) && (q % 3 == 0)) = false := by
      by_cases h1 : p ≤ q
      · have h2 : q % 3 ≠ 0 := fun h0 => hc ⟨h1, h0⟩
        simp [h1, h2]
      · simp [h1]
    simp [hb, hP]

private theorem cancelsBin3_sound_aux :
    ∀ (fuel n : ℕ) (p q : ℕ), 0 < p → 0 < q → Nat.Coprime p q → n ≤ 2 ^ fuel →
      (cancelsBin3 fuel n (p, q)).1 = stepPair3^[n] (p, q) ∧
      (cancelsBin3 fuel n (p, q)).2 =
        ((Finset.range n).filter (fun i =>
          T^[i] ((p : ℚ) / (q : ℚ)) ≤ 1 ∧ 3 ∣ (T^[i] ((p : ℚ) / (q : ℚ))).den)).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro n p q hp hq hcop hn
    have : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases this with rfl | rfl
    · simp [cancelsBin3]
    · exact ⟨rfl, cancelsBin3_one_card hp hq hcop⟩
  | succ fuel ih =>
    intro n p q hp hq hcop hn
    match n with
    | 0 => simp [cancelsBin3]
    | 1 => exact ⟨rfl, cancelsBin3_one_card hp hq hcop⟩
    | m + 2 =>
      simp only [cancelsBin3]
      set half := (m + 2) / 2
      have h1 : half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have h2 : m + 2 - half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      obtain ⟨he1, hc1⟩ := ih half p q hp hq hcop h1
      have hmid := T_iterate_pair hp hq hcop half
      set mp := (stepPair3^[half] (p, q)).1
      set mq := (stepPair3^[half] (p, q)).2
      have hpair_eq : (cancelsBin3 fuel half (p, q)).1 = (mp, mq) := he1
      rw [hpair_eq]
      obtain ⟨he2, hc2⟩ := ih (m + 2 - half) mp mq hmid.1 hmid.2.1 hmid.2.2.1 h2
      constructor
      · rw [he2]
        have hstep : stepPair3^[m + 2 - half] (mp, mq) = stepPair3^[m + 2] (p, q) := by
          change stepPair3^[m + 2 - half] (stepPair3^[half] (p, q)) = _
          rw [← Function.iterate_add_apply]; congr 1; omega
        exact hstep
      · rw [hc1, hc2]
        set P : ℕ → Prop := fun i =>
          T^[i] ((p : ℚ) / (q : ℚ)) ≤ 1 ∧ 3 ∣ (T^[i] ((p : ℚ) / (q : ℚ))).den
        set Q : ℕ → Prop := fun i =>
          T^[i] ((mp : ℚ) / (mq : ℚ)) ≤ 1 ∧ 3 ∣ (T^[i] ((mp : ℚ) / (mq : ℚ))).den
        have hsplit : Finset.range (m + 2) =
            Finset.range half ∪ (Finset.range (m + 2 - half)).image (· + half) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hk
            by_cases hkh : k < half
            · exact Or.inl hkh
            · exact Or.inr ⟨k - half, by omega, Nat.sub_add_cancel (by omega)⟩
          · rintro (hk | ⟨j, hj, rfl⟩) <;> omega
        have hdisj : Disjoint (Finset.range half) ((Finset.range (m + 2 - half)).image (· + half)) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [Finset.mem_range, Finset.mem_image] at hk1 hk2
          rcases hk2 with ⟨j, _, rfl⟩; omega
        have hdisjF : Disjoint ((Finset.range half).filter P)
            (((Finset.range (m + 2 - half)).image (· + half)).filter P) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_filter k hk1)
            (Finset.mem_of_mem_filter k hk2)
        have hinj : Function.Injective (fun j : ℕ => j + half) := by
          intro a b hab
          dsimp only at hab
          omega
        have hmid_rat : T^[half] ((p : ℚ) / (q : ℚ)) = (mp : ℚ) / (mq : ℚ) := hmid.2.2.2.1
        have hshift : (((Finset.range (m + 2 - half)).image (· + half)).filter P).card =
            ((Finset.range (m + 2 - half)).filter Q).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
          congr 1; ext j
          simp only [Finset.mem_filter, P, Q, Function.iterate_add_apply, hmid_rat]
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisjF, hshift]

/-! ### Soundness of strict tail-recursive `checkOrbit3` (defined in `OrbitCerts.lean`) -/

private theorem cancels_succ_shift (x y : ℚ) (n : ℕ) (hxy : T x = y) :
    (((Finset.range n).image (· + 1)).filter
      (fun i => T^[i] x ≤ 1 ∧ 3 ∣ (T^[i] x).den)).card =
    ((Finset.range n).filter
      (fun i => T^[i] y ≤ 1 ∧ 3 ∣ (T^[i] y).den)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
  congr 1; ext j
  simp only [Finset.mem_filter, Function.iterate_succ_apply, hxy]

theorem checkOrbit3_sound :
    ∀ (n p q pt qt maxH canc : ℕ),
      0 < p → 0 < q → Nat.Coprime p q →
      checkOrbit3 n p q pt qt maxH canc = true →
      stepPair3^[n] (p, q) = (pt, qt) ∧
      (∀ i ≤ n, height (T^[i] ((p : ℚ) / (q : ℚ))) ≤ maxH) ∧
      ((Finset.range n).filter (fun i =>
        T^[i] ((p : ℚ) / (q : ℚ)) ≤ 1 ∧ 3 ∣ (T^[i] ((p : ℚ) / (q : ℚ))).den)).card = canc := by
  intro n
  induction n with
  | zero =>
    intro p q pt qt maxH canc hp hq hcop h
    simp only [checkOrbit3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hpH⟩, hqH⟩, h0⟩ := h
    refine ⟨rfl, fun i hi => ?_, by simp [h0]⟩
    have hi0 : i = 0 := by omega
    rw [hi0, Function.iterate_zero, id_eq, height_div_of_coprime hq hcop]
    exact max_le hpH hqH
  | succ n ih =>
    intro p q pt qt maxH canc hp hq hcop h
    simp only [checkOrbit3] at h
    have hstep_eq := stepPair3_eq_stepPair (p, q)
    obtain ⟨hp', hq', hcop'⟩ := stepPair_pos_coprime (k := 3) (by decide) hp hq hcop
    rw [← hstep_eq] at hp' hq' hcop'
    have hrat : T ((p : ℚ) / (q : ℚ)) = ((stepPair3 (p, q)).1 : ℚ) / ((stepPair3 (p, q)).2 : ℚ) := by
      rw [hstep_eq]; exact (toRat_stepPair (k := 3) (by decide) hp hq).symm
    have hpos : (0 : ℚ) < (p : ℚ) / (q : ℚ) := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
    have hnd := div_num_natAbs_den_of_coprime hq hcop
    have hcond0 : (p ≤ q ∧ q % 3 = 0) ↔
        (T^[0] ((p : ℚ) / (q : ℚ)) ≤ 1 ∧ 3 ∣ (T^[0] ((p : ℚ) / (q : ℚ))).den) := by
      simp only [Function.iterate_zero, id_eq, rat_le_one_iff_num_le_den hpos, hnd.1, hnd.2,
        Nat.dvd_iff_mod_eq_zero]
    have hrange : Finset.range (n + 1) = insert 0 ((Finset.range n).image (· + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      cases k with
      | zero => simp
      | succ k => simp
    have h0not : 0 ∉ (Finset.range n).image (· + 1) := by simp
    set P : ℕ → Prop := fun i =>
      T^[i] ((p : ℚ) / (q : ℚ)) ≤ 1 ∧ 3 ∣ (T^[i] ((p : ℚ) / (q : ℚ))).den
    by_cases hpH : p ≤ maxH
    · simp only [hpH, ↓reduceIte] at h
      by_cases hqH : q ≤ maxH
      · simp only [hqH, ↓reduceIte] at h
        have hH : heightPair p q ≤ maxH := max_le hpH hqH
        by_cases hle : p ≤ q
        · simp only [hle, ↓reduceIte] at h
          by_cases h3 : q % 3 = 0
          · have hb3 : (q % 3 == 0) = true := by simp [h3]
            simp only [hb3, ↓reduceIte] at h
            by_cases hc0 : canc = 0
            · simp [hc0] at h
            · have hbc0 : (canc == 0) = false := by simp [hc0]
              simp only [hbc0, Bool.false_eq_true, ↓reduceIte] at h
              have hnext : stepPair3 (p, q) = (p, q / 3) := by simp [stepPair3, hle, h3]
              rw [hnext] at hp' hq' hcop' hrat
              obtain ⟨hend, hmax, hcan⟩ := ih p (q / 3) pt qt maxH (canc - 1) hp' hq' hcop' h
              have hshift := cancels_succ_shift _ _ n hrat
              refine ⟨by rw [Function.iterate_succ_apply, hnext]; exact hend, ?_, ?_⟩
              · intro i hi
                cases i with
                | zero =>
                  rw [Function.iterate_zero, id_eq, height_div_of_coprime hq hcop]; exact hH
                | succ i =>
                  rw [Function.iterate_succ_apply, hrat]; exact hmax i (by omega)
              · have hP0 : P 0 := hcond0.mp ⟨hle, h3⟩
                change ((Finset.range (n + 1)).filter P).card = canc
                rw [hrange, Finset.filter_insert]
                simp only [hP0, ↓reduceIte]
                rw [Finset.card_insert_of_notMem (fun hm => h0not (Finset.mem_of_mem_filter 0 hm))]
                dsimp only [P]
                rw [hshift, hcan]
                omega
          · have hb3 : (q % 3 == 0) = false := by simp [h3]
            simp only [hb3, Bool.false_eq_true, ↓reduceIte] at h
            have hnext : stepPair3 (p, q) = (3 * p, q) := by simp [stepPair3, hle, h3]
            rw [hnext] at hp' hq' hcop' hrat
            obtain ⟨hend, hmax, hcan⟩ := ih (3 * p) q pt qt maxH canc hp' hq' hcop' h
            have hshift := cancels_succ_shift _ _ n hrat
            refine ⟨by rw [Function.iterate_succ_apply, hnext]; exact hend, ?_, ?_⟩
            · intro i hi
              cases i with
              | zero =>
                rw [Function.iterate_zero, id_eq, height_div_of_coprime hq hcop]; exact hH
              | succ i =>
                rw [Function.iterate_succ_apply, hrat]; exact hmax i (by omega)
            · have hP0 : ¬ P 0 := fun hp0 => h3 (hcond0.mpr hp0).2
              change ((Finset.range (n + 1)).filter P).card = canc
              rw [hrange, Finset.filter_insert]
              simp only [hP0, ↓reduceIte]
              dsimp only [P]
              rw [hshift, hcan]
        · simp only [hle, ↓reduceIte] at h
          have hnext : stepPair3 (p, q) = (q, p - q) := by simp [stepPair3, hle]
          rw [hnext] at hp' hq' hcop' hrat
          obtain ⟨hend, hmax, hcan⟩ := ih q (p - q) pt qt maxH canc hp' hq' hcop' h
          have hshift := cancels_succ_shift _ _ n hrat
          refine ⟨by rw [Function.iterate_succ_apply, hnext]; exact hend, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero =>
              rw [Function.iterate_zero, id_eq, height_div_of_coprime hq hcop]; exact hH
            | succ i =>
              rw [Function.iterate_succ_apply, hrat]; exact hmax i (by omega)
          · have hP0 : ¬ P 0 := fun hp0 => hle (hcond0.mpr hp0).1
            change ((Finset.range (n + 1)).filter P).card = canc
            rw [hrange, Finset.filter_insert]
            simp only [hP0, ↓reduceIte]
            dsimp only [P]
            rw [hshift, hcan]
      · simp only [hqH, ↓reduceIte] at h
        exact Bool.noConfusion h
    · simp only [hpH, ↓reduceIte] at h
      exact Bool.noConfusion h

private theorem cancels_add_split (x : ℚ) (m n : ℕ) :
    ((Finset.range (m + n)).filter (fun i => T^[i] x ≤ 1 ∧ 3 ∣ (T^[i] x).den)).card =
      ((Finset.range m).filter (fun i => T^[i] x ≤ 1 ∧ 3 ∣ (T^[i] x).den)).card +
      ((Finset.range n).filter (fun i => T^[i] (T^[m] x) ≤ 1 ∧ 3 ∣ (T^[i] (T^[m] x)).den)).card := by
  set P : ℕ → Prop := fun i => T^[i] x ≤ 1 ∧ 3 ∣ (T^[i] x).den
  set Q : ℕ → Prop := fun i => T^[i] (T^[m] x) ≤ 1 ∧ 3 ∣ (T^[i] (T^[m] x)).den
  have hsplit : Finset.range (m + n) = Finset.range m ∪ (Finset.range n).image (· + m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hk
      by_cases hkm : k < m
      · exact Or.inl hkm
      · exact Or.inr ⟨k - m, by omega, Nat.sub_add_cancel (by omega)⟩
    · rintro (hk | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range m) ((Finset.range n).image (· + m)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_image] at hk1 hk2
    rcases hk2 with ⟨j, _, rfl⟩; omega
  have hdisjF : Disjoint ((Finset.range m).filter P) (((Finset.range n).image (· + m)).filter P) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_filter k hk1)
      (Finset.mem_of_mem_filter k hk2)
  have hinj : Function.Injective (fun j : ℕ => j + m) := by intro a b hab; dsimp only at hab; omega
  have hshift : (((Finset.range n).image (· + m)).filter P).card = ((Finset.range n).filter Q).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    congr 1; ext j
    simp only [Finset.mem_filter, P, Q, Function.iterate_add_apply]
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisjF, hshift]

theorem checkHops3_sound :
    ∀ (hops : List (ℕ × ℕ × ℕ × ℕ)) (cur target : ℕ × ℕ) (maxH : ℕ),
      0 < cur.1 → 0 < cur.2 → Nat.Coprime cur.1 cur.2 →
      checkHops3 cur hops target maxH = true →
      stepPair3^[sumSteps3 hops] cur = target ∧
      (∀ i ≤ sumSteps3 hops, height (T^[i] ((cur.1 : ℚ) / (cur.2 : ℚ))) ≤ maxH) ∧
      ((Finset.range (sumSteps3 hops)).filter (fun i =>
        T^[i] ((cur.1 : ℚ) / (cur.2 : ℚ)) ≤ 1 ∧
        3 ∣ (T^[i] ((cur.1 : ℚ) / (cur.2 : ℚ))).den)).card = sumCancs3 hops
  | [], cur, target, maxH, hp, hq, hcop, h => by
    simp only [checkHops3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, hpH⟩, hqH⟩ := h
    refine ⟨Prod.ext h1 h2, fun i hi => ?_, by simp [sumSteps3, sumCancs3]⟩
    have hi0 : i = 0 := by simp [sumSteps3] at hi; omega
    rw [hi0, Function.iterate_zero, id_eq, height_div_of_coprime hq hcop]
    exact max_le hpH hqH
  | (k, p, q, c) :: rest, cur, target, maxH, hp, hq, hcop, h => by
    simp only [checkHops3] at h
    split at h
    · rename_i hok
      obtain ⟨hs1, hm1, hc1⟩ := checkOrbit3_sound k cur.1 cur.2 p q maxH c hp hq hcop hok
      have hmid := T_iterate_pair hp hq hcop k
      rw [hs1] at hmid
      obtain ⟨hs2, hm2, hc2⟩ := checkHops3_sound rest (p, q) target maxH hmid.1 hmid.2.1 hmid.2.2.1 h
      simp only [sumSteps3, sumCancs3]
      refine ⟨?_, ?_, ?_⟩
      · rw [add_comm, Function.iterate_add_apply, hs1, hs2]
      · intro i hi
        by_cases hik : i ≤ k
        · exact hm1 i hik
        · have hsub : i = (i - k) + k := by omega
          rw [hsub, Function.iterate_add_apply, hmid.2.2.2.1]
          exact hm2 (i - k) (by omega)
      · rw [cancels_add_split _ k (sumSteps3 rest), hmid.2.2.2.1, hc1, hc2]
    · exact Bool.noConfusion h

/-! ### Proposition 5(3): Worked Orbits of `T` -/

/-- Worked start `4/7`: reaches `1` in 6 steps, peak height `12` at step `1`, `1` cancellation. -/
theorem worked_orbit_4_7 :
    T^[6] (4 / 7) = 1 ∧
    (∀ i ≤ 6, height (T^[i] (4 / 7)) ≤ 12) ∧
    height (T^[1] (4 / 7)) = 12 ∧
    ((Finset.range 6).filter (fun i => T^[i] (4 / 7) ≤ 1 ∧ 3 ∣ (T^[i] (4 / 7)).den)).card = 1 := by
  have hp : 0 < 4 := by decide
  have hq : 0 < 7 := by decide
  have hc : Nat.Coprime 4 7 := by decide
  have h6 : iterBin stepPair3 3 6 (4, 7) = (1, 1) := rfl
  have h1 : iterBin stepPair3 1 1 (4, 7) = (12, 7) := rfl
  have hmax : (maxHeightBin stepPair3 3 6 (4, 7)).2 = 12 := rfl
  have hcan : (cancelsBin3 3 6 (4, 7)).2 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (T_iterate_pair hp hq hc 6).2.2.2.1
    rw [← iterBin_eq stepPair3 3 6 (4, 7) (by decide), h6] at h
    simpa using h
  · intro i hi
    have h := (T_iterate_pair hp hq hc i).2.2.2.2.2.2
    have hle := (maxHeightBin_sound stepPair3 3 6 (4, 7) (by decide)).2 i hi
    rw [hmax] at hle
    norm_num at h; rw [h]; exact hle
  · have h := (T_iterate_pair hp hq hc 1).2.2.2.2.2.2
    rw [← iterBin_eq stepPair3 1 1 (4, 7) (by decide), h1] at h
    norm_num [heightPair] at h; exact h
  · have h := (cancelsBin3_sound_aux 3 6 4 7 hp hq hc (by decide)).2
    rw [hcan] at h; norm_num at h; exact h.symm

/-- Worked start `2/7`: reaches `1` in 9 steps, peak height `21` at step `4`, `2` cancellations. -/
theorem worked_orbit_2_7 :
    T^[9] (2 / 7) = 1 ∧
    (∀ i ≤ 9, height (T^[i] (2 / 7)) ≤ 21) ∧
    height (T^[4] (2 / 7)) = 21 ∧
    ((Finset.range 9).filter (fun i => T^[i] (2 / 7) ≤ 1 ∧ 3 ∣ (T^[i] (2 / 7)).den)).card = 2 := by
  have hp : 0 < 2 := by decide
  have hq : 0 < 7 := by decide
  have hc : Nat.Coprime 2 7 := by decide
  have h9 : iterBin stepPair3 4 9 (2, 7) = (1, 1) := rfl
  have h4 : iterBin stepPair3 2 4 (2, 7) = (21, 11) := rfl
  have hmax : (maxHeightBin stepPair3 4 9 (2, 7)).2 = 21 := rfl
  have hcan : (cancelsBin3 4 9 (2, 7)).2 = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (T_iterate_pair hp hq hc 9).2.2.2.1
    rw [← iterBin_eq stepPair3 4 9 (2, 7) (by decide), h9] at h
    simpa using h
  · intro i hi
    have h := (T_iterate_pair hp hq hc i).2.2.2.2.2.2
    have hle := (maxHeightBin_sound stepPair3 4 9 (2, 7) (by decide)).2 i hi
    rw [hmax] at hle
    norm_num at h; rw [h]; exact hle
  · have h := (T_iterate_pair hp hq hc 4).2.2.2.2.2.2
    rw [← iterBin_eq stepPair3 2 4 (2, 7) (by decide), h4] at h
    norm_num [heightPair] at h; exact h
  · have h := (cancelsBin3_sound_aux 4 9 2 7 hp hq hc (by decide)).2
    rw [hcan] at h; norm_num at h; exact h.symm

/-- Worked start `5`: reaches `1` in 17 steps, peak height `24` at step `11`, `2` cancellations. -/
theorem worked_orbit_5 :
    T^[17] 5 = 1 ∧
    (∀ i ≤ 17, height (T^[i] 5) ≤ 24) ∧
    height (T^[11] 5) = 24 ∧
    ((Finset.range 17).filter (fun i => T^[i] 5 ≤ 1 ∧ 3 ∣ (T^[i] 5).den)).card = 2 := by
  have hp : 0 < 5 := by decide
  have hq : 0 < 1 := by decide
  have hc : Nat.Coprime 5 1 := by decide
  have h17 : iterBin stepPair3 5 17 (5, 1) = (1, 1) := rfl
  have h11 : iterBin stepPair3 4 11 (5, 1) = (24, 13) := rfl
  have hmax : (maxHeightBin stepPair3 5 17 (5, 1)).2 = 24 := rfl
  have hcan : (cancelsBin3 5 17 (5, 1)).2 = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (T_iterate_pair hp hq hc 17).2.2.2.1
    rw [← iterBin_eq stepPair3 5 17 (5, 1) (by decide), h17] at h
    simpa using h
  · intro i hi
    have h := (T_iterate_pair hp hq hc i).2.2.2.2.2.2
    have hle := (maxHeightBin_sound stepPair3 5 17 (5, 1) (by decide)).2 i hi
    rw [hmax] at hle
    norm_num at h; rw [h]; exact hle
  · have h := (T_iterate_pair hp hq hc 11).2.2.2.2.2.2
    rw [← iterBin_eq stepPair3 4 11 (5, 1) (by decide), h11] at h
    norm_num [heightPair] at h; exact h
  · have h := (cancelsBin3_sound_aux 5 17 5 1 hp hq hc (by decide)).2
    rw [hcan] at h; norm_num at h; exact h.symm

/-- Climber `1189/1549`: canonical CF `[0, 1, 3, 3, 3, 3, 3, 3]`, reaches `1` in 103 steps,
peak height `2,433,927` at step `51`, `10` cancellations. -/
theorem worked_orbit_1189_1549 :
    contFrac (1189 / 1549) = [0, 1, 3, 3, 3, 3, 3, 3] ∧
    T^[103] (1189 / 1549) = 1 ∧
    (∀ i ≤ 103, height (T^[i] (1189 / 1549)) ≤ 2433927) ∧
    height (T^[51] (1189 / 1549)) = 2433927 ∧
    ((Finset.range 103).filter (fun i =>
      T^[i] (1189 / 1549) ≤ 1 ∧ 3 ∣ (T^[i] (1189 / 1549)).den)).card = 10 := by
  have hp : 0 < 1189 := by decide
  have hq : 0 < 1549 := by decide
  have hc : Nat.Coprime 1189 1549 := by decide
  have hq0 : (1189 : ℚ) / 1549 = ((1189 : ℕ) : ℚ) / ((1549 : ℕ) : ℚ) := by norm_num
  obtain ⟨hs1, hm1, hc1⟩ := checkHops3_sound hops_1189_1549_p1 (1189, 1549) (2433927, 1322498)
    2433927 hp hq hc orbit_1189_1549_p1_ok
  change stepPair3^[51] (1189, 1549) = (2433927, 1322498) at hs1
  change ∀ i ≤ 51, height (T^[i] (((1189 : ℕ) : ℚ) / ((1549 : ℕ) : ℚ))) ≤ 2433927 at hm1
  change ((Finset.range 51).filter (fun i =>
    T^[i] (((1189 : ℕ) : ℚ) / ((1549 : ℕ) : ℚ)) ≤ 1 ∧
    3 ∣ (T^[i] (((1189 : ℕ) : ℚ) / ((1549 : ℕ) : ℚ))).den)).card = 0 at hc1
  have hmid := T_iterate_pair hp hq hc 51
  rw [hs1] at hmid
  obtain ⟨hs2, hm2, hc2⟩ := checkHops3_sound hops_1189_1549_p2 (2433927, 1322498) (1, 1)
    2433927 hmid.1 hmid.2.1 hmid.2.2.1 orbit_1189_1549_p2_ok
  change stepPair3^[52] (2433927, 1322498) = (1, 1) at hs2
  change ∀ i ≤ 52, height (T^[i] (((2433927 : ℕ) : ℚ) / ((1322498 : ℕ) : ℚ))) ≤ 2433927 at hm2
  change ((Finset.range 52).filter (fun i =>
    T^[i] (((2433927 : ℕ) : ℚ) / ((1322498 : ℕ) : ℚ)) ≤ 1 ∧
    3 ∣ (T^[i] (((2433927 : ℕ) : ℚ) / ((1322498 : ℕ) : ℚ))).den)).card = 10 at hc2
  have h103_pair : stepPair3^[103] (1189, 1549) = (1, 1) := by
    change stepPair3^[52 + 51] (1189, 1549) = (1, 1)
    rw [Function.iterate_add_apply, hs1, hs2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contFrac_eq_of_canonical (by norm_num)
      (by simp [IsCanonicalCF, IsCanonicalTail]) (by norm_num [evalCF])
  · rw [hq0, (T_iterate_pair hp hq hc 103).2.2.2.1, h103_pair]; norm_num
  · intro i hi
    rw [hq0]
    by_cases hi51 : i ≤ 51
    · exact hm1 i hi51
    · have hsub : i = (i - 51) + 51 := by omega
      rw [hsub, Function.iterate_add_apply, hmid.2.2.2.1]
      exact hm2 (i - 51) (by omega)
  · rw [hq0, hmid.2.2.2.2.2.2]; decide
  · rw [hq0]
    have hsp := cancels_add_split (((1189 : ℕ) : ℚ) / ((1549 : ℕ) : ℚ)) 51 52
    rw [show (51 + 52 : ℕ) = 103 by rfl, hmid.2.2.2.1, hc1, hc2] at hsp
    exact hsp

/-! ### Witness Orbits for Externally Computed Sharp-Edge `k = 3` Records (`40/469` and `901/864`) -/

/-- Witness orbit for `40/469` (externally computed `H ≤ 500` & `H ≤ 1000` climb-ratio record
holder for `T`; Lean certifies only this individual orbit's statistics): `40/469` reaches `1`
in 134 steps with peak height `202,929` at step `43`. -/
theorem record_orbit_40_469 :
    T^[134] (40 / 469) = 1 ∧
    (∀ i ≤ 134, height (T^[i] (40 / 469)) ≤ 202929) ∧
    height (T^[43] (40 / 469)) = 202929 := by
  have hp : 0 < 40 := by decide
  have hq : 0 < 469 := by decide
  have hc : Nat.Coprime 40 469 := by decide
  have hq0 : (40 : ℚ) / 469 = ((40 : ℕ) : ℚ) / ((469 : ℕ) : ℚ) := by norm_num
  obtain ⟨hs1, hm1, _⟩ := checkHops3_sound hops_40_469_p1 (40, 469) (202929, 101668)
    202929 hp hq hc orbit_40_469_p1_ok
  change stepPair3^[43] (40, 469) = (202929, 101668) at hs1
  change ∀ i ≤ 43, height (T^[i] (((40 : ℕ) : ℚ) / ((469 : ℕ) : ℚ))) ≤ 202929 at hm1
  have hmid := T_iterate_pair hp hq hc 43
  rw [hs1] at hmid
  obtain ⟨hs2, hm2, _⟩ := checkHops3_sound hops_40_469_p2 (202929, 101668) (1, 1)
    202929 hmid.1 hmid.2.1 hmid.2.2.1 orbit_40_469_p2_ok
  change stepPair3^[91] (202929, 101668) = (1, 1) at hs2
  change ∀ i ≤ 91, height (T^[i] (((202929 : ℕ) : ℚ) / ((101668 : ℕ) : ℚ))) ≤ 202929 at hm2
  have h134_pair : stepPair3^[134] (40, 469) = (1, 1) := by
    change stepPair3^[91 + 43] (40, 469) = (1, 1)
    rw [Function.iterate_add_apply, hs1, hs2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hq0, (T_iterate_pair hp hq hc 134).2.2.2.1, h134_pair]; norm_num
  · intro i hi
    rw [hq0]
    by_cases hi43 : i ≤ 43
    · exact hm1 i hi43
    · have hsub : i = (i - 43) + 43 := by omega
      rw [hsub, Function.iterate_add_apply, hmid.2.2.2.1]
      exact hm2 (i - 43) (by omega)
  · rw [hq0, hmid.2.2.2.2.2.2]; decide

/-- Witness orbit for `901/864` (externally computed `H ≤ 1000` longest-orbit record holder
for `T`; Lean certifies only this individual orbit's statistics): `901/864` reaches `1` in
181 steps with peak height `8,952` at step `87`. -/
theorem record_orbit_901_864 :
    T^[181] (901 / 864) = 1 ∧
    (∀ i ≤ 181, height (T^[i] (901 / 864)) ≤ 8952) ∧
    height (T^[87] (901 / 864)) = 8952 := by
  have hp : 0 < 901 := by decide
  have hq : 0 < 864 := by decide
  have hc : Nat.Coprime 901 864 := by decide
  have hq0 : (901 : ℚ) / 864 = ((901 : ℕ) : ℚ) / ((864 : ℕ) : ℚ) := by norm_num
  obtain ⟨hs1, hm1, _⟩ := checkHops3_sound hops_901_864_p1 (901, 864) (8952, 5011)
    8952 hp hq hc orbit_901_864_p1_ok
  change stepPair3^[87] (901, 864) = (8952, 5011) at hs1
  change ∀ i ≤ 87, height (T^[i] (((901 : ℕ) : ℚ) / ((864 : ℕ) : ℚ))) ≤ 8952 at hm1
  have hmid := T_iterate_pair hp hq hc 87
  rw [hs1] at hmid
  obtain ⟨hs2, hm2, _⟩ := checkHops3_sound hops_901_864_p2 (8952, 5011) (1, 1)
    8952 hmid.1 hmid.2.1 hmid.2.2.1 orbit_901_864_p2_ok
  change stepPair3^[94] (8952, 5011) = (1, 1) at hs2
  change ∀ i ≤ 94, height (T^[i] (((8952 : ℕ) : ℚ) / ((5011 : ℕ) : ℚ))) ≤ 8952 at hm2
  have h181_pair : stepPair3^[181] (901, 864) = (1, 1) := by
    change stepPair3^[94 + 87] (901, 864) = (1, 1)
    rw [Function.iterate_add_apply, hs1, hs2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hq0, (T_iterate_pair hp hq hc 181).2.2.2.1, h181_pair]; norm_num
  · intro i hi
    rw [hq0]
    by_cases hi87 : i ≤ 87
    · exact hm1 i hi87
    · have hsub : i = (i - 87) + 87 := by omega
      rw [hsub, Function.iterate_add_apply, hmid.2.2.2.1]
      exact hm2 (i - 87) (by omega)
  · rw [hq0, hmid.2.2.2.2.2.2]; decide

/-! ### Companion `k = 4` (`T4`): 7-cycle at `1`, Two 40-Step Returns, and 34-Digit Climber `82/457` -/

/-- `T_4` has a closed 7-cycle through `1`: `1 → 4 → 1/3 → 4/3 → 3 → 1/2 → 2 → 1`. -/
theorem T4_seven_cycle :
    T4 1 = 4 ∧ T4 4 = 1 / 3 ∧ T4 (1 / 3) = 4 / 3 ∧ T4 (4 / 3) = 3 ∧
    T4 3 = 1 / 2 ∧ T4 (1 / 2) = 2 ∧ T4 2 = 1 ∧ T4^[7] 1 = 1 ∧
    ([1, 4, 1 / 3, 4 / 3, 3, 1 / 2, 2] : List ℚ).Nodup := by
  have h1 : T4 1 = 4 := by norm_num [T4, Tk]
  have h2 : T4 4 = 1 / 3 := by norm_num [T4, Tk]
  have h3 : T4 (1 / 3) = 4 / 3 := by norm_num [T4, Tk]
  have h4 : T4 (4 / 3) = 3 := by norm_num [T4, Tk]
  have h5 : T4 3 = 1 / 2 := by norm_num [T4, Tk]
  have h6 : T4 (1 / 2) = 2 := by norm_num [T4, Tk]
  have h7 : T4 2 = 1 := by norm_num [T4, Tk]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      h1, h2, h3, h4, h5, h6, h7]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true]
    norm_num

private theorem iterate_mod_pair {f : ℕ × ℕ → ℕ × ℕ} {L : ℕ}
    {pq : ℕ × ℕ} (hcyc : f^[L] pq = pq) (t : ℕ) : f^[t] pq = f^[t % L] pq := by
  have hdiv : t = t % L + L * (t / L) := by
    have := Nat.div_add_mod t L; omega
  conv_lhs => rw [hdiv, Function.iterate_add_apply]
  have hmul : ∀ k, f^[L * k] pq = pq := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
  rw [hmul]

/-- The `T_4` orbit of `203/605` closes in 40 steps, avoids `1`, has minimum `203/605` and
height at most `1,012`. The 14th iterate from `50/83` equals `203/605`. -/
theorem T4_extra_40_cycle_203_605 :
    T4^[40] (203 / 605) = 203 / 605 ∧
    (∀ t : ℕ, T4^[t] (203 / 605) ≠ 1) ∧
    (∀ t : ℕ, 203 / 605 ≤ T4^[t] (203 / 605)) ∧
    (∀ t : ℕ, height (T4^[t] (203 / 605)) ≤ 1012) ∧
    T4^[14] (50 / 83) = 203 / 605 := by
  have hp : 0 < 203 := by decide
  have hq : 0 < 605 := by decide
  have hc : Nat.Coprime 203 605 := by decide
  have hp50 : 0 < 50 := by decide
  have hq83 : 0 < 83 := by decide
  have hc50 : Nat.Coprime 50 83 := by decide
  have h40 : iterBin stepPair4 6 40 (203, 605) = (203, 605) := rfl
  have hcyc : stepPair4^[40] (203, 605) = (203, 605) :=
    (iterBin_eq stepPair4 6 40 (203, 605) (by decide)).symm.trans h40
  have havoid : (avoidsOneBin stepPair4 6 40 (203, 605)).2 = true := rfl
  have hmin : (allGeFracBin stepPair4 203 605 6 40 (203, 605)).2 = true := rfl
  have hmax : (maxHeightBin stepPair4 6 39 (203, 605)).2 = 1012 := rfl
  have h50 : iterBin stepPair4 4 14 (50, 83) = (203, 605) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := (T4_iterate_pair hp hq hc 40).2.2.2.1
    rw [hcyc] at h; simpa using h
  · intro t heq
    have ht := T4_iterate_pair hp hq hc t
    have hmod : stepPair4^[t] (203, 605) = stepPair4^[t % 40] (203, 605) :=
      iterate_mod_pair hcyc t
    have hne := (avoidsOneBin_sound stepPair4 6 40 (203, 605) (by decide)).2 havoid
      (t % 40) (Nat.mod_lt t (by decide))
    rw [← hmod] at hne
    have hrat : ((stepPair4^[t] (203, 605)).1 : ℚ) / ((stepPair4^[t] (203, 605)).2 : ℚ) = 1 := by
      have h1 := ht.2.2.2.1; norm_num at h1; rw [heq] at h1; exact h1.symm
    have hnd := div_num_natAbs_den_of_coprime ht.2.1 ht.2.2.1
    rw [hrat] at hnd
    have h1 : (stepPair4^[t] (203, 605)).1 = 1 := by simpa using hnd.1.symm
    have h2 : (stepPair4^[t] (203, 605)).2 = 1 := by simpa using hnd.2.symm
    exact hne (Prod.ext h1 h2)
  · intro t
    have ht := T4_iterate_pair hp hq hc t
    have hmod : stepPair4^[t] (203, 605) = stepPair4^[t % 40] (203, 605) :=
      iterate_mod_pair hcyc t
    have hle := (allGeFracBin_sound stepPair4 203 605 6 40 (203, 605) (by decide)).2 hmin
      (t % 40) (Nat.mod_lt t (by decide))
    rw [← hmod] at hle
    have hrat : T4^[t] (203 / 605) =
        ((stepPair4^[t] (203, 605)).1 : ℚ) / ((stepPair4^[t] (203, 605)).2 : ℚ) := by
      have h1 := ht.2.2.2.1; norm_num at h1; exact h1
    have hq2 : (0 : ℚ) < ((stepPair4^[t] (203, 605)).2 : ℚ) := by exact_mod_cast ht.2.1
    have hq0 : (0 : ℚ) < (605 : ℚ) := by norm_num
    rw [hrat, div_le_div_iff₀ hq0 hq2]
    exact_mod_cast hle
  · intro t
    have ht := (T4_iterate_pair hp hq hc t).2.2.2.2
    have hmod : stepPair4^[t] (203, 605) = stepPair4^[t % 40] (203, 605) :=
      iterate_mod_pair hcyc t
    have hlt40 : t % 40 ≤ 39 := by have := Nat.mod_lt t (by decide : 0 < 40); omega
    have hle := (maxHeightBin_sound stepPair4 6 39 (203, 605) (by decide)).2 (t % 40) hlt40
    rw [hmax, ← hmod] at hle
    norm_num at ht; rw [ht]; exact hle
  · have h := (T4_iterate_pair hp50 hq83 hc50 14).2.2.2.1
    rw [← iterBin_eq stepPair4 4 14 (50, 83) (by decide), h50] at h
    simpa using h

/-- The `T_4` orbit of `2216/919` closes in 40 steps, avoids `1`, stays at or above `1109/3309`
and has height at most `11,236`. -/
theorem T4_extra_40_cycle_2216_919 :
    T4^[40] (2216 / 919) = 2216 / 919 ∧
    (∀ t : ℕ, T4^[t] (2216 / 919) ≠ 1) ∧
    (∀ t : ℕ, 1109 / 3309 ≤ T4^[t] (2216 / 919)) ∧
    (∀ t : ℕ, height (T4^[t] (2216 / 919)) ≤ 11236) := by
  have hp : 0 < 2216 := by decide
  have hq : 0 < 919 := by decide
  have hc : Nat.Coprime 2216 919 := by decide
  have h40 : iterBin stepPair4 6 40 (2216, 919) = (2216, 919) := rfl
  have hcyc : stepPair4^[40] (2216, 919) = (2216, 919) :=
    (iterBin_eq stepPair4 6 40 (2216, 919) (by decide)).symm.trans h40
  have havoid : (avoidsOneBin stepPair4 6 40 (2216, 919)).2 = true := rfl
  have hmin : (allGeFracBin stepPair4 1109 3309 6 40 (2216, 919)).2 = true := rfl
  have hmax : (maxHeightBin stepPair4 6 39 (2216, 919)).2 = 11236 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (T4_iterate_pair hp hq hc 40).2.2.2.1
    rw [hcyc] at h; simpa using h
  · intro t heq
    have ht := T4_iterate_pair hp hq hc t
    have hmod : stepPair4^[t] (2216, 919) = stepPair4^[t % 40] (2216, 919) :=
      iterate_mod_pair hcyc t
    have hne := (avoidsOneBin_sound stepPair4 6 40 (2216, 919) (by decide)).2 havoid
      (t % 40) (Nat.mod_lt t (by decide))
    rw [← hmod] at hne
    have hrat : ((stepPair4^[t] (2216, 919)).1 : ℚ) / ((stepPair4^[t] (2216, 919)).2 : ℚ) = 1 := by
      have h1 := ht.2.2.2.1; norm_num at h1; rw [heq] at h1; exact h1.symm
    have hnd := div_num_natAbs_den_of_coprime ht.2.1 ht.2.2.1
    rw [hrat] at hnd
    have h1 : (stepPair4^[t] (2216, 919)).1 = 1 := by simpa using hnd.1.symm
    have h2 : (stepPair4^[t] (2216, 919)).2 = 1 := by simpa using hnd.2.symm
    exact hne (Prod.ext h1 h2)
  · intro t
    have ht := T4_iterate_pair hp hq hc t
    have hmod : stepPair4^[t] (2216, 919) = stepPair4^[t % 40] (2216, 919) :=
      iterate_mod_pair hcyc t
    have hle := (allGeFracBin_sound stepPair4 1109 3309 6 40 (2216, 919) (by decide)).2 hmin
      (t % 40) (Nat.mod_lt t (by decide))
    rw [← hmod] at hle
    have hrat : T4^[t] (2216 / 919) =
        ((stepPair4^[t] (2216, 919)).1 : ℚ) / ((stepPair4^[t] (2216, 919)).2 : ℚ) := by
      have h1 := ht.2.2.2.1; norm_num at h1; exact h1
    have hq2 : (0 : ℚ) < ((stepPair4^[t] (2216, 919)).2 : ℚ) := by exact_mod_cast ht.2.1
    have hq0 : (0 : ℚ) < (3309 : ℚ) := by norm_num
    rw [hrat, div_le_div_iff₀ hq0 hq2]
    exact_mod_cast hle
  · intro t
    have ht := (T4_iterate_pair hp hq hc t).2.2.2.2
    have hmod : stepPair4^[t] (2216, 919) = stepPair4^[t % 40] (2216, 919) :=
      iterate_mod_pair hcyc t
    have hlt40 : t % 40 ≤ 39 := by have := Nat.mod_lt t (by decide : 0 < 40); omega
    have hle := (maxHeightBin_sound stepPair4 6 39 (2216, 919) (by decide)).2 (t % 40) hlt40
    rw [hmax, ← hmod] at hle
    norm_num at ht; rw [ht]; exact hle

/-! ### Climber Witness `82/457` under `T_4` (via `Climber82457` hops of at most 50 steps) -/

private theorem checkSteps4_sound :
    ∀ (n p q pt qt : ℕ),
      checkSteps4 n p q pt qt = true →
      stepPair4^[n] (p, q) = (pt, qt)
  | 0, p, q, pt, qt, h => by
    simp only [checkSteps4, Bool.and_eq_true, beq_iff_eq] at h
    exact Prod.ext h.1 h.2
  | n + 1, p, q, pt, qt, h => by
    simp only [checkSteps4] at h
    rw [Function.iterate_succ_apply]
    unfold stepPair4
    by_cases hle : p ≤ q
    · simp only [hle, ↓reduceIte] at h ⊢
      by_cases h4 : (q % 4 == 0) = true
      · simp only [h4, ↓reduceIte] at h ⊢
        exact checkSteps4_sound n p (q / 4) pt qt h
      · have h4f : (q % 4 == 0) = false := Bool.eq_false_iff.mpr h4
        simp only [h4f, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h2 : (q % 2 == 0) = true
        · simp only [h2, ↓reduceIte] at h ⊢
          exact checkSteps4_sound n (2 * p) (q / 2) pt qt h
        · have h2f : (q % 2 == 0) = false := Bool.eq_false_iff.mpr h2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact checkSteps4_sound n (4 * p) q pt qt h
    · simp only [hle, ↓reduceIte] at h ⊢
      exact checkSteps4_sound n q (p - q) pt qt h

private theorem checkHops4_sound :
    ∀ (hops : List (ℕ × ℕ × ℕ)) (cur target : ℕ × ℕ),
      checkHops4 cur hops target = true →
      stepPair4^[sumHops4 hops] cur = target
  | [], cur, target, h => by
    simp only [checkHops4, Bool.and_eq_true, beq_iff_eq] at h
    exact Prod.ext h.1 h.2
  | (k, p, q) :: rest, cur, target, h => by
    simp only [checkHops4] at h
    split at h
    · rename_i hok
      have hstep : stepPair4^[k] cur = (p, q) := checkSteps4_sound k cur.1 cur.2 p q hok
      have hrest := checkHops4_sound rest (p, q) target h
      simp only [sumHops4]
      rw [add_comm, Function.iterate_add_apply, hstep, hrest]
    · exact Bool.noConfusion h

/-- Witness orbit for `k = 4` climber `82/457` (externally computed record classification):
certifies that the orbit attains the 34-digit height `5931884444394170888628060627757172` at
step `5,943` and arrives at `1` at step `12,084` (maximality over intervening heights is not
certified by this theorem). -/
theorem T4_record_climber_82_457 :
    height (T4^[5943] (82 / 457)) = 5931884444394170888628060627757172 ∧
    T4^[12084] (82 / 457) = 1 := by
  have hp : 0 < 82 := by decide
  have hq : 0 < 457 := by decide
  have hc : Nat.Coprime 82 457 := by decide
  have s1 : stepPair4^[5943] (82, 457) =
      (5931884444394170888628060627757172, 3106995382333541245206563066583487) := by
    have h := checkHops4_sound climber82457Part1_all _ _ climber82457Part1_check
    rw [climber82457Part1_steps] at h
    exact h
  have s2 : stepPair4^[6141]
      (5931884444394170888628060627757172, 3106995382333541245206563066583487) = (1, 1) := by
    have h := checkHops4_sound climber82457Part2_all _ _ climber82457Part2_check
    rw [climber82457Part2_steps] at h
    exact h
  have s12 : stepPair4^[12084] (82, 457) = (1, 1) := by
    change stepPair4^[6141 + 5943] (82, 457) = (1, 1)
    rw [Function.iterate_add_apply, s1, s2]
  have hq0 : (82 : ℚ) / 457 = ((82 : ℕ) : ℚ) / ((457 : ℕ) : ℚ) := by norm_num
  constructor
  · rw [hq0, (T4_iterate_pair hp hq hc 5943).2.2.2.2, s1]
    decide
  · rw [hq0, (T4_iterate_pair hp hq hc 12084).2.2.2.1, s12]
    norm_num

/-! ### Negative-Mutation Control: `mut2` (`3x` / `1/(2x - 2)`), 26-Step Return after `25/41` -/

/-- Negative-mutation control: under `mut2`, `25/41` reaches `41/68` at step `2`, which returns after 26 steps,
hits minimum `28/327` at step `20`, and never reaches `1`. -/
theorem mut2_extra_26_cycle_25_41 :
    mut2^[2] (25 / 41) = 41 / 68 ∧
    mut2^[26] (41 / 68) = 41 / 68 ∧
    mut2^[18] (41 / 68) = 28 / 327 ∧
    (∀ t : ℕ, 28 / 327 ≤ mut2^[t] (41 / 68)) ∧
    (∀ t : ℕ, mut2^[t] (25 / 41) ≠ 1) := by
  have hp : 0 < 25 := by decide
  have hq : 0 < 41 := by decide
  have hc : Nat.Coprime 25 41 := by decide
  have hp2 : 0 < 41 := by decide
  have hq2 : 0 < 68 := by decide
  have hc2 : Nat.Coprime 41 68 := by decide
  have h2 : iterBin stepPairMut2 2 2 (25, 41) = (41, 68) := rfl
  have h26 : iterBin stepPairMut2 5 26 (41, 68) = (41, 68) := rfl
  have h18 : iterBin stepPairMut2 5 18 (41, 68) = (28, 327) := rfl
  have hcyc : stepPairMut2^[26] (41, 68) = (41, 68) :=
    (iterBin_eq stepPairMut2 5 26 (41, 68) (by decide)).symm.trans h26
  have havoid : (avoidsOneBin stepPairMut2 5 26 (41, 68)).2 = true := rfl
  have hmin : (allGeFracBin stepPairMut2 28 327 5 26 (41, 68)).2 = true := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := (mut2_iterate_pair hp hq hc 2).2.2.2
    rw [← iterBin_eq stepPairMut2 2 2 (25, 41) (by decide), h2] at h; simpa using h
  · have h := (mut2_iterate_pair hp2 hq2 hc2 26).2.2.2
    rw [hcyc] at h; simpa using h
  · have h := (mut2_iterate_pair hp2 hq2 hc2 18).2.2.2
    rw [← iterBin_eq stepPairMut2 5 18 (41, 68) (by decide), h18] at h; simpa using h
  · intro t
    have ht := mut2_iterate_pair hp2 hq2 hc2 t
    have hmod : stepPairMut2^[t] (41, 68) = stepPairMut2^[t % 26] (41, 68) :=
      iterate_mod_pair hcyc t
    have hle := (allGeFracBin_sound stepPairMut2 28 327 5 26 (41, 68) (by decide)).2 hmin
      (t % 26) (Nat.mod_lt t (by decide))
    rw [← hmod] at hle
    have hrat : mut2^[t] (41 / 68) =
        ((stepPairMut2^[t] (41, 68)).1 : ℚ) / ((stepPairMut2^[t] (41, 68)).2 : ℚ) := by
      have h1 := ht.2.2.2; norm_num at h1; exact h1
    have hq' : (0 : ℚ) < ((stepPairMut2^[t] (41, 68)).2 : ℚ) := by exact_mod_cast ht.2.1
    have hq0 : (0 : ℚ) < (327 : ℚ) := by norm_num
    rw [hrat, div_le_div_iff₀ hq0 hq']
    exact_mod_cast hle
  · intro t heq
    match t with
    | 0 => norm_num at heq
    | 1 =>
      have h1 : mut2 (25 / 41) = 75 / 41 := by norm_num [mut2]
      simp only [Function.iterate_one, h1] at heq
      norm_num at heq
    | k + 2 =>
      have hpre : mut2^[2] (25 / 41) = 41 / 68 := by
        have h := (mut2_iterate_pair hp hq hc 2).2.2.2
        rw [← iterBin_eq stepPairMut2 2 2 (25, 41) (by decide), h2] at h; simpa using h
      have hsplit : mut2^[k + 2] (25 / 41) = mut2^[k] (41 / 68) := by
        rw [Function.iterate_add_apply, hpre]
      rw [hsplit] at heq
      have ht := mut2_iterate_pair hp2 hq2 hc2 k
      have hmod : stepPairMut2^[k] (41, 68) = stepPairMut2^[k % 26] (41, 68) :=
        iterate_mod_pair hcyc k
      have hne := (avoidsOneBin_sound stepPairMut2 5 26 (41, 68) (by decide)).2 havoid
        (k % 26) (Nat.mod_lt k (by decide))
      rw [← hmod] at hne
      have hrat : ((stepPairMut2^[k] (41, 68)).1 : ℚ) / ((stepPairMut2^[k] (41, 68)).2 : ℚ) = 1 := by
        have h1 := ht.2.2.2; norm_num at h1; rw [heq] at h1; exact h1.symm
      have hnd := div_num_natAbs_den_of_coprime ht.2.1 ht.2.2.1
      rw [hrat] at hnd
      have ha : (stepPairMut2^[k] (41, 68)).1 = 1 := by simpa using hnd.1.symm
      have hb : (stepPairMut2^[k] (41, 68)).2 = 1 := by simpa using hnd.2.symm
      exact hne (Prod.ext ha hb)

end TripleOrFlip
