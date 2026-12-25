/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.Basic
public import TripleOrFlip.NoOneCircuit
public import TripleOrFlip.Conjecture
public import TripleOrFlip.CycleChecker
public import TripleOrFlip.CycleShard01
public import TripleOrFlip.CycleShard02
public import TripleOrFlip.CycleShard03
public import TripleOrFlip.CycleShard04
public import TripleOrFlip.CycleShard05
public import TripleOrFlip.CycleShard06

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proposition 5(2): Exact Pure-Kernel Cycle Exclusion for `T` through Length `L ≤ 20`

Proves in Lean 4's pure kernel (`0 sorry`, `0 native_decide`, `0 set_option`, standard 3
axioms only) that the 5-cycle `1 → 3 → 1/2 → 3/2 → 2 → 1` is the UNIQUE positive
rational cycle of `T` of length `1 ≤ L ≤ 20`:
  `∀ {x : ℚ}, 0 < x → ∀ {L : ℕ}, 1 ≤ L → L ≤ 20 → T^[L] x = x → x ∈ fiveCycleFinset`.
-/

@[expose] public section

namespace TripleOrFlip

/-! ### Shard aggregation (`4 ≤ L ≤ 20`) -/

/-- All six init-only certificate shards establish `checkML m0 L = true` for all valid `(m0, L)`
with `1 ≤ m0`, `m0 + 3 ≤ L ≤ 20`. -/
theorem all_cycle_shards_ok {m0 L : ℕ} (hm : 1 ≤ m0) (hlo : m0 + 3 ≤ L) (hhi : L ≤ 20) :
    checkML m0 L = true := by
  by_cases h16 : L ≤ 16
  · exact cycleShard01_ok m0 L hm hlo h16
  · have hcases : L = 17 ∨ L = 18 ∨ L = 19 ∨ L = 20 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact cycleShard02_ok m0 hm hlo
    · exact cycleShard03_ok m0 hm hlo
    · exact cycleShard04_ok m0 hm hlo
    · by_cases hm2 : m0 ≤ 2
      · exact cycleShard05_ok m0 hm hm2
      · exact cycleShard06_ok m0 (by omega) hlo

/-! ### 6-state interval invariant `InState` for orbits avoiding `1` -/

/-- Semantic interval invariant corresponding to DFA states `0..5`. -/
def InState (st : ℕ) (y : ℚ) : Prop :=
  match st with
  | 0 => 0 < y
  | 1 => 0 < y ∧ y ≤ 3
  | 2 => 1 / 2 ≤ y
  | 3 => 3 / 2 ≤ y ∧ y ≤ 3
  | 4 => 1 / 2 ≤ y ∧ y ≤ 2
  | 5 => 1 ≤ y
  | _ => False

theorem inState_step {st : ℕ} {y : ℚ} (h : InState st y) (hne1 : y ≠ 1) :
    dfaNext st (decide (y ≤ 1)) < 6 ∧ InState (dfaNext st (decide (y ≤ 1))) (T y) := by
  by_cases hle : y ≤ 1
  · have hd : decide (y ≤ 1) = true := decide_eq_true hle
    rw [hd, T_of_le_one hle, A]
    match st with
    | 0 => exact ⟨by decide, by simp only [InState, dfaNext] at h ⊢; constructor <;> linarith⟩
    | 1 => exact ⟨by decide, by simp only [InState, dfaNext] at h ⊢; constructor <;> linarith⟩
    | 2 => exact ⟨by decide, by simp only [InState, dfaNext] at h ⊢; constructor <;> linarith⟩
    | 3 => simp only [InState] at h; linarith
    | 4 => exact ⟨by decide, by simp only [InState, dfaNext] at h ⊢; constructor <;> linarith⟩
    | 5 => simp only [InState] at h; exfalso; exact hne1 (le_antisymm hle h)
    | _ + 6 => exact False.elim h
  · have hgt : 1 < y := lt_of_not_ge hle
    have hd : decide (y ≤ 1) = false := decide_eq_false hle
    have hsub_pos : 0 < y - 1 := sub_pos.mpr hgt
    rw [hd, T_of_gt_one hgt, B]
    match st with
    | 0 => exact ⟨by decide, one_div_pos.mpr hsub_pos⟩
    | 1 =>
      refine ⟨by decide, ?_⟩
      simp only [InState, dfaNext] at h ⊢
      rw [div_le_div_iff₀ (by norm_num) hsub_pos]
      linarith
    | 2 => exact ⟨by decide, one_div_pos.mpr hsub_pos⟩
    | 3 =>
      refine ⟨by decide, ?_⟩
      simp only [InState, dfaNext] at h ⊢
      constructor
      · rw [div_le_div_iff₀ (by norm_num) hsub_pos]; linarith
      · rw [div_le_iff₀ hsub_pos]; linarith
    | 4 =>
      refine ⟨by decide, ?_⟩
      simp only [InState, dfaNext] at h ⊢
      rw [le_div_iff₀ hsub_pos]; linarith
    | 5 => exact ⟨by decide, one_div_pos.mpr hsub_pos⟩
    | _ + 6 => exact False.elim h

/-- Branch itinerary of length `r` starting at `T^[k] y` (`true` = `A`, `false` = `B`). -/
def branchWord (y : ℚ) (k r : ℕ) : List Bool :=
  (List.range r).map (fun i => decide (T^[k + i] y ≤ 1))

theorem branchWord_length (y : ℚ) (k r : ℕ) : (branchWord y k r).length = r := by
  simp [branchWord]

theorem branchWord_succ (y : ℚ) (k r : ℕ) :
    branchWord y k (r + 1) = decide (T^[k] y ≤ 1) :: branchWord y (k + 1) r := by
  unfold branchWord
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  have hidx : k + (i + 1) = k + 1 + i := by omega
  rw [hidx]

theorem inState_foldDfa (y : ℚ) (hne1 : ∀ t, T^[t] y ≠ 1) :
    ∀ (r k st : ℕ), InState st (T^[k] y) →
      foldDfa st (branchWord y k r) < 6 ∧
      InState (foldDfa st (branchWord y k r)) (T^[k + r] y) := by
  intro r
  induction r with
  | zero =>
    intro k st hst
    have hlt6 : st < 6 := by
      match st with
      | 0 | 1 | 2 | 3 | 4 | 5 => omega
      | _ + 6 => exact False.elim hst
    simpa [branchWord, foldDfa] using ⟨hlt6, hst⟩
  | succ r ih =>
    intro k st hst
    rw [branchWord_succ, foldDfa]
    obtain ⟨_, hnext⟩ := inState_step hst (hne1 k)
    have hstep_eq : T (T^[k] y) = T^[k + 1] y := (Function.iterate_succ_apply' T k y).symm
    rw [hstep_eq] at hnext
    have hrec := ih (k + 1) (dfaNext st (decide (T^[k] y ≤ 1))) hnext
    have hadd : k + 1 + r = k + (r + 1) := by omega
    rw [hadd] at hrec
    exact hrec

/-! ### Correspondence between `foldMat`/`foldDet` and rational iterates of `T` -/

/-- Interpret a 4-tuple of integers as a `2 × 2` integer matrix. -/
def tupleMat (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]

private theorem tupleMat_det (a b c d : ℤ) :
    Matrix.det (tupleMat a b c d) = a * d - b * c := by
  simp [tupleMat, Matrix.det_fin_two]

private theorem foldMat_orbit (y : ℚ) :
    ∀ (r k : ℕ) (a b c d : ℤ) (detAbs : ℕ) (detPos : Bool),
      (c : ℚ) * y + (d : ℚ) ≠ 0 →
      T^[k] y = ((a : ℚ) * y + (b : ℚ)) / ((c : ℚ) * y + (d : ℚ)) →
      a * d - b * c = (if detPos then (detAbs : ℤ) else -(detAbs : ℤ)) →
      1 ≤ detAbs →
      let res := foldMat a b c d (branchWord y k r)
      let det := foldDet detAbs detPos (branchWord y k r)
      (res.2.2.1 : ℚ) * y + (res.2.2.2 : ℚ) ≠ 0 ∧
      T^[k + r] y = ((res.1 : ℚ) * y + (res.2.1 : ℚ)) / ((res.2.2.1 : ℚ) * y + (res.2.2.2 : ℚ)) ∧
      res.1 * res.2.2.2 - res.2.1 * res.2.2.1 = (if det.2 then (det.1 : ℤ) else -(det.1 : ℤ)) ∧
      1 ≤ det.1 := by
  intro r
  induction r with
  | zero =>
    intro k a b c d detAbs detPos hden hval hdet hpos
    simpa [branchWord, foldMat, foldDet] using ⟨hden, hval, hdet, hpos⟩
  | succ r ih =>
    intro k a b c d detAbs detPos hden hval hdet hpos
    rw [branchWord_succ, foldMat, foldDet]
    have hadd : k + 1 + r = k + (r + 1) := by omega
    by_cases hle : T^[k] y ≤ 1
    · have hd : decide (T^[k] y ≤ 1) = true := decide_eq_true hle
      simp only [hd, stepMat, ↓reduceIte]
      have hval' : T^[k + 1] y = (((3 * a : ℤ) : ℚ) * y + ((3 * b : ℤ) : ℚ)) / ((c : ℚ) * y + (d : ℚ)) := by
        rw [Function.iterate_succ_apply', T_of_le_one hle, A, hval]
        push_cast; ring
      have hdet' : (3 * a) * d - (3 * b) * c =
          (if detPos then ((3 * detAbs : ℕ) : ℤ) else -((3 * detAbs : ℕ) : ℤ)) := by
        cases detPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdet ⊢ <;> push_cast <;> linarith
      have hrec := ih (k + 1) (3 * a) (3 * b) c d (3 * detAbs) detPos hden hval' hdet' (by omega)
      rw [hadd] at hrec
      exact hrec
    · have hgt : 1 < T^[k] y := lt_of_not_ge hle
      have hd : decide (T^[k] y ≤ 1) = false := decide_eq_false hle
      simp only [hd, stepMat, Bool.false_eq_true, ↓reduceIte]
      have hsub_ne : (((a - c : ℤ) : ℚ) * y + ((b - d : ℤ) : ℚ)) ≠ 0 := by
        intro h0
        have heq : (a : ℚ) * y + (b : ℚ) = (c : ℚ) * y + (d : ℚ) := by
          push_cast at h0; linarith
        have h1 : T^[k] y = 1 := by rw [hval, heq, div_self hden]
        linarith
      have hval' : T^[k + 1] y = ((c : ℚ) * y + (d : ℚ)) /
          (((a - c : ℤ) : ℚ) * y + ((b - d : ℤ) : ℚ)) := by
        rw [Function.iterate_succ_apply', T_of_gt_one hgt, B, hval]
        push_cast at hsub_ne ⊢
        have hsub : ((a : ℚ) * y + (b : ℚ)) / ((c : ℚ) * y + (d : ℚ)) - 1 =
            (((a : ℚ) - (c : ℚ)) * y + ((b : ℚ) - (d : ℚ))) / ((c : ℚ) * y + (d : ℚ)) := by
          rw [div_sub_one hden]
          congr 1
          ring
        rw [hsub, one_div_div]
      have hdet' : c * (b - d) - d * (a - c) =
          (if !detPos then (detAbs : ℤ) else -(detAbs : ℤ)) := by
        cases detPos <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdet ⊢ <;> linarith
      have hrec := ih (k + 1) c d (a - c) (b - d) detAbs (!detPos) hsub_ne hval' hdet' hpos
      rw [hadd] at hrec
      exact hrec

/-! ### Contradiction from `leafExcluded = true` -/

theorem leafExcluded_contradiction {a b c d : ℤ} {detAbs : ℕ} {detPos : Bool} {y : ℚ}
    (hy_pos : 0 < y) (hy_not : y ∉ fiveCycleFinset)
    (hdet : a * d - b * c = if detPos then (detAbs : ℤ) else -(detAbs : ℤ))
    (hdet_pos : 1 ≤ detAbs)
    (hfix : (a : ℚ) * y + (b : ℚ) = y * ((c : ℚ) * y + (d : ℚ)))
    (hexcl : leafExcluded a b c d detAbs detPos = true) : False := by
  unfold leafExcluded at hexcl
  by_cases h5 : (a == -3 && b == 2 && c == 12 && d == -5) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at h5
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h5
    have hfac : (2 * y - 1) * (3 * y + 1) = 0 := by
      push_cast at hfix; linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hy_half : y = 1 / 2 := by linarith
      apply hy_not
      rw [hy_half]
      simp [fiveCycleFinset]
    · linarith
  · have h5f : (a == -3 && b == 2 && c == 12 && d == -5) = false := Bool.eq_false_iff.mpr h5
    simp only [h5f, Bool.false_eq_true, ↓reduceIte] at hexcl
    set M := tupleMat a b c d
    have hMtr : Matrix.trace M = a + d := by
      simp [M, tupleMat, Matrix.trace, Fin.sum_univ_two]
    have hMdet : Matrix.det M = if detPos then (detAbs : ℤ) else -(detAbs : ℤ) := by
      rw [tupleMat_det]; exact hdet
    have hMdet_ne : Matrix.det M ≠ 0 := by
      rw [hMdet]; cases detPos <;> simp <;> omega
    have hMfix : (M 0 0 : ℚ) * y + (M 0 1 : ℚ) = y * ((M 1 0 : ℚ) * y + (M 1 1 : ℚ)) := by
      simpa [M, tupleMat] using hfix
    obtain ⟨⟨s, hs⟩, _, htr_bd⟩ := int_eigenvalues_of_rat_fixed_point M y hMfix
    have htr_le := htr_bd hMdet_ne
    rw [hMtr, hMdet] at hs htr_le
    by_cases htr_gt : (a + d).natAbs > detAbs + 1
    · have habs_det : |(if detPos then (detAbs : ℤ) else -(detAbs : ℤ))| = (detAbs : ℤ) := by
        cases detPos <;> simp
      have habs_tr : |a + d| = ((a + d).natAbs : ℤ) := (Int.natCast_natAbs (a + d)).symm
      rw [habs_det, habs_tr] at htr_le
      omega
    · simp only [htr_gt, ↓reduceIte] at hexcl
      set det : ℤ := if detPos then (detAbs : ℤ) else -(detAbs : ℤ)
      set disc : ℤ := (a + d) * (a + d) - 4 * det
      have hs' : s ^ 2 = disc := by
        simp only [disc, det]; linarith
      by_cases hneg : disc < 0
      · have : 0 ≤ s ^ 2 := sq_nonneg s
        linarith
      · have hexcl' : (if disc < 0 then true else
            let n : ℕ := disc.natAbs
            let r : ℕ := isqrtBin n 31 0 (detAbs + 4)
            r * r < n && n < (r + 1) * (r + 1)) = true := hexcl
        simp only [hneg, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hexcl'
        obtain ⟨hlo, hhi⟩ := hexcl'
        have hsnat : s.natAbs * s.natAbs = disc.natAbs := by
          have h1 : ((s.natAbs * s.natAbs : ℕ) : ℤ) = (disc.natAbs : ℤ) := by
            have hdisc_nonneg : 0 ≤ disc := le_of_not_gt hneg
            rw [Int.natAbs_of_nonneg hdisc_nonneg, ← hs']
            push_cast
            rw [sq, abs_mul_abs_self]
          exact_mod_cast h1
        exact not_sq_of_between hlo hhi s.natAbs hsnat

/-! ### Rotation to a maximal `A`-run and final `L ≤ 20` uniqueness theorem -/

private theorem orbit_avoids_fiveCycle {x : ℚ} {L : ℕ} (hL : 1 ≤ L)
    (hcyc : T^[L] x = x) (hnot : x ∉ fiveCycleFinset) (t : ℕ) :
    T^[t] x ∉ fiveCycleFinset ∧ T^[t] x ≠ 1 := by
  have hnot_mem : T^[t] x ∉ fiveCycleFinset := by
    intro hmem
    obtain ⟨k, hk⟩ := fiveCycleFinset_reaches_one hmem
    have hmul : ∀ q : ℕ, T^[L * q] x = x := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
    have hge : k + t ≤ L * (k + t) := Nat.le_mul_of_pos_left (k + t) hL
    have hsplit : L * (k + t) = (L * (k + t) - (k + t)) + (k + t) := (Nat.sub_add_cancel hge).symm
    have hx_eq : x = T^[L * (k + t) - (k + t)] 1 := by
      calc x = T^[L * (k + t)] x := (hmul (k + t)).symm
        _ = T^[(L * (k + t) - (k + t)) + (k + t)] x := by rw [← hsplit]
        _ = T^[L * (k + t) - (k + t)] (T^[k + t] x) := Function.iterate_add_apply _ _ _ _
        _ = T^[L * (k + t) - (k + t)] (T^[k] (T^[t] x)) := by rw [Function.iterate_add_apply]
        _ = T^[L * (k + t) - (k + t)] 1 := by rw [hk]
    apply hnot
    rw [hx_eq]
    exact T_iterate_one_mem_fiveCycleFinset _
  refine ⟨hnot_mem, fun h1 => hnot_mem ?_⟩
  rw [h1]; simp [fiveCycleFinset]

private theorem iterate_mod_T {x : ℚ} {L : ℕ} (_hL : 0 < L) (hcyc : T^[L] x = x) (k : ℕ) :
    T^[k] x = T^[k % L] x := by
  have hdiv : k = k % L + L * (k / L) := by
    have := Nat.div_add_mod k L; omega
  conv_lhs => rw [hdiv, Function.iterate_add_apply]
  have hmul : ∀ q, T^[L * q] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
  rw [hmul]

/-- Length of the consecutive `A`-run starting at `(j + 1) % L` for a `B → A` transition `j`. -/
private noncomputable def aRunLen (x : ℚ) (L j : ℕ) : ℕ :=
  if h : ∃ m : ℕ, m < L ∧ branchOf (T^[(j + 1 + m) % L] x) = .B then
    Nat.find h
  else 0

private theorem validTail_of_no_long_run (y : ℚ) (m0 L : ℕ)
    (hLast : 1 < T^[L - 1] y)
    (hNoLong : ∀ a, a + m0 < L → ∃ j ≤ m0, 1 < T^[a + j] y) :
    ∀ (r k curA : ℕ) (seen2 : Bool),
      1 ≤ r →
      k + r = L →
      curA ≤ m0 →
      curA ≤ k →
      (∀ j < curA, T^[k - curA + j] y ≤ 1) →
      (seen2 = true ∨ ∃ t, k ≤ t ∧ t < L - 1 ∧ T^[t] y ≤ 1) →
      ValidTail m0 curA seen2 (branchWord y k r) := by
  intro r
  induction r with
  | zero => intro _ _ _ h; omega
  | succ r ih =>
    intro k curA seen2 _ hkr hcur_le hcur_k hprev hseen
    cases r with
    | zero =>
      -- r + 1 = 1 -> k = L - 1
      have hk_last : k = L - 1 := by omega
      have hgt : 1 < T^[k] y := hk_last ▸ hLast
      have hd : decide (T^[k] y ≤ 1) = false := decide_eq_false (not_le.mpr hgt)
      have hw : branchWord y k 1 = [false] := by
        rw [branchWord_succ, hd]; rfl
      rw [hw]
      change seen2 = true
      rcases hseen with h | ⟨t, ht1, ht2, _⟩
      · exact h
      · omega
    | succ r' =>
      rw [branchWord_succ]
      have hw_ne : branchWord y (k + 1) (r' + 1) =
          decide (T^[k + 1] y ≤ 1) :: branchWord y (k + 2) r' :=
        branchWord_succ y (k + 1) r'
      by_cases hle : T^[k] y ≤ 1
      · have hd : decide (T^[k] y ≤ 1) = true := decide_eq_true hle
        rw [hd, hw_ne]
        change curA < m0 ∧ ValidTail m0 (curA + 1) true (decide (T^[k + 1] y ≤ 1) :: branchWord y (k + 2) r')
        rw [← hw_ne]
        have hcur_lt : curA < m0 := by
          by_contra hge
          have heq : curA = m0 := by omega
          have hltL : (k - m0) + m0 < L := by omega
          obtain ⟨j, hjm, hjgt⟩ := hNoLong (k - m0) hltL
          by_cases hjm_lt : j < m0
          · have hle_j := hprev j (by omega)
            rw [heq] at hle_j
            linarith
          · have hjeq : j = m0 := by omega
            have hidx : k - m0 + j = k := by omega
            rw [hidx] at hjgt
            linarith
        refine ⟨hcur_lt, ih (k + 1) (curA + 1) true (by omega) (by omega) (by omega) (by omega) ?_ (Or.inl rfl)⟩
        intro j hj
        by_cases hj_last : j < curA
        · have hidx : k + 1 - (curA + 1) + j = k - curA + j := by omega
          rw [hidx]; exact hprev j hj_last
        · have hjeq : j = curA := by omega
          have hidx : k + 1 - (curA + 1) + j = k := by omega
          rw [hidx]; exact hle
      · have hgt : 1 < T^[k] y := lt_of_not_ge hle
        have hd : decide (T^[k] y ≤ 1) = false := decide_eq_false hle
        rw [hd, hw_ne]
        change ValidTail m0 0 seen2 (decide (T^[k + 1] y ≤ 1) :: branchWord y (k + 2) r')
        rw [← hw_ne]
        have hseen' : seen2 = true ∨ ∃ t, k + 1 ≤ t ∧ t < L - 1 ∧ T^[t] y ≤ 1 := by
          rcases hseen with h | ⟨t, ht1, ht2, htA⟩
          · exact Or.inl h
          · right
            have hne : t ≠ k := fun heq => by rw [heq] at htA; linarith
            exact ⟨t, by omega, ht2, htA⟩
        exact ih (k + 1) 0 seen2 (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _)
          (fun _ hj => by omega) hseen'

/-- Proposition 5(2), pure-kernel theorem: the 5-cycle `{1, 3, 1/2, 3/2, 2}` is the UNIQUE
positive rational cycle of `T` of length `1 ≤ L ≤ 20`. -/
theorem unique_cycle_len_le_20 {x : ℚ} (hx : 0 < x) {L : ℕ} (hL1 : 1 ≤ L) (hL20 : L ≤ 20)
    (hcyc : T^[L] x = x) : x ∈ fiveCycleFinset := by
  by_contra hnot
  have hLpos : 0 < L := hL1
  obtain ⟨_, hba2⟩ := cycle_has_two_circuits hx hL1 hcyc
  set S_BA : Finset ℕ := (Finset.range L).filter (fun i =>
    branchOf (T^[i] x) = .B ∧ branchOf (T^[(i + 1) % L] x) = .A)
  have hS_card : 2 ≤ S_BA.card := hba2
  have hS_ne : S_BA.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨jStar, hjStar_mem, hjStar_max⟩ := Finset.exists_max_image S_BA (aRunLen x L) hS_ne
  have hjStar_spec := Finset.mem_filter.mp hjStar_mem
  have hjStar_lt : jStar < L := Finset.mem_range.mp hjStar_spec.1
  have hjStar_B : branchOf (T^[jStar] x) = .B := hjStar_spec.2.1
  have hjStar_A : branchOf (T^[(jStar + 1) % L] x) = .A := hjStar_spec.2.2
  -- Rotate to y = T^[(jStar + 1) % L] x
  set s0 : ℕ := (jStar + 1) % L
  set y : ℚ := T^[s0] x
  have hy_pos : 0 < y := T_iterate_pos hx s0
  have hy_cyc : T^[L] y = y := by
    dsimp only [y]
    rw [← Function.iterate_add_apply, add_comm L, Function.iterate_add_apply, hcyc]
  have hy_not : y ∉ fiveCycleFinset := (orbit_avoids_fiveCycle hL1 hcyc hnot s0).1
  have hy_ne1 : ∀ t, T^[t] y ≠ 1 := fun t => (orbit_avoids_fiveCycle hL1 hy_cyc hy_not t).2
  have hy_shift : ∀ k, T^[k] y = T^[(jStar + 1 + k) % L] x := by
    intro k
    dsimp only [y]
    rw [← Function.iterate_add_apply, iterate_mod_T hLpos hcyc]
    congr 1
    simp only [s0]
    rw [Nat.add_mod_mod]
    congr 1; omega
  have hy0_A : branchOf (T^[0] y) = .A := by simpa [y] using hjStar_A
  have hyLast_B : branchOf (T^[L - 1] y) = .B := by
    rw [hy_shift (L - 1)]
    have hidx : (jStar + 1 + (L - 1)) % L = jStar := by
      have : jStar + 1 + (L - 1) = jStar + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjStar_lt]
    rw [hidx]; exact hjStar_B
  have hLge2 : 2 ≤ L := by
    by_contra h
    have hL1' : L = 1 := by omega
    subst hL1'
    simp only [Nat.sub_self] at hyLast_B
    rw [hy0_A] at hyLast_B
    exact Branch.noConfusion hyLast_B
  -- Establish m0 := aRunLen x L jStar properties
  have hexB_jStar : ∃ m : ℕ, m < L ∧ branchOf (T^[(jStar + 1 + m) % L] x) = .B := by
    refine ⟨L - 1, by omega, ?_⟩
    rw [← hy_shift (L - 1)]; exact hyLast_B
  set m0 : ℕ := aRunLen x L jStar
  have hm0_eq : m0 = Nat.find hexB_jStar := by simp [m0, aRunLen, hexB_jStar]
  have hm0_spec : m0 < L ∧ branchOf (T^[m0] y) = .B := by
    rw [hy_shift m0, hm0_eq]; exact Nat.find_spec hexB_jStar
  have hm0_pos : 1 ≤ m0 := by
    by_contra h0
    have hm00 : m0 = 0 := by omega
    have := hm0_spec.2
    rw [hm00, hy0_A] at this
    exact Branch.noConfusion this
  have hA_init : ∀ i < m0, T^[i] y ≤ 1 := by
    intro i hi
    have hneB : branchOf (T^[i] y) ≠ .B := by
      rw [hy_shift i]
      intro hB
      exact Nat.find_min hexB_jStar (hm0_eq ▸ hi) ⟨lt_trans hi hm0_spec.1, hB⟩
    cases hb : branchOf (T^[i] y) with
    | A => exact (branchOf_eq_A_iff _).mp hb
    | B => exact absurd hb hneB
  have hB_m0 : 1 < T^[m0] y := (branchOf_eq_B_iff _).mp hm0_spec.2
  have hB_last : 1 < T^[L - 1] y := (branchOf_eq_B_iff _).mp hyLast_B
  -- No A-run of length m0 + 1 anywhere in 0..L-1
  have hNoLong : ∀ a, a + m0 < L → ∃ j ≤ m0, 1 < T^[a + j] y := by
    intro a haL
    by_contra hall
    push Not at hall
    -- Find the start of the A-run containing a: the largest B-index before a (wrapping around)
    -- Specifically, since T^[L - 1] y > 1, we know a > 0 or if a = 0 then L - 1 is B!
    -- Even cleaner: find the largest t ≤ a with t = 0 ∨ 1 < T^[t - 1] y (actually find least d ≥ 1 with 1 < T^[(a + L - d) % L] y)!
    have hexPrevB : ∃ d : ℕ, 1 ≤ d ∧ d ≤ L ∧ branchOf (T^[(a + L - d) % L] y) = .B := by
      refine ⟨a + 1, by omega, by omega, ?_⟩
      have hsub : (a + L - (a + 1)) % L = L - 1 := by
        have : a + L - (a + 1) = L - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]; exact hyLast_B
    -- Find least d ≥ 1 with branch B at (a + L - d) % L
    have hexD : ∃ d' : ℕ, branchOf (T^[(a + L - (d' + 1)) % L] y) = .B :=
      ⟨a, by
        have : a + L - (a + 1) = L - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]; exact hyLast_B⟩
    set d' := Nat.find hexD
    have hd'_B : branchOf (T^[(a + L - (d' + 1)) % L] y) = .B := Nat.find_spec hexD
    have hd'_le : d' ≤ a := Nat.find_min' hexD (by
      have : a + L - (a + 1) = L - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]; exact hyLast_B)
    -- Let j1 in S_BA correspond to (a + L - (d' + 1)) % L in y-coordinates!
    set j1 : ℕ := (jStar + 1 + (a + L - (d' + 1))) % L
    have hj1_lt : j1 < L := Nat.mod_lt _ hLpos
    have hj1_B : branchOf (T^[j1] x) = .B := by
      have h1 : T^[j1] x = T^[(a + L - (d' + 1)) % L] y := by
        rw [hy_shift]
        congr 1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]; exact hd'_B
    have hj1_next_eq : ∀ u : ℕ, T^[(j1 + 1 + u) % L] x = T^[(a - d' + u) % L] y := by
      intro u
      rw [hy_shift]
      congr 1
      have h1 : (j1 + 1 + u) % L = (jStar + 1 + (a + L - (d' + 1)) + 1 + u) % L := by
        simp only [j1, Nat.add_assoc, Nat.mod_add_mod]
      have h2 : jStar + 1 + (a + L - (d' + 1)) + 1 + u = jStar + 1 + (a - d' + u) + L := by omega
      rw [h1, h2, Nat.add_mod_right, ← Nat.add_mod_mod]
    have hrun_A : ∀ u ≤ d' + m0, branchOf (T^[(j1 + 1 + u) % L] x) = .A := by
      intro u hu
      rw [hj1_next_eq u]
      by_cases hud : u < d'
      · have hmod : (a - d' + u) % L = (a + L - (d' - u)) % L := by
          have h1 : a - d' + u < L := by omega
          have h2 : a + L - (d' - u) = (a - d' + u) + L := by omega
          rw [h2, Nat.add_mod_right]
        have hlt_d : d' - u - 1 < d' := by omega
        have hneB : branchOf (T^[(a + L - ((d' - u - 1) + 1)) % L] y) ≠ .B :=
          Nat.find_min hexD hlt_d
        have hsub : d' - u - 1 + 1 = d' - u := by omega
        rw [hsub] at hneB
        rw [hmod]
        cases hb : branchOf (T^[(a + L - (d' - u)) % L] y) with
        | A => rfl
        | B => exact absurd hb hneB
      · have hidx_lt : a - d' + u < L := by omega
        rw [Nat.mod_eq_of_lt hidx_lt]
        have heq : a - d' + u = a + (u - d') := by omega
        rw [heq]
        exact (branchOf_eq_A_iff _).mpr (hall (u - d') (by omega))
    have hj1_mem : j1 ∈ S_BA := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1_lt, hj1_B, ?_⟩
      simpa using hrun_A 0 (Nat.zero_le _)
    have hexB_j1 : ∃ m : ℕ, m < L ∧ branchOf (T^[(j1 + 1 + m) % L] x) = .B := by
      refine ⟨L - 1, by omega, ?_⟩
      have hidx : (j1 + 1 + (L - 1)) % L = j1 := by
        have : j1 + 1 + (L - 1) = j1 + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj1_lt]
      rw [hidx]; exact hj1_B
    have hlen_le : aRunLen x L j1 ≤ m0 := hjStar_max j1 hj1_mem
    have hlen_eq : aRunLen x L j1 = Nat.find hexB_j1 := by simp [aRunLen, hexB_j1]
    have hspec := Nat.find_spec hexB_j1
    rw [← hlen_eq] at hspec
    have hA_at := hrun_A (aRunLen x L j1) (by omega)
    rw [hspec.2] at hA_at
    exact Branch.noConfusion hA_at
  -- Show there exists at least one A in [m0 + 1, L - 1) (otherwise 1-circuit!)
  have hex_second_A : ∃ t, m0 + 1 ≤ t ∧ t < L - 1 ∧ T^[t] y ≤ 1 := by
    by_contra hnone
    push Not at hnone
    have hB_tail : ∀ j < L - m0, 1 < T^[m0 + j] y := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simpa using hB_m0
      · by_cases hjlast : m0 + j = L - 1
        · rw [hjlast]; exact hB_last
        · exact hnone (m0 + j) (by omega) (by omega)
    have hmn : m0 + (L - m0) = L := Nat.add_sub_of_le (le_of_lt hm0_spec.1)
    exact no_one_circuit_cycle hm0_pos (by omega : 1 ≤ L - m0) (hmn.symm ▸ hy_cyc) hA_init hB_tail
  obtain ⟨t2, ht2_lo, ht2_hi, ht2_A⟩ := hex_second_A
  have hm0_add3 : m0 + 3 ≤ L := by omega
  -- Check ValidTail on suffix w := branchWord y (m0 + 1) (L - (m0 + 1))
  set rem : ℕ := L - (m0 + 1)
  set w : List Bool := branchWord y (m0 + 1) rem
  have hw_len : w.length = rem := branchWord_length y (m0 + 1) rem
  have hw_valid : ValidTail m0 0 false w :=
    validTail_of_no_long_run y m0 L hB_last hNoLong rem (m0 + 1) 0 false
      (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _) (fun _ hj => by omega)
      (Or.inr ⟨t2, ht2_lo, ht2_hi, ht2_A⟩)
  -- Initial DFA state at T^[m0 + 1] y is state 2 (1/2 ≤ T^[m0 + 1] y)
  have hy_m0_le3 : T^[m0] y ≤ 3 := by
    have hprev : T^[m0 - 1] y ≤ 1 := hA_init (m0 - 1) (by omega)
    have hstep : T^[m0] y = T (T^[m0 - 1] y) := by
      have : m0 = (m0 - 1) + 1 := by omega
      conv_lhs => rw [this, Function.iterate_succ_apply']
    rw [hstep, T_of_le_one hprev, A]
    linarith
  have hst2 : InState 2 (T^[m0 + 1] y) := by
    have hstep : T^[m0 + 1] y = B (T^[m0] y) := by
      rw [Function.iterate_succ_apply', T_of_gt_one hB_m0]
    rw [hstep, B]
    simp only [InState]
    have hsub_pos : 0 < T^[m0] y - 1 := sub_pos.mpr hB_m0
    rw [div_le_div_iff₀ (by norm_num) hsub_pos]
    linarith
  obtain ⟨hdfa_lt6, hdfa_end⟩ := inState_foldDfa y hy_ne1 rem (m0 + 1) 2 hst2
  have haddL : m0 + 1 + rem = L := by omega
  rw [haddL, hy_cyc] at hdfa_end
  -- Wraparound state constraints on y = T^[L] y
  have hy_lt1 : y < 1 := lt_of_le_of_ne (hA_init 0 (by omega)) (hy_ne1 0)
  have hm1_ne5 : m0 = 1 → foldDfa 2 w ≠ 5 := by
    intro _ h5
    change InState (foldDfa 2 w) y at hdfa_end
    rw [h5] at hdfa_end
    simp only [InState] at hdfa_end
    linarith
  have hm2_eq0 : m0 ≥ 2 → foldDfa 2 w = 0 := by
    intro hm2
    have hy_le_third : y ≤ 1 / 3 := by
      have h1 : T^[1] y ≤ 1 := hA_init 1 (by omega)
      rw [Function.iterate_one, T_of_le_one (le_of_lt hy_lt1), A] at h1
      linarith
    have hnot1 : foldDfa 2 w ≠ 1 := by
      have hlast_eq : w = branchWord y (m0 + 1) (rem - 1) ++ [false] := by
        have hrem1 : rem = (rem - 1) + 1 := by omega
        have hhd : decide (T^[m0 + 1 + (rem - 1)] y ≤ 1) = false := by
          have hidx : m0 + 1 + (rem - 1) = L - 1 := by omega
          rw [hidx]; exact decide_eq_false (not_le.mpr hB_last)
        unfold w branchWord
        conv_lhs => rw [hrem1, List.range_succ, List.map_append]
        simp [hhd]
      have hfold_append : ∀ (st : ℕ) (u v : List Bool), foldDfa st (u ++ v) = foldDfa (foldDfa st u) v := by
        intro st u v
        induction u generalizing st with
        | nil => rfl
        | cons b rest ih => simp [foldDfa, ih]
      rw [hlast_eq, hfold_append, foldDfa]
      set stPrev := foldDfa 2 (branchWord y (m0 + 1) (rem - 1))
      match stPrev with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | 4 => decide
      | 5 => decide
      | _ + 6 => simp [dfaNext, foldDfa]
    change InState (foldDfa 2 w) y at hdfa_end
    change foldDfa 2 w < 6 at hdfa_lt6
    match hst_eq : foldDfa 2 w with
    | 0 => rfl
    | 1 => exact absurd hst_eq hnot1
    | 2 => rw [hst_eq] at hdfa_end; simp only [InState] at hdfa_end; linarith
    | 3 => rw [hst_eq] at hdfa_end; simp only [InState] at hdfa_end; linarith
    | 4 => rw [hst_eq] at hdfa_end; simp only [InState] at hdfa_end; linarith
    | 5 => rw [hst_eq] at hdfa_end; simp only [InState] at hdfa_end; linarith
    | n + 6 => rw [hst_eq] at hdfa_lt6; omega
  -- Apply shard certificate checkML m0 L = true
  have hcert : checkML m0 L = true := all_cycle_shards_ok hm0_pos hm0_add3 hL20
  have hchk : checkCycles m0 w.length 2 0 false 0 1 ((3 ^ m0 : ℕ) : ℤ) (-1) (3 ^ m0) false = true := by
    rw [hw_len]
    unfold checkML at hcert
    have hnotlt : ¬ L < m0 + 3 := by omega
    simpa [hnotlt, rem] using hcert
  have hleaf := checkCycles_sound m0 w 2 0 false 0 1 ((3 ^ m0 : ℕ) : ℤ) (-1) (3 ^ m0) false
    hchk hw_valid hdfa_lt6 hm2_eq0 hm1_ne5
  -- Connect initial matrix (0, 1, 3^m0, -1) to T^[m0 + 1] y and fold through w to T^[L] y = y
  have hTm0 : T^[m0] y = (3 : ℚ) ^ m0 * y := by
    rw [T_iterate_eq_A_iterate hA_init, A_iterate]
  have hden0 : (((3 ^ m0 : ℕ) : ℤ) : ℚ) * y + ((-1 : ℤ) : ℚ) ≠ 0 := by
    push_cast
    linarith [hTm0, hB_m0]
  have hval0 : T^[m0 + 1] y = (((0 : ℤ) : ℚ) * y + ((1 : ℤ) : ℚ)) /
      ((((3 ^ m0 : ℕ) : ℤ) : ℚ) * y + ((-1 : ℤ) : ℚ)) := by
    rw [Function.iterate_succ_apply', T_of_gt_one hB_m0, B, hTm0]
    push_cast; ring
  have h3pos : 1 ≤ 3 ^ m0 := Nat.one_le_pow m0 3 (by decide)
  obtain ⟨hdenF, hvalF, hdetF, hposF⟩ :=
    foldMat_orbit y rem (m0 + 1) 0 1 ((3 ^ m0 : ℕ) : ℤ) (-1) (3 ^ m0) false
      hden0 hval0 (by simp) h3pos
  rw [haddL, hy_cyc] at hvalF
  set res := foldMat 0 1 ((3 ^ m0 : ℕ) : ℤ) (-1) w
  set det := foldDet (3 ^ m0) false w
  have hfix : (res.1 : ℚ) * y + (res.2.1 : ℚ) = y * ((res.2.2.1 : ℚ) * y + (res.2.2.2 : ℚ)) := by
    have hmul := (eq_div_iff hdenF).mp hvalF
    linarith
  exact leafExcluded_contradiction hy_pos hy_not hdetF hposF hfix hleaf

end TripleOrFlip
