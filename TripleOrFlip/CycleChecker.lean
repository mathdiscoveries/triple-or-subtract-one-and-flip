/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Pure-Kernel Cycle-Equation Checker for `T` (`CycleChecker`)

Init-only module (zero Mathlib overhead) implementing:
- The 6-state interval DFA `dfaNext` for orbits of `T` avoiding `1`:
  - `0`: `(0, ∞)`
  - `1`: `(0, 3]`
  - `2`: `[1/2, ∞)`
  - `3`: `[3/2, 3]` (`A` forbidden)
  - `4`: `[1/2, 2]`
  - `5`: `[1, ∞)` (`A` forces `x = 1`, forbidden on cycles avoiding `1`)
  - `6`: dead/forbidden state.
- Structural binary-search integer square root `isqrtBin` and exact leaf exclusion test
  `leafExcluded` checking `|tr| > |det| + 1`, `disc < 0`, `r^2 < disc < (r + 1)^2`, or the
  sole 5-cycle matrix `ABBAB = [[-3, 2], [12, -5]]`.
- Pure structural DFS `checkCycles` and its soundness theorem `checkCycles_sound` (for suffixes
  whose final DFA state meets the closing conditions), plus tree-splitting lemma
  `checkCycles_branch` for heartbeat-clean init-only shards.
-/

@[expose] public section

namespace TripleOrFlip

/-- 6-state interval DFA transition (`true` = branch `A`, `false` = branch `B`; `6` = forbidden). -/
def dfaNext (st : Nat) (isA : Bool) : Nat :=
  match st, isA with
  | 0, true  => 1
  | 0, false => 0
  | 1, true  => 1
  | 1, false => 2
  | 2, true  => 3
  | 2, false => 0
  | 3, true  => 6
  | 3, false => 4
  | 4, true  => 3
  | 4, false => 5
  | 5, true  => 6
  | 5, false => 0
  | _, _     => 6

/-- Pure structural binary-search helper for `⌊√n⌋` (no `WellFounded.fix`). -/
def isqrtBin (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 >= hi then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid <= n then isqrtBin n fuel mid hi
      else isqrtBin n fuel lo mid

/-- Exact leaf exclusion check for an integer matrix `[[a, b], [c, d]]` with determinant
`±detAbs`. Returns `true` only when either:
- `(a, b, c, d) = (-3, 2, 12, -5)` (the unique 5-cycle rotation `ABBAB`, whose sole positive
  fixed point is `1/2 ∈ fiveCycle`), or
- `|a + d| > detAbs + 1`, or
- `disc = (a + d)^2 - 4 * det < 0`, or
- `r^2 < disc < (r + 1)^2` for `r = isqrtBin disc.natAbs 31 0 (detAbs + 4)`. -/
def leafExcluded (a b c d : Int) (detAbs : Nat) (detPos : Bool) : Bool :=
  if a == -3 && b == 2 && c == 12 && d == -5 then true
  else
    let tr : Int := a + d
    if tr.natAbs > detAbs + 1 then true
    else
      let det : Int := if detPos then (detAbs : Int) else -(detAbs : Int)
      let disc : Int := tr * tr - 4 * det
      if disc < 0 then true
      else
        let n : Nat := disc.natAbs
        let r : Nat := isqrtBin n 31 0 (detAbs + 4)
        r * r < n && n < (r + 1) * (r + 1)

/-- DFS over length-`rem` suffixes ending in `B`, with `A`-runs of length at most `m0` and
at least one `A` if `seen2 = false`. The leaf test requires a live final state, equal to `0`
for `m0 ≥ 2` and different from `5` for `m0 = 1`. -/
def checkCycles (m0 : Nat) :
    Nat → Nat → Nat → Bool → Int → Int → Int → Int → Nat → Bool → Bool
  | 0, _, _, _, _, _, _, _, _, _ => true
  | 1, st, _, seen2, a, b, c, d, detAbs, detPos =>
    if !seen2 then true
    else
      let nst := dfaNext st false
      if nst >= 6 then true
      else if m0 >= 2 && nst != 0 then true
      else if m0 == 1 && nst == 5 then true
      else leafExcluded c d (a - c) (b - d) detAbs (!detPos)
  | rem + 2, st, curA, seen2, a, b, c, d, detAbs, detPos =>
    let okA :=
      if curA < m0 then
        let nstA := dfaNext st true
        if nstA >= 6 then true
        else checkCycles m0 (rem + 1) nstA (curA + 1) true (3 * a) (3 * b) c d (3 * detAbs) detPos
      else true
    if !okA then false
    else
      let nstB := dfaNext st false
      if nstB >= 6 then true
      else checkCycles m0 (rem + 1) nstB 0 seen2 c d (a - c) (b - d) detAbs (!detPos)

/-- Top-level checker for cycle length `L` with maximal `A`-run length `m0` (`1 ≤ m0`, `m0 + 3 ≤ L`). -/
def checkML (m0 L : Nat) : Bool :=
  if L < m0 + 3 then true
  else
    let p3 : Nat := 3 ^ m0
    checkCycles m0 (L - (m0 + 1)) 2 0 false 0 1 (p3 : Int) (-1) p3 false

/-- Non-unfolding bridge from a split `checkCycles` proof to `checkML m0 L = true`. -/
theorem checkML_of_checkCycles {m0 L rem p3 : Nat} (hlo : m0 + 3 ≤ L)
    (hrem : L - (m0 + 1) = rem) (hp3 : 3 ^ m0 = p3)
    (h : checkCycles m0 rem 2 0 false 0 1 (p3 : Int) (-1) p3 false = true) :
    checkML m0 L = true := by
  unfold checkML
  have hnot : ¬ L < m0 + 3 := by omega
  simp only [hnot, ↓reduceIte, hrem, hp3]
  exact h

/-! ### Folding specifications and soundness of `checkCycles` -/

/-- One-step left matrix multiplication by `matA` (`true`) or `matB` (`false`). -/
def stepMat (a b c d : Int) (isA : Bool) : Int × Int × Int × Int :=
  if isA then (3 * a, 3 * b, c, d) else (c, d, a - c, b - d)

/-- Fold left matrix multiplications along a branch word `w`. -/
def foldMat (a b c d : Int) : List Bool → Int × Int × Int × Int
  | [] => (a, b, c, d)
  | isA :: rest =>
    let (a', b', c', d') := stepMat a b c d isA
    foldMat a' b' c' d' rest

/-- Fold determinant magnitude and sign along a branch word `w`. -/
def foldDet (detAbs : Nat) (detPos : Bool) : List Bool → Nat × Bool
  | [] => (detAbs, detPos)
  | isA :: rest =>
    if isA then foldDet (3 * detAbs) detPos rest
    else foldDet detAbs (!detPos) rest

/-- Fold DFA state transitions along a branch word `w`. -/
def foldDfa (st : Nat) : List Bool → Nat
  | [] => st
  | isA :: rest => foldDfa (dfaNext st isA) rest

/-- Structural validity predicate for a suffix word `w` ending in `B`, with no `A`-run
longer than `m0` (continuing a current run of length `curA`), and containing at least one `A`
when `seen2 = false`. -/
def ValidTail (m0 : Nat) : Nat → Bool → List Bool → Prop
  | _, _, [] => False
  | _, _, [true] => False
  | _, seen2, [false] => seen2 = true
  | curA, _, true :: b :: rest => curA < m0 ∧ ValidTail m0 (curA + 1) true (b :: rest)
  | _, seen2, false :: b :: rest => ValidTail m0 0 seen2 (b :: rest)

theorem foldDfa_ge_six (st : Nat) (hst : st >= 6) (w : List Bool) :
    foldDfa st w >= 6 := by
  induction w generalizing st with
  | nil => exact hst
  | cons isA rest ih =>
    apply ih
    match st, isA with
    | 0, _ => omega
    | 1, _ => omega
    | 2, _ => omega
    | 3, _ => omega
    | 4, _ => omega
    | 5, _ => omega
    | _ + 6, true => exact Nat.le_refl 6
    | _ + 6, false => exact Nat.le_refl 6

theorem not_sq_of_between {r n : Nat} (h1 : r * r < n) (h2 : n < (r + 1) * (r + 1)) :
    ∀ s : Nat, s * s ≠ n := by
  intro s hs
  by_cases hle : s ≤ r
  · have : s * s ≤ r * r := Nat.mul_le_mul hle hle
    omega
  · have hge : r + 1 ≤ s := by omega
    have : (r + 1) * (r + 1) ≤ s * s := Nat.mul_le_mul hge hge
    omega

/-- Branch-splitting lemma so init-only shards can verify large `checkCycles` calls in small
heartbeat-safe chunks without `set_option`. -/
theorem checkCycles_branch (m0 rem st curA : Nat) (seen2 : Bool)
    (a b c d : Int) (detAbs : Nat) (detPos : Bool)
    (hA : curA < m0 → dfaNext st true < 6 →
      checkCycles m0 (rem + 1) (dfaNext st true) (curA + 1) true (3 * a) (3 * b) c d (3 * detAbs) detPos = true)
    (hB : dfaNext st false < 6 →
      checkCycles m0 (rem + 1) (dfaNext st false) 0 seen2 c d (a - c) (b - d) detAbs (!detPos) = true) :
    checkCycles m0 (rem + 2) st curA seen2 a b c d detAbs detPos = true := by
  simp only [checkCycles]
  have hokA :
      (if curA < m0 then
        let nstA := dfaNext st true
        if nstA >= 6 then true
        else checkCycles m0 (rem + 1) nstA (curA + 1) true (3 * a) (3 * b) c d (3 * detAbs) detPos
      else true) = true := by
    split
    · rename_i hlt
      dsimp only
      split
      · rfl
      · rename_i hge
        exact hA hlt (by omega)
    · rfl
  rw [hokA]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rename_i hge
    exact hB (by omega)

/-- If `checkCycles` returns `true`, each `ValidTail` with a live final DFA state satisfying
the two closing conditions ends in a matrix satisfying `leafExcluded = true`. -/
theorem checkCycles_sound (m0 : Nat) :
    ∀ (w : List Bool) (st curA : Nat) (seen2 : Bool)
      (a b c d : Int) (detAbs : Nat) (detPos : Bool),
      checkCycles m0 w.length st curA seen2 a b c d detAbs detPos = true →
      ValidTail m0 curA seen2 w →
      foldDfa st w < 6 →
      (m0 ≥ 2 → foldDfa st w = 0) →
      (m0 = 1 → foldDfa st w ≠ 5) →
      let res := foldMat a b c d w
      let det := foldDet detAbs detPos w
      leafExcluded res.1 res.2.1 res.2.2.1 res.2.2.2 det.1 det.2 = true := by
  intro w
  match w with
  | [] =>
    intro _ _ _ _ _ _ _ _ _ _ hval
    exact False.elim hval
  | [true] =>
    intro _ _ _ _ _ _ _ _ _ _ hval
    exact False.elim hval
  | [false] =>
    intro st curA seen2 a b c d detAbs detPos hchk hval hlt6 hm2 hm1
    have hseen : seen2 = true := hval
    subst hseen
    simp only [List.length_singleton, checkCycles, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    simp only [foldDfa] at hlt6 hm2 hm1
    have hnotge : ¬ (dfaNext st false ≥ 6) := by omega
    simp only [hnotge, ↓reduceIte] at hchk
    have hnotm2 : ¬ (m0 ≥ 2 ∧ dfaNext st false ≠ 0) := by
      intro ⟨h1, h2⟩; exact h2 (hm2 h1)
    have hnotm1 : ¬ (m0 = 1 ∧ dfaNext st false = 5) := by
      intro ⟨h1, h2⟩; exact hm1 h1 h2
    have hcond1 : (decide (m0 ≥ 2) && (dfaNext st false != 0)) = false := by
      cases h1 : decide (m0 ≥ 2)
      · rfl
      · cases h2 : (dfaNext st false != 0)
        · rfl
        · exfalso
          exact hnotm2 ⟨of_decide_eq_true h1, by
            intro heq; simp [heq] at h2⟩
    have hcond2 : ((m0 == 1) && (dfaNext st false == 5)) = false := by
      cases h1 : (m0 == 1)
      · rfl
      · cases h2 : (dfaNext st false == 5)
        · rfl
        · exfalso
          exact hnotm1 ⟨by simpa using h1, by simpa using h2⟩
    simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte] at hchk
    simpa [foldMat, stepMat, foldDet] using hchk
  | true :: b :: rest =>
    intro st curA seen2 a b' c d detAbs detPos hchk hval hlt6 hm2 hm1
    have hlen : (true :: b :: rest).length = rest.length + 2 := rfl
    rw [hlen] at hchk
    simp only [checkCycles] at hchk
    obtain ⟨hcur, hval'⟩ := hval
    have hnst_lt : dfaNext st true < 6 := by
      cases Nat.lt_or_ge (dfaNext st true) 6 with
      | inl h => exact h
      | inr hge =>
        have hbad := foldDfa_ge_six (dfaNext st true) hge (b :: rest)
        change foldDfa (dfaNext st true) (b :: rest) < 6 at hlt6
        omega
    have hokA_true :
        (if curA < m0 then
          let nstA := dfaNext st true
          if nstA >= 6 then true
          else checkCycles m0 (rest.length + 1) nstA (curA + 1) true (3 * a) (3 * b') c d (3 * detAbs) detPos
        else true) = true := by
      cases h : (if curA < m0 then
          let nstA := dfaNext st true
          if nstA >= 6 then true
          else checkCycles m0 (rest.length + 1) nstA (curA + 1) true (3 * a) (3 * b') c d (3 * detAbs) detPos
        else true)
      · rw [h] at hchk
        simp at hchk
      · rfl
    have hrec : checkCycles m0 (b :: rest).length (dfaNext st true) (curA + 1) true
        (3 * a) (3 * b') c d (3 * detAbs) detPos = true := by
      have hnotge : ¬ (dfaNext st true ≥ 6) := by omega
      simp only [hcur, ↓reduceIte, hnotge] at hokA_true
      exact hokA_true
    simpa [foldMat, stepMat, foldDet] using
      checkCycles_sound m0 (b :: rest) (dfaNext st true) (curA + 1) true
        (3 * a) (3 * b') c d (3 * detAbs) detPos hrec hval' hlt6 hm2 hm1
  | false :: b :: rest =>
    intro st curA seen2 a b' c d detAbs detPos hchk hval hlt6 hm2 hm1
    have hlen : (false :: b :: rest).length = rest.length + 2 := rfl
    rw [hlen] at hchk
    simp only [checkCycles] at hchk
    have hnst_lt : dfaNext st false < 6 := by
      cases Nat.lt_or_ge (dfaNext st false) 6 with
      | inl h => exact h
      | inr hge =>
        have hbad := foldDfa_ge_six (dfaNext st false) hge (b :: rest)
        change foldDfa (dfaNext st false) (b :: rest) < 6 at hlt6
        omega
    have hokB_true :
        (let nstB := dfaNext st false
         if nstB >= 6 then true
         else checkCycles m0 (rest.length + 1) nstB 0 seen2 c d (a - c) (b' - d) detAbs (!detPos)) = true := by
      cases hokA : (if curA < m0 then
          let nstA := dfaNext st true
          if nstA >= 6 then true
          else checkCycles m0 (rest.length + 1) nstA (curA + 1) true (3 * a) (3 * b') c d (3 * detAbs) detPos
        else true)
      · rw [hokA] at hchk; simp at hchk
      · rw [hokA] at hchk; simpa using hchk
    have hnotge : ¬ (dfaNext st false ≥ 6) := by omega
    simp only [hnotge, ↓reduceIte] at hokB_true
    simpa [foldMat, stepMat, foldDet] using
      checkCycles_sound m0 (b :: rest) (dfaNext st false) 0 seen2
        c d (a - c) (b' - d) detAbs (!detPos) hokB_true hval hlt6 hm2 hm1

end TripleOrFlip
