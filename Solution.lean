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
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.SetTheory.Cardinal.Finite
public import TripleOrFlip.PaperDraft3

import Mathlib.Tactic

/-!
# Palomar Solution: Triple-or-Subtract-One-and-Flip (152 Compared Theorems)

Self-contained Lean 4.35 + Mathlib solution proving all 152 theorems of `Challenge.lean`
directly from the pure-kernel `TripleOrFlip` library (`0 sorry`, `0 native_decide`,
standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).
-/

@[expose] public section

namespace TripleOrFlipChallenge

open scoped BigOperators

/-! ### Core definitions (identical to `Challenge.lean`) -/

def A (x : ℚ) : ℚ := 3 * x

def B (x : ℚ) : ℚ := 1 / (x - 1)

def Tk (k : ℕ) (x : ℚ) : ℚ :=
  if x ≤ 1 then (k : ℚ) * x else 1 / (x - 1)

def T (x : ℚ) : ℚ := Tk 3 x

abbrev T2 (x : ℚ) : ℚ := Tk 2 x

abbrev T4 (x : ℚ) : ℚ := Tk 4 x

def mut2 (x : ℚ) : ℚ :=
  if x ≤ 1 then 3 * x else 1 / (2 * x - 2)

abbrev PosRat : Type := {x : ℚ // 0 < x}

abbrev NonnegRat : Type := {x : ℚ // 0 ≤ x}

def TkPos (k : ℕ) (hk : 1 ≤ k) (x : PosRat) : PosRat :=
  if h : x.val ≤ 1 then
    ⟨(k : ℚ) * x.val, mul_pos (Nat.cast_pos.mpr hk) x.property⟩
  else
    ⟨1 / (x.val - 1), one_div_pos.mpr (sub_pos.mpr (lt_of_not_ge h))⟩

def TPos (x : PosRat) : PosRat :=
  TkPos 3 (Nat.succ_le_succ (Nat.zero_le 2)) x

def stepPair (k p q : ℕ) : ℕ × ℕ :=
  if p ≤ q then
    let g := Nat.gcd k q
    ((k / g) * p, q / g)
  else
    (q, p - q)

def height (x : ℚ) : ℕ := max x.num.natAbs x.den

def heightPair (p q : ℕ) : ℕ := max p q

def posRatsLeHeight (H : ℕ) : Finset ℚ :=
  (((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun pq => Nat.Coprime pq.1 pq.2)).image
    (fun pq => (pq.1 : ℚ) / (pq.2 : ℚ))

def fiveCycle : List ℚ := [1, 3, 1 / 2, 3 / 2, 2]

def fiveCycleFinset : Finset ℚ := {1, 3, 1 / 2, 3 / 2, 2}

def A_real (x : ℝ) : ℝ := 3 * x

noncomputable def B_real (x : ℝ) : ℝ := 1 / (x - 1)

noncomputable def T_real (x : ℝ) : ℝ :=
  if x ≤ 1 then 3 * x else 1 / (x - 1)

noncomputable def xStar : ℝ := (1 + Real.sqrt 13) / 6

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

def siblingT (x : ℚ) : ℚ :=
  if x ≤ 1 then 2 * x else 1 / (3 * x - 3)

def siblingFiveCycle : List ℚ := [1, 2, 1 / 3, 2 / 3, 4 / 3]

def evalCF : List ℕ → ℚ
  | [] => 0
  | [a] => (a : ℚ)
  | a :: b :: rest => (a : ℚ) + 1 / evalCF (b :: rest)

def IsCanonicalTail : List ℕ → Prop
  | [] => True
  | [a] => 2 ≤ a
  | a :: b :: rest => 1 ≤ a ∧ IsCanonicalTail (b :: rest)

def IsCanonicalCF : List ℕ → Prop
  | [] => False
  | [_] => True
  | _ :: b :: rest => IsCanonicalTail (b :: rest)

def contFracAuxFuel : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, p, q =>
    if q = 0 then []
    else (p / q) :: contFracAuxFuel fuel q (p % q)

def contFrac (x : ℚ) : List ℕ :=
  contFracAuxFuel (x.den + 1) x.num.natAbs x.den

def matA : Matrix (Fin 2) (Fin 2) ℤ := !![3, 0; 0, 1]

def matB : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -1]

def mobius (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℚ) : ℚ :=
  ((M 0 0 : ℚ) * x + (M 0 1 : ℚ)) / ((M 1 0 : ℚ) * x + (M 1 1 : ℚ))

abbrev Branch : Type := Bool

abbrev Branch.A : Branch := true

abbrev Branch.B : Branch := false

def branchOf (x : ℚ) : Branch :=
  if x ≤ 1 then Branch.A else Branch.B

def abTransitions (x : ℚ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun i =>
    branchOf (T^[i] x) = Branch.A ∧ branchOf (T^[(i + 1) % L] x) = Branch.B)).card

def baTransitions (x : ℚ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun i =>
    branchOf (T^[i] x) = Branch.B ∧ branchOf (T^[(i + 1) % L] x) = Branch.A)).card

def javaheriPhi (a b x : ℚ) : ℚ :=
  if 1 ≤ x then (x - 1) / a else (b * x) / (1 - x)

def javaheriTheta (x : ℚ) : ℚ :=
  javaheriPhi 3 2 x

def javaheriPhiNonneg (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (x : NonnegRat) : NonnegRat :=
  if h : 1 ≤ x.val then
    ⟨(x.val - 1) / a, div_nonneg (sub_nonneg.mpr h) (le_of_lt ha)⟩
  else
    ⟨(b * x.val) / (1 - x.val),
      div_nonneg (mul_nonneg (le_of_lt hb) x.property)
        (le_of_lt (sub_pos.mpr (lt_of_not_ge h)))⟩

abbrev javaheriThetaNonneg : NonnegRat → NonnegRat :=
  javaheriPhiNonneg 3 2 (Nat.cast_pos.mpr (Nat.succ_pos 2)) (Nat.cast_pos.mpr (Nat.succ_pos 1))

def Conjecture6 : Prop :=
  ∀ x : PosRat, ∃ t : ℕ, T^[t] x.val = 1

/-! ### Private specification bridges to `TripleOrFlip` -/

private theorem evalCF_eq : ∀ l : List ℕ, evalCF l = TripleOrFlip.evalCF l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [evalCF, TripleOrFlip.evalCF, evalCF_eq (b :: rest)]

private theorem isCanonicalTail_iff :
    ∀ l : List ℕ, IsCanonicalTail l ↔ TripleOrFlip.IsCanonicalTail l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: b :: rest => by
    simp only [IsCanonicalTail, TripleOrFlip.IsCanonicalTail, isCanonicalTail_iff (b :: rest)]

private theorem isCanonicalCF_iff :
    ∀ l : List ℕ, IsCanonicalCF l ↔ TripleOrFlip.IsCanonicalCF l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: b :: rest => isCanonicalTail_iff (b :: rest)

private theorem contFracAuxFuel_eq :
    ∀ (fuel p q : ℕ), q < fuel → contFracAuxFuel fuel p q = TripleOrFlip.contFracAux p q
  | 0, _, _, h => by omega
  | fuel + 1, p, q, h => by
    unfold contFracAuxFuel
    rw [TripleOrFlip.contFracAux]
    by_cases hq : q = 0
    · simp [hq]
    · simp only [hq, ↓reduceIte, ↓reduceDIte, List.cons.injEq, true_and]
      have hmod : p % q < q := Nat.mod_lt p (Nat.pos_of_ne_zero hq)
      exact contFracAuxFuel_eq fuel q (p % q) (by omega)

private theorem contFrac_eq (x : ℚ) : contFrac x = TripleOrFlip.contFrac x :=
  contFracAuxFuel_eq (x.den + 1) x.num.natAbs x.den (Nat.lt_succ_self x.den)

private theorem branchOf_A_bridge (x : ℚ) :
    branchOf x = Branch.A ↔ TripleOrFlip.branchOf x = .A := by
  unfold branchOf TripleOrFlip.branchOf
  by_cases h : x ≤ 1 <;> simp [h, Branch.A, Branch.B]

private theorem branchOf_B_bridge (x : ℚ) :
    branchOf x = Branch.B ↔ TripleOrFlip.branchOf x = .B := by
  unfold branchOf TripleOrFlip.branchOf
  by_cases h : x ≤ 1 <;> simp [h, Branch.A, Branch.B]

private theorem abTransitions_eq (x : ℚ) (L : ℕ) :
    abTransitions x L = TripleOrFlip.abTransitions x L := by
  unfold abTransitions TripleOrFlip.abTransitions
  congr 1
  ext i
  simp only [Finset.mem_filter, branchOf_A_bridge, branchOf_B_bridge]
  rfl

private theorem baTransitions_eq (x : ℚ) (L : ℕ) :
    baTransitions x L = TripleOrFlip.baTransitions x L := by
  unfold baTransitions TripleOrFlip.baTransitions
  congr 1
  ext i
  simp only [Finset.mem_filter, branchOf_A_bridge, branchOf_B_bridge]
  rfl

private theorem TkPos_eq (k : ℕ) (hk : 1 ≤ k) : TkPos k hk = TripleOrFlip.TkPos k hk := by
  funext x
  apply Subtype.ext
  unfold TkPos TripleOrFlip.TkPos TripleOrFlip.Tk
  split_ifs <;> rfl

private theorem TPos_eq : TPos = TripleOrFlip.TPos := by
  funext x
  apply Subtype.ext
  unfold TPos TkPos TripleOrFlip.TPos TripleOrFlip.TkPos TripleOrFlip.Tk
  split_ifs <;> rfl

private theorem javaheriPhiNonneg_eq (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    javaheriPhiNonneg a b ha hb = TripleOrFlip.javaheriPhiNonneg a b ha hb := by
  funext x
  apply Subtype.ext
  unfold javaheriPhiNonneg TripleOrFlip.javaheriPhiNonneg TripleOrFlip.javaheriPhi
  split_ifs <;> rfl

private theorem javaheriThetaNonneg_eq :
    javaheriThetaNonneg = TripleOrFlip.javaheriThetaNonneg := by
  funext x
  apply Subtype.ext
  unfold javaheriThetaNonneg javaheriPhiNonneg TripleOrFlip.javaheriThetaNonneg
    TripleOrFlip.javaheriPhiNonneg TripleOrFlip.javaheriPhi
  split_ifs <;> rfl

/-! ### Part 1: Basic dynamics, pair representation, height, 5-cycle, real 2-cycle, sibling map -/

theorem Tk_of_le_one (k : ℕ) {x : ℚ} (hx : x ≤ 1) : Tk k x = (k : ℚ) * x :=
  TripleOrFlip.Tk_of_le_one k hx

theorem Tk_of_gt_one (k : ℕ) {x : ℚ} (hx : 1 < x) : Tk k x = 1 / (x - 1) :=
  TripleOrFlip.Tk_of_gt_one k hx

theorem T_of_le_one {x : ℚ} (hx : x ≤ 1) : T x = A x :=
  TripleOrFlip.T_of_le_one hx

theorem T_of_gt_one {x : ℚ} (hx : 1 < x) : T x = B x :=
  TripleOrFlip.T_of_gt_one hx

theorem Tk_pos {k : ℕ} (hk : 1 ≤ k) {x : ℚ} (hx : 0 < x) : 0 < Tk k x :=
  TripleOrFlip.Tk_pos hk hx

theorem T_pos {x : ℚ} (hx : 0 < x) : 0 < T x :=
  TripleOrFlip.T_pos hx

theorem Tk_iterate_pos {k : ℕ} (hk : 1 ≤ k) {x : ℚ} (hx : 0 < x) (n : ℕ) :
    0 < (Tk k)^[n] x :=
  TripleOrFlip.Tk_iterate_pos hk hx n

theorem T_iterate_pos {x : ℚ} (hx : 0 < x) (n : ℕ) : 0 < T^[n] x :=
  TripleOrFlip.T_iterate_pos hx n

theorem TkPos_val (k : ℕ) (hk : 1 ≤ k) (x : PosRat) :
    (TkPos k hk x).val = Tk k x.val := by
  rw [TkPos_eq]; rfl

theorem TPos_val (x : PosRat) : (TPos x).val = T x.val := by
  rw [TPos_eq]; rfl

theorem TkPos_iterate_val (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (x : PosRat) :
    ((TkPos k hk)^[n] x).val = (Tk k)^[n] x.val := by
  rw [TkPos_eq]
  exact TripleOrFlip.TkPos_iterate_val k hk n x

theorem TPos_iterate_val (n : ℕ) (x : PosRat) :
    (TPos^[n] x).val = T^[n] x.val := by
  rw [TPos_eq]
  exact TripleOrFlip.TPos_iterate_val n x

theorem rat_num_pos_of_pos {x : ℚ} (hx : 0 < x) : 0 < x.num :=
  TripleOrFlip.rat_num_pos_of_pos hx

theorem rat_num_natAbs_pos {x : ℚ} (hx : 0 < x) : 0 < x.num.natAbs :=
  TripleOrFlip.rat_num_natAbs_pos hx

theorem rat_num_natAbs_eq {x : ℚ} (hx : 0 < x) : (x.num.natAbs : ℤ) = x.num :=
  TripleOrFlip.rat_num_natAbs_eq hx

theorem rat_eq_div_natAbs {x : ℚ} (hx : 0 < x) :
    ((x.num.natAbs : ℚ) / (x.den : ℚ)) = x :=
  TripleOrFlip.rat_eq_div_natAbs hx

theorem rat_le_one_iff_num_le_den {x : ℚ} (hx : 0 < x) :
    x ≤ 1 ↔ x.num.natAbs ≤ x.den :=
  TripleOrFlip.rat_le_one_iff_num_le_den hx

theorem rat_gt_one_iff_den_lt_num {x : ℚ} (hx : 0 < x) :
    1 < x ↔ x.den < x.num.natAbs :=
  TripleOrFlip.rat_gt_one_iff_den_lt_num hx

theorem div_num_natAbs_den_of_coprime {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    (((p : ℚ) / (q : ℚ)).num.natAbs = p) ∧ (((p : ℚ) / (q : ℚ)).den = q) :=
  TripleOrFlip.div_num_natAbs_den_of_coprime hq hcop

theorem div_num_den_of_coprime {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    (((p : ℚ) / (q : ℚ)).num = (p : ℤ)) ∧ (((p : ℚ) / (q : ℚ)).den = q) :=
  TripleOrFlip.div_num_den_of_coprime hq hcop

theorem stepPair_pos_coprime {k p q : ℕ} (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) :
    0 < (stepPair k p q).1 ∧ 0 < (stepPair k p q).2 ∧
      Nat.Coprime (stepPair k p q).1 (stepPair k p q).2 :=
  TripleOrFlip.stepPair_pos_coprime hk hp hq hcop

theorem toRat_stepPair {k p q : ℕ} (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q) :
    ((stepPair k p q).1 : ℚ) / ((stepPair k p q).2 : ℚ) = Tk k ((p : ℚ) / (q : ℚ)) :=
  TripleOrFlip.toRat_stepPair hk hp hq

theorem Tk_num_den_eq_stepPair {k : ℕ} (hk : 1 ≤ k) {x : ℚ} (hx : 0 < x) :
    (Tk k x).num.natAbs = (stepPair k x.num.natAbs x.den).1 ∧
    (Tk k x).den = (stepPair k x.num.natAbs x.den).2 :=
  TripleOrFlip.Tk_num_den_eq_stepPair hk hx

theorem height_pos {x : ℚ} (hx : 0 < x) : 1 ≤ height x :=
  TripleOrFlip.height_pos hx

theorem height_div_of_coprime {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    height ((p : ℚ) / (q : ℚ)) = max p q :=
  TripleOrFlip.height_div_of_coprime hq hcop

theorem height_eq_one_iff {x : ℚ} (hx : 0 < x) : height x = 1 ↔ x = 1 :=
  TripleOrFlip.height_eq_one_iff hx

theorem height_Tk_eq_stepPair {k : ℕ} (hk : 1 ≤ k) {x : ℚ} (hx : 0 < x) :
    height (Tk k x) =
      heightPair (stepPair k x.num.natAbs x.den).1 (stepPair k x.num.natAbs x.den).2 :=
  TripleOrFlip.height_Tk_eq_stepPair hk hx

theorem mem_posRatsLeHeight {H : ℕ} {x : ℚ} :
    x ∈ posRatsLeHeight H ↔ 0 < x ∧ height x ≤ H :=
  TripleOrFlip.mem_posRatsLeHeight

theorem card_posRatsLeHeight {H : ℕ} (hH : 1 ≤ H) :
    (posRatsLeHeight H).card = 2 * (∑ h ∈ Finset.Icc 1 H, Nat.totient h) - 1 :=
  TripleOrFlip.card_posRatsLeHeight hH

theorem T_one : T 1 = 3 := TripleOrFlip.T_one

theorem T_three : T 3 = 1 / 2 := TripleOrFlip.T_three

theorem T_half : T (1 / 2) = 3 / 2 := TripleOrFlip.T_half

theorem T_three_halves : T (3 / 2) = 2 := TripleOrFlip.T_three_halves

theorem T_two : T 2 = 1 := TripleOrFlip.T_two

theorem T_fiveCycle_closes : T^[5] 1 = 1 := TripleOrFlip.T_fiveCycle_closes

theorem fiveCycle_nodup : fiveCycle.Nodup := TripleOrFlip.fiveCycle_nodup

theorem fiveCycle_step_mem {x : ℚ} (hx : x ∈ fiveCycle) : T x ∈ fiveCycle :=
  TripleOrFlip.fiveCycle_step_mem hx

theorem sqrt13_gt_three : (3 : ℝ) < Real.sqrt 13 := TripleOrFlip.sqrt13_gt_three

theorem sqrt13_lt_four : Real.sqrt 13 < 4 := TripleOrFlip.sqrt13_lt_four

theorem xStar_pos : 0 < xStar := TripleOrFlip.xStar_pos

theorem xStar_lt_one : xStar < 1 := TripleOrFlip.xStar_lt_one

theorem three_mul_xStar_gt_one : 1 < 3 * xStar := TripleOrFlip.three_mul_xStar_gt_one

theorem xStar_quadratic : 3 * xStar ^ 2 - xStar - 1 = 0 := TripleOrFlip.xStar_quadratic

theorem B_real_A_real_xStar : B_real (A_real xStar) = xStar := TripleOrFlip.B_real_A_real_xStar

theorem T_real_xStar : T_real xStar = 3 * xStar := TripleOrFlip.T_real_xStar

theorem T_real_three_xStar : T_real (3 * xStar) = xStar := TripleOrFlip.T_real_three_xStar

theorem T_real_two_cycle_xStar : T_real^[2] xStar = xStar := TripleOrFlip.T_real_two_cycle_xStar

theorem xStar_multiplier_eq :
    -(3 : ℝ) * xStar ^ 2 = -(7 + Real.sqrt 13) / 6 :=
  TripleOrFlip.xStar_multiplier_eq

theorem xStar_multiplier_lt_neg_one : -(7 + Real.sqrt 13) / 6 < -1 :=
  TripleOrFlip.xStar_multiplier_lt_neg_one

theorem hasDerivAt_BA_xStar :
    HasDerivAt (fun x : ℝ => B_real (A_real x)) (-(7 + Real.sqrt 13) / 6) xStar :=
  TripleOrFlip.hasDerivAt_BA_xStar

theorem inv_xStar_eq : 1 / xStar = (Real.sqrt 13 - 1) / 2 :=
  TripleOrFlip.inv_xStar_eq

theorem matBA_eigenvector_xStar :
    Matrix.mulVec !![(0 : ℝ), 1; 3, -1] ![xStar, 1] = (1 / xStar) • ![xStar, 1] :=
  TripleOrFlip.matBA_eigenvector_xStar

theorem siblingT_fiveCycle :
    siblingT 1 = 2 ∧
    siblingT 2 = 1 / 3 ∧
    siblingT (1 / 3) = 2 / 3 ∧
    siblingT (2 / 3) = 4 / 3 ∧
    siblingT (4 / 3) = 1 :=
  TripleOrFlip.siblingT_fiveCycle

theorem siblingT_fiveCycle_closes : siblingT^[5] 1 = 1 :=
  TripleOrFlip.siblingT_fiveCycle_closes

theorem siblingFiveCycle_nodup : siblingFiveCycle.Nodup :=
  TripleOrFlip.siblingFiveCycle_nodup

/-! ### Part 2: Theorem 1 — Flip Height Descent, Golden Ratio, and Continued Fractions -/

theorem B_num_den {x : ℚ} (hx : 1 < x) :
    (B x).num.natAbs = x.den ∧ (B x).den = x.num.natAbs - x.den :=
  TripleOrFlip.B_num_den hx

theorem B_eq_div {x : ℚ} (hx : 1 < x) :
    B x = (x.den : ℚ) / ((x.num.natAbs - x.den : ℕ) : ℚ) :=
  TripleOrFlip.B_eq_div hx

theorem B_coprime {x : ℚ} (hx : 1 < x) :
    Nat.Coprime x.den (x.num.natAbs - x.den) :=
  TripleOrFlip.B_coprime hx

theorem height_of_gt_one {x : ℚ} (hx : 1 < x) :
    height x = x.num.natAbs :=
  TripleOrFlip.height_of_gt_one hx

theorem height_ge_two_of_gt_one {x : ℚ} (hx : 1 < x) :
    2 ≤ height x :=
  TripleOrFlip.height_ge_two_of_gt_one hx

theorem flip_height_descent {x : ℚ} (hx : 1 < x) :
    height (B x) = max x.den (x.num.natAbs - x.den) ∧
    height (B x) ≤ height x - 1 ∧
    height (B x) < height x :=
  TripleOrFlip.flip_height_descent hx

theorem flip_finite_return {x : ℚ} (hx : 1 < x) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ height x - 1 ∧
      0 < B^[k] x ∧ B^[k] x ≤ 1 ∧
      (∀ j < k, 1 < B^[j] x) ∧
      (∀ j ≤ k, T^[j] x = B^[j] x) :=
  TripleOrFlip.flip_finite_return hx

theorem no_rational_infinite_flip_orbit {x : ℚ} (hx : 1 < x) :
    ¬ (∀ n : ℕ, 1 < B^[n] x) :=
  TripleOrFlip.no_rational_infinite_flip_orbit hx

theorem sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := TripleOrFlip.sqrt5_gt_two

theorem sqrt5_lt_three : Real.sqrt 5 < 3 := TripleOrFlip.sqrt5_lt_three

theorem phi_gt_one : 1 < phi := TripleOrFlip.phi_gt_one

theorem phi_lt_two : phi < 2 := TripleOrFlip.phi_lt_two

theorem phi_sq : phi ^ 2 = phi + 1 := TripleOrFlip.phi_sq

theorem B_real_phi : B_real phi = phi := TripleOrFlip.B_real_phi

theorem B_real_iterate_phi (n : ℕ) : B_real^[n] phi = phi :=
  TripleOrFlip.B_real_iterate_phi n

theorem irrational_phi : Irrational phi := TripleOrFlip.irrational_phi

theorem real_infinite_flip_orbit_iff_phi {x : ℝ} (hx : 1 < x) :
    (∀ n : ℕ, 1 < B_real^[n] x) ↔ x = phi :=
  TripleOrFlip.real_infinite_flip_orbit_iff_phi hx

theorem isCanonicalCF_of_tail {l : List ℕ} (hne : l ≠ []) (ht : IsCanonicalTail l) :
    IsCanonicalCF l :=
  (isCanonicalCF_iff l).mpr (TripleOrFlip.isCanonicalCF_of_tail hne ((isCanonicalTail_iff l).mp ht))

theorem evalCF_tail_gt_one {l : List ℕ} (hne : l ≠ []) (ht : IsCanonicalTail l) :
    1 < evalCF l := by
  rw [evalCF_eq]
  exact TripleOrFlip.evalCF_tail_gt_one hne ((isCanonicalTail_iff l).mp ht)

theorem evalCF_cons_bounds {a b : ℕ} {rest : List ℕ} (ht : IsCanonicalTail (b :: rest)) :
    (a : ℚ) < evalCF (a :: b :: rest) ∧ evalCF (a :: b :: rest) < (a : ℚ) + 1 := by
  rw [evalCF_eq]
  exact TripleOrFlip.evalCF_cons_bounds ((isCanonicalTail_iff (b :: rest)).mp ht)

theorem evalCF_injective_of_canonical {l₁ l₂ : List ℕ}
    (h1 : IsCanonicalCF l₁) (h2 : IsCanonicalCF l₂) (heq : evalCF l₁ = evalCF l₂) :
    l₁ = l₂ := by
  rw [evalCF_eq, evalCF_eq] at heq
  exact TripleOrFlip.evalCF_injective_of_canonical
    ((isCanonicalCF_iff l₁).mp h1) ((isCanonicalCF_iff l₂).mp h2) heq

theorem isCanonicalCF_contFrac (x : ℚ) : IsCanonicalCF (contFrac x) := by
  rw [contFrac_eq, isCanonicalCF_iff]
  exact TripleOrFlip.isCanonicalCF_contFrac x

theorem evalCF_contFrac {x : ℚ} (hx : 0 < x) : evalCF (contFrac x) = x := by
  rw [contFrac_eq, evalCF_eq]
  exact TripleOrFlip.evalCF_contFrac hx

theorem contFrac_eq_of_canonical {x : ℚ} (hx : 0 < x) {l : List ℕ}
    (hcan : IsCanonicalCF l) (heval : evalCF l = x) : contFrac x = l := by
  rw [contFrac_eq]
  rw [evalCF_eq] at heval
  exact TripleOrFlip.contFrac_eq_of_canonical hx ((isCanonicalCF_iff l).mp hcan) heval

theorem flip_cf_head_one {a₀ : ℕ} {tail : List ℕ}
    (hcan : IsCanonicalCF (a₀ :: tail)) (hgt : 1 < evalCF (a₀ :: tail)) (ha0 : a₀ = 1) :
    tail ≠ [] ∧ IsCanonicalCF tail ∧
      B (evalCF (a₀ :: tail)) = evalCF tail ∧
      contFrac (B (evalCF (a₀ :: tail))) = tail := by
  rw [isCanonicalCF_iff] at hcan ⊢
  simp only [evalCF_eq, contFrac_eq] at hgt ⊢
  exact TripleOrFlip.flip_cf_head_one hcan hgt ha0

theorem flip_cf_two :
    evalCF [2] = 2 ∧ B (evalCF [2]) = evalCF [1] ∧
      IsCanonicalCF [1] ∧ contFrac (B 2) = [1] := by
  simp only [evalCF_eq, isCanonicalCF_iff, contFrac_eq]
  exact TripleOrFlip.flip_cf_two

theorem flip_cf_head_ge_two {a₀ : ℕ} {tail : List ℕ}
    (hcan : IsCanonicalCF (a₀ :: tail)) (ha0 : 2 ≤ a₀) (hne2 : evalCF (a₀ :: tail) ≠ 2) :
    IsCanonicalCF (0 :: (a₀ - 1) :: tail) ∧
      B (evalCF (a₀ :: tail)) = evalCF (0 :: (a₀ - 1) :: tail) ∧
      0 < B (evalCF (a₀ :: tail)) ∧ B (evalCF (a₀ :: tail)) < 1 ∧
      contFrac (B (evalCF (a₀ :: tail))) = 0 :: (a₀ - 1) :: tail := by
  rw [isCanonicalCF_iff] at hcan ⊢
  simp only [evalCF_eq, contFrac_eq] at hne2 ⊢
  exact TripleOrFlip.flip_cf_head_ge_two hcan ha0 hne2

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
  simp only [isCanonicalCF_iff, evalCF_eq, contFrac_eq] at hcan hgt ⊢
  exact TripleOrFlip.flip_cf_shift hcan hgt

/-! ### Part 3: Theorem 2 — Non-Existence of Rational One-Circuit Cycles -/

theorem det_matA : Matrix.det matA = 3 := TripleOrFlip.det_matA

theorem det_matB : Matrix.det matB = -1 := TripleOrFlip.det_matB

theorem matA_pow (m : ℕ) : matA ^ m = !![(3 : ℤ) ^ m, 0; 0, 1] :=
  TripleOrFlip.matA_pow m

theorem matB_pow {n : ℕ} (hn : 1 ≤ n) :
    matB ^ n = (-1 : ℤ) ^ n •
      !![(Nat.fib (n - 1) : ℤ), -(Nat.fib n : ℤ);
         -(Nat.fib n : ℤ), (Nat.fib (n + 1) : ℤ)] :=
  TripleOrFlip.matB_pow hn

theorem matB_pow_mul_matA_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    matB ^ n * matA ^ m = (-1 : ℤ) ^ n •
      !![(3 : ℤ) ^ m * (Nat.fib (n - 1) : ℤ), -(Nat.fib n : ℤ);
         -(3 : ℤ) ^ m * (Nat.fib n : ℤ), (Nat.fib (n + 1) : ℤ)] :=
  TripleOrFlip.matB_pow_mul_matA_pow m hn

theorem trace_matB_pow_mul_matA_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Matrix.trace (matB ^ n * matA ^ m) =
      (-1 : ℤ) ^ n * ((3 : ℤ) ^ m * (Nat.fib (n - 1) : ℤ) + (Nat.fib (n + 1) : ℤ)) :=
  TripleOrFlip.trace_matB_pow_mul_matA_pow m hn

theorem det_matB_pow_mul_matA_pow (m n : ℕ) :
    Matrix.det (matB ^ n * matA ^ m) = (-1 : ℤ) ^ n * (3 : ℤ) ^ m :=
  TripleOrFlip.det_matB_pow_mul_matA_pow m n

theorem int_eigenvalues_of_rat_fixed_point (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℚ)
    (hfix : (M 0 0 : ℚ) * x + (M 0 1 : ℚ) = x * ((M 1 0 : ℚ) * x + (M 1 1 : ℚ))) :
    (∃ r : ℤ, r ^ 2 = (Matrix.trace M) ^ 2 - 4 * Matrix.det M) ∧
    (∃ lam1 lam2 : ℤ, lam1 + lam2 = Matrix.trace M ∧ lam1 * lam2 = Matrix.det M) ∧
    (Matrix.det M ≠ 0 → |Matrix.trace M| ≤ |Matrix.det M| + 1) :=
  TripleOrFlip.int_eigenvalues_of_rat_fixed_point M x hfix

theorem mat_no_rat_fixed_point_Bn_Am {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x : ℚ) :
    let M := matB ^ n * matA ^ m
    (M 0 0 : ℚ) * x + (M 0 1 : ℚ) ≠ x * ((M 1 0 : ℚ) * x + (M 1 1 : ℚ)) :=
  TripleOrFlip.mat_no_rat_fixed_point_Bn_Am hm hn x

theorem A_iterate (m : ℕ) (x : ℚ) : A^[m] x = (3 : ℚ) ^ m * x :=
  TripleOrFlip.A_iterate m x

theorem B_iterate_eq_mobius (n : ℕ) (y : ℚ) (hnp : ∀ j < n, B^[j] y ≠ 1) :
    ((matB ^ n) 1 0 : ℚ) * y + ((matB ^ n) 1 1 : ℚ) ≠ 0 ∧
    B^[n] y = mobius (matB ^ n) y :=
  TripleOrFlip.B_iterate_eq_mobius n y hnp

theorem no_rat_fixed_point_Bn_Am {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x : ℚ) :
    B^[n] (A^[m] x) ≠ x :=
  TripleOrFlip.no_rat_fixed_point_Bn_Am hm hn x

theorem branchOf_eq_A_iff (x : ℚ) : branchOf x = Branch.A ↔ x ≤ 1 := by
  rw [branchOf_A_bridge]
  exact TripleOrFlip.branchOf_eq_A_iff x

theorem branchOf_eq_B_iff (x : ℚ) : branchOf x = Branch.B ↔ 1 < x := by
  rw [branchOf_B_bridge]
  exact TripleOrFlip.branchOf_eq_B_iff x

theorem T_iterate_eq_A_iterate {x : ℚ} {m : ℕ} (hA : ∀ i < m, T^[i] x ≤ 1) :
    T^[m] x = A^[m] x :=
  TripleOrFlip.T_iterate_eq_A_iterate hA

theorem T_iterate_eq_B_iterate {x : ℚ} {n : ℕ} (hB : ∀ j < n, 1 < T^[j] x) :
    T^[n] x = B^[n] x :=
  TripleOrFlip.T_iterate_eq_B_iterate hB

theorem no_pure_A_cycle {x : ℚ} (hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hcyc : T^[L] x = x) :
    ∃ i < L, branchOf (T^[i] x) = Branch.B := by
  obtain ⟨i, hi, hB⟩ := TripleOrFlip.no_pure_A_cycle hx hL hcyc
  exact ⟨i, hi, (branchOf_B_bridge _).mpr hB⟩

theorem no_pure_B_cycle {x : ℚ} (hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hcyc : T^[L] x = x) :
    ∃ i < L, branchOf (T^[i] x) = Branch.A := by
  obtain ⟨i, hi, hA⟩ := TripleOrFlip.no_pure_B_cycle hx hL hcyc
  exact ⟨i, hi, (branchOf_A_bridge _).mpr hA⟩

theorem no_one_circuit_cycle {x : ℚ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcyc : T^[m + n] x = x)
    (hA : ∀ i < m, T^[i] x ≤ 1)
    (hB : ∀ j < n, 1 < T^[m + j] x) : False :=
  TripleOrFlip.no_one_circuit_cycle hm hn hcyc hA hB

theorem cycle_has_two_circuits {x : ℚ} (hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hcyc : T^[L] x = x) :
    2 ≤ abTransitions x L ∧ 2 ≤ baTransitions x L := by
  rw [abTransitions_eq, baTransitions_eq]
  exact TripleOrFlip.cycle_has_two_circuits hx hL hcyc

theorem fiveCycle_is_two_circuit : abTransitions 1 5 = 2 ∧ baTransitions 1 5 = 2 := by
  rw [abTransitions_eq, baTransitions_eq]
  exact TripleOrFlip.fiveCycle_is_two_circuit

/-! ### Part 4: Theorem 3 — Complete Global Convergence and Height Bound for `T_2` -/

theorem T2_of_le_one {x : ℚ} (hx : x ≤ 1) : T2 x = 2 * x :=
  TripleOrFlip.T2_of_le_one hx

theorem T2_of_gt_one {x : ℚ} (hx : 1 < x) : T2 x = B x :=
  TripleOrFlip.T2_of_gt_one hx

theorem T2_one : T2 1 = 2 := TripleOrFlip.T2_one

theorem T2_two : T2 2 = 1 := TripleOrFlip.T2_two

theorem T2_two_cycle_closes : T2^[2] 1 = 1 := TripleOrFlip.T2_two_cycle_closes

theorem T2_iterate_one_mem (t : ℕ) : T2^[t] 1 = 1 ∨ T2^[t] 1 = 2 :=
  TripleOrFlip.T2_iterate_one_mem t

theorem T2_iterate_one_height_le_two (t : ℕ) : height (T2^[t] 1) ≤ 2 :=
  TripleOrFlip.T2_iterate_one_height_le_two t

theorem T2_descent_step {x : ℚ} (hx : 0 < x) (hne1 : x ≠ 1) :
    ∃ s : ℕ, 1 ≤ s ∧ height (T2^[s] x) < height x ∧
      ∀ t ≤ s, height (T2^[t] x) ≤ 2 * height x - 2 :=
  TripleOrFlip.T2_descent_step hx hne1

theorem T2_reaches_one {x : ℚ} (hx : 0 < x) : ∃ t : ℕ, T2^[t] x = 1 :=
  TripleOrFlip.T2_reaches_one hx

theorem T2_unique_cycle {x : ℚ} (hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hcyc : T2^[L] x = x) :
    x = 1 ∨ x = 2 :=
  TripleOrFlip.T2_unique_cycle hx hL hcyc

theorem T2_height_bound {x : ℚ} (hx : 0 < x) (hne1 : x ≠ 1) :
    ∀ t : ℕ, height (T2^[t] x) ≤ 2 * height x - 2 :=
  TripleOrFlip.T2_height_bound hx hne1

theorem T2_tightness_249_499 :
    T2 (249 / 499) = 498 / 499 ∧
    T2 (498 / 499) = 996 / 499 ∧
    height (249 / 499) = 499 ∧
    height (T2^[2] (249 / 499)) = 996 ∧
    height (T2^[2] (249 / 499)) = 2 * height (249 / 499) - 2 :=
  TripleOrFlip.T2_tightness_249_499

/-! ### Part 5: Proposition 4 — In-Degree Asymmetry and Non-Conjugacy to Javaheri's Map -/

theorem card_preimage_TPos_le_three {y : PosRat} (hy : y.val ≤ 3) :
    Nat.card {x : PosRat // TPos x = y} = 2 := by
  rw [TPos_eq, Nat.card_eq_fintype_card]
  exact TripleOrFlip.card_preimage_TPos_le_three hy

theorem card_preimage_TPos_gt_three {y : PosRat} (hy : 3 < y.val) :
    Nat.card {x : PosRat // TPos x = y} = 1 := by
  rw [TPos_eq, Nat.card_eq_fintype_card]
  exact TripleOrFlip.card_preimage_TPos_gt_three hy

theorem TPos_unique_preimage_of_gt_three {y : PosRat} (hy : 3 < y.val)
    {x₁ x₂ : PosRat} (h1 : TPos x₁ = y) (h2 : TPos x₂ = y) : x₁ = x₂ := by
  rw [TPos_eq] at h1 h2
  exact TripleOrFlip.TPos_unique_preimage_of_gt_three hy h1 h2

theorem T_no_fixed_point {x : ℚ} (hx : 0 < x) : T x ≠ x :=
  TripleOrFlip.T_no_fixed_point hx

theorem TPos_no_fixed_point (x : PosRat) : TPos x ≠ x := by
  rw [TPos_eq]
  exact TripleOrFlip.TPos_no_fixed_point x

theorem javaheriPhi_nonneg {a b : ℚ} (ha : 0 < a) (hb : 0 < b) {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ javaheriPhi a b x :=
  TripleOrFlip.javaheriPhi_nonneg ha hb hx

theorem javaheriPhiNonneg_fixes_zero {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    javaheriPhiNonneg a b ha hb ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
  rw [javaheriPhiNonneg_eq]
  exact TripleOrFlip.javaheriPhiNonneg_fixes_zero ha hb

theorem javaheriThetaNonneg_fixes_zero :
    javaheriThetaNonneg ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
  rw [javaheriThetaNonneg_eq]
  exact TripleOrFlip.javaheriThetaNonneg_fixes_zero

theorem card_preimage_javaheriPhi {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (y : NonnegRat) :
    Nat.card {x : NonnegRat // javaheriPhiNonneg a b ha hb x = y} = 2 := by
  rw [javaheriPhiNonneg_eq, Nat.card_eq_fintype_card]
  exact TripleOrFlip.card_preimage_javaheriPhi ha hb y

theorem card_preimage_javaheriTheta (y : NonnegRat) :
    Nat.card {x : NonnegRat // javaheriThetaNonneg x = y} = 2 := by
  rw [javaheriThetaNonneg_eq, Nat.card_eq_fintype_card]
  exact TripleOrFlip.card_preimage_javaheriTheta y

theorem not_conjugate_of_two_to_one {α : Type*} (g : α → α)
    (h2 : ∀ z : α, ∃ u₁ u₂ : α, u₁ ≠ u₂ ∧ g u₁ = z ∧ g u₂ = z) :
    ¬ ∃ Φ : PosRat ≃ α, ∀ x : PosRat, Φ (TPos x) = g (Φ x) := by
  rw [TPos_eq]
  exact TripleOrFlip.not_conjugate_of_two_to_one g h2

theorem not_conjugate_of_fixed_point {α : Type*} (g : α → α) (hfix : ∃ z : α, g z = z) :
    ¬ ∃ Φ : PosRat ≃ α, ∀ x : PosRat, Φ (TPos x) = g (Φ x) := by
  rw [TPos_eq]
  exact TripleOrFlip.not_conjugate_of_fixed_point g hfix

theorem not_conjugate_javaheriPhi {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    ¬ ∃ Φ : PosRat ≃ NonnegRat,
      ∀ x : PosRat, Φ (TPos x) = javaheriPhiNonneg a b ha hb (Φ x) := by
  rw [TPos_eq, javaheriPhiNonneg_eq]
  exact TripleOrFlip.not_conjugate_javaheriPhi ha hb

theorem not_conjugate_javaheriTheta :
    ¬ ∃ Φ : PosRat ≃ NonnegRat,
      ∀ x : PosRat, Φ (TPos x) = javaheriThetaNonneg (Φ x) := by
  rw [TPos_eq, javaheriThetaNonneg_eq]
  exact TripleOrFlip.not_conjugate_javaheriTheta

/-! ### Part 6: Conjecture 6 Equivalence -/

theorem mem_fiveCycleFinset_iff {x : ℚ} :
    x ∈ fiveCycleFinset ↔ x ∈ fiveCycle :=
  TripleOrFlip.mem_fiveCycleFinset_iff

theorem T_iterate_one_mem_fiveCycleFinset (t : ℕ) :
    T^[t] 1 ∈ fiveCycleFinset :=
  TripleOrFlip.T_iterate_one_mem_fiveCycleFinset t

theorem height_le_three_of_mem_fiveCycleFinset {x : ℚ} (hx : x ∈ fiveCycleFinset) :
    height x ≤ 3 :=
  TripleOrFlip.height_le_three_of_mem_fiveCycleFinset hx

theorem fiveCycleFinset_reaches_one {x : ℚ} (hx : x ∈ fiveCycleFinset) :
    ∃ k : ℕ, T^[k] x = 1 :=
  TripleOrFlip.fiveCycleFinset_reaches_one hx

theorem conjecture6_iff_bounded_and_unique_cycle :
    Conjecture6 ↔
      (∀ x : PosRat, ∃ M : ℕ, ∀ t : ℕ, height (T^[t] x.val) ≤ M) ∧
      (∀ x : PosRat, ∀ n : ℕ, 0 < n → T^[n] x.val = x.val → x.val ∈ fiveCycleFinset) :=
  TripleOrFlip.conjecture6_iff_bounded_and_unique_cycle

/-! ### Part 7: Proposition 5 — Pure-Kernel Cycle Exclusion (`L ≤ 20`) and Certified Orbits -/

theorem unique_cycle_len_le_20 {x : ℚ} (hx : 0 < x) {L : ℕ} (hL1 : 1 ≤ L) (hL20 : L ≤ 20)
    (hcyc : T^[L] x = x) : x ∈ fiveCycleFinset :=
  TripleOrFlip.unique_cycle_len_le_20 hx hL1 hL20 hcyc

theorem worked_orbit_4_7 :
    T^[6] (4 / 7) = 1 ∧
    (∀ i ≤ 6, height (T^[i] (4 / 7)) ≤ 12) ∧
    height (T^[1] (4 / 7)) = 12 ∧
    ((Finset.range 6).filter (fun i => T^[i] (4 / 7) ≤ 1 ∧ 3 ∣ (T^[i] (4 / 7)).den)).card = 1 :=
  TripleOrFlip.worked_orbit_4_7

theorem worked_orbit_2_7 :
    T^[9] (2 / 7) = 1 ∧
    (∀ i ≤ 9, height (T^[i] (2 / 7)) ≤ 21) ∧
    height (T^[4] (2 / 7)) = 21 ∧
    ((Finset.range 9).filter (fun i => T^[i] (2 / 7) ≤ 1 ∧ 3 ∣ (T^[i] (2 / 7)).den)).card = 2 :=
  TripleOrFlip.worked_orbit_2_7

theorem worked_orbit_5 :
    T^[17] 5 = 1 ∧
    (∀ i ≤ 17, height (T^[i] 5) ≤ 24) ∧
    height (T^[11] 5) = 24 ∧
    ((Finset.range 17).filter (fun i => T^[i] 5 ≤ 1 ∧ 3 ∣ (T^[i] 5).den)).card = 2 :=
  TripleOrFlip.worked_orbit_5

theorem worked_orbit_1189_1549 :
    contFrac (1189 / 1549) = [0, 1, 3, 3, 3, 3, 3, 3] ∧
    T^[103] (1189 / 1549) = 1 ∧
    (∀ i ≤ 103, height (T^[i] (1189 / 1549)) ≤ 2433927) ∧
    height (T^[51] (1189 / 1549)) = 2433927 ∧
    ((Finset.range 103).filter (fun i =>
      T^[i] (1189 / 1549) ≤ 1 ∧ 3 ∣ (T^[i] (1189 / 1549)).den)).card = 10 := by
  rw [contFrac_eq]
  exact TripleOrFlip.worked_orbit_1189_1549

theorem record_orbit_40_469 :
    T^[134] (40 / 469) = 1 ∧
    (∀ i ≤ 134, height (T^[i] (40 / 469)) ≤ 202929) ∧
    height (T^[43] (40 / 469)) = 202929 :=
  TripleOrFlip.record_orbit_40_469

theorem record_orbit_901_864 :
    T^[181] (901 / 864) = 1 ∧
    (∀ i ≤ 181, height (T^[i] (901 / 864)) ≤ 8952) ∧
    height (T^[87] (901 / 864)) = 8952 :=
  TripleOrFlip.record_orbit_901_864

theorem T4_seven_cycle :
    T4 1 = 4 ∧ T4 4 = 1 / 3 ∧ T4 (1 / 3) = 4 / 3 ∧ T4 (4 / 3) = 3 ∧
    T4 3 = 1 / 2 ∧ T4 (1 / 2) = 2 ∧ T4 2 = 1 ∧ T4^[7] 1 = 1 ∧
    ([1, 4, 1 / 3, 4 / 3, 3, 1 / 2, 2] : List ℚ).Nodup :=
  TripleOrFlip.T4_seven_cycle

theorem T4_extra_40_cycle_203_605 :
    T4^[40] (203 / 605) = 203 / 605 ∧
    (∀ t : ℕ, T4^[t] (203 / 605) ≠ 1) ∧
    (∀ t : ℕ, 203 / 605 ≤ T4^[t] (203 / 605)) ∧
    (∀ t : ℕ, height (T4^[t] (203 / 605)) ≤ 1012) ∧
    T4^[14] (50 / 83) = 203 / 605 :=
  TripleOrFlip.T4_extra_40_cycle_203_605

theorem T4_extra_40_cycle_2216_919 :
    T4^[40] (2216 / 919) = 2216 / 919 ∧
    (∀ t : ℕ, T4^[t] (2216 / 919) ≠ 1) ∧
    (∀ t : ℕ, 1109 / 3309 ≤ T4^[t] (2216 / 919)) ∧
    (∀ t : ℕ, height (T4^[t] (2216 / 919)) ≤ 11236) :=
  TripleOrFlip.T4_extra_40_cycle_2216_919

theorem T4_record_climber_82_457 :
    height (T4^[5943] (82 / 457)) = 5931884444394170888628060627757172 ∧
    T4^[12084] (82 / 457) = 1 :=
  TripleOrFlip.T4_record_climber_82_457

theorem mut2_extra_26_cycle_25_41 :
    mut2^[2] (25 / 41) = 41 / 68 ∧
    mut2^[26] (41 / 68) = 41 / 68 ∧
    mut2^[18] (41 / 68) = 28 / 327 ∧
    (∀ t : ℕ, 28 / 327 ≤ mut2^[t] (41 / 68)) ∧
    (∀ t : ℕ, mut2^[t] (25 / 41) ≠ 1) :=
  TripleOrFlip.mut2_extra_26_cycle_25_41

/-! ### Part 8: Headline Paper Bundles (Theorems 1–3 and Propositions 4–5) -/

theorem paper_thm1_flip_descent :
    (∀ {x : ℚ}, 1 < x →
      (B x).num.natAbs = x.den ∧
      (B x).den = x.num.natAbs - x.den ∧
      Nat.Coprime x.den (x.num.natAbs - x.den) ∧
      height (B x) = max x.den (x.num.natAbs - x.den) ∧
      height (B x) ≤ height x - 1 ∧
      height (B x) < height x) ∧
    (∀ {x : ℚ}, 1 < x →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ height x - 1 ∧
        0 < B^[k] x ∧ B^[k] x ≤ 1 ∧
        (∀ j < k, 1 < B^[j] x) ∧
        (∀ j ≤ k, T^[j] x = B^[j] x)) ∧
    (∀ {x : ℚ}, 1 < x → ¬ (∀ n : ℕ, 1 < B^[n] x)) ∧
    Irrational phi ∧
    (∀ {x : ℝ}, 1 < x → ((∀ n : ℕ, 1 < B_real^[n] x) ↔ x = phi)) ∧
    (∀ {x : ℚ}, 0 < x → IsCanonicalCF (contFrac x) ∧ evalCF (contFrac x) = x) ∧
    (∀ {a₀ : ℕ} {tail : List ℕ},
      IsCanonicalCF (a₀ :: tail) → 1 < evalCF (a₀ :: tail) →
      1 ≤ a₀ ∧
      (a₀ = 1 → tail ≠ [] ∧ IsCanonicalCF tail ∧
        B (evalCF (a₀ :: tail)) = evalCF tail ∧ contFrac (B (evalCF (a₀ :: tail))) = tail) ∧
      (evalCF (a₀ :: tail) = 2 → a₀ = 2 ∧ tail = [] ∧
        B (evalCF (a₀ :: tail)) = evalCF [1] ∧ contFrac (B (evalCF (a₀ :: tail))) = [1]) ∧
      (2 ≤ a₀ → evalCF (a₀ :: tail) ≠ 2 →
        IsCanonicalCF (0 :: (a₀ - 1) :: tail) ∧
        B (evalCF (a₀ :: tail)) = evalCF (0 :: (a₀ - 1) :: tail) ∧
        0 < B (evalCF (a₀ :: tail)) ∧ B (evalCF (a₀ :: tail)) < 1 ∧
        contFrac (B (evalCF (a₀ :: tail))) = 0 :: (a₀ - 1) :: tail)) := by
  refine ⟨fun hx => ?_, fun hx => flip_finite_return hx,
    fun hx => no_rational_infinite_flip_orbit hx, irrational_phi,
    fun hx => real_infinite_flip_orbit_iff_phi hx,
    fun hx => ⟨isCanonicalCF_contFrac _, evalCF_contFrac hx⟩,
    fun hcan hgt => flip_cf_shift hcan hgt⟩
  obtain ⟨hn, hd⟩ := B_num_den hx
  obtain ⟨hH, hle, hlt⟩ := flip_height_descent hx
  exact ⟨hn, hd, B_coprime hx, hH, hle, hlt⟩

theorem paper_thm2_no_one_circuit :
    (∀ {n : ℕ}, 1 ≤ n →
      matB ^ n = (-1 : ℤ) ^ n •
        !![(Nat.fib (n - 1) : ℤ), -(Nat.fib n : ℤ);
           -(Nat.fib n : ℤ), (Nat.fib (n + 1) : ℤ)]) ∧
    (∀ (m : ℕ) {n : ℕ}, 1 ≤ n →
      Matrix.trace (matB ^ n * matA ^ m) =
        (-1 : ℤ) ^ n * ((3 : ℤ) ^ m * (Nat.fib (n - 1) : ℤ) + (Nat.fib (n + 1) : ℤ)) ∧
      Matrix.det (matB ^ n * matA ^ m) = (-1 : ℤ) ^ n * (3 : ℤ) ^ m) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℚ),
      (M 0 0 : ℚ) * x + (M 0 1 : ℚ) = x * ((M 1 0 : ℚ) * x + (M 1 1 : ℚ)) →
      Matrix.det M ≠ 0 → |Matrix.trace M| ≤ |Matrix.det M| + 1) ∧
    (∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → ∀ x : ℚ, B^[n] (A^[m] x) ≠ x) ∧
    (∀ {x : ℚ} {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      T^[m + n] x = x →
      (∀ i < m, T^[i] x ≤ 1) →
      (∀ j < n, 1 < T^[m + j] x) → False) ∧
    (∀ {x : ℚ}, 0 < x → ∀ {L : ℕ}, 1 ≤ L → T^[L] x = x →
      2 ≤ abTransitions x L ∧ 2 ≤ baTransitions x L) ∧
    (abTransitions 1 5 = 2 ∧ baTransitions 1 5 = 2) :=
  ⟨fun hn => matB_pow hn,
   fun m _ hn => ⟨trace_matB_pow_mul_matA_pow m hn, det_matB_pow_mul_matA_pow m _⟩,
   fun M x hfix hdet => (int_eigenvalues_of_rat_fixed_point M x hfix).2.2 hdet,
   fun hm hn x => no_rat_fixed_point_Bn_Am hm hn x,
   fun hm hn hcyc hA hB => no_one_circuit_cycle hm hn hcyc hA hB,
   fun hx _ hL hcyc => cycle_has_two_circuits hx hL hcyc,
   fiveCycle_is_two_circuit⟩

theorem paper_thm3_k2_convergence :
    (∀ {x : ℚ}, 0 < x → ∃ t : ℕ, T2^[t] x = 1) ∧
    (T2 1 = 2 ∧ T2 2 = 1 ∧ T2^[2] 1 = 1) ∧
    (∀ {x : ℚ}, 0 < x → ∀ {L : ℕ}, 1 ≤ L → T2^[L] x = x → x = 1 ∨ x = 2) ∧
    (∀ {x : ℚ}, 0 < x → x ≠ 1 → ∀ t : ℕ, height (T2^[t] x) ≤ 2 * height x - 2) ∧
    (T2 (249 / 499) = 498 / 499 ∧
      T2 (498 / 499) = 996 / 499 ∧
      height (249 / 499) = 499 ∧
      height (T2^[2] (249 / 499)) = 996 ∧
      height (T2^[2] (249 / 499)) = 2 * height (249 / 499) - 2) :=
  TripleOrFlip.paper_thm3_k2_convergence

theorem paper_prop4_non_conjugacy :
    (∀ {y : PosRat}, y.val ≤ 3 → Nat.card {x : PosRat // TPos x = y} = 2) ∧
    (∀ {y : PosRat}, 3 < y.val → Nat.card {x : PosRat // TPos x = y} = 1) ∧
    (∀ {x : ℚ}, 0 < x → T x ≠ x) ∧
    (∀ {a b : ℚ} (ha : 0 < a) (hb : 0 < b),
      javaheriPhiNonneg a b ha hb ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ ∧
      (∀ y : NonnegRat, Nat.card {x : NonnegRat // javaheriPhiNonneg a b ha hb x = y} = 2) ∧
      ¬ ∃ Φ : PosRat ≃ NonnegRat,
        ∀ x : PosRat, Φ (TPos x) = javaheriPhiNonneg a b ha hb (Φ x)) ∧
    (javaheriThetaNonneg ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ ∧
      (∀ y : NonnegRat, Nat.card {x : NonnegRat // javaheriThetaNonneg x = y} = 2) ∧
      ¬ ∃ Φ : PosRat ≃ NonnegRat,
        ∀ x : PosRat, Φ (TPos x) = javaheriThetaNonneg (Φ x)) :=
  ⟨fun hy => card_preimage_TPos_le_three hy,
   fun hy => card_preimage_TPos_gt_three hy,
   fun hx => T_no_fixed_point hx,
   fun ha hb =>
     ⟨javaheriPhiNonneg_fixes_zero ha hb,
      fun y => card_preimage_javaheriPhi ha hb y,
      not_conjugate_javaheriPhi ha hb⟩,
   ⟨javaheriThetaNonneg_fixes_zero,
    fun y => card_preimage_javaheriTheta y,
    not_conjugate_javaheriTheta⟩⟩

theorem paper_prop5_cycles_and_witnesses :
    (T 1 = 3 ∧ T 3 = 1 / 2 ∧ T (1 / 2) = 3 / 2 ∧ T (3 / 2) = 2 ∧ T 2 = 1 ∧
      T^[5] 1 = 1 ∧ fiveCycle.Nodup) ∧
    (∀ {H : ℕ}, 1 ≤ H →
      (posRatsLeHeight H).card = 2 * (∑ h ∈ Finset.Icc 1 H, Nat.totient h) - 1) ∧
    (0 < xStar ∧ xStar < 1 ∧ 1 < 3 * xStar ∧
      T_real xStar = 3 * xStar ∧ T_real (3 * xStar) = xStar ∧ T_real^[2] xStar = xStar ∧
      HasDerivAt (fun x : ℝ => B_real (A_real x)) (-(7 + Real.sqrt 13) / 6) xStar ∧
      -(7 + Real.sqrt 13) / 6 < -1 ∧
      Matrix.mulVec !![(0 : ℝ), 1; 3, -1] ![xStar, 1] = (1 / xStar) • ![xStar, 1]) ∧
    (siblingT 1 = 2 ∧ siblingT 2 = 1 / 3 ∧ siblingT (1 / 3) = 2 / 3 ∧
      siblingT (2 / 3) = 4 / 3 ∧ siblingT (4 / 3) = 1 ∧
      siblingT^[5] 1 = 1 ∧ siblingFiveCycle.Nodup) ∧
    (Conjecture6 ↔
      (∀ x : PosRat, ∃ M : ℕ, ∀ t : ℕ, height (T^[t] x.val) ≤ M) ∧
      (∀ x : PosRat, ∀ n : ℕ, 0 < n → T^[n] x.val = x.val → x.val ∈ fiveCycleFinset)) ∧
    (∀ {x : ℚ}, 0 < x → ∀ {L : ℕ}, 1 ≤ L → L ≤ 20 → T^[L] x = x → x ∈ fiveCycleFinset) ∧
    (T^[6] (4 / 7) = 1 ∧ (∀ i ≤ 6, height (T^[i] (4 / 7)) ≤ 12) ∧
      height (T^[1] (4 / 7)) = 12 ∧
      ((Finset.range 6).filter (fun i => T^[i] (4 / 7) ≤ 1 ∧ 3 ∣ (T^[i] (4 / 7)).den)).card = 1) ∧
    (T^[9] (2 / 7) = 1 ∧ (∀ i ≤ 9, height (T^[i] (2 / 7)) ≤ 21) ∧
      height (T^[4] (2 / 7)) = 21 ∧
      ((Finset.range 9).filter (fun i => T^[i] (2 / 7) ≤ 1 ∧ 3 ∣ (T^[i] (2 / 7)).den)).card = 2) ∧
    (T^[17] 5 = 1 ∧ (∀ i ≤ 17, height (T^[i] 5) ≤ 24) ∧
      height (T^[11] 5) = 24 ∧
      ((Finset.range 17).filter (fun i => T^[i] 5 ≤ 1 ∧ 3 ∣ (T^[i] 5).den)).card = 2) ∧
    (contFrac (1189 / 1549) = [0, 1, 3, 3, 3, 3, 3, 3] ∧
      T^[103] (1189 / 1549) = 1 ∧
      (∀ i ≤ 103, height (T^[i] (1189 / 1549)) ≤ 2433927) ∧
      height (T^[51] (1189 / 1549)) = 2433927 ∧
      ((Finset.range 103).filter (fun i =>
        T^[i] (1189 / 1549) ≤ 1 ∧ 3 ∣ (T^[i] (1189 / 1549)).den)).card = 10) ∧
    (T^[134] (40 / 469) = 1 ∧ (∀ i ≤ 134, height (T^[i] (40 / 469)) ≤ 202929) ∧
      height (T^[43] (40 / 469)) = 202929) ∧
    (T^[181] (901 / 864) = 1 ∧ (∀ i ≤ 181, height (T^[i] (901 / 864)) ≤ 8952) ∧
      height (T^[87] (901 / 864)) = 8952) ∧
    (T4 1 = 4 ∧ T4 4 = 1 / 3 ∧ T4 (1 / 3) = 4 / 3 ∧ T4 (4 / 3) = 3 ∧
      T4 3 = 1 / 2 ∧ T4 (1 / 2) = 2 ∧ T4 2 = 1 ∧ T4^[7] 1 = 1 ∧
      ([1, 4, 1 / 3, 4 / 3, 3, 1 / 2, 2] : List ℚ).Nodup) ∧
    (T4^[40] (203 / 605) = 203 / 605 ∧ (∀ t : ℕ, T4^[t] (203 / 605) ≠ 1) ∧
      (∀ t : ℕ, 203 / 605 ≤ T4^[t] (203 / 605)) ∧
      (∀ t : ℕ, height (T4^[t] (203 / 605)) ≤ 1012) ∧ T4^[14] (50 / 83) = 203 / 605) ∧
    (T4^[40] (2216 / 919) = 2216 / 919 ∧ (∀ t : ℕ, T4^[t] (2216 / 919) ≠ 1) ∧
      (∀ t : ℕ, 1109 / 3309 ≤ T4^[t] (2216 / 919)) ∧
      (∀ t : ℕ, height (T4^[t] (2216 / 919)) ≤ 11236)) ∧
    (height (T4^[5943] (82 / 457)) = 5931884444394170888628060627757172 ∧
      T4^[12084] (82 / 457) = 1) ∧
    (mut2^[2] (25 / 41) = 41 / 68 ∧ mut2^[26] (41 / 68) = 41 / 68 ∧
      mut2^[18] (41 / 68) = 28 / 327 ∧ (∀ t : ℕ, 28 / 327 ≤ mut2^[t] (41 / 68)) ∧
      (∀ t : ℕ, mut2^[t] (25 / 41) ≠ 1)) := by
  rw [contFrac_eq]
  exact TripleOrFlip.paper_prop5_cycles_and_witnesses

end TripleOrFlipChallenge
