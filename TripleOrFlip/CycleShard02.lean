/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.CycleChecker

/-!
# Pure-Kernel Cycle-Exclusion Certificate Shard `CycleShard02` (L = 17)

Init-only certificate shard (zero Mathlib imports, zero `set_option`, zero `native_decide`).
Each `rfl` leaf theorem verifies at most 150 candidate matrix leaves in its own declaration.
-/

@[expose] public section

namespace TripleOrFlip

private theorem leaf_1_17_1 : checkCycles 1 12 3 1 true 9 (-3) (-3) 4 27 true = true := rfl
private theorem leaf_1_17_2 : checkCycles 1 12 5 0 true (-3) 4 6 (-5) 9 false = true := rfl
private theorem node_1_17_3 : checkCycles 1 13 4 0 true 3 (-1) (-3) 4 9 true = true :=
  checkCycles_branch 1 11 4 0 true 3 (-1) (-3) 4 9 true
    (fun _ _ => leaf_1_17_1)
    (fun _ => leaf_1_17_2)
private theorem node_1_17_4 : checkCycles 1 14 3 1 true 0 3 3 (-1) 9 false = true :=
  checkCycles_branch 1 12 3 1 true 0 3 3 (-1) 9 false
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_17_3)
private theorem leaf_1_17_5 : checkCycles 1 11 3 1 true (-9) 6 12 (-5) 27 false = true := rfl
private theorem leaf_1_17_6 : checkCycles 1 11 0 0 true 12 (-5) (-15) 7 9 true = true := rfl
private theorem node_1_17_7 : checkCycles 1 12 2 0 true (-3) 2 12 (-5) 9 false = true :=
  checkCycles_branch 1 10 2 0 true (-3) 2 12 (-5) 9 false
    (fun _ _ => leaf_1_17_5)
    (fun _ => leaf_1_17_6)
private theorem node_1_17_8 : checkCycles 1 13 1 1 true 9 (-3) (-3) 2 9 true = true :=
  checkCycles_branch 1 11 1 1 true 9 (-3) (-3) 2 9 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_17_7)
private theorem leaf_1_17_9 : checkCycles 1 12 1 1 true (-9) 6 6 (-3) 9 false = true := rfl
private theorem leaf_1_17_10 : checkCycles 1 11 1 1 true 18 (-9) (-9) 5 9 true = true := rfl
private theorem leaf_1_17_11 : checkCycles 1 11 0 0 false (-9) 5 15 (-8) 3 false = true := rfl
private theorem node_1_17_12 : checkCycles 1 12 0 0 false 6 (-3) (-9) 5 3 true = true :=
  checkCycles_branch 1 10 0 0 false 6 (-3) (-9) 5 3 true
    (fun _ _ => leaf_1_17_10)
    (fun _ => leaf_1_17_11)
private theorem node_1_17_13 : checkCycles 1 13 0 0 false (-3) 2 6 (-3) 3 false = true :=
  checkCycles_branch 1 11 0 0 false (-3) 2 6 (-3) 3 false
    (fun _ _ => leaf_1_17_9)
    (fun _ => node_1_17_12)
private theorem node_1_17_14 : checkCycles 1 14 0 0 false 3 (-1) (-3) 2 3 true = true :=
  checkCycles_branch 1 12 0 0 false 3 (-1) (-3) 2 3 true
    (fun _ _ => node_1_17_8)
    (fun _ => node_1_17_13)
private theorem node_1_17_15 : checkCycles 1 15 2 0 false 0 1 3 (-1) 3 false = true :=
  checkCycles_branch 1 13 2 0 false 0 1 3 (-1) 3 false
    (fun _ _ => node_1_17_4)
    (fun _ => node_1_17_14)
private theorem ml_1_17 : checkML 1 17 = true :=
  checkML_of_checkCycles (m0 := 1) (L := 17) (rem := 15) (p3 := 3) (by omega) rfl rfl node_1_17_15
private theorem leaf_2_17_16 : checkCycles 2 13 3 1 true 0 3 9 (-1) 27 false = true := rfl
private theorem leaf_2_17_17 : checkCycles 2 11 1 2 true 81 (-9) (-9) 2 81 true = true := rfl
private theorem leaf_2_17_18 : checkCycles 2 11 2 0 true (-9) 2 36 (-5) 27 false = true := rfl
private theorem node_2_17_19 : checkCycles 2 12 1 1 true 27 (-3) (-9) 2 27 true = true :=
  checkCycles_branch 2 10 1 1 true 27 (-3) (-9) 2 27 true
    (fun _ _ => leaf_2_17_17)
    (fun _ => leaf_2_17_18)
private theorem leaf_2_17_20 : checkCycles 2 11 1 1 true (-27) 6 18 (-3) 27 false = true := rfl
private theorem leaf_2_17_21 : checkCycles 2 10 1 1 true 54 (-9) (-27) 5 27 true = true := rfl
private theorem leaf_2_17_22 : checkCycles 2 10 0 0 false (-27) 5 45 (-8) 9 false = true := rfl
private theorem node_2_17_23 : checkCycles 2 11 0 0 false 18 (-3) (-27) 5 9 true = true :=
  checkCycles_branch 2 9 0 0 false 18 (-3) (-27) 5 9 true
    (fun _ _ => leaf_2_17_21)
    (fun _ => leaf_2_17_22)
private theorem node_2_17_24 : checkCycles 2 12 0 0 false (-9) 2 18 (-3) 9 false = true :=
  checkCycles_branch 2 10 0 0 false (-9) 2 18 (-3) 9 false
    (fun _ _ => leaf_2_17_20)
    (fun _ => node_2_17_23)
private theorem node_2_17_25 : checkCycles 2 13 0 0 false 9 (-1) (-9) 2 9 true = true :=
  checkCycles_branch 2 11 0 0 false 9 (-1) (-9) 2 9 true
    (fun _ _ => node_2_17_19)
    (fun _ => node_2_17_24)
private theorem node_2_17_26 : checkCycles 2 14 2 0 false 0 1 9 (-1) 9 false = true :=
  checkCycles_branch 2 12 2 0 false 0 1 9 (-1) 9 false
    (fun _ _ => leaf_2_17_16)
    (fun _ => node_2_17_25)
private theorem ml_2_17 : checkML 2 17 = true :=
  checkML_of_checkCycles (m0 := 2) (L := 17) (rem := 14) (p3 := 9) (by omega) rfl rfl node_2_17_26
private theorem leaf_3_17_27 : checkCycles 3 12 3 1 true 0 3 27 (-1) 81 false = true := rfl
private theorem leaf_3_17_28 : checkCycles 3 10 1 2 true 243 (-9) (-27) 2 243 true = true := rfl
private theorem leaf_3_17_29 : checkCycles 3 10 2 0 true (-27) 2 108 (-5) 81 false = true := rfl
private theorem node_3_17_30 : checkCycles 3 11 1 1 true 81 (-3) (-27) 2 81 true = true :=
  checkCycles_branch 3 9 1 1 true 81 (-3) (-27) 2 81 true
    (fun _ _ => leaf_3_17_28)
    (fun _ => leaf_3_17_29)
private theorem leaf_3_17_31 : checkCycles 3 10 1 1 true (-81) 6 54 (-3) 81 false = true := rfl
private theorem leaf_3_17_32 : checkCycles 3 10 0 0 false 54 (-3) (-81) 5 27 true = true := rfl
private theorem node_3_17_33 : checkCycles 3 11 0 0 false (-27) 2 54 (-3) 27 false = true :=
  checkCycles_branch 3 9 0 0 false (-27) 2 54 (-3) 27 false
    (fun _ _ => leaf_3_17_31)
    (fun _ => leaf_3_17_32)
private theorem node_3_17_34 : checkCycles 3 12 0 0 false 27 (-1) (-27) 2 27 true = true :=
  checkCycles_branch 3 10 0 0 false 27 (-1) (-27) 2 27 true
    (fun _ _ => node_3_17_30)
    (fun _ => node_3_17_33)
private theorem node_3_17_35 : checkCycles 3 13 2 0 false 0 1 27 (-1) 27 false = true :=
  checkCycles_branch 3 11 2 0 false 0 1 27 (-1) 27 false
    (fun _ _ => leaf_3_17_27)
    (fun _ => node_3_17_34)
private theorem ml_3_17 : checkML 3 17 = true :=
  checkML_of_checkCycles (m0 := 3) (L := 17) (rem := 13) (p3 := 27) (by omega) rfl rfl node_3_17_35
private theorem leaf_4_17_36 : checkCycles 4 11 3 1 true 0 3 81 (-1) 243 false = true := rfl
private theorem leaf_4_17_37 : checkCycles 4 10 1 1 true 243 (-3) (-81) 2 243 true = true := rfl
private theorem leaf_4_17_38 : checkCycles 4 10 0 0 false (-81) 2 162 (-3) 81 false = true := rfl
private theorem node_4_17_39 : checkCycles 4 11 0 0 false 81 (-1) (-81) 2 81 true = true :=
  checkCycles_branch 4 9 0 0 false 81 (-1) (-81) 2 81 true
    (fun _ _ => leaf_4_17_37)
    (fun _ => leaf_4_17_38)
private theorem node_4_17_40 : checkCycles 4 12 2 0 false 0 1 81 (-1) 81 false = true :=
  checkCycles_branch 4 10 2 0 false 0 1 81 (-1) 81 false
    (fun _ _ => leaf_4_17_36)
    (fun _ => node_4_17_39)
private theorem ml_4_17 : checkML 4 17 = true :=
  checkML_of_checkCycles (m0 := 4) (L := 17) (rem := 12) (p3 := 81) (by omega) rfl rfl node_4_17_40
private theorem leaf_5_17_41 : checkCycles 5 10 3 1 true 0 3 243 (-1) 729 false = true := rfl
private theorem leaf_5_17_42 : checkCycles 5 10 0 0 false 243 (-1) (-243) 2 243 true = true := rfl
private theorem node_5_17_43 : checkCycles 5 11 2 0 false 0 1 243 (-1) 243 false = true :=
  checkCycles_branch 5 9 2 0 false 0 1 243 (-1) 243 false
    (fun _ _ => leaf_5_17_41)
    (fun _ => leaf_5_17_42)
private theorem ml_5_17 : checkML 5 17 = true :=
  checkML_of_checkCycles (m0 := 5) (L := 17) (rem := 11) (p3 := 243) (by omega) rfl rfl node_5_17_43
private theorem ml_6_17 : checkML 6 17 = true := rfl
private theorem ml_7_17 : checkML 7 17 = true := rfl
private theorem ml_8_17 : checkML 8 17 = true := rfl
private theorem ml_9_17 : checkML 9 17 = true := rfl
private theorem ml_10_17 : checkML 10 17 = true := rfl
private theorem ml_11_17 : checkML 11 17 = true := rfl
private theorem ml_12_17 : checkML 12 17 = true := rfl
private theorem ml_13_17 : checkML 13 17 = true := rfl
private theorem ml_14_17 : checkML 14 17 = true := rfl

theorem cycleShard02_ok (m0 : Nat) (hm : 1 ≤ m0) (hhi : m0 + 3 ≤ 17) :
    checkML m0 17 = true := by
  if hm0 : m0 = 1 then subst hm0; exact ml_1_17 else
  if hm0 : m0 = 2 then subst hm0; exact ml_2_17 else
  if hm0 : m0 = 3 then subst hm0; exact ml_3_17 else
  if hm0 : m0 = 4 then subst hm0; exact ml_4_17 else
  if hm0 : m0 = 5 then subst hm0; exact ml_5_17 else
  if hm0 : m0 = 6 then subst hm0; exact ml_6_17 else
  if hm0 : m0 = 7 then subst hm0; exact ml_7_17 else
  if hm0 : m0 = 8 then subst hm0; exact ml_8_17 else
  if hm0 : m0 = 9 then subst hm0; exact ml_9_17 else
  if hm0 : m0 = 10 then subst hm0; exact ml_10_17 else
  if hm0 : m0 = 11 then subst hm0; exact ml_11_17 else
  if hm0 : m0 = 12 then subst hm0; exact ml_12_17 else
  if hm0 : m0 = 13 then subst hm0; exact ml_13_17 else
  if hm0 : m0 = 14 then subst hm0; exact ml_14_17 else
  omega

end TripleOrFlip
