/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.CycleChecker

/-!
# Pure-Kernel Cycle-Exclusion Certificate Shard `CycleShard01` (L ∈ [4, 16])

Init-only certificate shard (zero Mathlib imports, zero `set_option`, zero `native_decide`).
Each `rfl` leaf theorem verifies at most 150 candidate matrix leaves in its own declaration.
-/

@[expose] public section

namespace TripleOrFlip

private theorem ml_1_4 : checkML 1 4 = true := rfl
private theorem ml_1_5 : checkML 1 5 = true := rfl
private theorem ml_2_5 : checkML 2 5 = true := rfl
private theorem ml_1_6 : checkML 1 6 = true := rfl
private theorem ml_2_6 : checkML 2 6 = true := rfl
private theorem ml_3_6 : checkML 3 6 = true := rfl
private theorem ml_1_7 : checkML 1 7 = true := rfl
private theorem ml_2_7 : checkML 2 7 = true := rfl
private theorem ml_3_7 : checkML 3 7 = true := rfl
private theorem ml_4_7 : checkML 4 7 = true := rfl
private theorem ml_1_8 : checkML 1 8 = true := rfl
private theorem ml_2_8 : checkML 2 8 = true := rfl
private theorem ml_3_8 : checkML 3 8 = true := rfl
private theorem ml_4_8 : checkML 4 8 = true := rfl
private theorem ml_5_8 : checkML 5 8 = true := rfl
private theorem ml_1_9 : checkML 1 9 = true := rfl
private theorem ml_2_9 : checkML 2 9 = true := rfl
private theorem ml_3_9 : checkML 3 9 = true := rfl
private theorem ml_4_9 : checkML 4 9 = true := rfl
private theorem ml_5_9 : checkML 5 9 = true := rfl
private theorem ml_6_9 : checkML 6 9 = true := rfl
private theorem ml_1_10 : checkML 1 10 = true := rfl
private theorem ml_2_10 : checkML 2 10 = true := rfl
private theorem ml_3_10 : checkML 3 10 = true := rfl
private theorem ml_4_10 : checkML 4 10 = true := rfl
private theorem ml_5_10 : checkML 5 10 = true := rfl
private theorem ml_6_10 : checkML 6 10 = true := rfl
private theorem ml_7_10 : checkML 7 10 = true := rfl
private theorem ml_1_11 : checkML 1 11 = true := rfl
private theorem ml_2_11 : checkML 2 11 = true := rfl
private theorem ml_3_11 : checkML 3 11 = true := rfl
private theorem ml_4_11 : checkML 4 11 = true := rfl
private theorem ml_5_11 : checkML 5 11 = true := rfl
private theorem ml_6_11 : checkML 6 11 = true := rfl
private theorem ml_7_11 : checkML 7 11 = true := rfl
private theorem ml_8_11 : checkML 8 11 = true := rfl
private theorem ml_1_12 : checkML 1 12 = true := rfl
private theorem ml_2_12 : checkML 2 12 = true := rfl
private theorem ml_3_12 : checkML 3 12 = true := rfl
private theorem ml_4_12 : checkML 4 12 = true := rfl
private theorem ml_5_12 : checkML 5 12 = true := rfl
private theorem ml_6_12 : checkML 6 12 = true := rfl
private theorem ml_7_12 : checkML 7 12 = true := rfl
private theorem ml_8_12 : checkML 8 12 = true := rfl
private theorem ml_9_12 : checkML 9 12 = true := rfl
private theorem ml_1_13 : checkML 1 13 = true := rfl
private theorem ml_2_13 : checkML 2 13 = true := rfl
private theorem ml_3_13 : checkML 3 13 = true := rfl
private theorem ml_4_13 : checkML 4 13 = true := rfl
private theorem ml_5_13 : checkML 5 13 = true := rfl
private theorem ml_6_13 : checkML 6 13 = true := rfl
private theorem ml_7_13 : checkML 7 13 = true := rfl
private theorem ml_8_13 : checkML 8 13 = true := rfl
private theorem ml_9_13 : checkML 9 13 = true := rfl
private theorem ml_10_13 : checkML 10 13 = true := rfl
private theorem leaf_1_14_1 : checkCycles 1 11 3 1 true 0 3 3 (-1) 9 false = true := rfl
private theorem leaf_1_14_2 : checkCycles 1 11 0 0 false 3 (-1) (-3) 2 3 true = true := rfl
private theorem node_1_14_3 : checkCycles 1 12 2 0 false 0 1 3 (-1) 3 false = true :=
  checkCycles_branch 1 10 2 0 false 0 1 3 (-1) 3 false
    (fun _ _ => leaf_1_14_1)
    (fun _ => leaf_1_14_2)
private theorem ml_1_14 : checkML 1 14 = true :=
  checkML_of_checkCycles (m0 := 1) (L := 14) (rem := 12) (p3 := 3) (by omega) rfl rfl node_1_14_3
private theorem ml_2_14 : checkML 2 14 = true := rfl
private theorem ml_3_14 : checkML 3 14 = true := rfl
private theorem ml_4_14 : checkML 4 14 = true := rfl
private theorem ml_5_14 : checkML 5 14 = true := rfl
private theorem ml_6_14 : checkML 6 14 = true := rfl
private theorem ml_7_14 : checkML 7 14 = true := rfl
private theorem ml_8_14 : checkML 8 14 = true := rfl
private theorem ml_9_14 : checkML 9 14 = true := rfl
private theorem ml_10_14 : checkML 10 14 = true := rfl
private theorem ml_11_14 : checkML 11 14 = true := rfl
private theorem leaf_1_15_4 : checkCycles 1 12 3 1 true 0 3 3 (-1) 9 false = true := rfl
private theorem leaf_1_15_5 : checkCycles 1 11 1 1 true 9 (-3) (-3) 2 9 true = true := rfl
private theorem leaf_1_15_6 : checkCycles 1 11 0 0 false (-3) 2 6 (-3) 3 false = true := rfl
private theorem node_1_15_7 : checkCycles 1 12 0 0 false 3 (-1) (-3) 2 3 true = true :=
  checkCycles_branch 1 10 0 0 false 3 (-1) (-3) 2 3 true
    (fun _ _ => leaf_1_15_5)
    (fun _ => leaf_1_15_6)
private theorem node_1_15_8 : checkCycles 1 13 2 0 false 0 1 3 (-1) 3 false = true :=
  checkCycles_branch 1 11 2 0 false 0 1 3 (-1) 3 false
    (fun _ _ => leaf_1_15_4)
    (fun _ => node_1_15_7)
private theorem ml_1_15 : checkML 1 15 = true :=
  checkML_of_checkCycles (m0 := 1) (L := 15) (rem := 13) (p3 := 3) (by omega) rfl rfl node_1_15_8
private theorem leaf_2_15_9 : checkCycles 2 11 3 1 true 0 3 9 (-1) 27 false = true := rfl
private theorem leaf_2_15_10 : checkCycles 2 10 1 1 true 27 (-3) (-9) 2 27 true = true := rfl
private theorem leaf_2_15_11 : checkCycles 2 10 0 0 false (-9) 2 18 (-3) 9 false = true := rfl
private theorem node_2_15_12 : checkCycles 2 11 0 0 false 9 (-1) (-9) 2 9 true = true :=
  checkCycles_branch 2 9 0 0 false 9 (-1) (-9) 2 9 true
    (fun _ _ => leaf_2_15_10)
    (fun _ => leaf_2_15_11)
private theorem node_2_15_13 : checkCycles 2 12 2 0 false 0 1 9 (-1) 9 false = true :=
  checkCycles_branch 2 10 2 0 false 0 1 9 (-1) 9 false
    (fun _ _ => leaf_2_15_9)
    (fun _ => node_2_15_12)
private theorem ml_2_15 : checkML 2 15 = true :=
  checkML_of_checkCycles (m0 := 2) (L := 15) (rem := 12) (p3 := 9) (by omega) rfl rfl node_2_15_13
private theorem ml_3_15 : checkML 3 15 = true := rfl
private theorem ml_4_15 : checkML 4 15 = true := rfl
private theorem ml_5_15 : checkML 5 15 = true := rfl
private theorem ml_6_15 : checkML 6 15 = true := rfl
private theorem ml_7_15 : checkML 7 15 = true := rfl
private theorem ml_8_15 : checkML 8 15 = true := rfl
private theorem ml_9_15 : checkML 9 15 = true := rfl
private theorem ml_10_15 : checkML 10 15 = true := rfl
private theorem ml_11_15 : checkML 11 15 = true := rfl
private theorem ml_12_15 : checkML 12 15 = true := rfl
private theorem leaf_1_16_14 : checkCycles 1 13 3 1 true 0 3 3 (-1) 9 false = true := rfl
private theorem leaf_1_16_15 : checkCycles 1 12 1 1 true 9 (-3) (-3) 2 9 true = true := rfl
private theorem leaf_1_16_16 : checkCycles 1 11 1 1 true (-9) 6 6 (-3) 9 false = true := rfl
private theorem leaf_1_16_17 : checkCycles 1 11 0 0 false 6 (-3) (-9) 5 3 true = true := rfl
private theorem node_1_16_18 : checkCycles 1 12 0 0 false (-3) 2 6 (-3) 3 false = true :=
  checkCycles_branch 1 10 0 0 false (-3) 2 6 (-3) 3 false
    (fun _ _ => leaf_1_16_16)
    (fun _ => leaf_1_16_17)
private theorem node_1_16_19 : checkCycles 1 13 0 0 false 3 (-1) (-3) 2 3 true = true :=
  checkCycles_branch 1 11 0 0 false 3 (-1) (-3) 2 3 true
    (fun _ _ => leaf_1_16_15)
    (fun _ => node_1_16_18)
private theorem node_1_16_20 : checkCycles 1 14 2 0 false 0 1 3 (-1) 3 false = true :=
  checkCycles_branch 1 12 2 0 false 0 1 3 (-1) 3 false
    (fun _ _ => leaf_1_16_14)
    (fun _ => node_1_16_19)
private theorem ml_1_16 : checkML 1 16 = true :=
  checkML_of_checkCycles (m0 := 1) (L := 16) (rem := 14) (p3 := 3) (by omega) rfl rfl node_1_16_20
private theorem leaf_2_16_21 : checkCycles 2 12 3 1 true 0 3 9 (-1) 27 false = true := rfl
private theorem leaf_2_16_22 : checkCycles 2 11 1 1 true 27 (-3) (-9) 2 27 true = true := rfl
private theorem leaf_2_16_23 : checkCycles 2 10 1 1 true (-27) 6 18 (-3) 27 false = true := rfl
private theorem leaf_2_16_24 : checkCycles 2 10 0 0 false 18 (-3) (-27) 5 9 true = true := rfl
private theorem node_2_16_25 : checkCycles 2 11 0 0 false (-9) 2 18 (-3) 9 false = true :=
  checkCycles_branch 2 9 0 0 false (-9) 2 18 (-3) 9 false
    (fun _ _ => leaf_2_16_23)
    (fun _ => leaf_2_16_24)
private theorem node_2_16_26 : checkCycles 2 12 0 0 false 9 (-1) (-9) 2 9 true = true :=
  checkCycles_branch 2 10 0 0 false 9 (-1) (-9) 2 9 true
    (fun _ _ => leaf_2_16_22)
    (fun _ => node_2_16_25)
private theorem node_2_16_27 : checkCycles 2 13 2 0 false 0 1 9 (-1) 9 false = true :=
  checkCycles_branch 2 11 2 0 false 0 1 9 (-1) 9 false
    (fun _ _ => leaf_2_16_21)
    (fun _ => node_2_16_26)
private theorem ml_2_16 : checkML 2 16 = true :=
  checkML_of_checkCycles (m0 := 2) (L := 16) (rem := 13) (p3 := 9) (by omega) rfl rfl node_2_16_27
private theorem leaf_3_16_28 : checkCycles 3 11 3 1 true 0 3 27 (-1) 81 false = true := rfl
private theorem leaf_3_16_29 : checkCycles 3 10 1 1 true 81 (-3) (-27) 2 81 true = true := rfl
private theorem leaf_3_16_30 : checkCycles 3 10 0 0 false (-27) 2 54 (-3) 27 false = true := rfl
private theorem node_3_16_31 : checkCycles 3 11 0 0 false 27 (-1) (-27) 2 27 true = true :=
  checkCycles_branch 3 9 0 0 false 27 (-1) (-27) 2 27 true
    (fun _ _ => leaf_3_16_29)
    (fun _ => leaf_3_16_30)
private theorem node_3_16_32 : checkCycles 3 12 2 0 false 0 1 27 (-1) 27 false = true :=
  checkCycles_branch 3 10 2 0 false 0 1 27 (-1) 27 false
    (fun _ _ => leaf_3_16_28)
    (fun _ => node_3_16_31)
private theorem ml_3_16 : checkML 3 16 = true :=
  checkML_of_checkCycles (m0 := 3) (L := 16) (rem := 12) (p3 := 27) (by omega) rfl rfl node_3_16_32
private theorem leaf_4_16_33 : checkCycles 4 10 3 1 true 0 3 81 (-1) 243 false = true := rfl
private theorem leaf_4_16_34 : checkCycles 4 10 0 0 false 81 (-1) (-81) 2 81 true = true := rfl
private theorem node_4_16_35 : checkCycles 4 11 2 0 false 0 1 81 (-1) 81 false = true :=
  checkCycles_branch 4 9 2 0 false 0 1 81 (-1) 81 false
    (fun _ _ => leaf_4_16_33)
    (fun _ => leaf_4_16_34)
private theorem ml_4_16 : checkML 4 16 = true :=
  checkML_of_checkCycles (m0 := 4) (L := 16) (rem := 11) (p3 := 81) (by omega) rfl rfl node_4_16_35
private theorem ml_5_16 : checkML 5 16 = true := rfl
private theorem ml_6_16 : checkML 6 16 = true := rfl
private theorem ml_7_16 : checkML 7 16 = true := rfl
private theorem ml_8_16 : checkML 8 16 = true := rfl
private theorem ml_9_16 : checkML 9 16 = true := rfl
private theorem ml_10_16 : checkML 10 16 = true := rfl
private theorem ml_11_16 : checkML 11 16 = true := rfl
private theorem ml_12_16 : checkML 12 16 = true := rfl
private theorem ml_13_16 : checkML 13 16 = true := rfl

theorem cycleShard01_ok (m0 L : Nat) (hm : 1 ≤ m0) (hlo : m0 + 3 ≤ L) (hhi : L ≤ 16) :
    checkML m0 L = true := by
  if hL : L = 4 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_4 else
    omega
  else
  if hL : L = 5 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_5 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_5 else
    omega
  else
  if hL : L = 6 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_6 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_6 else
    if hm0 : m0 = 3 then subst hm0; exact ml_3_6 else
    omega
  else
  if hL : L = 7 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_7 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_7 else
    if hm0 : m0 = 3 then subst hm0; exact ml_3_7 else
    if hm0 : m0 = 4 then subst hm0; exact ml_4_7 else
    omega
  else
  if hL : L = 8 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_8 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_8 else
    if hm0 : m0 = 3 then subst hm0; exact ml_3_8 else
    if hm0 : m0 = 4 then subst hm0; exact ml_4_8 else
    if hm0 : m0 = 5 then subst hm0; exact ml_5_8 else
    omega
  else
  if hL : L = 9 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_9 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_9 else
    if hm0 : m0 = 3 then subst hm0; exact ml_3_9 else
    if hm0 : m0 = 4 then subst hm0; exact ml_4_9 else
    if hm0 : m0 = 5 then subst hm0; exact ml_5_9 else
    if hm0 : m0 = 6 then subst hm0; exact ml_6_9 else
    omega
  else
  if hL : L = 10 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_10 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_10 else
    if hm0 : m0 = 3 then subst hm0; exact ml_3_10 else
    if hm0 : m0 = 4 then subst hm0; exact ml_4_10 else
    if hm0 : m0 = 5 then subst hm0; exact ml_5_10 else
    if hm0 : m0 = 6 then subst hm0; exact ml_6_10 else
    if hm0 : m0 = 7 then subst hm0; exact ml_7_10 else
    omega
  else
  if hL : L = 11 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_11 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_11 else
    if hm0 : m0 = 3 then subst hm0; exact ml_3_11 else
    if hm0 : m0 = 4 then subst hm0; exact ml_4_11 else
    if hm0 : m0 = 5 then subst hm0; exact ml_5_11 else
    if hm0 : m0 = 6 then subst hm0; exact ml_6_11 else
    if hm0 : m0 = 7 then subst hm0; exact ml_7_11 else
    if hm0 : m0 = 8 then subst hm0; exact ml_8_11 else
    omega
  else
  if hL : L = 12 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_12 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_12 else
    if hm0 : m0 = 3 then subst hm0; exact ml_3_12 else
    if hm0 : m0 = 4 then subst hm0; exact ml_4_12 else
    if hm0 : m0 = 5 then subst hm0; exact ml_5_12 else
    if hm0 : m0 = 6 then subst hm0; exact ml_6_12 else
    if hm0 : m0 = 7 then subst hm0; exact ml_7_12 else
    if hm0 : m0 = 8 then subst hm0; exact ml_8_12 else
    if hm0 : m0 = 9 then subst hm0; exact ml_9_12 else
    omega
  else
  if hL : L = 13 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_13 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_13 else
    if hm0 : m0 = 3 then subst hm0; exact ml_3_13 else
    if hm0 : m0 = 4 then subst hm0; exact ml_4_13 else
    if hm0 : m0 = 5 then subst hm0; exact ml_5_13 else
    if hm0 : m0 = 6 then subst hm0; exact ml_6_13 else
    if hm0 : m0 = 7 then subst hm0; exact ml_7_13 else
    if hm0 : m0 = 8 then subst hm0; exact ml_8_13 else
    if hm0 : m0 = 9 then subst hm0; exact ml_9_13 else
    if hm0 : m0 = 10 then subst hm0; exact ml_10_13 else
    omega
  else
  if hL : L = 14 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_14 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_14 else
    if hm0 : m0 = 3 then subst hm0; exact ml_3_14 else
    if hm0 : m0 = 4 then subst hm0; exact ml_4_14 else
    if hm0 : m0 = 5 then subst hm0; exact ml_5_14 else
    if hm0 : m0 = 6 then subst hm0; exact ml_6_14 else
    if hm0 : m0 = 7 then subst hm0; exact ml_7_14 else
    if hm0 : m0 = 8 then subst hm0; exact ml_8_14 else
    if hm0 : m0 = 9 then subst hm0; exact ml_9_14 else
    if hm0 : m0 = 10 then subst hm0; exact ml_10_14 else
    if hm0 : m0 = 11 then subst hm0; exact ml_11_14 else
    omega
  else
  if hL : L = 15 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_15 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_15 else
    if hm0 : m0 = 3 then subst hm0; exact ml_3_15 else
    if hm0 : m0 = 4 then subst hm0; exact ml_4_15 else
    if hm0 : m0 = 5 then subst hm0; exact ml_5_15 else
    if hm0 : m0 = 6 then subst hm0; exact ml_6_15 else
    if hm0 : m0 = 7 then subst hm0; exact ml_7_15 else
    if hm0 : m0 = 8 then subst hm0; exact ml_8_15 else
    if hm0 : m0 = 9 then subst hm0; exact ml_9_15 else
    if hm0 : m0 = 10 then subst hm0; exact ml_10_15 else
    if hm0 : m0 = 11 then subst hm0; exact ml_11_15 else
    if hm0 : m0 = 12 then subst hm0; exact ml_12_15 else
    omega
  else
  if hL : L = 16 then
    subst hL
    if hm0 : m0 = 1 then subst hm0; exact ml_1_16 else
    if hm0 : m0 = 2 then subst hm0; exact ml_2_16 else
    if hm0 : m0 = 3 then subst hm0; exact ml_3_16 else
    if hm0 : m0 = 4 then subst hm0; exact ml_4_16 else
    if hm0 : m0 = 5 then subst hm0; exact ml_5_16 else
    if hm0 : m0 = 6 then subst hm0; exact ml_6_16 else
    if hm0 : m0 = 7 then subst hm0; exact ml_7_16 else
    if hm0 : m0 = 8 then subst hm0; exact ml_8_16 else
    if hm0 : m0 = 9 then subst hm0; exact ml_9_16 else
    if hm0 : m0 = 10 then subst hm0; exact ml_10_16 else
    if hm0 : m0 = 11 then subst hm0; exact ml_11_16 else
    if hm0 : m0 = 12 then subst hm0; exact ml_12_16 else
    if hm0 : m0 = 13 then subst hm0; exact ml_13_16 else
    omega
  else
  omega

end TripleOrFlip
