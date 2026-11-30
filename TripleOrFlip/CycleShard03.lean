/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.CycleChecker

/-!
# Pure-Kernel Cycle-Exclusion Certificate Shard `CycleShard03` (L = 18)

Init-only certificate shard (zero Mathlib imports, zero `set_option`, zero `native_decide`).
Each `rfl` leaf theorem verifies at most 150 candidate matrix leaves in its own declaration.
-/

@[expose] public section

namespace TripleOrFlip

private theorem leaf_1_18_1 : checkCycles 1 13 3 1 true 9 (-3) (-3) 4 27 true = true := rfl
private theorem leaf_1_18_2 : checkCycles 1 11 1 1 true 18 (-15) (-9) 9 27 true = true := rfl
private theorem leaf_1_18_3 : checkCycles 1 11 0 0 true (-9) 9 15 (-14) 9 false = true := rfl
private theorem node_1_18_4 : checkCycles 1 12 0 0 true 6 (-5) (-9) 9 9 true = true :=
  checkCycles_branch 1 10 0 0 true 6 (-5) (-9) 9 9 true
    (fun _ _ => leaf_1_18_2)
    (fun _ => leaf_1_18_3)
private theorem node_1_18_5 : checkCycles 1 13 5 0 true (-3) 4 6 (-5) 9 false = true :=
  checkCycles_branch 1 11 5 0 true (-3) 4 6 (-5) 9 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_1_18_4)
private theorem node_1_18_6 : checkCycles 1 14 4 0 true 3 (-1) (-3) 4 9 true = true :=
  checkCycles_branch 1 12 4 0 true 3 (-1) (-3) 4 9 true
    (fun _ _ => leaf_1_18_1)
    (fun _ => node_1_18_5)
private theorem node_1_18_7 : checkCycles 1 15 3 1 true 0 3 3 (-1) 9 false = true :=
  checkCycles_branch 1 13 3 1 true 0 3 3 (-1) 9 false
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_18_6)
private theorem leaf_1_18_8 : checkCycles 1 12 3 1 true (-9) 6 12 (-5) 27 false = true := rfl
private theorem leaf_1_18_9 : checkCycles 1 11 1 1 true 36 (-15) (-15) 7 27 true = true := rfl
private theorem leaf_1_18_10 : checkCycles 1 11 0 0 true (-15) 7 27 (-12) 9 false = true := rfl
private theorem node_1_18_11 : checkCycles 1 12 0 0 true 12 (-5) (-15) 7 9 true = true :=
  checkCycles_branch 1 10 0 0 true 12 (-5) (-15) 7 9 true
    (fun _ _ => leaf_1_18_9)
    (fun _ => leaf_1_18_10)
private theorem node_1_18_12 : checkCycles 1 13 2 0 true (-3) 2 12 (-5) 9 false = true :=
  checkCycles_branch 1 11 2 0 true (-3) 2 12 (-5) 9 false
    (fun _ _ => leaf_1_18_8)
    (fun _ => node_1_18_11)
private theorem node_1_18_13 : checkCycles 1 14 1 1 true 9 (-3) (-3) 2 9 true = true :=
  checkCycles_branch 1 12 1 1 true 9 (-3) (-3) 2 9 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_18_12)
private theorem leaf_1_18_14 : checkCycles 1 11 3 1 true 18 (-9) (-15) 9 27 true = true := rfl
private theorem leaf_1_18_15 : checkCycles 1 11 0 0 true (-15) 9 21 (-12) 9 false = true := rfl
private theorem node_1_18_16 : checkCycles 1 12 2 0 true 6 (-3) (-15) 9 9 true = true :=
  checkCycles_branch 1 10 2 0 true 6 (-3) (-15) 9 9 true
    (fun _ _ => leaf_1_18_14)
    (fun _ => leaf_1_18_15)
private theorem node_1_18_17 : checkCycles 1 13 1 1 true (-9) 6 6 (-3) 9 false = true :=
  checkCycles_branch 1 11 1 1 true (-9) 6 6 (-3) 9 false
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_18_16)
private theorem leaf_1_18_18 : checkCycles 1 12 1 1 true 18 (-9) (-9) 5 9 true = true := rfl
private theorem leaf_1_18_19 : checkCycles 1 11 1 1 true (-27) 15 15 (-8) 9 false = true := rfl
private theorem leaf_1_18_20 : checkCycles 1 11 0 0 false 15 (-8) (-24) 13 3 true = true := rfl
private theorem node_1_18_21 : checkCycles 1 12 0 0 false (-9) 5 15 (-8) 3 false = true :=
  checkCycles_branch 1 10 0 0 false (-9) 5 15 (-8) 3 false
    (fun _ _ => leaf_1_18_19)
    (fun _ => leaf_1_18_20)
private theorem node_1_18_22 : checkCycles 1 13 0 0 false 6 (-3) (-9) 5 3 true = true :=
  checkCycles_branch 1 11 0 0 false 6 (-3) (-9) 5 3 true
    (fun _ _ => leaf_1_18_18)
    (fun _ => node_1_18_21)
private theorem node_1_18_23 : checkCycles 1 14 0 0 false (-3) 2 6 (-3) 3 false = true :=
  checkCycles_branch 1 12 0 0 false (-3) 2 6 (-3) 3 false
    (fun _ _ => node_1_18_17)
    (fun _ => node_1_18_22)
private theorem node_1_18_24 : checkCycles 1 15 0 0 false 3 (-1) (-3) 2 3 true = true :=
  checkCycles_branch 1 13 0 0 false 3 (-1) (-3) 2 3 true
    (fun _ _ => node_1_18_13)
    (fun _ => node_1_18_23)
private theorem node_1_18_25 : checkCycles 1 16 2 0 false 0 1 3 (-1) 3 false = true :=
  checkCycles_branch 1 14 2 0 false 0 1 3 (-1) 3 false
    (fun _ _ => node_1_18_7)
    (fun _ => node_1_18_24)
private theorem ml_1_18 : checkML 1 18 = true :=
  checkML_of_checkCycles (m0 := 1) (L := 18) (rem := 16) (p3 := 3) (by omega) rfl rfl node_1_18_25
private theorem leaf_2_18_26 : checkCycles 2 12 3 1 true 27 (-3) (-9) 4 81 true = true := rfl
private theorem leaf_2_18_27 : checkCycles 2 10 1 1 true 54 (-15) (-27) 9 81 true = true := rfl
private theorem leaf_2_18_28 : checkCycles 2 10 0 0 true (-27) 9 45 (-14) 27 false = true := rfl
private theorem node_2_18_29 : checkCycles 2 11 0 0 true 18 (-5) (-27) 9 27 true = true :=
  checkCycles_branch 2 9 0 0 true 18 (-5) (-27) 9 27 true
    (fun _ _ => leaf_2_18_27)
    (fun _ => leaf_2_18_28)
private theorem node_2_18_30 : checkCycles 2 12 5 0 true (-9) 4 18 (-5) 27 false = true :=
  checkCycles_branch 2 10 5 0 true (-9) 4 18 (-5) 27 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_2_18_29)
private theorem node_2_18_31 : checkCycles 2 13 4 0 true 9 (-1) (-9) 4 27 true = true :=
  checkCycles_branch 2 11 4 0 true 9 (-1) (-9) 4 27 true
    (fun _ _ => leaf_2_18_26)
    (fun _ => node_2_18_30)
private theorem node_2_18_32 : checkCycles 2 14 3 1 true 0 3 9 (-1) 27 false = true :=
  checkCycles_branch 2 12 3 1 true 0 3 9 (-1) 27 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_2_18_31)
private theorem leaf_2_18_33 : checkCycles 2 12 1 2 true 81 (-9) (-9) 2 81 true = true := rfl
private theorem leaf_2_18_34 : checkCycles 2 11 3 1 true (-27) 6 36 (-5) 81 false = true := rfl
private theorem leaf_2_18_35 : checkCycles 2 10 1 1 true 108 (-15) (-45) 7 81 true = true := rfl
private theorem leaf_2_18_36 : checkCycles 2 10 0 0 true (-45) 7 81 (-12) 27 false = true := rfl
private theorem node_2_18_37 : checkCycles 2 11 0 0 true 36 (-5) (-45) 7 27 true = true :=
  checkCycles_branch 2 9 0 0 true 36 (-5) (-45) 7 27 true
    (fun _ _ => leaf_2_18_35)
    (fun _ => leaf_2_18_36)
private theorem node_2_18_38 : checkCycles 2 12 2 0 true (-9) 2 36 (-5) 27 false = true :=
  checkCycles_branch 2 10 2 0 true (-9) 2 36 (-5) 27 false
    (fun _ _ => leaf_2_18_34)
    (fun _ => node_2_18_37)
private theorem node_2_18_39 : checkCycles 2 13 1 1 true 27 (-3) (-9) 2 27 true = true :=
  checkCycles_branch 2 11 1 1 true 27 (-3) (-9) 2 27 true
    (fun _ _ => leaf_2_18_33)
    (fun _ => node_2_18_38)
private theorem leaf_2_18_40 : checkCycles 2 11 1 2 true (-81) 18 18 (-3) 81 false = true := rfl
private theorem leaf_2_18_41 : checkCycles 2 11 2 0 true 18 (-3) (-45) 9 27 true = true := rfl
private theorem node_2_18_42 : checkCycles 2 12 1 1 true (-27) 6 18 (-3) 27 false = true :=
  checkCycles_branch 2 10 1 1 true (-27) 6 18 (-3) 27 false
    (fun _ _ => leaf_2_18_40)
    (fun _ => leaf_2_18_41)
private theorem leaf_2_18_43 : checkCycles 2 11 1 1 true 54 (-9) (-27) 5 27 true = true := rfl
private theorem leaf_2_18_44 : checkCycles 2 10 1 1 true (-81) 15 45 (-8) 27 false = true := rfl
private theorem leaf_2_18_45 : checkCycles 2 10 0 0 false 45 (-8) (-72) 13 9 true = true := rfl
private theorem node_2_18_46 : checkCycles 2 11 0 0 false (-27) 5 45 (-8) 9 false = true :=
  checkCycles_branch 2 9 0 0 false (-27) 5 45 (-8) 9 false
    (fun _ _ => leaf_2_18_44)
    (fun _ => leaf_2_18_45)
private theorem node_2_18_47 : checkCycles 2 12 0 0 false 18 (-3) (-27) 5 9 true = true :=
  checkCycles_branch 2 10 0 0 false 18 (-3) (-27) 5 9 true
    (fun _ _ => leaf_2_18_43)
    (fun _ => node_2_18_46)
private theorem node_2_18_48 : checkCycles 2 13 0 0 false (-9) 2 18 (-3) 9 false = true :=
  checkCycles_branch 2 11 0 0 false (-9) 2 18 (-3) 9 false
    (fun _ _ => node_2_18_42)
    (fun _ => node_2_18_47)
private theorem node_2_18_49 : checkCycles 2 14 0 0 false 9 (-1) (-9) 2 9 true = true :=
  checkCycles_branch 2 12 0 0 false 9 (-1) (-9) 2 9 true
    (fun _ _ => node_2_18_39)
    (fun _ => node_2_18_48)
private theorem node_2_18_50 : checkCycles 2 15 2 0 false 0 1 9 (-1) 9 false = true :=
  checkCycles_branch 2 13 2 0 false 0 1 9 (-1) 9 false
    (fun _ _ => node_2_18_32)
    (fun _ => node_2_18_49)
private theorem ml_2_18 : checkML 2 18 = true :=
  checkML_of_checkCycles (m0 := 2) (L := 18) (rem := 15) (p3 := 9) (by omega) rfl rfl node_2_18_50
private theorem leaf_3_18_51 : checkCycles 3 11 3 1 true 81 (-3) (-27) 4 243 true = true := rfl
private theorem leaf_3_18_52 : checkCycles 3 11 5 0 true (-27) 4 54 (-5) 81 false = true := rfl
private theorem node_3_18_53 : checkCycles 3 12 4 0 true 27 (-1) (-27) 4 81 true = true :=
  checkCycles_branch 3 10 4 0 true 27 (-1) (-27) 4 81 true
    (fun _ _ => leaf_3_18_51)
    (fun _ => leaf_3_18_52)
private theorem node_3_18_54 : checkCycles 3 13 3 1 true 0 3 27 (-1) 81 false = true :=
  checkCycles_branch 3 11 3 1 true 0 3 27 (-1) 81 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_3_18_53)
private theorem leaf_3_18_55 : checkCycles 3 11 1 2 true 243 (-9) (-27) 2 243 true = true := rfl
private theorem leaf_3_18_56 : checkCycles 3 11 2 0 true (-27) 2 108 (-5) 81 false = true := rfl
private theorem node_3_18_57 : checkCycles 3 12 1 1 true 81 (-3) (-27) 2 81 true = true :=
  checkCycles_branch 3 10 1 1 true 81 (-3) (-27) 2 81 true
    (fun _ _ => leaf_3_18_55)
    (fun _ => leaf_3_18_56)
private theorem leaf_3_18_58 : checkCycles 3 10 1 2 true (-243) 18 54 (-3) 243 false = true := rfl
private theorem leaf_3_18_59 : checkCycles 3 10 2 0 true 54 (-3) (-135) 9 81 true = true := rfl
private theorem node_3_18_60 : checkCycles 3 11 1 1 true (-81) 6 54 (-3) 81 false = true :=
  checkCycles_branch 3 9 1 1 true (-81) 6 54 (-3) 81 false
    (fun _ _ => leaf_3_18_58)
    (fun _ => leaf_3_18_59)
private theorem leaf_3_18_61 : checkCycles 3 10 1 1 true 162 (-9) (-81) 5 81 true = true := rfl
private theorem leaf_3_18_62 : checkCycles 3 10 0 0 false (-81) 5 135 (-8) 27 false = true := rfl
private theorem node_3_18_63 : checkCycles 3 11 0 0 false 54 (-3) (-81) 5 27 true = true :=
  checkCycles_branch 3 9 0 0 false 54 (-3) (-81) 5 27 true
    (fun _ _ => leaf_3_18_61)
    (fun _ => leaf_3_18_62)
private theorem node_3_18_64 : checkCycles 3 12 0 0 false (-27) 2 54 (-3) 27 false = true :=
  checkCycles_branch 3 10 0 0 false (-27) 2 54 (-3) 27 false
    (fun _ _ => node_3_18_60)
    (fun _ => node_3_18_63)
private theorem node_3_18_65 : checkCycles 3 13 0 0 false 27 (-1) (-27) 2 27 true = true :=
  checkCycles_branch 3 11 0 0 false 27 (-1) (-27) 2 27 true
    (fun _ _ => node_3_18_57)
    (fun _ => node_3_18_64)
private theorem node_3_18_66 : checkCycles 3 14 2 0 false 0 1 27 (-1) 27 false = true :=
  checkCycles_branch 3 12 2 0 false 0 1 27 (-1) 27 false
    (fun _ _ => node_3_18_54)
    (fun _ => node_3_18_65)
private theorem ml_3_18 : checkML 3 18 = true :=
  checkML_of_checkCycles (m0 := 3) (L := 18) (rem := 14) (p3 := 27) (by omega) rfl rfl node_3_18_66
private theorem leaf_4_18_67 : checkCycles 4 12 3 1 true 0 3 81 (-1) 243 false = true := rfl
private theorem leaf_4_18_68 : checkCycles 4 10 1 2 true 729 (-9) (-81) 2 729 true = true := rfl
private theorem leaf_4_18_69 : checkCycles 4 10 2 0 true (-81) 2 324 (-5) 243 false = true := rfl
private theorem node_4_18_70 : checkCycles 4 11 1 1 true 243 (-3) (-81) 2 243 true = true :=
  checkCycles_branch 4 9 1 1 true 243 (-3) (-81) 2 243 true
    (fun _ _ => leaf_4_18_68)
    (fun _ => leaf_4_18_69)
private theorem leaf_4_18_71 : checkCycles 4 10 1 1 true (-243) 6 162 (-3) 243 false = true := rfl
private theorem leaf_4_18_72 : checkCycles 4 10 0 0 false 162 (-3) (-243) 5 81 true = true := rfl
private theorem node_4_18_73 : checkCycles 4 11 0 0 false (-81) 2 162 (-3) 81 false = true :=
  checkCycles_branch 4 9 0 0 false (-81) 2 162 (-3) 81 false
    (fun _ _ => leaf_4_18_71)
    (fun _ => leaf_4_18_72)
private theorem node_4_18_74 : checkCycles 4 12 0 0 false 81 (-1) (-81) 2 81 true = true :=
  checkCycles_branch 4 10 0 0 false 81 (-1) (-81) 2 81 true
    (fun _ _ => node_4_18_70)
    (fun _ => node_4_18_73)
private theorem node_4_18_75 : checkCycles 4 13 2 0 false 0 1 81 (-1) 81 false = true :=
  checkCycles_branch 4 11 2 0 false 0 1 81 (-1) 81 false
    (fun _ _ => leaf_4_18_67)
    (fun _ => node_4_18_74)
private theorem ml_4_18 : checkML 4 18 = true :=
  checkML_of_checkCycles (m0 := 4) (L := 18) (rem := 13) (p3 := 81) (by omega) rfl rfl node_4_18_75
private theorem leaf_5_18_76 : checkCycles 5 11 3 1 true 0 3 243 (-1) 729 false = true := rfl
private theorem leaf_5_18_77 : checkCycles 5 10 1 1 true 729 (-3) (-243) 2 729 true = true := rfl
private theorem leaf_5_18_78 : checkCycles 5 10 0 0 false (-243) 2 486 (-3) 243 false = true := rfl
private theorem node_5_18_79 : checkCycles 5 11 0 0 false 243 (-1) (-243) 2 243 true = true :=
  checkCycles_branch 5 9 0 0 false 243 (-1) (-243) 2 243 true
    (fun _ _ => leaf_5_18_77)
    (fun _ => leaf_5_18_78)
private theorem node_5_18_80 : checkCycles 5 12 2 0 false 0 1 243 (-1) 243 false = true :=
  checkCycles_branch 5 10 2 0 false 0 1 243 (-1) 243 false
    (fun _ _ => leaf_5_18_76)
    (fun _ => node_5_18_79)
private theorem ml_5_18 : checkML 5 18 = true :=
  checkML_of_checkCycles (m0 := 5) (L := 18) (rem := 12) (p3 := 243) (by omega) rfl rfl node_5_18_80
private theorem leaf_6_18_81 : checkCycles 6 10 3 1 true 0 3 729 (-1) 2187 false = true := rfl
private theorem leaf_6_18_82 : checkCycles 6 10 0 0 false 729 (-1) (-729) 2 729 true = true := rfl
private theorem node_6_18_83 : checkCycles 6 11 2 0 false 0 1 729 (-1) 729 false = true :=
  checkCycles_branch 6 9 2 0 false 0 1 729 (-1) 729 false
    (fun _ _ => leaf_6_18_81)
    (fun _ => leaf_6_18_82)
private theorem ml_6_18 : checkML 6 18 = true :=
  checkML_of_checkCycles (m0 := 6) (L := 18) (rem := 11) (p3 := 729) (by omega) rfl rfl node_6_18_83
private theorem ml_7_18 : checkML 7 18 = true := rfl
private theorem ml_8_18 : checkML 8 18 = true := rfl
private theorem ml_9_18 : checkML 9 18 = true := rfl
private theorem ml_10_18 : checkML 10 18 = true := rfl
private theorem ml_11_18 : checkML 11 18 = true := rfl
private theorem ml_12_18 : checkML 12 18 = true := rfl
private theorem ml_13_18 : checkML 13 18 = true := rfl
private theorem ml_14_18 : checkML 14 18 = true := rfl
private theorem ml_15_18 : checkML 15 18 = true := rfl

theorem cycleShard03_ok (m0 : Nat) (hm : 1 ≤ m0) (hhi : m0 + 3 ≤ 18) :
    checkML m0 18 = true := by
  if hm0 : m0 = 1 then subst hm0; exact ml_1_18 else
  if hm0 : m0 = 2 then subst hm0; exact ml_2_18 else
  if hm0 : m0 = 3 then subst hm0; exact ml_3_18 else
  if hm0 : m0 = 4 then subst hm0; exact ml_4_18 else
  if hm0 : m0 = 5 then subst hm0; exact ml_5_18 else
  if hm0 : m0 = 6 then subst hm0; exact ml_6_18 else
  if hm0 : m0 = 7 then subst hm0; exact ml_7_18 else
  if hm0 : m0 = 8 then subst hm0; exact ml_8_18 else
  if hm0 : m0 = 9 then subst hm0; exact ml_9_18 else
  if hm0 : m0 = 10 then subst hm0; exact ml_10_18 else
  if hm0 : m0 = 11 then subst hm0; exact ml_11_18 else
  if hm0 : m0 = 12 then subst hm0; exact ml_12_18 else
  if hm0 : m0 = 13 then subst hm0; exact ml_13_18 else
  if hm0 : m0 = 14 then subst hm0; exact ml_14_18 else
  if hm0 : m0 = 15 then subst hm0; exact ml_15_18 else
  omega

end TripleOrFlip
