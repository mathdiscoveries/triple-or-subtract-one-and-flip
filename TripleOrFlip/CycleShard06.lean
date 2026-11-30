/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.CycleChecker

/-!
# Pure-Kernel Cycle-Exclusion Certificate Shard `CycleShard06` (L = 20, m0 ∈ [3, 17])

Init-only certificate shard (zero Mathlib imports, zero `set_option`, zero `native_decide`).
Each `rfl` leaf theorem verifies at most 150 candidate matrix leaves in its own declaration.
-/

@[expose] public section

namespace TripleOrFlip

private theorem leaf_3_20_1 : checkCycles 3 11 3 1 true (-81) 12 108 (-7) 729 false = true := rfl
private theorem leaf_3_20_2 : checkCycles 3 11 5 0 true 108 (-7) (-135) 11 243 true = true := rfl
private theorem node_3_20_3 : checkCycles 3 12 4 0 true (-27) 4 108 (-7) 243 false = true :=
  checkCycles_branch 3 10 4 0 true (-27) 4 108 (-7) 243 false
    (fun _ _ => leaf_3_20_1)
    (fun _ => leaf_3_20_2)
private theorem node_3_20_4 : checkCycles 3 13 3 1 true 81 (-3) (-27) 4 243 true = true :=
  checkCycles_branch 3 11 3 1 true 81 (-3) (-27) 4 243 true
    (fun _ h => absurd h (by decide))
    (fun _ => node_3_20_3)
private theorem leaf_3_20_5 : checkCycles 3 10 1 2 true 486 (-45) (-81) 9 729 true = true := rfl
private theorem leaf_3_20_6 : checkCycles 3 10 2 0 true (-81) 9 243 (-24) 243 false = true := rfl
private theorem node_3_20_7 : checkCycles 3 11 1 1 true 162 (-15) (-81) 9 243 true = true :=
  checkCycles_branch 3 9 1 1 true 162 (-15) (-81) 9 243 true
    (fun _ _ => leaf_3_20_5)
    (fun _ => leaf_3_20_6)
private theorem leaf_3_20_8 : checkCycles 3 10 1 1 true (-243) 27 135 (-14) 243 false = true := rfl
private theorem leaf_3_20_9 : checkCycles 3 10 0 0 true 135 (-14) (-216) 23 81 true = true := rfl
private theorem node_3_20_10 : checkCycles 3 11 0 0 true (-81) 9 135 (-14) 81 false = true :=
  checkCycles_branch 3 9 0 0 true (-81) 9 135 (-14) 81 false
    (fun _ _ => leaf_3_20_8)
    (fun _ => leaf_3_20_9)
private theorem node_3_20_11 : checkCycles 3 12 0 0 true 54 (-5) (-81) 9 81 true = true :=
  checkCycles_branch 3 10 0 0 true 54 (-5) (-81) 9 81 true
    (fun _ _ => node_3_20_7)
    (fun _ => node_3_20_10)
private theorem node_3_20_12 : checkCycles 3 13 5 0 true (-27) 4 54 (-5) 81 false = true :=
  checkCycles_branch 3 11 5 0 true (-27) 4 54 (-5) 81 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_3_20_11)
private theorem node_3_20_13 : checkCycles 3 14 4 0 true 27 (-1) (-27) 4 81 true = true :=
  checkCycles_branch 3 12 4 0 true 27 (-1) (-27) 4 81 true
    (fun _ _ => node_3_20_4)
    (fun _ => node_3_20_12)
private theorem node_3_20_14 : checkCycles 3 15 3 1 true 0 3 27 (-1) 81 false = true :=
  checkCycles_branch 3 13 3 1 true 0 3 27 (-1) 81 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_3_20_13)
private theorem leaf_3_20_15 : checkCycles 3 12 1 3 true 729 (-27) (-27) 2 729 true = true := rfl
private theorem leaf_3_20_16 : checkCycles 3 11 3 1 true (-81) 6 270 (-11) 729 false = true := rfl
private theorem leaf_3_20_17 : checkCycles 3 10 1 1 true 810 (-33) (-297) 13 729 true = true := rfl
private theorem leaf_3_20_18 : checkCycles 3 10 0 0 true (-297) 13 567 (-24) 243 false = true := rfl
private theorem node_3_20_19 : checkCycles 3 11 0 0 true 270 (-11) (-297) 13 243 true = true :=
  checkCycles_branch 3 9 0 0 true 270 (-11) (-297) 13 243 true
    (fun _ _ => leaf_3_20_17)
    (fun _ => leaf_3_20_18)
private theorem node_3_20_20 : checkCycles 3 12 2 0 true (-27) 2 270 (-11) 243 false = true :=
  checkCycles_branch 3 10 2 0 true (-27) 2 270 (-11) 243 false
    (fun _ _ => leaf_3_20_16)
    (fun _ => node_3_20_19)
private theorem node_3_20_21 : checkCycles 3 13 1 2 true 243 (-9) (-27) 2 243 true = true :=
  checkCycles_branch 3 11 1 2 true 243 (-9) (-27) 2 243 true
    (fun _ _ => leaf_3_20_15)
    (fun _ => node_3_20_20)
private theorem leaf_3_20_22 : checkCycles 3 12 3 1 true (-81) 6 108 (-5) 243 false = true := rfl
private theorem leaf_3_20_23 : checkCycles 3 10 1 2 true 972 (-45) (-135) 7 729 true = true := rfl
private theorem leaf_3_20_24 : checkCycles 3 10 2 0 true (-135) 7 459 (-22) 243 false = true := rfl
private theorem node_3_20_25 : checkCycles 3 11 1 1 true 324 (-15) (-135) 7 243 true = true :=
  checkCycles_branch 3 9 1 1 true 324 (-15) (-135) 7 243 true
    (fun _ _ => leaf_3_20_23)
    (fun _ => leaf_3_20_24)
private theorem leaf_3_20_26 : checkCycles 3 10 1 1 true (-405) 21 243 (-12) 243 false = true := rfl
private theorem leaf_3_20_27 : checkCycles 3 10 0 0 true 243 (-12) (-378) 19 81 true = true := rfl
private theorem node_3_20_28 : checkCycles 3 11 0 0 true (-135) 7 243 (-12) 81 false = true :=
  checkCycles_branch 3 9 0 0 true (-135) 7 243 (-12) 81 false
    (fun _ _ => leaf_3_20_26)
    (fun _ => leaf_3_20_27)
private theorem node_3_20_29 : checkCycles 3 12 0 0 true 108 (-5) (-135) 7 81 true = true :=
  checkCycles_branch 3 10 0 0 true 108 (-5) (-135) 7 81 true
    (fun _ _ => node_3_20_25)
    (fun _ => node_3_20_28)
private theorem node_3_20_30 : checkCycles 3 13 2 0 true (-27) 2 108 (-5) 81 false = true :=
  checkCycles_branch 3 11 2 0 true (-27) 2 108 (-5) 81 false
    (fun _ _ => leaf_3_20_22)
    (fun _ => node_3_20_29)
private theorem node_3_20_31 : checkCycles 3 14 1 1 true 81 (-3) (-27) 2 81 true = true :=
  checkCycles_branch 3 12 1 1 true 81 (-3) (-27) 2 81 true
    (fun _ _ => node_3_20_21)
    (fun _ => node_3_20_30)
private theorem leaf_3_20_32 : checkCycles 3 11 1 3 true (-729) 54 54 (-3) 729 false = true := rfl
private theorem leaf_3_20_33 : checkCycles 3 11 2 0 true 54 (-3) (-297) 21 243 true = true := rfl
private theorem node_3_20_34 : checkCycles 3 12 1 2 true (-243) 18 54 (-3) 243 false = true :=
  checkCycles_branch 3 10 1 2 true (-243) 18 54 (-3) 243 false
    (fun _ _ => leaf_3_20_32)
    (fun _ => leaf_3_20_33)
private theorem leaf_3_20_35 : checkCycles 3 11 3 1 true 162 (-9) (-135) 9 243 true = true := rfl
private theorem leaf_3_20_36 : checkCycles 3 10 1 1 true (-405) 27 189 (-12) 243 false = true := rfl
private theorem leaf_3_20_37 : checkCycles 3 10 0 0 true 189 (-12) (-324) 21 81 true = true := rfl
private theorem node_3_20_38 : checkCycles 3 11 0 0 true (-135) 9 189 (-12) 81 false = true :=
  checkCycles_branch 3 9 0 0 true (-135) 9 189 (-12) 81 false
    (fun _ _ => leaf_3_20_36)
    (fun _ => leaf_3_20_37)
private theorem node_3_20_39 : checkCycles 3 12 2 0 true 54 (-3) (-135) 9 81 true = true :=
  checkCycles_branch 3 10 2 0 true 54 (-3) (-135) 9 81 true
    (fun _ _ => leaf_3_20_35)
    (fun _ => node_3_20_38)
private theorem node_3_20_40 : checkCycles 3 13 1 1 true (-81) 6 54 (-3) 81 false = true :=
  checkCycles_branch 3 11 1 1 true (-81) 6 54 (-3) 81 false
    (fun _ _ => node_3_20_34)
    (fun _ => node_3_20_39)
private theorem leaf_3_20_41 : checkCycles 3 11 1 2 true 486 (-27) (-81) 5 243 true = true := rfl
private theorem leaf_3_20_42 : checkCycles 3 11 2 0 true (-81) 5 243 (-14) 81 false = true := rfl
private theorem node_3_20_43 : checkCycles 3 12 1 1 true 162 (-9) (-81) 5 81 true = true :=
  checkCycles_branch 3 10 1 1 true 162 (-9) (-81) 5 81 true
    (fun _ _ => leaf_3_20_41)
    (fun _ => leaf_3_20_42)
private theorem leaf_3_20_44 : checkCycles 3 10 1 2 true (-729) 45 135 (-8) 243 false = true := rfl
private theorem leaf_3_20_45 : checkCycles 3 10 2 0 true 135 (-8) (-378) 23 81 true = true := rfl
private theorem node_3_20_46 : checkCycles 3 11 1 1 true (-243) 15 135 (-8) 81 false = true :=
  checkCycles_branch 3 9 1 1 true (-243) 15 135 (-8) 81 false
    (fun _ _ => leaf_3_20_44)
    (fun _ => leaf_3_20_45)
private theorem leaf_3_20_47 : checkCycles 3 10 1 1 true 405 (-24) (-216) 13 81 true = true := rfl
private theorem leaf_3_20_48 : checkCycles 3 10 0 0 false (-216) 13 351 (-21) 27 false = true := rfl
private theorem node_3_20_49 : checkCycles 3 11 0 0 false 135 (-8) (-216) 13 27 true = true :=
  checkCycles_branch 3 9 0 0 false 135 (-8) (-216) 13 27 true
    (fun _ _ => leaf_3_20_47)
    (fun _ => leaf_3_20_48)
private theorem node_3_20_50 : checkCycles 3 12 0 0 false (-81) 5 135 (-8) 27 false = true :=
  checkCycles_branch 3 10 0 0 false (-81) 5 135 (-8) 27 false
    (fun _ _ => node_3_20_46)
    (fun _ => node_3_20_49)
private theorem node_3_20_51 : checkCycles 3 13 0 0 false 54 (-3) (-81) 5 27 true = true :=
  checkCycles_branch 3 11 0 0 false 54 (-3) (-81) 5 27 true
    (fun _ _ => node_3_20_43)
    (fun _ => node_3_20_50)
private theorem node_3_20_52 : checkCycles 3 14 0 0 false (-27) 2 54 (-3) 27 false = true :=
  checkCycles_branch 3 12 0 0 false (-27) 2 54 (-3) 27 false
    (fun _ _ => node_3_20_40)
    (fun _ => node_3_20_51)
private theorem node_3_20_53 : checkCycles 3 15 0 0 false 27 (-1) (-27) 2 27 true = true :=
  checkCycles_branch 3 13 0 0 false 27 (-1) (-27) 2 27 true
    (fun _ _ => node_3_20_31)
    (fun _ => node_3_20_52)
private theorem node_3_20_54 : checkCycles 3 16 2 0 false 0 1 27 (-1) 27 false = true :=
  checkCycles_branch 3 14 2 0 false 0 1 27 (-1) 27 false
    (fun _ _ => node_3_20_14)
    (fun _ => node_3_20_53)
private theorem ml_3_20 : checkML 3 20 = true :=
  checkML_of_checkCycles (m0 := 3) (L := 20) (rem := 16) (p3 := 27) (by omega) rfl rfl node_3_20_54
private theorem leaf_4_20_55 : checkCycles 4 12 3 1 true 243 (-3) (-81) 4 729 true = true := rfl
private theorem leaf_4_20_56 : checkCycles 4 10 1 1 true 486 (-15) (-243) 9 729 true = true := rfl
private theorem leaf_4_20_57 : checkCycles 4 10 0 0 true (-243) 9 405 (-14) 243 false = true := rfl
private theorem node_4_20_58 : checkCycles 4 11 0 0 true 162 (-5) (-243) 9 243 true = true :=
  checkCycles_branch 4 9 0 0 true 162 (-5) (-243) 9 243 true
    (fun _ _ => leaf_4_20_56)
    (fun _ => leaf_4_20_57)
private theorem node_4_20_59 : checkCycles 4 12 5 0 true (-81) 4 162 (-5) 243 false = true :=
  checkCycles_branch 4 10 5 0 true (-81) 4 162 (-5) 243 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_4_20_58)
private theorem node_4_20_60 : checkCycles 4 13 4 0 true 81 (-1) (-81) 4 243 true = true :=
  checkCycles_branch 4 11 4 0 true 81 (-1) (-81) 4 243 true
    (fun _ _ => leaf_4_20_55)
    (fun _ => node_4_20_59)
private theorem node_4_20_61 : checkCycles 4 14 3 1 true 0 3 81 (-1) 243 false = true :=
  checkCycles_branch 4 12 3 1 true 0 3 81 (-1) 243 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_4_20_60)
private theorem leaf_4_20_62 : checkCycles 4 11 1 3 true 2187 (-27) (-81) 2 2187 true = true := rfl
private theorem leaf_4_20_63 : checkCycles 4 10 3 1 true (-243) 6 810 (-11) 2187 false = true := rfl
private theorem leaf_4_20_64 : checkCycles 4 10 0 0 true 810 (-11) (-891) 13 729 true = true := rfl
private theorem node_4_20_65 : checkCycles 4 11 2 0 true (-81) 2 810 (-11) 729 false = true :=
  checkCycles_branch 4 9 2 0 true (-81) 2 810 (-11) 729 false
    (fun _ _ => leaf_4_20_63)
    (fun _ => leaf_4_20_64)
private theorem node_4_20_66 : checkCycles 4 12 1 2 true 729 (-9) (-81) 2 729 true = true :=
  checkCycles_branch 4 10 1 2 true 729 (-9) (-81) 2 729 true
    (fun _ _ => leaf_4_20_62)
    (fun _ => node_4_20_65)
private theorem leaf_4_20_67 : checkCycles 4 11 3 1 true (-243) 6 324 (-5) 729 false = true := rfl
private theorem leaf_4_20_68 : checkCycles 4 10 1 1 true 972 (-15) (-405) 7 729 true = true := rfl
private theorem leaf_4_20_69 : checkCycles 4 10 0 0 true (-405) 7 729 (-12) 243 false = true := rfl
private theorem node_4_20_70 : checkCycles 4 11 0 0 true 324 (-5) (-405) 7 243 true = true :=
  checkCycles_branch 4 9 0 0 true 324 (-5) (-405) 7 243 true
    (fun _ _ => leaf_4_20_68)
    (fun _ => leaf_4_20_69)
private theorem node_4_20_71 : checkCycles 4 12 2 0 true (-81) 2 324 (-5) 243 false = true :=
  checkCycles_branch 4 10 2 0 true (-81) 2 324 (-5) 243 false
    (fun _ _ => leaf_4_20_67)
    (fun _ => node_4_20_70)
private theorem node_4_20_72 : checkCycles 4 13 1 1 true 243 (-3) (-81) 2 243 true = true :=
  checkCycles_branch 4 11 1 1 true 243 (-3) (-81) 2 243 true
    (fun _ _ => node_4_20_66)
    (fun _ => node_4_20_71)
private theorem leaf_4_20_73 : checkCycles 4 10 1 3 true (-2187) 54 162 (-3) 2187 false = true := rfl
private theorem leaf_4_20_74 : checkCycles 4 10 2 0 true 162 (-3) (-891) 21 729 true = true := rfl
private theorem node_4_20_75 : checkCycles 4 11 1 2 true (-729) 18 162 (-3) 729 false = true :=
  checkCycles_branch 4 9 1 2 true (-729) 18 162 (-3) 729 false
    (fun _ _ => leaf_4_20_73)
    (fun _ => leaf_4_20_74)
private theorem leaf_4_20_76 : checkCycles 4 10 3 1 true 486 (-9) (-405) 9 729 true = true := rfl
private theorem leaf_4_20_77 : checkCycles 4 10 0 0 true (-405) 9 567 (-12) 243 false = true := rfl
private theorem node_4_20_78 : checkCycles 4 11 2 0 true 162 (-3) (-405) 9 243 true = true :=
  checkCycles_branch 4 9 2 0 true 162 (-3) (-405) 9 243 true
    (fun _ _ => leaf_4_20_76)
    (fun _ => leaf_4_20_77)
private theorem node_4_20_79 : checkCycles 4 12 1 1 true (-243) 6 162 (-3) 243 false = true :=
  checkCycles_branch 4 10 1 1 true (-243) 6 162 (-3) 243 false
    (fun _ _ => node_4_20_75)
    (fun _ => node_4_20_78)
private theorem leaf_4_20_80 : checkCycles 4 10 1 2 true 1458 (-27) (-243) 5 729 true = true := rfl
private theorem leaf_4_20_81 : checkCycles 4 10 2 0 true (-243) 5 729 (-14) 243 false = true := rfl
private theorem node_4_20_82 : checkCycles 4 11 1 1 true 486 (-9) (-243) 5 243 true = true :=
  checkCycles_branch 4 9 1 1 true 486 (-9) (-243) 5 243 true
    (fun _ _ => leaf_4_20_80)
    (fun _ => leaf_4_20_81)
private theorem leaf_4_20_83 : checkCycles 4 10 1 1 true (-729) 15 405 (-8) 243 false = true := rfl
private theorem leaf_4_20_84 : checkCycles 4 10 0 0 false 405 (-8) (-648) 13 81 true = true := rfl
private theorem node_4_20_85 : checkCycles 4 11 0 0 false (-243) 5 405 (-8) 81 false = true :=
  checkCycles_branch 4 9 0 0 false (-243) 5 405 (-8) 81 false
    (fun _ _ => leaf_4_20_83)
    (fun _ => leaf_4_20_84)
private theorem node_4_20_86 : checkCycles 4 12 0 0 false 162 (-3) (-243) 5 81 true = true :=
  checkCycles_branch 4 10 0 0 false 162 (-3) (-243) 5 81 true
    (fun _ _ => node_4_20_82)
    (fun _ => node_4_20_85)
private theorem node_4_20_87 : checkCycles 4 13 0 0 false (-81) 2 162 (-3) 81 false = true :=
  checkCycles_branch 4 11 0 0 false (-81) 2 162 (-3) 81 false
    (fun _ _ => node_4_20_79)
    (fun _ => node_4_20_86)
private theorem node_4_20_88 : checkCycles 4 14 0 0 false 81 (-1) (-81) 2 81 true = true :=
  checkCycles_branch 4 12 0 0 false 81 (-1) (-81) 2 81 true
    (fun _ _ => node_4_20_72)
    (fun _ => node_4_20_87)
private theorem node_4_20_89 : checkCycles 4 15 2 0 false 0 1 81 (-1) 81 false = true :=
  checkCycles_branch 4 13 2 0 false 0 1 81 (-1) 81 false
    (fun _ _ => node_4_20_61)
    (fun _ => node_4_20_88)
private theorem ml_4_20 : checkML 4 20 = true :=
  checkML_of_checkCycles (m0 := 4) (L := 20) (rem := 15) (p3 := 81) (by omega) rfl rfl node_4_20_89
private theorem leaf_5_20_90 : checkCycles 5 11 3 1 true 729 (-3) (-243) 4 2187 true = true := rfl
private theorem leaf_5_20_91 : checkCycles 5 11 5 0 true (-243) 4 486 (-5) 729 false = true := rfl
private theorem node_5_20_92 : checkCycles 5 12 4 0 true 243 (-1) (-243) 4 729 true = true :=
  checkCycles_branch 5 10 4 0 true 243 (-1) (-243) 4 729 true
    (fun _ _ => leaf_5_20_90)
    (fun _ => leaf_5_20_91)
private theorem node_5_20_93 : checkCycles 5 13 3 1 true 0 3 243 (-1) 729 false = true :=
  checkCycles_branch 5 11 3 1 true 0 3 243 (-1) 729 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_5_20_92)
private theorem leaf_5_20_94 : checkCycles 5 10 1 3 true 6561 (-27) (-243) 2 6561 true = true := rfl
private theorem leaf_5_20_95 : checkCycles 5 10 2 0 true (-243) 2 2430 (-11) 2187 false = true := rfl
private theorem node_5_20_96 : checkCycles 5 11 1 2 true 2187 (-9) (-243) 2 2187 true = true :=
  checkCycles_branch 5 9 1 2 true 2187 (-9) (-243) 2 2187 true
    (fun _ _ => leaf_5_20_94)
    (fun _ => leaf_5_20_95)
private theorem leaf_5_20_97 : checkCycles 5 10 3 1 true (-729) 6 972 (-5) 2187 false = true := rfl
private theorem leaf_5_20_98 : checkCycles 5 10 0 0 true 972 (-5) (-1215) 7 729 true = true := rfl
private theorem node_5_20_99 : checkCycles 5 11 2 0 true (-243) 2 972 (-5) 729 false = true :=
  checkCycles_branch 5 9 2 0 true (-243) 2 972 (-5) 729 false
    (fun _ _ => leaf_5_20_97)
    (fun _ => leaf_5_20_98)
private theorem node_5_20_100 : checkCycles 5 12 1 1 true 729 (-3) (-243) 2 729 true = true :=
  checkCycles_branch 5 10 1 1 true 729 (-3) (-243) 2 729 true
    (fun _ _ => node_5_20_96)
    (fun _ => node_5_20_99)
private theorem leaf_5_20_101 : checkCycles 5 10 1 2 true (-2187) 18 486 (-3) 2187 false = true := rfl
private theorem leaf_5_20_102 : checkCycles 5 10 2 0 true 486 (-3) (-1215) 9 729 true = true := rfl
private theorem node_5_20_103 : checkCycles 5 11 1 1 true (-729) 6 486 (-3) 729 false = true :=
  checkCycles_branch 5 9 1 1 true (-729) 6 486 (-3) 729 false
    (fun _ _ => leaf_5_20_101)
    (fun _ => leaf_5_20_102)
private theorem leaf_5_20_104 : checkCycles 5 10 1 1 true 1458 (-9) (-729) 5 729 true = true := rfl
private theorem leaf_5_20_105 : checkCycles 5 10 0 0 false (-729) 5 1215 (-8) 243 false = true := rfl
private theorem node_5_20_106 : checkCycles 5 11 0 0 false 486 (-3) (-729) 5 243 true = true :=
  checkCycles_branch 5 9 0 0 false 486 (-3) (-729) 5 243 true
    (fun _ _ => leaf_5_20_104)
    (fun _ => leaf_5_20_105)
private theorem node_5_20_107 : checkCycles 5 12 0 0 false (-243) 2 486 (-3) 243 false = true :=
  checkCycles_branch 5 10 0 0 false (-243) 2 486 (-3) 243 false
    (fun _ _ => node_5_20_103)
    (fun _ => node_5_20_106)
private theorem node_5_20_108 : checkCycles 5 13 0 0 false 243 (-1) (-243) 2 243 true = true :=
  checkCycles_branch 5 11 0 0 false 243 (-1) (-243) 2 243 true
    (fun _ _ => node_5_20_100)
    (fun _ => node_5_20_107)
private theorem node_5_20_109 : checkCycles 5 14 2 0 false 0 1 243 (-1) 243 false = true :=
  checkCycles_branch 5 12 2 0 false 0 1 243 (-1) 243 false
    (fun _ _ => node_5_20_93)
    (fun _ => node_5_20_108)
private theorem ml_5_20 : checkML 5 20 = true :=
  checkML_of_checkCycles (m0 := 5) (L := 20) (rem := 14) (p3 := 243) (by omega) rfl rfl node_5_20_109
private theorem leaf_6_20_110 : checkCycles 6 12 3 1 true 0 3 729 (-1) 2187 false = true := rfl
private theorem leaf_6_20_111 : checkCycles 6 10 1 2 true 6561 (-9) (-729) 2 6561 true = true := rfl
private theorem leaf_6_20_112 : checkCycles 6 10 2 0 true (-729) 2 2916 (-5) 2187 false = true := rfl
private theorem node_6_20_113 : checkCycles 6 11 1 1 true 2187 (-3) (-729) 2 2187 true = true :=
  checkCycles_branch 6 9 1 1 true 2187 (-3) (-729) 2 2187 true
    (fun _ _ => leaf_6_20_111)
    (fun _ => leaf_6_20_112)
private theorem leaf_6_20_114 : checkCycles 6 10 1 1 true (-2187) 6 1458 (-3) 2187 false = true := rfl
private theorem leaf_6_20_115 : checkCycles 6 10 0 0 false 1458 (-3) (-2187) 5 729 true = true := rfl
private theorem node_6_20_116 : checkCycles 6 11 0 0 false (-729) 2 1458 (-3) 729 false = true :=
  checkCycles_branch 6 9 0 0 false (-729) 2 1458 (-3) 729 false
    (fun _ _ => leaf_6_20_114)
    (fun _ => leaf_6_20_115)
private theorem node_6_20_117 : checkCycles 6 12 0 0 false 729 (-1) (-729) 2 729 true = true :=
  checkCycles_branch 6 10 0 0 false 729 (-1) (-729) 2 729 true
    (fun _ _ => node_6_20_113)
    (fun _ => node_6_20_116)
private theorem node_6_20_118 : checkCycles 6 13 2 0 false 0 1 729 (-1) 729 false = true :=
  checkCycles_branch 6 11 2 0 false 0 1 729 (-1) 729 false
    (fun _ _ => leaf_6_20_110)
    (fun _ => node_6_20_117)
private theorem ml_6_20 : checkML 6 20 = true :=
  checkML_of_checkCycles (m0 := 6) (L := 20) (rem := 13) (p3 := 729) (by omega) rfl rfl node_6_20_118
private theorem leaf_7_20_119 : checkCycles 7 11 3 1 true 0 3 2187 (-1) 6561 false = true := rfl
private theorem leaf_7_20_120 : checkCycles 7 10 1 1 true 6561 (-3) (-2187) 2 6561 true = true := rfl
private theorem leaf_7_20_121 : checkCycles 7 10 0 0 false (-2187) 2 4374 (-3) 2187 false = true := rfl
private theorem node_7_20_122 : checkCycles 7 11 0 0 false 2187 (-1) (-2187) 2 2187 true = true :=
  checkCycles_branch 7 9 0 0 false 2187 (-1) (-2187) 2 2187 true
    (fun _ _ => leaf_7_20_120)
    (fun _ => leaf_7_20_121)
private theorem node_7_20_123 : checkCycles 7 12 2 0 false 0 1 2187 (-1) 2187 false = true :=
  checkCycles_branch 7 10 2 0 false 0 1 2187 (-1) 2187 false
    (fun _ _ => leaf_7_20_119)
    (fun _ => node_7_20_122)
private theorem ml_7_20 : checkML 7 20 = true :=
  checkML_of_checkCycles (m0 := 7) (L := 20) (rem := 12) (p3 := 2187) (by omega) rfl rfl node_7_20_123
private theorem leaf_8_20_124 : checkCycles 8 10 3 1 true 0 3 6561 (-1) 19683 false = true := rfl
private theorem leaf_8_20_125 : checkCycles 8 10 0 0 false 6561 (-1) (-6561) 2 6561 true = true := rfl
private theorem node_8_20_126 : checkCycles 8 11 2 0 false 0 1 6561 (-1) 6561 false = true :=
  checkCycles_branch 8 9 2 0 false 0 1 6561 (-1) 6561 false
    (fun _ _ => leaf_8_20_124)
    (fun _ => leaf_8_20_125)
private theorem ml_8_20 : checkML 8 20 = true :=
  checkML_of_checkCycles (m0 := 8) (L := 20) (rem := 11) (p3 := 6561) (by omega) rfl rfl node_8_20_126
private theorem ml_9_20 : checkML 9 20 = true := rfl
private theorem ml_10_20 : checkML 10 20 = true := rfl
private theorem ml_11_20 : checkML 11 20 = true := rfl
private theorem ml_12_20 : checkML 12 20 = true := rfl
private theorem ml_13_20 : checkML 13 20 = true := rfl
private theorem ml_14_20 : checkML 14 20 = true := rfl
private theorem ml_15_20 : checkML 15 20 = true := rfl
private theorem ml_16_20 : checkML 16 20 = true := rfl
private theorem ml_17_20 : checkML 17 20 = true := rfl

theorem cycleShard06_ok (m0 : Nat) (hm : 3 ≤ m0) (hhi : m0 + 3 ≤ 20) :
    checkML m0 20 = true := by
  if hm0 : m0 = 3 then subst hm0; exact ml_3_20 else
  if hm0 : m0 = 4 then subst hm0; exact ml_4_20 else
  if hm0 : m0 = 5 then subst hm0; exact ml_5_20 else
  if hm0 : m0 = 6 then subst hm0; exact ml_6_20 else
  if hm0 : m0 = 7 then subst hm0; exact ml_7_20 else
  if hm0 : m0 = 8 then subst hm0; exact ml_8_20 else
  if hm0 : m0 = 9 then subst hm0; exact ml_9_20 else
  if hm0 : m0 = 10 then subst hm0; exact ml_10_20 else
  if hm0 : m0 = 11 then subst hm0; exact ml_11_20 else
  if hm0 : m0 = 12 then subst hm0; exact ml_12_20 else
  if hm0 : m0 = 13 then subst hm0; exact ml_13_20 else
  if hm0 : m0 = 14 then subst hm0; exact ml_14_20 else
  if hm0 : m0 = 15 then subst hm0; exact ml_15_20 else
  if hm0 : m0 = 16 then subst hm0; exact ml_16_20 else
  if hm0 : m0 = 17 then subst hm0; exact ml_17_20 else
  omega

end TripleOrFlip
