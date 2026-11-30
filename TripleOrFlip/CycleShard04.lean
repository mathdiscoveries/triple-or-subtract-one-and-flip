/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.CycleChecker

/-!
# Pure-Kernel Cycle-Exclusion Certificate Shard `CycleShard04` (L = 19)

Init-only certificate shard (zero Mathlib imports, zero `set_option`, zero `native_decide`).
Each `rfl` leaf theorem verifies at most 150 candidate matrix leaves in its own declaration.
-/

@[expose] public section

namespace TripleOrFlip

private theorem leaf_1_19_1 : checkCycles 1 12 3 1 true (-9) 12 12 (-7) 81 false = true := rfl
private theorem leaf_1_19_2 : checkCycles 1 12 5 0 true 12 (-7) (-15) 11 27 true = true := rfl
private theorem node_1_19_3 : checkCycles 1 13 4 0 true (-3) 4 12 (-7) 27 false = true :=
  checkCycles_branch 1 11 4 0 true (-3) 4 12 (-7) 27 false
    (fun _ _ => leaf_1_19_1)
    (fun _ => leaf_1_19_2)
private theorem node_1_19_4 : checkCycles 1 14 3 1 true 9 (-3) (-3) 4 27 true = true :=
  checkCycles_branch 1 12 3 1 true 9 (-3) (-3) 4 27 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_19_3)
private theorem leaf_1_19_5 : checkCycles 1 12 1 1 true 18 (-15) (-9) 9 27 true = true := rfl
private theorem leaf_1_19_6 : checkCycles 1 11 1 1 true (-27) 27 15 (-14) 27 false = true := rfl
private theorem leaf_1_19_7 : checkCycles 1 11 0 0 true 15 (-14) (-24) 23 9 true = true := rfl
private theorem node_1_19_8 : checkCycles 1 12 0 0 true (-9) 9 15 (-14) 9 false = true :=
  checkCycles_branch 1 10 0 0 true (-9) 9 15 (-14) 9 false
    (fun _ _ => leaf_1_19_6)
    (fun _ => leaf_1_19_7)
private theorem node_1_19_9 : checkCycles 1 13 0 0 true 6 (-5) (-9) 9 9 true = true :=
  checkCycles_branch 1 11 0 0 true 6 (-5) (-9) 9 9 true
    (fun _ _ => leaf_1_19_5)
    (fun _ => node_1_19_8)
private theorem node_1_19_10 : checkCycles 1 14 5 0 true (-3) 4 6 (-5) 9 false = true :=
  checkCycles_branch 1 12 5 0 true (-3) 4 6 (-5) 9 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_1_19_9)
private theorem node_1_19_11 : checkCycles 1 15 4 0 true 3 (-1) (-3) 4 9 true = true :=
  checkCycles_branch 1 13 4 0 true 3 (-1) (-3) 4 9 true
    (fun _ _ => node_1_19_4)
    (fun _ => node_1_19_10)
private theorem node_1_19_12 : checkCycles 1 16 3 1 true 0 3 3 (-1) 9 false = true :=
  checkCycles_branch 1 14 3 1 true 0 3 3 (-1) 9 false
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_19_11)
private theorem leaf_1_19_13 : checkCycles 1 13 3 1 true (-9) 6 12 (-5) 27 false = true := rfl
private theorem leaf_1_19_14 : checkCycles 1 12 1 1 true 36 (-15) (-15) 7 27 true = true := rfl
private theorem leaf_1_19_15 : checkCycles 1 11 1 1 true (-45) 21 27 (-12) 27 false = true := rfl
private theorem leaf_1_19_16 : checkCycles 1 11 0 0 true 27 (-12) (-42) 19 9 true = true := rfl
private theorem node_1_19_17 : checkCycles 1 12 0 0 true (-15) 7 27 (-12) 9 false = true :=
  checkCycles_branch 1 10 0 0 true (-15) 7 27 (-12) 9 false
    (fun _ _ => leaf_1_19_15)
    (fun _ => leaf_1_19_16)
private theorem node_1_19_18 : checkCycles 1 13 0 0 true 12 (-5) (-15) 7 9 true = true :=
  checkCycles_branch 1 11 0 0 true 12 (-5) (-15) 7 9 true
    (fun _ _ => leaf_1_19_14)
    (fun _ => node_1_19_17)
private theorem node_1_19_19 : checkCycles 1 14 2 0 true (-3) 2 12 (-5) 9 false = true :=
  checkCycles_branch 1 12 2 0 true (-3) 2 12 (-5) 9 false
    (fun _ _ => leaf_1_19_13)
    (fun _ => node_1_19_18)
private theorem node_1_19_20 : checkCycles 1 15 1 1 true 9 (-3) (-3) 2 9 true = true :=
  checkCycles_branch 1 13 1 1 true 9 (-3) (-3) 2 9 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_19_19)
private theorem leaf_1_19_21 : checkCycles 1 12 3 1 true 18 (-9) (-15) 9 27 true = true := rfl
private theorem leaf_1_19_22 : checkCycles 1 11 1 1 true (-45) 27 21 (-12) 27 false = true := rfl
private theorem leaf_1_19_23 : checkCycles 1 11 0 0 true 21 (-12) (-36) 21 9 true = true := rfl
private theorem node_1_19_24 : checkCycles 1 12 0 0 true (-15) 9 21 (-12) 9 false = true :=
  checkCycles_branch 1 10 0 0 true (-15) 9 21 (-12) 9 false
    (fun _ _ => leaf_1_19_22)
    (fun _ => leaf_1_19_23)
private theorem node_1_19_25 : checkCycles 1 13 2 0 true 6 (-3) (-15) 9 9 true = true :=
  checkCycles_branch 1 11 2 0 true 6 (-3) (-15) 9 9 true
    (fun _ _ => leaf_1_19_21)
    (fun _ => node_1_19_24)
private theorem node_1_19_26 : checkCycles 1 14 1 1 true (-9) 6 6 (-3) 9 false = true :=
  checkCycles_branch 1 12 1 1 true (-9) 6 6 (-3) 9 false
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_19_25)
private theorem leaf_1_19_27 : checkCycles 1 11 3 1 true (-27) 15 27 (-14) 27 false = true := rfl
private theorem leaf_1_19_28 : checkCycles 1 11 0 0 true 27 (-14) (-36) 19 9 true = true := rfl
private theorem node_1_19_29 : checkCycles 1 12 2 0 true (-9) 5 27 (-14) 9 false = true :=
  checkCycles_branch 1 10 2 0 true (-9) 5 27 (-14) 9 false
    (fun _ _ => leaf_1_19_27)
    (fun _ => leaf_1_19_28)
private theorem node_1_19_30 : checkCycles 1 13 1 1 true 18 (-9) (-9) 5 9 true = true :=
  checkCycles_branch 1 11 1 1 true 18 (-9) (-9) 5 9 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_19_29)
private theorem leaf_1_19_31 : checkCycles 1 12 1 1 true (-27) 15 15 (-8) 9 false = true := rfl
private theorem leaf_1_19_32 : checkCycles 1 11 1 1 true 45 (-24) (-24) 13 9 true = true := rfl
private theorem leaf_1_19_33 : checkCycles 1 11 0 0 false (-24) 13 39 (-21) 3 false = true := rfl
private theorem node_1_19_34 : checkCycles 1 12 0 0 false 15 (-8) (-24) 13 3 true = true :=
  checkCycles_branch 1 10 0 0 false 15 (-8) (-24) 13 3 true
    (fun _ _ => leaf_1_19_32)
    (fun _ => leaf_1_19_33)
private theorem node_1_19_35 : checkCycles 1 13 0 0 false (-9) 5 15 (-8) 3 false = true :=
  checkCycles_branch 1 11 0 0 false (-9) 5 15 (-8) 3 false
    (fun _ _ => leaf_1_19_31)
    (fun _ => node_1_19_34)
private theorem node_1_19_36 : checkCycles 1 14 0 0 false 6 (-3) (-9) 5 3 true = true :=
  checkCycles_branch 1 12 0 0 false 6 (-3) (-9) 5 3 true
    (fun _ _ => node_1_19_30)
    (fun _ => node_1_19_35)
private theorem node_1_19_37 : checkCycles 1 15 0 0 false (-3) 2 6 (-3) 3 false = true :=
  checkCycles_branch 1 13 0 0 false (-3) 2 6 (-3) 3 false
    (fun _ _ => node_1_19_26)
    (fun _ => node_1_19_36)
private theorem node_1_19_38 : checkCycles 1 16 0 0 false 3 (-1) (-3) 2 3 true = true :=
  checkCycles_branch 1 14 0 0 false 3 (-1) (-3) 2 3 true
    (fun _ _ => node_1_19_20)
    (fun _ => node_1_19_37)
private theorem node_1_19_39 : checkCycles 1 17 2 0 false 0 1 3 (-1) 3 false = true :=
  checkCycles_branch 1 15 2 0 false 0 1 3 (-1) 3 false
    (fun _ _ => node_1_19_12)
    (fun _ => node_1_19_38)
private theorem ml_1_19 : checkML 1 19 = true :=
  checkML_of_checkCycles (m0 := 1) (L := 19) (rem := 17) (p3 := 3) (by omega) rfl rfl node_1_19_39
private theorem leaf_2_19_40 : checkCycles 2 13 3 1 true 27 (-3) (-9) 4 81 true = true := rfl
private theorem leaf_2_19_41 : checkCycles 2 11 1 1 true 54 (-15) (-27) 9 81 true = true := rfl
private theorem leaf_2_19_42 : checkCycles 2 10 1 1 true (-81) 27 45 (-14) 81 false = true := rfl
private theorem leaf_2_19_43 : checkCycles 2 10 0 0 true 45 (-14) (-72) 23 27 true = true := rfl
private theorem node_2_19_44 : checkCycles 2 11 0 0 true (-27) 9 45 (-14) 27 false = true :=
  checkCycles_branch 2 9 0 0 true (-27) 9 45 (-14) 27 false
    (fun _ _ => leaf_2_19_42)
    (fun _ => leaf_2_19_43)
private theorem node_2_19_45 : checkCycles 2 12 0 0 true 18 (-5) (-27) 9 27 true = true :=
  checkCycles_branch 2 10 0 0 true 18 (-5) (-27) 9 27 true
    (fun _ _ => leaf_2_19_41)
    (fun _ => node_2_19_44)
private theorem node_2_19_46 : checkCycles 2 13 5 0 true (-9) 4 18 (-5) 27 false = true :=
  checkCycles_branch 2 11 5 0 true (-9) 4 18 (-5) 27 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_2_19_45)
private theorem node_2_19_47 : checkCycles 2 14 4 0 true 9 (-1) (-9) 4 27 true = true :=
  checkCycles_branch 2 12 4 0 true 9 (-1) (-9) 4 27 true
    (fun _ _ => leaf_2_19_40)
    (fun _ => node_2_19_46)
private theorem node_2_19_48 : checkCycles 2 15 3 1 true 0 3 9 (-1) 27 false = true :=
  checkCycles_branch 2 13 3 1 true 0 3 9 (-1) 27 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_2_19_47)
private theorem leaf_2_19_49 : checkCycles 2 11 3 1 true (-27) 6 90 (-11) 243 false = true := rfl
private theorem leaf_2_19_50 : checkCycles 2 10 1 1 true 270 (-33) (-99) 13 243 true = true := rfl
private theorem leaf_2_19_51 : checkCycles 2 10 0 0 true (-99) 13 189 (-24) 81 false = true := rfl
private theorem node_2_19_52 : checkCycles 2 11 0 0 true 90 (-11) (-99) 13 81 true = true :=
  checkCycles_branch 2 9 0 0 true 90 (-11) (-99) 13 81 true
    (fun _ _ => leaf_2_19_50)
    (fun _ => leaf_2_19_51)
private theorem node_2_19_53 : checkCycles 2 12 2 0 true (-9) 2 90 (-11) 81 false = true :=
  checkCycles_branch 2 10 2 0 true (-9) 2 90 (-11) 81 false
    (fun _ _ => leaf_2_19_49)
    (fun _ => node_2_19_52)
private theorem node_2_19_54 : checkCycles 2 13 1 2 true 81 (-9) (-9) 2 81 true = true :=
  checkCycles_branch 2 11 1 2 true 81 (-9) (-9) 2 81 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_2_19_53)
private theorem leaf_2_19_55 : checkCycles 2 12 3 1 true (-27) 6 36 (-5) 81 false = true := rfl
private theorem leaf_2_19_56 : checkCycles 2 11 1 1 true 108 (-15) (-45) 7 81 true = true := rfl
private theorem leaf_2_19_57 : checkCycles 2 10 1 1 true (-135) 21 81 (-12) 81 false = true := rfl
private theorem leaf_2_19_58 : checkCycles 2 10 0 0 true 81 (-12) (-126) 19 27 true = true := rfl
private theorem node_2_19_59 : checkCycles 2 11 0 0 true (-45) 7 81 (-12) 27 false = true :=
  checkCycles_branch 2 9 0 0 true (-45) 7 81 (-12) 27 false
    (fun _ _ => leaf_2_19_57)
    (fun _ => leaf_2_19_58)
private theorem node_2_19_60 : checkCycles 2 12 0 0 true 36 (-5) (-45) 7 27 true = true :=
  checkCycles_branch 2 10 0 0 true 36 (-5) (-45) 7 27 true
    (fun _ _ => leaf_2_19_56)
    (fun _ => node_2_19_59)
private theorem node_2_19_61 : checkCycles 2 13 2 0 true (-9) 2 36 (-5) 27 false = true :=
  checkCycles_branch 2 11 2 0 true (-9) 2 36 (-5) 27 false
    (fun _ _ => leaf_2_19_55)
    (fun _ => node_2_19_60)
private theorem node_2_19_62 : checkCycles 2 14 1 1 true 27 (-3) (-9) 2 27 true = true :=
  checkCycles_branch 2 12 1 1 true 27 (-3) (-9) 2 27 true
    (fun _ _ => node_2_19_54)
    (fun _ => node_2_19_61)
private theorem leaf_2_19_63 : checkCycles 2 12 1 2 true (-81) 18 18 (-3) 81 false = true := rfl
private theorem leaf_2_19_64 : checkCycles 2 11 3 1 true 54 (-9) (-45) 9 81 true = true := rfl
private theorem leaf_2_19_65 : checkCycles 2 10 1 1 true (-135) 27 63 (-12) 81 false = true := rfl
private theorem leaf_2_19_66 : checkCycles 2 10 0 0 true 63 (-12) (-108) 21 27 true = true := rfl
private theorem node_2_19_67 : checkCycles 2 11 0 0 true (-45) 9 63 (-12) 27 false = true :=
  checkCycles_branch 2 9 0 0 true (-45) 9 63 (-12) 27 false
    (fun _ _ => leaf_2_19_65)
    (fun _ => leaf_2_19_66)
private theorem node_2_19_68 : checkCycles 2 12 2 0 true 18 (-3) (-45) 9 27 true = true :=
  checkCycles_branch 2 10 2 0 true 18 (-3) (-45) 9 27 true
    (fun _ _ => leaf_2_19_64)
    (fun _ => node_2_19_67)
private theorem node_2_19_69 : checkCycles 2 13 1 1 true (-27) 6 18 (-3) 27 false = true :=
  checkCycles_branch 2 11 1 1 true (-27) 6 18 (-3) 27 false
    (fun _ _ => leaf_2_19_63)
    (fun _ => node_2_19_68)
private theorem leaf_2_19_70 : checkCycles 2 11 1 2 true 162 (-27) (-27) 5 81 true = true := rfl
private theorem leaf_2_19_71 : checkCycles 2 11 2 0 true (-27) 5 81 (-14) 27 false = true := rfl
private theorem node_2_19_72 : checkCycles 2 12 1 1 true 54 (-9) (-27) 5 27 true = true :=
  checkCycles_branch 2 10 1 1 true 54 (-9) (-27) 5 27 true
    (fun _ _ => leaf_2_19_70)
    (fun _ => leaf_2_19_71)
private theorem leaf_2_19_73 : checkCycles 2 11 1 1 true (-81) 15 45 (-8) 27 false = true := rfl
private theorem leaf_2_19_74 : checkCycles 2 10 1 1 true 135 (-24) (-72) 13 27 true = true := rfl
private theorem leaf_2_19_75 : checkCycles 2 10 0 0 false (-72) 13 117 (-21) 9 false = true := rfl
private theorem node_2_19_76 : checkCycles 2 11 0 0 false 45 (-8) (-72) 13 9 true = true :=
  checkCycles_branch 2 9 0 0 false 45 (-8) (-72) 13 9 true
    (fun _ _ => leaf_2_19_74)
    (fun _ => leaf_2_19_75)
private theorem node_2_19_77 : checkCycles 2 12 0 0 false (-27) 5 45 (-8) 9 false = true :=
  checkCycles_branch 2 10 0 0 false (-27) 5 45 (-8) 9 false
    (fun _ _ => leaf_2_19_73)
    (fun _ => node_2_19_76)
private theorem node_2_19_78 : checkCycles 2 13 0 0 false 18 (-3) (-27) 5 9 true = true :=
  checkCycles_branch 2 11 0 0 false 18 (-3) (-27) 5 9 true
    (fun _ _ => node_2_19_72)
    (fun _ => node_2_19_77)
private theorem node_2_19_79 : checkCycles 2 14 0 0 false (-9) 2 18 (-3) 9 false = true :=
  checkCycles_branch 2 12 0 0 false (-9) 2 18 (-3) 9 false
    (fun _ _ => node_2_19_69)
    (fun _ => node_2_19_78)
private theorem node_2_19_80 : checkCycles 2 15 0 0 false 9 (-1) (-9) 2 9 true = true :=
  checkCycles_branch 2 13 0 0 false 9 (-1) (-9) 2 9 true
    (fun _ _ => node_2_19_62)
    (fun _ => node_2_19_79)
private theorem node_2_19_81 : checkCycles 2 16 2 0 false 0 1 9 (-1) 9 false = true :=
  checkCycles_branch 2 14 2 0 false 0 1 9 (-1) 9 false
    (fun _ _ => node_2_19_48)
    (fun _ => node_2_19_80)
private theorem ml_2_19 : checkML 2 19 = true :=
  checkML_of_checkCycles (m0 := 2) (L := 19) (rem := 16) (p3 := 9) (by omega) rfl rfl node_2_19_81
private theorem leaf_3_19_82 : checkCycles 3 12 3 1 true 81 (-3) (-27) 4 243 true = true := rfl
private theorem leaf_3_19_83 : checkCycles 3 10 1 1 true 162 (-15) (-81) 9 243 true = true := rfl
private theorem leaf_3_19_84 : checkCycles 3 10 0 0 true (-81) 9 135 (-14) 81 false = true := rfl
private theorem node_3_19_85 : checkCycles 3 11 0 0 true 54 (-5) (-81) 9 81 true = true :=
  checkCycles_branch 3 9 0 0 true 54 (-5) (-81) 9 81 true
    (fun _ _ => leaf_3_19_83)
    (fun _ => leaf_3_19_84)
private theorem node_3_19_86 : checkCycles 3 12 5 0 true (-27) 4 54 (-5) 81 false = true :=
  checkCycles_branch 3 10 5 0 true (-27) 4 54 (-5) 81 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_3_19_85)
private theorem node_3_19_87 : checkCycles 3 13 4 0 true 27 (-1) (-27) 4 81 true = true :=
  checkCycles_branch 3 11 4 0 true 27 (-1) (-27) 4 81 true
    (fun _ _ => leaf_3_19_82)
    (fun _ => node_3_19_86)
private theorem node_3_19_88 : checkCycles 3 14 3 1 true 0 3 27 (-1) 81 false = true :=
  checkCycles_branch 3 12 3 1 true 0 3 27 (-1) 81 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_3_19_87)
private theorem leaf_3_19_89 : checkCycles 3 11 1 3 true 729 (-27) (-27) 2 729 true = true := rfl
private theorem leaf_3_19_90 : checkCycles 3 11 2 0 true (-27) 2 270 (-11) 243 false = true := rfl
private theorem node_3_19_91 : checkCycles 3 12 1 2 true 243 (-9) (-27) 2 243 true = true :=
  checkCycles_branch 3 10 1 2 true 243 (-9) (-27) 2 243 true
    (fun _ _ => leaf_3_19_89)
    (fun _ => leaf_3_19_90)
private theorem leaf_3_19_92 : checkCycles 3 11 3 1 true (-81) 6 108 (-5) 243 false = true := rfl
private theorem leaf_3_19_93 : checkCycles 3 10 1 1 true 324 (-15) (-135) 7 243 true = true := rfl
private theorem leaf_3_19_94 : checkCycles 3 10 0 0 true (-135) 7 243 (-12) 81 false = true := rfl
private theorem node_3_19_95 : checkCycles 3 11 0 0 true 108 (-5) (-135) 7 81 true = true :=
  checkCycles_branch 3 9 0 0 true 108 (-5) (-135) 7 81 true
    (fun _ _ => leaf_3_19_93)
    (fun _ => leaf_3_19_94)
private theorem node_3_19_96 : checkCycles 3 12 2 0 true (-27) 2 108 (-5) 81 false = true :=
  checkCycles_branch 3 10 2 0 true (-27) 2 108 (-5) 81 false
    (fun _ _ => leaf_3_19_92)
    (fun _ => node_3_19_95)
private theorem node_3_19_97 : checkCycles 3 13 1 1 true 81 (-3) (-27) 2 81 true = true :=
  checkCycles_branch 3 11 1 1 true 81 (-3) (-27) 2 81 true
    (fun _ _ => node_3_19_91)
    (fun _ => node_3_19_96)
private theorem leaf_3_19_98 : checkCycles 3 11 1 2 true (-243) 18 54 (-3) 243 false = true := rfl
private theorem leaf_3_19_99 : checkCycles 3 11 2 0 true 54 (-3) (-135) 9 81 true = true := rfl
private theorem node_3_19_100 : checkCycles 3 12 1 1 true (-81) 6 54 (-3) 81 false = true :=
  checkCycles_branch 3 10 1 1 true (-81) 6 54 (-3) 81 false
    (fun _ _ => leaf_3_19_98)
    (fun _ => leaf_3_19_99)
private theorem leaf_3_19_101 : checkCycles 3 10 1 2 true 486 (-27) (-81) 5 243 true = true := rfl
private theorem leaf_3_19_102 : checkCycles 3 10 2 0 true (-81) 5 243 (-14) 81 false = true := rfl
private theorem node_3_19_103 : checkCycles 3 11 1 1 true 162 (-9) (-81) 5 81 true = true :=
  checkCycles_branch 3 9 1 1 true 162 (-9) (-81) 5 81 true
    (fun _ _ => leaf_3_19_101)
    (fun _ => leaf_3_19_102)
private theorem leaf_3_19_104 : checkCycles 3 10 1 1 true (-243) 15 135 (-8) 81 false = true := rfl
private theorem leaf_3_19_105 : checkCycles 3 10 0 0 false 135 (-8) (-216) 13 27 true = true := rfl
private theorem node_3_19_106 : checkCycles 3 11 0 0 false (-81) 5 135 (-8) 27 false = true :=
  checkCycles_branch 3 9 0 0 false (-81) 5 135 (-8) 27 false
    (fun _ _ => leaf_3_19_104)
    (fun _ => leaf_3_19_105)
private theorem node_3_19_107 : checkCycles 3 12 0 0 false 54 (-3) (-81) 5 27 true = true :=
  checkCycles_branch 3 10 0 0 false 54 (-3) (-81) 5 27 true
    (fun _ _ => node_3_19_103)
    (fun _ => node_3_19_106)
private theorem node_3_19_108 : checkCycles 3 13 0 0 false (-27) 2 54 (-3) 27 false = true :=
  checkCycles_branch 3 11 0 0 false (-27) 2 54 (-3) 27 false
    (fun _ _ => node_3_19_100)
    (fun _ => node_3_19_107)
private theorem node_3_19_109 : checkCycles 3 14 0 0 false 27 (-1) (-27) 2 27 true = true :=
  checkCycles_branch 3 12 0 0 false 27 (-1) (-27) 2 27 true
    (fun _ _ => node_3_19_97)
    (fun _ => node_3_19_108)
private theorem node_3_19_110 : checkCycles 3 15 2 0 false 0 1 27 (-1) 27 false = true :=
  checkCycles_branch 3 13 2 0 false 0 1 27 (-1) 27 false
    (fun _ _ => node_3_19_88)
    (fun _ => node_3_19_109)
private theorem ml_3_19 : checkML 3 19 = true :=
  checkML_of_checkCycles (m0 := 3) (L := 19) (rem := 15) (p3 := 27) (by omega) rfl rfl node_3_19_110
private theorem leaf_4_19_111 : checkCycles 4 11 3 1 true 243 (-3) (-81) 4 729 true = true := rfl
private theorem leaf_4_19_112 : checkCycles 4 11 5 0 true (-81) 4 162 (-5) 243 false = true := rfl
private theorem node_4_19_113 : checkCycles 4 12 4 0 true 81 (-1) (-81) 4 243 true = true :=
  checkCycles_branch 4 10 4 0 true 81 (-1) (-81) 4 243 true
    (fun _ _ => leaf_4_19_111)
    (fun _ => leaf_4_19_112)
private theorem node_4_19_114 : checkCycles 4 13 3 1 true 0 3 81 (-1) 243 false = true :=
  checkCycles_branch 4 11 3 1 true 0 3 81 (-1) 243 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_4_19_113)
private theorem leaf_4_19_115 : checkCycles 4 10 1 3 true 2187 (-27) (-81) 2 2187 true = true := rfl
private theorem leaf_4_19_116 : checkCycles 4 10 2 0 true (-81) 2 810 (-11) 729 false = true := rfl
private theorem node_4_19_117 : checkCycles 4 11 1 2 true 729 (-9) (-81) 2 729 true = true :=
  checkCycles_branch 4 9 1 2 true 729 (-9) (-81) 2 729 true
    (fun _ _ => leaf_4_19_115)
    (fun _ => leaf_4_19_116)
private theorem leaf_4_19_118 : checkCycles 4 10 3 1 true (-243) 6 324 (-5) 729 false = true := rfl
private theorem leaf_4_19_119 : checkCycles 4 10 0 0 true 324 (-5) (-405) 7 243 true = true := rfl
private theorem node_4_19_120 : checkCycles 4 11 2 0 true (-81) 2 324 (-5) 243 false = true :=
  checkCycles_branch 4 9 2 0 true (-81) 2 324 (-5) 243 false
    (fun _ _ => leaf_4_19_118)
    (fun _ => leaf_4_19_119)
private theorem node_4_19_121 : checkCycles 4 12 1 1 true 243 (-3) (-81) 2 243 true = true :=
  checkCycles_branch 4 10 1 1 true 243 (-3) (-81) 2 243 true
    (fun _ _ => node_4_19_117)
    (fun _ => node_4_19_120)
private theorem leaf_4_19_122 : checkCycles 4 10 1 2 true (-729) 18 162 (-3) 729 false = true := rfl
private theorem leaf_4_19_123 : checkCycles 4 10 2 0 true 162 (-3) (-405) 9 243 true = true := rfl
private theorem node_4_19_124 : checkCycles 4 11 1 1 true (-243) 6 162 (-3) 243 false = true :=
  checkCycles_branch 4 9 1 1 true (-243) 6 162 (-3) 243 false
    (fun _ _ => leaf_4_19_122)
    (fun _ => leaf_4_19_123)
private theorem leaf_4_19_125 : checkCycles 4 10 1 1 true 486 (-9) (-243) 5 243 true = true := rfl
private theorem leaf_4_19_126 : checkCycles 4 10 0 0 false (-243) 5 405 (-8) 81 false = true := rfl
private theorem node_4_19_127 : checkCycles 4 11 0 0 false 162 (-3) (-243) 5 81 true = true :=
  checkCycles_branch 4 9 0 0 false 162 (-3) (-243) 5 81 true
    (fun _ _ => leaf_4_19_125)
    (fun _ => leaf_4_19_126)
private theorem node_4_19_128 : checkCycles 4 12 0 0 false (-81) 2 162 (-3) 81 false = true :=
  checkCycles_branch 4 10 0 0 false (-81) 2 162 (-3) 81 false
    (fun _ _ => node_4_19_124)
    (fun _ => node_4_19_127)
private theorem node_4_19_129 : checkCycles 4 13 0 0 false 81 (-1) (-81) 2 81 true = true :=
  checkCycles_branch 4 11 0 0 false 81 (-1) (-81) 2 81 true
    (fun _ _ => node_4_19_121)
    (fun _ => node_4_19_128)
private theorem node_4_19_130 : checkCycles 4 14 2 0 false 0 1 81 (-1) 81 false = true :=
  checkCycles_branch 4 12 2 0 false 0 1 81 (-1) 81 false
    (fun _ _ => node_4_19_114)
    (fun _ => node_4_19_129)
private theorem ml_4_19 : checkML 4 19 = true :=
  checkML_of_checkCycles (m0 := 4) (L := 19) (rem := 14) (p3 := 81) (by omega) rfl rfl node_4_19_130
private theorem leaf_5_19_131 : checkCycles 5 12 3 1 true 0 3 243 (-1) 729 false = true := rfl
private theorem leaf_5_19_132 : checkCycles 5 10 1 2 true 2187 (-9) (-243) 2 2187 true = true := rfl
private theorem leaf_5_19_133 : checkCycles 5 10 2 0 true (-243) 2 972 (-5) 729 false = true := rfl
private theorem node_5_19_134 : checkCycles 5 11 1 1 true 729 (-3) (-243) 2 729 true = true :=
  checkCycles_branch 5 9 1 1 true 729 (-3) (-243) 2 729 true
    (fun _ _ => leaf_5_19_132)
    (fun _ => leaf_5_19_133)
private theorem leaf_5_19_135 : checkCycles 5 10 1 1 true (-729) 6 486 (-3) 729 false = true := rfl
private theorem leaf_5_19_136 : checkCycles 5 10 0 0 false 486 (-3) (-729) 5 243 true = true := rfl
private theorem node_5_19_137 : checkCycles 5 11 0 0 false (-243) 2 486 (-3) 243 false = true :=
  checkCycles_branch 5 9 0 0 false (-243) 2 486 (-3) 243 false
    (fun _ _ => leaf_5_19_135)
    (fun _ => leaf_5_19_136)
private theorem node_5_19_138 : checkCycles 5 12 0 0 false 243 (-1) (-243) 2 243 true = true :=
  checkCycles_branch 5 10 0 0 false 243 (-1) (-243) 2 243 true
    (fun _ _ => node_5_19_134)
    (fun _ => node_5_19_137)
private theorem node_5_19_139 : checkCycles 5 13 2 0 false 0 1 243 (-1) 243 false = true :=
  checkCycles_branch 5 11 2 0 false 0 1 243 (-1) 243 false
    (fun _ _ => leaf_5_19_131)
    (fun _ => node_5_19_138)
private theorem ml_5_19 : checkML 5 19 = true :=
  checkML_of_checkCycles (m0 := 5) (L := 19) (rem := 13) (p3 := 243) (by omega) rfl rfl node_5_19_139
private theorem leaf_6_19_140 : checkCycles 6 11 3 1 true 0 3 729 (-1) 2187 false = true := rfl
private theorem leaf_6_19_141 : checkCycles 6 10 1 1 true 2187 (-3) (-729) 2 2187 true = true := rfl
private theorem leaf_6_19_142 : checkCycles 6 10 0 0 false (-729) 2 1458 (-3) 729 false = true := rfl
private theorem node_6_19_143 : checkCycles 6 11 0 0 false 729 (-1) (-729) 2 729 true = true :=
  checkCycles_branch 6 9 0 0 false 729 (-1) (-729) 2 729 true
    (fun _ _ => leaf_6_19_141)
    (fun _ => leaf_6_19_142)
private theorem node_6_19_144 : checkCycles 6 12 2 0 false 0 1 729 (-1) 729 false = true :=
  checkCycles_branch 6 10 2 0 false 0 1 729 (-1) 729 false
    (fun _ _ => leaf_6_19_140)
    (fun _ => node_6_19_143)
private theorem ml_6_19 : checkML 6 19 = true :=
  checkML_of_checkCycles (m0 := 6) (L := 19) (rem := 12) (p3 := 729) (by omega) rfl rfl node_6_19_144
private theorem leaf_7_19_145 : checkCycles 7 10 3 1 true 0 3 2187 (-1) 6561 false = true := rfl
private theorem leaf_7_19_146 : checkCycles 7 10 0 0 false 2187 (-1) (-2187) 2 2187 true = true := rfl
private theorem node_7_19_147 : checkCycles 7 11 2 0 false 0 1 2187 (-1) 2187 false = true :=
  checkCycles_branch 7 9 2 0 false 0 1 2187 (-1) 2187 false
    (fun _ _ => leaf_7_19_145)
    (fun _ => leaf_7_19_146)
private theorem ml_7_19 : checkML 7 19 = true :=
  checkML_of_checkCycles (m0 := 7) (L := 19) (rem := 11) (p3 := 2187) (by omega) rfl rfl node_7_19_147
private theorem ml_8_19 : checkML 8 19 = true := rfl
private theorem ml_9_19 : checkML 9 19 = true := rfl
private theorem ml_10_19 : checkML 10 19 = true := rfl
private theorem ml_11_19 : checkML 11 19 = true := rfl
private theorem ml_12_19 : checkML 12 19 = true := rfl
private theorem ml_13_19 : checkML 13 19 = true := rfl
private theorem ml_14_19 : checkML 14 19 = true := rfl
private theorem ml_15_19 : checkML 15 19 = true := rfl
private theorem ml_16_19 : checkML 16 19 = true := rfl

theorem cycleShard04_ok (m0 : Nat) (hm : 1 ≤ m0) (hhi : m0 + 3 ≤ 19) :
    checkML m0 19 = true := by
  if hm0 : m0 = 1 then subst hm0; exact ml_1_19 else
  if hm0 : m0 = 2 then subst hm0; exact ml_2_19 else
  if hm0 : m0 = 3 then subst hm0; exact ml_3_19 else
  if hm0 : m0 = 4 then subst hm0; exact ml_4_19 else
  if hm0 : m0 = 5 then subst hm0; exact ml_5_19 else
  if hm0 : m0 = 6 then subst hm0; exact ml_6_19 else
  if hm0 : m0 = 7 then subst hm0; exact ml_7_19 else
  if hm0 : m0 = 8 then subst hm0; exact ml_8_19 else
  if hm0 : m0 = 9 then subst hm0; exact ml_9_19 else
  if hm0 : m0 = 10 then subst hm0; exact ml_10_19 else
  if hm0 : m0 = 11 then subst hm0; exact ml_11_19 else
  if hm0 : m0 = 12 then subst hm0; exact ml_12_19 else
  if hm0 : m0 = 13 then subst hm0; exact ml_13_19 else
  if hm0 : m0 = 14 then subst hm0; exact ml_14_19 else
  if hm0 : m0 = 15 then subst hm0; exact ml_15_19 else
  if hm0 : m0 = 16 then subst hm0; exact ml_16_19 else
  omega

end TripleOrFlip
