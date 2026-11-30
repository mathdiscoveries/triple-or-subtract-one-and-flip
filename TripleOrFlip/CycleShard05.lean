/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TripleOrFlip.CycleChecker

/-!
# Pure-Kernel Cycle-Exclusion Certificate Shard `CycleShard05` (L = 20, m0 ∈ {1, 2})

Init-only certificate shard (zero Mathlib imports, zero `set_option`, zero `native_decide`).
Each `rfl` leaf theorem verifies at most 150 candidate matrix leaves in its own declaration.
-/

@[expose] public section

namespace TripleOrFlip

private theorem leaf_1_20_1 : checkCycles 1 13 3 1 true (-9) 12 12 (-7) 81 false = true := rfl
private theorem leaf_1_20_2 : checkCycles 1 11 1 1 true (-45) 33 27 (-18) 81 false = true := rfl
private theorem leaf_1_20_3 : checkCycles 1 11 0 0 true 27 (-18) (-42) 29 27 true = true := rfl
private theorem node_1_20_4 : checkCycles 1 12 0 0 true (-15) 11 27 (-18) 27 false = true :=
  checkCycles_branch 1 10 0 0 true (-15) 11 27 (-18) 27 false
    (fun _ _ => leaf_1_20_2)
    (fun _ => leaf_1_20_3)
private theorem node_1_20_5 : checkCycles 1 13 5 0 true 12 (-7) (-15) 11 27 true = true :=
  checkCycles_branch 1 11 5 0 true 12 (-7) (-15) 11 27 true
    (fun _ h => absurd h (by decide))
    (fun _ => node_1_20_4)
private theorem node_1_20_6 : checkCycles 1 14 4 0 true (-3) 4 12 (-7) 27 false = true :=
  checkCycles_branch 1 12 4 0 true (-3) 4 12 (-7) 27 false
    (fun _ _ => leaf_1_20_1)
    (fun _ => node_1_20_5)
private theorem node_1_20_7 : checkCycles 1 15 3 1 true 9 (-3) (-3) 4 27 true = true :=
  checkCycles_branch 1 13 3 1 true 9 (-3) (-3) 4 27 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_20_6)
private theorem leaf_1_20_8 : checkCycles 1 11 3 1 true (-27) 27 27 (-24) 81 false = true := rfl
private theorem leaf_1_20_9 : checkCycles 1 11 0 0 true 27 (-24) (-36) 33 27 true = true := rfl
private theorem node_1_20_10 : checkCycles 1 12 2 0 true (-9) 9 27 (-24) 27 false = true :=
  checkCycles_branch 1 10 2 0 true (-9) 9 27 (-24) 27 false
    (fun _ _ => leaf_1_20_8)
    (fun _ => leaf_1_20_9)
private theorem node_1_20_11 : checkCycles 1 13 1 1 true 18 (-15) (-9) 9 27 true = true :=
  checkCycles_branch 1 11 1 1 true 18 (-15) (-9) 9 27 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_20_10)
private theorem leaf_1_20_12 : checkCycles 1 12 1 1 true (-27) 27 15 (-14) 27 false = true := rfl
private theorem leaf_1_20_13 : checkCycles 1 11 1 1 true 45 (-42) (-24) 23 27 true = true := rfl
private theorem leaf_1_20_14 : checkCycles 1 11 0 0 true (-24) 23 39 (-37) 9 false = true := rfl
private theorem node_1_20_15 : checkCycles 1 12 0 0 true 15 (-14) (-24) 23 9 true = true :=
  checkCycles_branch 1 10 0 0 true 15 (-14) (-24) 23 9 true
    (fun _ _ => leaf_1_20_13)
    (fun _ => leaf_1_20_14)
private theorem node_1_20_16 : checkCycles 1 13 0 0 true (-9) 9 15 (-14) 9 false = true :=
  checkCycles_branch 1 11 0 0 true (-9) 9 15 (-14) 9 false
    (fun _ _ => leaf_1_20_12)
    (fun _ => node_1_20_15)
private theorem node_1_20_17 : checkCycles 1 14 0 0 true 6 (-5) (-9) 9 9 true = true :=
  checkCycles_branch 1 12 0 0 true 6 (-5) (-9) 9 9 true
    (fun _ _ => node_1_20_11)
    (fun _ => node_1_20_16)
private theorem node_1_20_18 : checkCycles 1 15 5 0 true (-3) 4 6 (-5) 9 false = true :=
  checkCycles_branch 1 13 5 0 true (-3) 4 6 (-5) 9 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_1_20_17)
private theorem node_1_20_19 : checkCycles 1 16 4 0 true 3 (-1) (-3) 4 9 true = true :=
  checkCycles_branch 1 14 4 0 true 3 (-1) (-3) 4 9 true
    (fun _ _ => node_1_20_7)
    (fun _ => node_1_20_18)
private theorem node_1_20_20 : checkCycles 1 17 3 1 true 0 3 3 (-1) 9 false = true :=
  checkCycles_branch 1 15 3 1 true 0 3 3 (-1) 9 false
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_20_19)
private theorem leaf_1_20_21 : checkCycles 1 12 3 1 true 36 (-15) (-21) 11 81 true = true := rfl
private theorem leaf_1_20_22 : checkCycles 1 12 5 0 true (-21) 11 33 (-16) 27 false = true := rfl
private theorem node_1_20_23 : checkCycles 1 13 4 0 true 12 (-5) (-21) 11 27 true = true :=
  checkCycles_branch 1 11 4 0 true 12 (-5) (-21) 11 27 true
    (fun _ _ => leaf_1_20_21)
    (fun _ => leaf_1_20_22)
private theorem node_1_20_24 : checkCycles 1 14 3 1 true (-9) 6 12 (-5) 27 false = true :=
  checkCycles_branch 1 12 3 1 true (-9) 6 12 (-5) 27 false
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_20_23)
private theorem leaf_1_20_25 : checkCycles 1 11 3 1 true (-45) 21 51 (-22) 81 false = true := rfl
private theorem leaf_1_20_26 : checkCycles 1 11 0 0 true 51 (-22) (-66) 29 27 true = true := rfl
private theorem node_1_20_27 : checkCycles 1 12 2 0 true (-15) 7 51 (-22) 27 false = true :=
  checkCycles_branch 1 10 2 0 true (-15) 7 51 (-22) 27 false
    (fun _ _ => leaf_1_20_25)
    (fun _ => leaf_1_20_26)
private theorem node_1_20_28 : checkCycles 1 13 1 1 true 36 (-15) (-15) 7 27 true = true :=
  checkCycles_branch 1 11 1 1 true 36 (-15) (-15) 7 27 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_20_27)
private theorem leaf_1_20_29 : checkCycles 1 12 1 1 true (-45) 21 27 (-12) 27 false = true := rfl
private theorem leaf_1_20_30 : checkCycles 1 11 1 1 true 81 (-36) (-42) 19 27 true = true := rfl
private theorem leaf_1_20_31 : checkCycles 1 11 0 0 true (-42) 19 69 (-31) 9 false = true := rfl
private theorem node_1_20_32 : checkCycles 1 12 0 0 true 27 (-12) (-42) 19 9 true = true :=
  checkCycles_branch 1 10 0 0 true 27 (-12) (-42) 19 9 true
    (fun _ _ => leaf_1_20_30)
    (fun _ => leaf_1_20_31)
private theorem node_1_20_33 : checkCycles 1 13 0 0 true (-15) 7 27 (-12) 9 false = true :=
  checkCycles_branch 1 11 0 0 true (-15) 7 27 (-12) 9 false
    (fun _ _ => leaf_1_20_29)
    (fun _ => node_1_20_32)
private theorem node_1_20_34 : checkCycles 1 14 0 0 true 12 (-5) (-15) 7 9 true = true :=
  checkCycles_branch 1 12 0 0 true 12 (-5) (-15) 7 9 true
    (fun _ _ => node_1_20_28)
    (fun _ => node_1_20_33)
private theorem node_1_20_35 : checkCycles 1 15 2 0 true (-3) 2 12 (-5) 9 false = true :=
  checkCycles_branch 1 13 2 0 true (-3) 2 12 (-5) 9 false
    (fun _ _ => node_1_20_24)
    (fun _ => node_1_20_34)
private theorem node_1_20_36 : checkCycles 1 16 1 1 true 9 (-3) (-3) 2 9 true = true :=
  checkCycles_branch 1 14 1 1 true 9 (-3) (-3) 2 9 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_20_35)
private theorem leaf_1_20_37 : checkCycles 1 13 3 1 true 18 (-9) (-15) 9 27 true = true := rfl
private theorem leaf_1_20_38 : checkCycles 1 12 1 1 true (-45) 27 21 (-12) 27 false = true := rfl
private theorem leaf_1_20_39 : checkCycles 1 11 1 1 true 63 (-36) (-36) 21 27 true = true := rfl
private theorem leaf_1_20_40 : checkCycles 1 11 0 0 true (-36) 21 57 (-33) 9 false = true := rfl
private theorem node_1_20_41 : checkCycles 1 12 0 0 true 21 (-12) (-36) 21 9 true = true :=
  checkCycles_branch 1 10 0 0 true 21 (-12) (-36) 21 9 true
    (fun _ _ => leaf_1_20_39)
    (fun _ => leaf_1_20_40)
private theorem node_1_20_42 : checkCycles 1 13 0 0 true (-15) 9 21 (-12) 9 false = true :=
  checkCycles_branch 1 11 0 0 true (-15) 9 21 (-12) 9 false
    (fun _ _ => leaf_1_20_38)
    (fun _ => node_1_20_41)
private theorem node_1_20_43 : checkCycles 1 14 2 0 true 6 (-3) (-15) 9 9 true = true :=
  checkCycles_branch 1 12 2 0 true 6 (-3) (-15) 9 9 true
    (fun _ _ => leaf_1_20_37)
    (fun _ => node_1_20_42)
private theorem node_1_20_44 : checkCycles 1 15 1 1 true (-9) 6 6 (-3) 9 false = true :=
  checkCycles_branch 1 13 1 1 true (-9) 6 6 (-3) 9 false
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_20_43)
private theorem leaf_1_20_45 : checkCycles 1 12 3 1 true (-27) 15 27 (-14) 27 false = true := rfl
private theorem leaf_1_20_46 : checkCycles 1 11 1 1 true 81 (-42) (-36) 19 27 true = true := rfl
private theorem leaf_1_20_47 : checkCycles 1 11 0 0 true (-36) 19 63 (-33) 9 false = true := rfl
private theorem node_1_20_48 : checkCycles 1 12 0 0 true 27 (-14) (-36) 19 9 true = true :=
  checkCycles_branch 1 10 0 0 true 27 (-14) (-36) 19 9 true
    (fun _ _ => leaf_1_20_46)
    (fun _ => leaf_1_20_47)
private theorem node_1_20_49 : checkCycles 1 13 2 0 true (-9) 5 27 (-14) 9 false = true :=
  checkCycles_branch 1 11 2 0 true (-9) 5 27 (-14) 9 false
    (fun _ _ => leaf_1_20_45)
    (fun _ => node_1_20_48)
private theorem node_1_20_50 : checkCycles 1 14 1 1 true 18 (-9) (-9) 5 9 true = true :=
  checkCycles_branch 1 12 1 1 true 18 (-9) (-9) 5 9 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_20_49)
private theorem leaf_1_20_51 : checkCycles 1 11 3 1 true 45 (-24) (-42) 23 27 true = true := rfl
private theorem leaf_1_20_52 : checkCycles 1 11 0 0 true (-42) 23 57 (-31) 9 false = true := rfl
private theorem node_1_20_53 : checkCycles 1 12 2 0 true 15 (-8) (-42) 23 9 true = true :=
  checkCycles_branch 1 10 2 0 true 15 (-8) (-42) 23 9 true
    (fun _ _ => leaf_1_20_51)
    (fun _ => leaf_1_20_52)
private theorem node_1_20_54 : checkCycles 1 13 1 1 true (-27) 15 15 (-8) 9 false = true :=
  checkCycles_branch 1 11 1 1 true (-27) 15 15 (-8) 9 false
    (fun h _ => absurd h (by omega))
    (fun _ => node_1_20_53)
private theorem leaf_1_20_55 : checkCycles 1 12 1 1 true 45 (-24) (-24) 13 9 true = true := rfl
private theorem leaf_1_20_56 : checkCycles 1 11 1 1 true (-72) 39 39 (-21) 9 false = true := rfl
private theorem leaf_1_20_57 : checkCycles 1 11 0 0 false 39 (-21) (-63) 34 3 true = true := rfl
private theorem node_1_20_58 : checkCycles 1 12 0 0 false (-24) 13 39 (-21) 3 false = true :=
  checkCycles_branch 1 10 0 0 false (-24) 13 39 (-21) 3 false
    (fun _ _ => leaf_1_20_56)
    (fun _ => leaf_1_20_57)
private theorem node_1_20_59 : checkCycles 1 13 0 0 false 15 (-8) (-24) 13 3 true = true :=
  checkCycles_branch 1 11 0 0 false 15 (-8) (-24) 13 3 true
    (fun _ _ => leaf_1_20_55)
    (fun _ => node_1_20_58)
private theorem node_1_20_60 : checkCycles 1 14 0 0 false (-9) 5 15 (-8) 3 false = true :=
  checkCycles_branch 1 12 0 0 false (-9) 5 15 (-8) 3 false
    (fun _ _ => node_1_20_54)
    (fun _ => node_1_20_59)
private theorem node_1_20_61 : checkCycles 1 15 0 0 false 6 (-3) (-9) 5 3 true = true :=
  checkCycles_branch 1 13 0 0 false 6 (-3) (-9) 5 3 true
    (fun _ _ => node_1_20_50)
    (fun _ => node_1_20_60)
private theorem node_1_20_62 : checkCycles 1 16 0 0 false (-3) 2 6 (-3) 3 false = true :=
  checkCycles_branch 1 14 0 0 false (-3) 2 6 (-3) 3 false
    (fun _ _ => node_1_20_44)
    (fun _ => node_1_20_61)
private theorem node_1_20_63 : checkCycles 1 17 0 0 false 3 (-1) (-3) 2 3 true = true :=
  checkCycles_branch 1 15 0 0 false 3 (-1) (-3) 2 3 true
    (fun _ _ => node_1_20_36)
    (fun _ => node_1_20_62)
private theorem node_1_20_64 : checkCycles 1 18 2 0 false 0 1 3 (-1) 3 false = true :=
  checkCycles_branch 1 16 2 0 false 0 1 3 (-1) 3 false
    (fun _ _ => node_1_20_20)
    (fun _ => node_1_20_63)
private theorem ml_1_20 : checkML 1 20 = true :=
  checkML_of_checkCycles (m0 := 1) (L := 20) (rem := 18) (p3 := 3) (by omega) rfl rfl node_1_20_64
private theorem leaf_2_20_65 : checkCycles 2 12 3 1 true (-27) 12 36 (-7) 243 false = true := rfl
private theorem leaf_2_20_66 : checkCycles 2 10 1 1 true (-135) 33 81 (-18) 243 false = true := rfl
private theorem leaf_2_20_67 : checkCycles 2 10 0 0 true 81 (-18) (-126) 29 81 true = true := rfl
private theorem node_2_20_68 : checkCycles 2 11 0 0 true (-45) 11 81 (-18) 81 false = true :=
  checkCycles_branch 2 9 0 0 true (-45) 11 81 (-18) 81 false
    (fun _ _ => leaf_2_20_66)
    (fun _ => leaf_2_20_67)
private theorem node_2_20_69 : checkCycles 2 12 5 0 true 36 (-7) (-45) 11 81 true = true :=
  checkCycles_branch 2 10 5 0 true 36 (-7) (-45) 11 81 true
    (fun _ h => absurd h (by decide))
    (fun _ => node_2_20_68)
private theorem node_2_20_70 : checkCycles 2 13 4 0 true (-9) 4 36 (-7) 81 false = true :=
  checkCycles_branch 2 11 4 0 true (-9) 4 36 (-7) 81 false
    (fun _ _ => leaf_2_20_65)
    (fun _ => node_2_20_69)
private theorem node_2_20_71 : checkCycles 2 14 3 1 true 27 (-3) (-9) 4 81 true = true :=
  checkCycles_branch 2 12 3 1 true 27 (-3) (-9) 4 81 true
    (fun _ h => absurd h (by decide))
    (fun _ => node_2_20_70)
private theorem leaf_2_20_72 : checkCycles 2 11 1 2 true 162 (-45) (-27) 9 243 true = true := rfl
private theorem leaf_2_20_73 : checkCycles 2 11 2 0 true (-27) 9 81 (-24) 81 false = true := rfl
private theorem node_2_20_74 : checkCycles 2 12 1 1 true 54 (-15) (-27) 9 81 true = true :=
  checkCycles_branch 2 10 1 1 true 54 (-15) (-27) 9 81 true
    (fun _ _ => leaf_2_20_72)
    (fun _ => leaf_2_20_73)
private theorem leaf_2_20_75 : checkCycles 2 11 1 1 true (-81) 27 45 (-14) 81 false = true := rfl
private theorem leaf_2_20_76 : checkCycles 2 10 1 1 true 135 (-42) (-72) 23 81 true = true := rfl
private theorem leaf_2_20_77 : checkCycles 2 10 0 0 true (-72) 23 117 (-37) 27 false = true := rfl
private theorem node_2_20_78 : checkCycles 2 11 0 0 true 45 (-14) (-72) 23 27 true = true :=
  checkCycles_branch 2 9 0 0 true 45 (-14) (-72) 23 27 true
    (fun _ _ => leaf_2_20_76)
    (fun _ => leaf_2_20_77)
private theorem node_2_20_79 : checkCycles 2 12 0 0 true (-27) 9 45 (-14) 27 false = true :=
  checkCycles_branch 2 10 0 0 true (-27) 9 45 (-14) 27 false
    (fun _ _ => leaf_2_20_75)
    (fun _ => node_2_20_78)
private theorem node_2_20_80 : checkCycles 2 13 0 0 true 18 (-5) (-27) 9 27 true = true :=
  checkCycles_branch 2 11 0 0 true 18 (-5) (-27) 9 27 true
    (fun _ _ => node_2_20_74)
    (fun _ => node_2_20_79)
private theorem node_2_20_81 : checkCycles 2 14 5 0 true (-9) 4 18 (-5) 27 false = true :=
  checkCycles_branch 2 12 5 0 true (-9) 4 18 (-5) 27 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_2_20_80)
private theorem node_2_20_82 : checkCycles 2 15 4 0 true 9 (-1) (-9) 4 27 true = true :=
  checkCycles_branch 2 13 4 0 true 9 (-1) (-9) 4 27 true
    (fun _ _ => node_2_20_71)
    (fun _ => node_2_20_81)
private theorem node_2_20_83 : checkCycles 2 16 3 1 true 0 3 9 (-1) 27 false = true :=
  checkCycles_branch 2 14 3 1 true 0 3 9 (-1) 27 false
    (fun _ h => absurd h (by decide))
    (fun _ => node_2_20_82)
private theorem leaf_2_20_84 : checkCycles 2 12 3 1 true (-27) 6 90 (-11) 243 false = true := rfl
private theorem leaf_2_20_85 : checkCycles 2 11 1 1 true 270 (-33) (-99) 13 243 true = true := rfl
private theorem leaf_2_20_86 : checkCycles 2 10 1 1 true (-297) 39 189 (-24) 243 false = true := rfl
private theorem leaf_2_20_87 : checkCycles 2 10 0 0 true 189 (-24) (-288) 37 81 true = true := rfl
private theorem node_2_20_88 : checkCycles 2 11 0 0 true (-99) 13 189 (-24) 81 false = true :=
  checkCycles_branch 2 9 0 0 true (-99) 13 189 (-24) 81 false
    (fun _ _ => leaf_2_20_86)
    (fun _ => leaf_2_20_87)
private theorem node_2_20_89 : checkCycles 2 12 0 0 true 90 (-11) (-99) 13 81 true = true :=
  checkCycles_branch 2 10 0 0 true 90 (-11) (-99) 13 81 true
    (fun _ _ => leaf_2_20_85)
    (fun _ => node_2_20_88)
private theorem node_2_20_90 : checkCycles 2 13 2 0 true (-9) 2 90 (-11) 81 false = true :=
  checkCycles_branch 2 11 2 0 true (-9) 2 90 (-11) 81 false
    (fun _ _ => leaf_2_20_84)
    (fun _ => node_2_20_89)
private theorem node_2_20_91 : checkCycles 2 14 1 2 true 81 (-9) (-9) 2 81 true = true :=
  checkCycles_branch 2 12 1 2 true 81 (-9) (-9) 2 81 true
    (fun h _ => absurd h (by omega))
    (fun _ => node_2_20_90)
private theorem leaf_2_20_92 : checkCycles 2 13 3 1 true (-27) 6 36 (-5) 81 false = true := rfl
private theorem leaf_2_20_93 : checkCycles 2 11 1 2 true 324 (-45) (-45) 7 243 true = true := rfl
private theorem leaf_2_20_94 : checkCycles 2 11 2 0 true (-45) 7 153 (-22) 81 false = true := rfl
private theorem node_2_20_95 : checkCycles 2 12 1 1 true 108 (-15) (-45) 7 81 true = true :=
  checkCycles_branch 2 10 1 1 true 108 (-15) (-45) 7 81 true
    (fun _ _ => leaf_2_20_93)
    (fun _ => leaf_2_20_94)
private theorem leaf_2_20_96 : checkCycles 2 11 1 1 true (-135) 21 81 (-12) 81 false = true := rfl
private theorem leaf_2_20_97 : checkCycles 2 10 1 1 true 243 (-36) (-126) 19 81 true = true := rfl
private theorem leaf_2_20_98 : checkCycles 2 10 0 0 true (-126) 19 207 (-31) 27 false = true := rfl
private theorem node_2_20_99 : checkCycles 2 11 0 0 true 81 (-12) (-126) 19 27 true = true :=
  checkCycles_branch 2 9 0 0 true 81 (-12) (-126) 19 27 true
    (fun _ _ => leaf_2_20_97)
    (fun _ => leaf_2_20_98)
private theorem node_2_20_100 : checkCycles 2 12 0 0 true (-45) 7 81 (-12) 27 false = true :=
  checkCycles_branch 2 10 0 0 true (-45) 7 81 (-12) 27 false
    (fun _ _ => leaf_2_20_96)
    (fun _ => node_2_20_99)
private theorem node_2_20_101 : checkCycles 2 13 0 0 true 36 (-5) (-45) 7 27 true = true :=
  checkCycles_branch 2 11 0 0 true 36 (-5) (-45) 7 27 true
    (fun _ _ => node_2_20_95)
    (fun _ => node_2_20_100)
private theorem node_2_20_102 : checkCycles 2 14 2 0 true (-9) 2 36 (-5) 27 false = true :=
  checkCycles_branch 2 12 2 0 true (-9) 2 36 (-5) 27 false
    (fun _ _ => leaf_2_20_92)
    (fun _ => node_2_20_101)
private theorem node_2_20_103 : checkCycles 2 15 1 1 true 27 (-3) (-9) 2 27 true = true :=
  checkCycles_branch 2 13 1 1 true 27 (-3) (-9) 2 27 true
    (fun _ _ => node_2_20_91)
    (fun _ => node_2_20_102)
private theorem leaf_2_20_104 : checkCycles 2 11 3 1 true 54 (-9) (-99) 21 243 true = true := rfl
private theorem leaf_2_20_105 : checkCycles 2 10 1 1 true (-297) 63 117 (-24) 243 false = true := rfl
private theorem leaf_2_20_106 : checkCycles 2 10 0 0 true 117 (-24) (-216) 45 81 true = true := rfl
private theorem node_2_20_107 : checkCycles 2 11 0 0 true (-99) 21 117 (-24) 81 false = true :=
  checkCycles_branch 2 9 0 0 true (-99) 21 117 (-24) 81 false
    (fun _ _ => leaf_2_20_105)
    (fun _ => leaf_2_20_106)
private theorem node_2_20_108 : checkCycles 2 12 2 0 true 18 (-3) (-99) 21 81 true = true :=
  checkCycles_branch 2 10 2 0 true 18 (-3) (-99) 21 81 true
    (fun _ _ => leaf_2_20_104)
    (fun _ => node_2_20_107)
private theorem node_2_20_109 : checkCycles 2 13 1 2 true (-81) 18 18 (-3) 81 false = true :=
  checkCycles_branch 2 11 1 2 true (-81) 18 18 (-3) 81 false
    (fun h _ => absurd h (by omega))
    (fun _ => node_2_20_108)
private theorem leaf_2_20_110 : checkCycles 2 12 3 1 true 54 (-9) (-45) 9 81 true = true := rfl
private theorem leaf_2_20_111 : checkCycles 2 11 1 1 true (-135) 27 63 (-12) 81 false = true := rfl
private theorem leaf_2_20_112 : checkCycles 2 10 1 1 true 189 (-36) (-108) 21 81 true = true := rfl
private theorem leaf_2_20_113 : checkCycles 2 10 0 0 true (-108) 21 171 (-33) 27 false = true := rfl
private theorem node_2_20_114 : checkCycles 2 11 0 0 true 63 (-12) (-108) 21 27 true = true :=
  checkCycles_branch 2 9 0 0 true 63 (-12) (-108) 21 27 true
    (fun _ _ => leaf_2_20_112)
    (fun _ => leaf_2_20_113)
private theorem node_2_20_115 : checkCycles 2 12 0 0 true (-45) 9 63 (-12) 27 false = true :=
  checkCycles_branch 2 10 0 0 true (-45) 9 63 (-12) 27 false
    (fun _ _ => leaf_2_20_111)
    (fun _ => node_2_20_114)
private theorem node_2_20_116 : checkCycles 2 13 2 0 true 18 (-3) (-45) 9 27 true = true :=
  checkCycles_branch 2 11 2 0 true 18 (-3) (-45) 9 27 true
    (fun _ _ => leaf_2_20_110)
    (fun _ => node_2_20_115)
private theorem node_2_20_117 : checkCycles 2 14 1 1 true (-27) 6 18 (-3) 27 false = true :=
  checkCycles_branch 2 12 1 1 true (-27) 6 18 (-3) 27 false
    (fun _ _ => node_2_20_109)
    (fun _ => node_2_20_116)
private theorem leaf_2_20_118 : checkCycles 2 12 1 2 true 162 (-27) (-27) 5 81 true = true := rfl
private theorem leaf_2_20_119 : checkCycles 2 11 3 1 true (-81) 15 81 (-14) 81 false = true := rfl
private theorem leaf_2_20_120 : checkCycles 2 10 1 1 true 243 (-42) (-108) 19 81 true = true := rfl
private theorem leaf_2_20_121 : checkCycles 2 10 0 0 true (-108) 19 189 (-33) 27 false = true := rfl
private theorem node_2_20_122 : checkCycles 2 11 0 0 true 81 (-14) (-108) 19 27 true = true :=
  checkCycles_branch 2 9 0 0 true 81 (-14) (-108) 19 27 true
    (fun _ _ => leaf_2_20_120)
    (fun _ => leaf_2_20_121)
private theorem node_2_20_123 : checkCycles 2 12 2 0 true (-27) 5 81 (-14) 27 false = true :=
  checkCycles_branch 2 10 2 0 true (-27) 5 81 (-14) 27 false
    (fun _ _ => leaf_2_20_119)
    (fun _ => node_2_20_122)
private theorem node_2_20_124 : checkCycles 2 13 1 1 true 54 (-9) (-27) 5 27 true = true :=
  checkCycles_branch 2 11 1 1 true 54 (-9) (-27) 5 27 true
    (fun _ _ => leaf_2_20_118)
    (fun _ => node_2_20_123)
private theorem leaf_2_20_125 : checkCycles 2 11 1 2 true (-243) 45 45 (-8) 81 false = true := rfl
private theorem leaf_2_20_126 : checkCycles 2 11 2 0 true 45 (-8) (-126) 23 27 true = true := rfl
private theorem node_2_20_127 : checkCycles 2 12 1 1 true (-81) 15 45 (-8) 27 false = true :=
  checkCycles_branch 2 10 1 1 true (-81) 15 45 (-8) 27 false
    (fun _ _ => leaf_2_20_125)
    (fun _ => leaf_2_20_126)
private theorem leaf_2_20_128 : checkCycles 2 11 1 1 true 135 (-24) (-72) 13 27 true = true := rfl
private theorem leaf_2_20_129 : checkCycles 2 10 1 1 true (-216) 39 117 (-21) 27 false = true := rfl
private theorem leaf_2_20_130 : checkCycles 2 10 0 0 false 117 (-21) (-189) 34 9 true = true := rfl
private theorem node_2_20_131 : checkCycles 2 11 0 0 false (-72) 13 117 (-21) 9 false = true :=
  checkCycles_branch 2 9 0 0 false (-72) 13 117 (-21) 9 false
    (fun _ _ => leaf_2_20_129)
    (fun _ => leaf_2_20_130)
private theorem node_2_20_132 : checkCycles 2 12 0 0 false 45 (-8) (-72) 13 9 true = true :=
  checkCycles_branch 2 10 0 0 false 45 (-8) (-72) 13 9 true
    (fun _ _ => leaf_2_20_128)
    (fun _ => node_2_20_131)
private theorem node_2_20_133 : checkCycles 2 13 0 0 false (-27) 5 45 (-8) 9 false = true :=
  checkCycles_branch 2 11 0 0 false (-27) 5 45 (-8) 9 false
    (fun _ _ => node_2_20_127)
    (fun _ => node_2_20_132)
private theorem node_2_20_134 : checkCycles 2 14 0 0 false 18 (-3) (-27) 5 9 true = true :=
  checkCycles_branch 2 12 0 0 false 18 (-3) (-27) 5 9 true
    (fun _ _ => node_2_20_124)
    (fun _ => node_2_20_133)
private theorem node_2_20_135 : checkCycles 2 15 0 0 false (-9) 2 18 (-3) 9 false = true :=
  checkCycles_branch 2 13 0 0 false (-9) 2 18 (-3) 9 false
    (fun _ _ => node_2_20_117)
    (fun _ => node_2_20_134)
private theorem node_2_20_136 : checkCycles 2 16 0 0 false 9 (-1) (-9) 2 9 true = true :=
  checkCycles_branch 2 14 0 0 false 9 (-1) (-9) 2 9 true
    (fun _ _ => node_2_20_103)
    (fun _ => node_2_20_135)
private theorem node_2_20_137 : checkCycles 2 17 2 0 false 0 1 9 (-1) 9 false = true :=
  checkCycles_branch 2 15 2 0 false 0 1 9 (-1) 9 false
    (fun _ _ => node_2_20_83)
    (fun _ => node_2_20_136)
private theorem ml_2_20 : checkML 2 20 = true :=
  checkML_of_checkCycles (m0 := 2) (L := 20) (rem := 17) (p3 := 9) (by omega) rfl rfl node_2_20_137

theorem cycleShard05_ok (m0 : Nat) (hm : 1 ≤ m0) (hhi : m0 ≤ 2) :
    checkML m0 20 = true := by
  if hm0 : m0 = 1 then subst hm0; exact ml_1_20 else
  if hm0 : m0 = 2 then subst hm0; exact ml_2_20 else
  omega

end TripleOrFlip
