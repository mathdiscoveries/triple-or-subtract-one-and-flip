/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Pure-Kernel `T`-Orbit Checkpoint Certificates (`OrbitCerts.lean`)

Init-only certificate module (zero Mathlib imports, zero `set_option`, zero `native_decide`)
providing a strict tail-recursive reduced-pair verifier `checkOrbit3` and `≤ 20`-step hop
chains (`checkHops3`) for the three long `k = 3` worked/record orbits:
- `1189/1549` (103 steps to `1`, peak `2,433,927` at step 51, 10 cancellations),
- `40/469` (134 steps to `1`, peak `202,929` at step 43, 5 cancellations),
- `901/864` (181 steps to `1`, peak `8,952` at step 87, 8 cancellations).
-/

@[expose] public section

namespace TripleOrFlip

/-- Strict tail-recursive checker for `n` steps of `T` from `(p, q)` to `(pt, qt)`,
verifying all coordinates `≤ maxH` and exact cancellation count `canc`. -/
def checkOrbit3 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, p, q, pt, qt, maxH, canc =>
    p == pt && q == qt && decide (p ≤ maxH) && decide (q ≤ maxH) && canc == 0
  | n + 1, p, q, pt, qt, maxH, canc =>
    if p ≤ maxH then
      if q ≤ maxH then
        if p ≤ q then
          if q % 3 == 0 then
            if canc == 0 then false
            else checkOrbit3 n p (q / 3) pt qt maxH (canc - 1)
          else checkOrbit3 n (3 * p) q pt qt maxH canc
        else checkOrbit3 n q (p - q) pt qt maxH canc
      else false
    else false

/-- Total steps in a `T`-orbit hop chain `(k, p, q, canc)`. -/
def sumSteps3 : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (k, _, _, _) :: rest => k + sumSteps3 rest

/-- Total cancellations in a `T`-orbit hop chain `(k, p, q, canc)`. -/
def sumCancs3 : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, _, _, c) :: rest => c + sumCancs3 rest

/-- Verify a `T`-orbit hop chain from `cur` to `target` with height bound `maxH`. -/
def checkHops3 : Nat × Nat → List (Nat × Nat × Nat × Nat) → Nat × Nat → Nat → Bool
  | cur, [], target, maxH =>
    cur.1 == target.1 && cur.2 == target.2 && decide (cur.1 ≤ maxH) && decide (cur.2 ≤ maxH)
  | cur, (k, p, q, c) :: rest, target, maxH =>
    if checkOrbit3 k cur.1 cur.2 p q maxH c then checkHops3 (p, q) rest target maxH else false

def hops_1189_1549_p1 : List (Nat × Nat × Nat × Nat) :=
  [(20, 16745, 21814, 0), (20, 236954, 304597, 0), (11, 2433927, 1322498, 0)]

def hops_1189_1549_p2 : List (Nat × Nat × Nat × Nat) :=
  [(20, 5294, 3417, 4), (20, 103, 164, 3), (12, 1, 1, 3)]

theorem orbit_1189_1549_p1_ok :
    checkHops3 (1189, 1549) hops_1189_1549_p1 (2433927, 1322498) 2433927 = true := rfl

theorem orbit_1189_1549_p2_ok :
    checkHops3 (2433927, 1322498) hops_1189_1549_p2 (1, 1) 2433927 = true := rfl

def hops_40_469_p1 : List (Nat × Nat × Nat × Nat) :=
  [(20, 3892, 5069, 0), (20, 56437, 67643, 0), (3, 202929, 101668, 0)]

def hops_40_469_p2 : List (Nat × Nat × Nat × Nat) :=
  [(20, 9626, 14227, 2), (20, 3540, 1211, 1), (20, 81, 490, 0),
   (20, 93, 50, 0), (11, 1, 1, 2)]

theorem orbit_40_469_p1_ok :
    checkHops3 (40, 469) hops_40_469_p1 (202929, 101668) 202929 = true := rfl

theorem orbit_40_469_p2_ok :
    checkHops3 (202929, 101668) hops_40_469_p2 (1, 1) 202929 = true := rfl

def hops_901_864_p1 : List (Nat × Nat × Nat × Nat) :=
  [(20, 3212, 1615, 0), (20, 1797, 871, 1), (20, 1123, 1511, 0),
   (20, 1516, 1883, 1), (7, 8952, 5011, 0)]

def hops_901_864_p2 : List (Nat × Nat × Nat × Nat) :=
  [(20, 4593, 1850, 1), (20, 186, 1009, 0), (20, 225, 98, 1),
   (20, 241, 159, 1), (14, 1, 1, 3)]

theorem orbit_901_864_p1_ok :
    checkHops3 (901, 864) hops_901_864_p1 (8952, 5011) 8952 = true := rfl

theorem orbit_901_864_p2_ok :
    checkHops3 (8952, 5011) hops_901_864_p2 (1, 1) 8952 = true := rfl

end TripleOrFlip
