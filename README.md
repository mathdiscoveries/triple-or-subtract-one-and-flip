# Structural Bounds and Evidence for the Triple-or-Subtract-One-and-Flip Map

Pure-kernel Lean 4.35 + Mathlib formalization of the piecewise Möbius map $T : \mathbb{Q}_{>0} \to \mathbb{Q}_{>0}$ defined by $T(x) = 3x$ for $0 < x \le 1$ and $T(x) = 1 / (x - 1)$ for $x > 1$, together with the companion one-parameter family $T_k$, covering **all 5 of 5 proved main results (100%)** and **all 5 of 5 proved abstract claims (100%)** with **zero external certificates** (`136` compared theorems in `Challenge.lean` / `Solution.lean`; `208/208` axiom-audited public declarations in the companion verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only). Conjecture 6 (global convergence of every positive rational to $1$ under $T$) remains explicitly open.

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/triple-or-subtract-one-and-flip
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Flip Height Descent, Continued-Fraction Shift & Golden-Ratio Uniqueness (`flip_height_descent`, `flip_finite_return`, `real_infinite_flip_orbit_iff_phi`, `flip_cf_shift`, `paper_thm1_flip_descent`):** For every reduced $x = p/q > 1$, $B(x) = q / (p - q)$ is reduced with $H(B(x)) = \max(q, p - q) \le H(x) - 1 < H(x)$, every rational orbit enters $(0, 1]$ within $H(x) - 1$ flips, $\varphi = (1 + \sqrt{5}) / 2$ is the unique real in $(1, \infty)$ whose flip orbit stays above $1$ forever, and $B$ acts as the exact three-case canonical continued-fraction shift.
- **Non-Existence of Rational One-Circuit Cycles (`matB_pow`, `int_eigenvalues_of_rat_fixed_point`, `no_rat_fixed_point_Bn_Am`, `no_one_circuit_cycle`, `cycle_has_two_circuits`, `paper_thm2_no_one_circuit`):** For all $m, n \ge 1$, $B^n$ is given by signed Fibonacci entries, every $2 \times 2$ integer matrix with $\det M \ne 0$ and a rational fixed point obeys $|\operatorname{tr}(M)| \le |\det(M)| + 1$, no $B^n \circ A^m$ fixes a rational, and every cycle of $T$ in $\mathbb{Q}_{>0}$ has at least two $A \to B$ and two $B \to A$ transitions, attained by the 5-cycle $1 \to 3 \to 1/2 \to 3/2 \to 2 \to 1$.
- **Complete Global Convergence & Sharp Height Bound for $T_2$ (`T2_descent_step`, `T2_reaches_one`, `T2_unique_cycle`, `T2_height_bound`, `T2_tightness_249_499`, `paper_thm3_k2_convergence`):** Every $x \in \mathbb{Q}_{>0}$ reaches $1$ under $T_2$ with unique cycle $1 \leftrightarrow 2$, obeying the global orbit bound $H(T_2^t(x)) \le 2 H(x) - 2$ for every $x \ne 1$, sharp at $249/499 \to 498/499 \to 996/499$.
- **In-Degree Asymmetry & Non-Conjugacy to Javaheri's Maps (`card_preimage_TPos_le_three`, `card_preimage_TPos_gt_three`, `T_no_fixed_point`, `card_preimage_javaheriPhi`, `not_conjugate_javaheriPhi`, `not_conjugate_javaheriTheta`, `paper_prop4_non_conjugacy`):** $T$ has preimage cardinality $2$ on $(0, 3]$ and $1$ on $(3, \infty)$ with no fixed point in $\mathbb{Q}_{>0}$, whereas Javaheri's (2012) $\theta$ and $\phi_{a,b}$ for $a, b \in \mathbb{Q}_{>0}$ on $\mathbb{Q}_{\ge 0}$ fix $0$ and are everywhere 2-to-1; hence no bijection conjugates $T$ to $\theta$ or any $\phi_{a,b}$.
- **Pure-Kernel Cycle Exclusion for $L \le 20$, Structural Witnesses & Certified Orbits (`unique_cycle_len_le_20`, `card_posRatsLeHeight`, `hasDerivAt_BA_xStar`, `conjecture6_iff_bounded_and_unique_cycle`, `worked_orbit_1189_1549`, `T4_extra_40_cycle_203_605`, `T4_extra_40_cycle_2216_919`, `T4_record_climber_82_457`, `mut2_extra_26_cycle_25_41`, `paper_prop5_cycles_and_witnesses`):** A 6-state interval DFA across six init-only shards proves that every cycle of $T$ in $\mathbb{Q}_{>0}$ of length $1 \le L \le 20$ lies in $\lbrace 1, 3, 1/2, 3/2, 2 \rbrace$, alongside the totient height-ball formula, repelling real 2-cycle $x^* = (1 + \sqrt{13}) / 6$, sibling 5-cycle, Conjecture 6 equivalence, worked orbits including $1189/1549$ (peak 2,433,927), $T_4$'s 7-cycle and extra 40-cycles, 34-digit $T_4$ climber $82/457$, and the `mut2` 26-cycle control.

## Prior Work and Antecedents

- **Mohammad Javaheri**, *"A Collatz-type conjecture on the set of rational numbers"* ([arXiv:1010.3692](https://arxiv.org/abs/1010.3692), [doi:10.1016/j.jnt.2012.05.005](https://doi.org/10.1016/j.jnt.2012.05.005)) — Javaheri (2012), J. Number Theory 132(11), 2582-2594 (DOI 10.1016/j.jnt.2012.05.005; arXiv:1010.3692), introduces threshold-switched rational Collatz-type maps phi_{a,b}; Proposition 4 proves T is not bijectively conjugate to any phi_{a,b}.
- **Lorenz Halbeisen, Norbert Hungerbühler**, *"Optimal bounds for the length of rational Collatz cycles"* ([doi:10.4064/aa-78-3-227-239](https://doi.org/10.4064/aa-78-3-227-239)) — Halbeisen and Hungerbühler (1997), Acta Arith. 78(3), 227-239 (DOI 10.4064/aa-78-3-227-239; abstract read via CORE), study rational Collatz cycle arithmetic contrasted with piecewise Möbius maps on Q_{>0}.
- **Jeffrey C. Lagarias**, *"The 3x+1 problem: An annotated bibliography (1963-1999) and II (2000-2009)"* ([arXiv:math/0309224](https://arxiv.org/abs/math/0309224), [arXiv:math/0608208](https://arxiv.org/abs/math/0608208)) — Lagarias annotated 3x+1 bibliographies (arXiv:math/0309224 and arXiv:math/0608208) searched for prior occurrences of T.

## Verification

```sh
lake build Challenge Solution
```

Conjecture 6 — whether every $x \in \mathbb{Q}_{>0}$ reaches $1$ under $T$ — remains open. No human mathematician has yet refereed the proof.
