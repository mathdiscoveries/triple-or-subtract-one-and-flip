# Structural Bounds and Evidence for the Triple-or-Subtract-One-and-Flip Map

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/triple-or-subtract-one-and-flip
- **Repository:** https://github.com/mathdiscoveries/triple-or-subtract-one-and-flip
- **License:** Apache-2.0

## Coverage and Trust Boundary

- **Main claims:** All 5 of 5 proved main results (Theorems 1, 2, 3 and Propositions 4, 5, each stated as one theorem `paper_*` in `TripleOrFlip/PaperDraft3.lean`) are proved unconditionally in pure-kernel Lean 4.35 + Mathlib (`63` compared Lean declarations prepared in `comparator.json` for Palomar Comparator verification against `Challenge.lean` on submission: `36` structural and real-analytic theorems—`30` universally quantified over infinite domains plus `6` irrationality/real-2-cycle theorems at `phi` and `x*`—and `27` certified concrete rational cycle, orbit, and witness evaluations including `1` negative-mutation control `mut2`; Comparator verification remains pending, no Comparator report is pinned in this package, and `Solution.lean` and `comparator.json` are excluded from `TripleOrFlip/receipt.json` `inputs_sha256`; `Challenge.lean` intentionally contains `63` `sorry` placeholders for the 63 compared declarations plus `4` proved helper lemmas `Tk_pos`, `mem_preimagesTPos`, `javaheriPhi_nonneg`, and `mem_preimagesJavaheri` required by subtype and `Fintype` definitions, whereas `Solution.lean` and the `210` public theorems and lemmas explicitly listed in `TripleOrFlip/Verify.lean`—`208` audited declarations in `TripleOrFlip/VerifyDraft3.lean` including the `5` `paper_*` conjunction bundles—use no `sorry`, no `native_decide`, and only the standard axioms `[propext, Classical.choice, Quot.sound]`; `TripleOrFlip/Sanity.lean` holds separate calibration and hypothesis-satisfiability tests).
- **Open and external statements:** Conjecture 6 (`Conjecture6`: every positive rational reaches `1` under `T`) remains open. Proposition 7 (hermetic exact-rational Python height censuses through `H <= 500` for `k = 2, 3, 4` and `H <= 1,000` for `k = 3`, exhaustive cycle check through `L <= 20`, and controls) and separate earlier C/GMP sweeps through `H <= 100,000` and `L <= 40` (not replayed locally) are external computations not formalized in Lean.

## Build and Check

```bash
lake build TripleOrFlip TripleOrFlip.Verify TripleOrFlip.Sanity Challenge Solution
```

## Prior Work and Antecedents

- **Mohammad Javaheri**, *"A Collatz-type conjecture on the set of rational numbers"*, *Journal of Number Theory* 132 (2012), no. 11, 2582–2594 ([doi:10.1016/j.jnt.2012.05.005](https://doi.org/10.1016/j.jnt.2012.05.005), [arXiv:1010.3692](https://arxiv.org/abs/1010.3692); revised preprint read in full) — Nearest published relative: threshold-1 rational map `theta(x) = (x - 1)/3` (`x >= 1`) and `2x/(1 - x)` (`0 <= x < 1`) and two-parameter family `phi_{a,b}`, everywhere 2-to-1 with fixed point `0`. Proposition 4 proves no bijection `PosRat <-> NonnegRat` conjugates `T` to `theta` or any `phi_{a,b}` (`a, b > 0`).
- **Mohammad Javaheri**, *"Transitive actions and purely periodic N-expansions"*, *Journal of Number Theory* 283 (2026), 1–14 ([doi:10.1016/j.jnt.2025.11.013](https://doi.org/10.1016/j.jnt.2025.11.013); paywalled, no open preprint, unread) — Later paper citing Javaheri (2012).
- **Lorenz Halbeisen and Norbert Hungerbühler**, *"Optimal bounds for the length of rational Collatz cycles"*, *Acta Arithmetica* 78 (1997), no. 3, 227–239 ([doi:10.4064/aa-78-3-227-239](https://doi.org/10.4064/aa-78-3-227-239); abstract read only) — Rational Collatz cycle arithmetic contrasted with piecewise Möbius maps on `Q_{>0}`.
- **Melvyn B. Nathanson**, *"A forest of linear fractional transformations"* ([arXiv:1401.0012](https://arxiv.org/abs/1401.0012); abstract read only) — Free monoids and forests of linear fractional transformations on `Q_{>0}`, distinct from threshold-switched iteration.
- **Jeffrey C. Lagarias and Alan Weiss**, *"The 3x+1 problem: Two stochastic models"*, *The Annals of Applied Probability* 2 (1992), no. 1, 229–261 ([doi:10.1214/aoap/1177005779](https://doi.org/10.1214/aoap/1177005779); abstract read only) — Stochastic drift-and-excursion background for Collatz-like dynamics.
- **Richard K. Guy**, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004 ([doi:10.1007/978-0-387-26677-0](https://doi.org/10.1007/978-0-387-26677-0); unread print reference) — Background open-problem compendium noted as unsearched in print.
- **Jeffrey C. Lagarias**, *"The 3x+1 problem: An annotated bibliography"* ([arXiv:math/0309224](https://arxiv.org/abs/math/0309224), [arXiv:math/0608208](https://arxiv.org/abs/math/0608208)) — Annotated bibliographies keyword-searched during prior-work verification.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
