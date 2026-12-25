# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-rational verifier for triple-or-subtract-one-and-flip (Draft 3). | Sections 2, 3, 4, 7 | 56 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner hero figure at 1:1 print scale (6.50in x 1.55in, 300 DPI). | not named in the text | 145 s |
| `paper/figures/make_orbits_and_climber.py` | Generate Figure 2: Worked orbits (4/7, 2/7, 5) and climber 1189/1549 (300 DPI). | not named in the text | 9 s |
| `paper/figures/make_sharp_edge_family.py` | Generate Figure 3: Sharp-edge multiplier comparison k = 2, 3, 4 on H <= 500 (300 DPI). | not named in the text | 35 s |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Prop. 7 (Section 4.1 secondary): Hermetic exact-rational Python replay (compute.py) verifies all 152,231 reduced fractions of height <= 500 for k = 2, 3, 4 (k = 4: 152,162 reach 1 and 69 enter the 203/605 40-cycle; k = 2: H_max <= 2H(x) - 2 for x != 1), all 608,383 fractions of height <= 1,000 for k = 3, Fraction vs. pair cross-checks on p, q <= 100 (6,087 pairs), finite checks of Theorems 1-2 (76,115 flips, n <= 80, 1,600 pairs), exhaustive L <= 20 search (524,287 words, 74 positive rational word-root occurrences, 8 branch-valid positive occurrences, 28,569 DFA leaves matching Lean), least periods (40, 40, 26), disjointness of the two T_4 40-cycles (50/83 preperiod 0), first-hit times of all Prop. 5(3) witnesses, and 4/4 control checks (3 negative-mutation perturbations + Sec. 1 baseline) | by the program, not in Lean | `paper/compute.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-24-v7 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `aae1876a7d2d329d24ec4ca3158604989d4825c4e49872b362614c6709adbfce`; of this copy: `432836410f88faebace0835f4ca0d042892fafb6e4b106a2c0cb9003b4e21af0`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
