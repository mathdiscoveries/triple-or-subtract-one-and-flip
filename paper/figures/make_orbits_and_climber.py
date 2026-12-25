#!/usr/bin/env python3
"""Generate Figure 2: Worked orbits (4/7, 2/7, 5) and climber 1189/1549 (300 DPI)."""

from __future__ import annotations

import argparse
from fractions import Fraction
import math
from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from compute import height_frac, orbit_frac  # noqa: E402

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A10"
GREEN = "#1E6B45"
RED = "#A62626"
MUTED = "#4A5568"
INK = "#1A1A1A"
TINT = "#EDF3F7"


def main() -> int:
    ap = argparse.ArgumentParser(description="Build orbits_and_climber.png")
    ap.add_argument(
        "-o",
        "--out",
        default=str(Path(__file__).resolve().parent / "orbits_and_climber.png"),
        help="Output PNG path",
    )
    args = ap.parse_args()

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "font.size": 8.0,
        "axes.edgecolor": "#8AA0B0",
        "axes.linewidth": 0.7,
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2,
        figsize=(7.00, 2.75),
        gridspec_kw={"width_ratios": [1.05, 1.15]},
    )
    fig.patch.set_facecolor("white")

    # ---- Panel A: Worked orbits 4/7, 2/7, and 5 ----
    specs = [
        (Fraction(4, 7), "4/7 (6 steps)", GREEN, "--"),
        (Fraction(2, 7), "2/7 (9 steps)", GOLD, "-."),
        (Fraction(5, 1), "5 (17 steps)", NAVY, "-"),
    ]
    for x0, lbl, col, ls in specs:
        orb = orbit_frac(x0, 3)
        hs = [height_frac(v) for v in orb]
        xs = np.arange(len(hs))
        ax1.plot(xs, hs, color=col, lw=1.45, ls=ls, label=lbl, zorder=2)
        # Mark cancellation steps (x <= 1 with 3 | q) as hollow green diamonds
        for i, v in enumerate(orb[:-1]):
            if v <= 1 and v.denominator % 3 == 0:
                ax1.scatter([i], [hs[i]], marker="D", s=34, facecolors="white", edgecolors=RED, lw=1.2, zorder=5)
            else:
                ax1.scatter([i], [hs[i]], s=14, color=col, zorder=4)
        ax1.scatter([len(hs) - 1], [1], s=18, color=col, zorder=4)

    # Dummy legend handle for mod-3 cancellation
    ax1.scatter([], [], marker="D", s=34, facecolors="white", edgecolors=RED, lw=1.2, label="3 | q cancellation")

    ax1.annotate("24/13", xy=(11, 24), xytext=(12.2, 23.2), fontsize=7.5, fontweight="bold", color=NAVY)
    ax1.annotate("2/9 → 2/3", xy=(14, 9), xytext=(12.4, 14.6), fontsize=7.3, fontweight="bold", color=RED,
                 arrowprops=dict(arrowstyle="->", color=RED, lw=0.7, shrinkA=1, shrinkB=2))
    ax1.annotate("21/11", xy=(4, 21), xytext=(5.1, 21.3), fontsize=7.4, fontweight="bold", color=GOLD)
    ax1.set_xlim(-0.5, 17.8)
    ax1.set_ylim(0, 31.8)
    ax1.set_xticks([0, 3, 6, 9, 12, 15, 17])
    ax1.set_yticks([0, 5, 10, 15, 20, 25])
    ax1.set_xlabel("Step", fontsize=8.2, color=INK)
    ax1.set_ylabel("Height max(p, q)", fontsize=8.2, color=INK)
    ax1.set_title("A. Worked orbits: 4/7, 2/7, and 5", fontsize=8.8, fontweight="bold", color=DARK_NAVY, loc="left", pad=5)
    ax1.grid(axis="y", color="#E6EAEE", lw=0.5)
    ax1.legend(loc="upper center", ncol=2, frameon=True, facecolor="white", edgecolor="#D8E0E8", fontsize=6.9, handlelength=1.6, columnspacing=1.0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # ---- Panel B: Climber 1189/1549 ----
    orb_c = orbit_frac(Fraction(1189, 1549), 3)
    hs_c = [height_frac(v) for v in orb_c]
    xs_c = np.arange(len(hs_c))
    peak_h = max(hs_c)
    peak_i = hs_c.index(peak_h)

    ax2.axvspan(0, 40, color=TINT, alpha=0.90, zorder=0)
    ax2.plot(xs_c, hs_c, color=NAVY, lw=1.35, zorder=2, label="H(Tⁿ(1189/1549))")

    # Theoretical shadowing slope: (1/x*)^(n/2) from start height 1549 over steps 0..40
    x_star = (1.0 + math.sqrt(13.0)) / 6.0
    rate = 1.0 / x_star  # ~ 1.3027756 every 2 steps
    ref_x = np.arange(0, 41, 2)
    ref_y = 1549.0 * (rate ** (ref_x / 2.0))
    ax2.plot(ref_x, ref_y, color=GOLD, lw=1.2, ls="--", zorder=3, label=r"$(1/x^*)^{n/2}$ (×1.303 / 2 steps)")

    # Mark mod-3 cancellations on 1189/1549
    canc_x = [i for i, v in enumerate(orb_c[:-1]) if v <= 1 and v.denominator % 3 == 0]
    ax2.scatter(canc_x, [hs_c[i] for i in canc_x], marker="D", s=22, facecolors="white", edgecolors=GREEN, lw=1.0, zorder=4, label="3 | q cancellation (10)")
    ax2.scatter([peak_i], [peak_h], s=28, color=RED, zorder=5)

    ax2.set_yscale("log")
    ax2.set_ylim(0.6, 1.4e7)
    ax2.set_xlim(-2, 106)
    ax2.set_yticks([1, 1e2, 1e4, 1e6])
    ax2.set_yticklabels(["1", r"$10^2$", r"$10^4$", r"$10^6$"])
    ax2.set_xticks([0, 20, 40, 51, 75, 103])
    ax2.set_xlabel("Step", fontsize=8.2, color=INK)
    ax2.set_ylabel("Height max(p, q) (log)", fontsize=8.2, color=INK)
    ax2.set_title("B. Shadowing climber: 1189/1549", fontsize=8.8, fontweight="bold", color=DARK_NAVY, loc="left", pad=5)
    ax2.grid(axis="y", color="#E6EAEE", lw=0.5)
    ax2.annotate(
        "Peak 2,433,927\n(step 51, 1,571×)", xy=(peak_i, peak_h), xytext=(62, 1.5e6),
        fontsize=7.3, fontweight="bold", color=RED,
        arrowprops=dict(arrowstyle="->", color=RED, lw=0.75, shrinkA=1, shrinkB=2),
    )
    ax2.text(19, 1.2e6, "Leading 3s in CF\n(steps 0–40)", ha="center", va="center", fontsize=6.9, color=MUTED)
    ax2.legend(loc="lower left", frameon=True, facecolor="white", edgecolor="#D8E0E8", fontsize=6.9, handlelength=1.6)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    fig.subplots_adjust(left=0.075, right=0.985, top=0.88, bottom=0.16, wspace=0.28)
    out = Path(args.out)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"wrote {out.name} (7.00x2.75 in @ 300 DPI); climber_canc={len(canc_x)}, peak={peak_h}@{peak_i}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
