#!/usr/bin/env python3
"""Generate Page-1 wide-banner hero figure at 1:1 print scale (6.50in x 1.55in, 300 DPI)."""

from __future__ import annotations

import argparse
from fractions import Fraction
import math
from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Circle, FancyArrowPatch  # noqa: E402
import numpy as np  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from compute import census_k, height_frac, height_pair, orbit_frac, reduced_upto, step_pair  # noqa: E402

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A10"
GREEN = "#1E6B45"
RED = "#A62626"
MUTED = "#4A5568"
INK = "#1A1A1A"
TINT = "#EDF3F7"


def per_height_max_climbs(k: int, top: int) -> tuple[list[int], list[float], list[tuple[int, float]]]:
    """Compute per-height max climb ratio (and stray points) for multiplier k up to top."""
    memo: dict[tuple[int, int], tuple[str, int]] = {(1, 1): ("one", 1)}
    best: dict[int, float] = {}
    stray: list[tuple[int, float]] = []

    for start in reduced_upto(top):
        x = start
        path: list[tuple[int, int]] = []
        seen: dict[tuple[int, int], int] = {}
        while x not in memo and x not in seen:
            seen[x] = len(path)
            path.append(x)
            x = step_pair(x[0], x[1], k)
        if x in memo:
            tag, cur_peak = memo[x]
            for node in reversed(path):
                h_n = height_pair(node[0], node[1])
                if h_n > cur_peak:
                    cur_peak = h_n
                memo[node] = (tag, cur_peak)
        else:
            c0 = seen[x]
            cyc = path[c0:]
            cyc_peak = max(height_pair(p, q) for p, q in cyc)
            for node in cyc:
                memo[node] = ("loop", cyc_peak)
            cur_peak = cyc_peak
            for node in reversed(path[:c0]):
                h_n = height_pair(node[0], node[1])
                if h_n > cur_peak:
                    cur_peak = h_n
                memo[node] = ("loop", cur_peak)

        tag, peak = memo[start]
        h0 = height_pair(start[0], start[1])
        ratio = peak / h0
        if ratio > best.get(h0, 0.0):
            best[h0] = ratio
        if tag != "one":
            stray.append((h0, ratio))

    hs = sorted(best)
    return hs, [best[h] for h in hs], stray


def main() -> int:
    ap = argparse.ArgumentParser(description="Build hero_triple_or_subtract_one_and_flip.png")
    ap.add_argument(
        "-o",
        "--out",
        default=str(Path(__file__).resolve().parent / "hero_triple_or_subtract_one_and_flip.png"),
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

    # 1:1 print scale: 6.50 in x 1.55 in (aspect 4.19:1)
    fig, axes = plt.subplots(
        1, 3,
        figsize=(6.50, 1.55),
        gridspec_kw={"width_ratios": [1.05, 1.15, 1.15]},
    )
    fig.patch.set_facecolor("white")

    # ---- Panel A: 5-cycle attractor pentagon ----
    ax = axes[0]
    ax.set_xlim(-1.48, 1.48)
    ax.set_ylim(-1.26, 1.28)
    ax.set_aspect("equal", adjustable="box")
    ax.axis("off")
    ax.set_title("Known 5-cycle", fontsize=8.5, fontweight="bold", color=DARK_NAVY, loc="left", pad=3)

    # Pentagon vertices clockwise starting at top
    angles_deg = [90, 18, -54, -126, 162]
    labels = ["1", "3", "1/2", "3/2", "2"]
    edges = [
        (0, 1, "×3", NAVY, 0.14),
        (1, 2, "flip", GOLD, 0.14),
        (2, 3, "×3", NAVY, 0.14),
        (3, 4, "flip", GOLD, 0.14),
        (4, 0, "flip", GOLD, 0.14),
    ]
    R = 0.84
    coords = [(R * math.cos(math.radians(a)), R * math.sin(math.radians(a)) - 0.04) for a in angles_deg]
    node_r = 0.27

    for (x, y), lbl in zip(coords, labels):
        fill = NAVY if lbl == "1" else TINT
        fg = "white" if lbl == "1" else DARK_NAVY
        c = Circle((x, y), node_r, facecolor=fill, edgecolor=NAVY, lw=1.0, zorder=4)
        ax.add_patch(c)
        ax.text(x, y - 0.01, lbl, ha="center", va="center", fontsize=7.8, fontweight="bold", color=fg, zorder=5)

    for i, j, elbl, ecol, rad in edges:
        x0, y0 = coords[i]
        x1, y1 = coords[j]
        dx, dy = x1 - x0, y1 - y0
        dist = math.hypot(dx, dy)
        sx, sy = x0 + dx * (node_r + 0.05) / dist, y0 + dy * (node_r + 0.05) / dist
        ex, ey = x1 - dx * (node_r + 0.07) / dist, y1 - dy * (node_r + 0.07) / dist
        arr = FancyArrowPatch(
            (sx, sy), (ex, ey),
            connectionstyle=f"arc3,rad=-{rad}",
            arrowstyle="-|>,head_length=3.6,head_width=2.2",
            color=ecol, lw=1.15, zorder=3,
        )
        ax.add_patch(arr)
        mx, my = 0.5 * (x0 + x1), 0.5 * (y0 + y1)
        nx, ny = mx, my + 0.04
        nlen = math.hypot(nx, ny)
        ox, oy = mx + 0.36 * nx / nlen, my + 0.32 * ny / nlen
        if i == 2 and j == 3:
            oy -= 0.07
        ax.text(ox, oy, elbl, ha="center", va="center", fontsize=7.1, fontweight="bold", color=ecol, zorder=5)

    # ---- Panel B: 1189/1549 excursion ----
    ax = axes[1]
    orb = orbit_frac(Fraction(1189, 1549), 3)
    hs = [height_frac(v) for v in orb]
    steps = np.arange(len(hs))
    peak_h = max(hs)
    peak_i = hs.index(peak_h)
    ax.axvspan(0, 40, color="#EDF3F7", alpha=0.85, zorder=0)
    ax.plot(steps, hs, color=NAVY, lw=1.25, zorder=2)
    ax.scatter([peak_i], [peak_h], s=22, color=RED, zorder=4)
    ax.set_yscale("log")
    ax.set_ylim(0.6, 1.2e7)
    ax.set_xlim(-2, 106)
    ax.set_yticks([1, 1e2, 1e4, 1e6])
    ax.set_yticklabels(["1", r"$10^2$", r"$10^4$", r"$10^6$"], fontsize=7.5)
    ax.set_xticks([0, 51, 103])
    ax.set_xticklabels(["0", "51", "103"], fontsize=7.5)
    ax.set_xlabel("Step (1189/1549)", fontsize=7.8, labelpad=1.5, color=INK)
    ax.set_ylabel("Height (log)", fontsize=7.8, labelpad=1.0, color=INK)
    ax.set_title("Climber: 1189/1549", fontsize=8.5, fontweight="bold", color=NAVY, loc="left", pad=3)
    ax.text(20, 4.5, "shadow\nnear x*", ha="center", va="center", fontsize=6.8, color=MUTED)
    ax.annotate(
        "2.43M", xy=(peak_i, peak_h), xytext=(65, 2.2e6),
        fontsize=7.5, fontweight="bold", color=RED,
        arrowprops=dict(arrowstyle="->", color=RED, lw=0.65, shrinkA=1, shrinkB=2),
    )
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # ---- Panel C: Sharp edge across k = 2, 3, 4 (H <= 500) ----
    ax = axes[2]
    h2, r2, _ = per_height_max_climbs(2, 500)
    h3, r3, _ = per_height_max_climbs(3, 500)
    h4, r4, stray4 = per_height_max_climbs(4, 500)

    ax.plot(h4, r4, ".", ms=1.8, color=GOLD, alpha=0.80)
    ax.plot(h3, r3, ".", ms=2.0, color=NAVY, alpha=0.90)
    ax.plot(h2, r2, ".", ms=2.0, color=GREEN, alpha=0.90)
    if stray4:
        ax.plot([s[0] for s in stray4], [s[1] for s in stray4], "x", ms=2.6, mew=0.65, color=RED, zorder=5)
    ax.set_yscale("log")
    ax.set_ylim(0.5, 1e36)
    ax.set_xlim(0, 515)
    ax.set_yticks([1, 1e10, 1e20, 1e30])
    ax.set_yticklabels(["1", r"$10^{10}$", r"$10^{20}$", r"$10^{30}$"], fontsize=7.5)
    ax.set_xticks([0, 250, 500])
    ax.set_xticklabels(["0", "250", "500"], fontsize=7.5)
    ax.set_xlabel("Start height H ≤ 500", fontsize=7.8, labelpad=1.5, color=INK)
    ax.set_ylabel("Max climb", fontsize=7.8, labelpad=1.0, color=INK)
    ax.set_title("Sharp edge: k = 2, 3, 4", fontsize=8.5, fontweight="bold", color=DARK_NAVY, loc="left", pad=3)
    # Clean stacked legend in upper-left open white space (zero overlap with data points)
    ax.set_ylim(0.5, 1e39)
    ax.text(14, 2e35, "k=4: 40-cycle (×)", fontsize=6.8, fontweight="bold", color=RED, va="center",
            bbox=dict(fc="white", ec="none", alpha=0.85, pad=0.4))
    ax.text(14, 2e28, "k=3: max ≈433×", fontsize=6.8, fontweight="bold", color=NAVY, va="center",
            bbox=dict(fc="white", ec="none", alpha=0.85, pad=0.4))
    ax.text(14, 2e21, "k=2: ≤2× (proved)", fontsize=6.8, fontweight="bold", color=GREEN, va="center",
            bbox=dict(fc="white", ec="none", alpha=0.85, pad=0.4))
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    fig.subplots_adjust(left=0.01, right=0.988, top=0.84, bottom=0.23, wspace=0.36)
    out = Path(args.out)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(
        f"wrote {out.name} (6.50x1.55 in @ 300 DPI); "
        f"climber_steps={len(hs)-1}, peak={peak_h}@{peak_i}, "
        f"k2_max={max(r2):.3f}, k3_max={max(r3):.1f}, k4_stray={len(stray4)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
