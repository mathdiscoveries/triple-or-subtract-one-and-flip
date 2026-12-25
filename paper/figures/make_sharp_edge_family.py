#!/usr/bin/env python3
"""Generate Figure 3: Sharp-edge multiplier comparison k = 2, 3, 4 on H <= 500 (300 DPI)."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from compute import height_pair, reduced_upto, step_pair  # noqa: E402

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A10"
GREEN = "#1E6B45"
RED = "#A62626"
MUTED = "#4A5568"
INK = "#1A1A1A"


def collect(k: int, top: int):
    memo: dict[tuple[int, int], tuple[str, int]] = {(1, 1): ("one", 1)}
    best: dict[int, tuple[float, tuple[int, int]]] = {}
    stray: list[tuple[int, float]] = []
    n_one = 0
    n_loop = 0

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
        if tag == "one":
            n_one += 1
        else:
            n_loop += 1
            stray.append((h0, ratio))
        if ratio > best.get(h0, (0.0, (1, 1)))[0]:
            best[h0] = (ratio, start)

    return n_one, n_loop, best, stray


def main() -> int:
    ap = argparse.ArgumentParser(description="Build sharp_edge_family.png")
    ap.add_argument(
        "-o",
        "--out",
        default=str(Path(__file__).resolve().parent / "sharp_edge_family.png"),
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

    top = 500
    data = {k: collect(k, top) for k in (2, 3, 4)}

    fig, axes = plt.subplots(1, 3, figsize=(7.00, 2.55), sharey=True)
    fig.patch.set_facecolor("white")

    titles = {
        2: "k = 2: proved (Thm. 3)",
        3: "k = 3: this map (unsettled)",
        4: "k = 4: extra 40-cycle",
    }
    colors = {2: GREEN, 3: NAVY, 4: GOLD}

    for ax, k in zip(axes, (2, 3, 4)):
        n_one, n_loop, best, stray = data[k]
        hs = sorted(best)
        ys = [best[h][0] for h in hs]
        ax.plot(hs, ys, ".", ms=2.2, color=colors[k], zorder=3, label="max climb at height H")
        if k == 2:
            ax.axhline(2.0, color=GREEN, ls="--", lw=0.85, zorder=2)
        if stray:
            ax.plot([s[0] for s in stray], [s[1] for s in stray], "x", ms=3.8, mew=0.8, color=RED, zorder=5, label="enters 40-cycle (69)")
        ax.set_yscale("log")
        ax.set_ylim(0.5, 1e52)
        ax.set_xlim(0, top + 12)
        ax.set_xticks([0, 250, 500])
        ax.set_xlabel("Start height H = max(p, q)", fontsize=7.8, color=INK)
        ax.set_title(titles[k], fontsize=8.5, fontweight="bold", color=colors[k] if k != 4 else RED, loc="left", pad=5)
        ax.grid(axis="y", color="#E6EAEE", lw=0.5)
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)

        if k == 2:
            note = "All 152,231 reach 1\nMax climb: 1.996× (249/499)\n" + r"Bound: $H_{\max} \leq 2H - 2$ ($x \neq 1$)"
        elif k == 3:
            note = "All 152,231 reach 1\nMax climb: 432.7× (40/469)\nExternal: H ≤ 10⁵ all reach 1"
        else:
            note = "152,162 reach 1; 69 loop\nMax climb: 1.30×10³¹× (82/457)\n40-cycle min: 203/605 (×)"
        ax.text(
            0.04, 0.975, note, transform=ax.transAxes, fontsize=6.9, color=INK,
            va="top", ha="left",
            bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#D8E0E8", lw=0.6, alpha=0.95),
            zorder=6,
        )

    axes[0].set_ylabel("Peak height / start height (log)", fontsize=8.0, color=INK)
    axes[0].set_yticks([1, 1e6, 1e12, 1e18, 1e24, 1e30, 1e36])
    axes[0].set_yticklabels(["1", r"$10^6$", r"$10^{12}$", r"$10^{18}$", r"$10^{24}$", r"$10^{30}$", r"$10^{36}$"])

    fig.subplots_adjust(left=0.085, right=0.988, top=0.87, bottom=0.18, wspace=0.12)
    out = Path(args.out)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(
        f"wrote {out.name} (7.00x2.55 in @ 300 DPI); "
        f"k2_one={data[2][0]}, k3_one={data[3][0]}, k4_one={data[4][0]}, k4_loop={data[4][1]}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
