#!/usr/bin/env python3
"""Generate 300 DPI collision word-length and multiplier landscape figure."""
import argparse
import math
from fractions import Fraction as F
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
LIGHT_BLUE = "#7FB3D5"
GOLD = "#D49B1A"
RED = "#A62626"
MUTED = "#4A5568"
INK = "#1A1A1A"
PALE_BG = "#F7F9FB"

FREE = [(3, 2), (10, 3), (-5, 4)]


def nearest_dist(p, q):
    r = F(p, q)
    return float(min(abs(r - F(fp, fq)) for fp, fq in FREE))


def main():
    p = argparse.ArgumentParser(description="Generate collision_landscape.png.")
    # The archived tables sit beside this figure folder (the copies that
    # compute.py audits), so the figure rebuilds from the paper archive.
    p.add_argument("-d", "--data-dir", type=Path, default=Path(__file__).resolve().parent.parent / "data")
    p.add_argument("-o", "--out", type=Path, default=Path(__file__).resolve().parent / "collision_landscape.png")
    args = p.parse_args()

    data_dir = args.data_dir
    census_path = data_dir / "census.tsv"
    allm_path = data_dir / "falsifier-allM.txt"
    near_path = data_dir / "falsifier-nearfree.tsv"

    # Load census.tsv (H <= 30)
    c_r, c_len = [], []
    with census_path.open() as fh:
        next(fh)
        for line in fh:
            num, den, mstar, nlet = (int(x) for x in line.split())
            if den > 0 and mstar > 0 and -3 <= num / den <= 5:
                c_r.append(num / den)
                c_len.append(nlet)

    # Load falsifier-allM.txt (H <= 100, finite colliding)
    a_d, a_m = [], []
    with allm_path.open() as fh:
        for line in fh:
            num, den, mstar, _ = (int(x) for x in line.split())
            if den > 0:
                a_d.append(nearest_dist(num, den))
                a_m.append(mstar)

    # Load falsifier-nearfree.tsv (1,460 near-free ratios q=101..300)
    n_d, n_m = [], []
    with near_path.open() as fh:
        next(fh)
        for line in fh:
            parts = line.split()
            num, den, mstar = int(parts[0]), int(parts[1]), int(parts[4])
            n_d.append(nearest_dist(num, den))
            n_m.append(mstar)

    # OLS log-log fit on near-free points
    xs = np.log(1.0 / np.array(n_d))
    ys = np.log(np.array(n_m, dtype=float))
    slope, icept = np.polyfit(xs, ys, 1)

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica", "DejaVu Sans"],
        "axes.edgecolor": MUTED,
        "axes.linewidth": 0.7,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.5, 2.75), dpi=300, facecolor="white",
                                   gridspec_kw={"width_ratios": [1.0, 1.15], "wspace": 0.26})

    # === Panel A: Word length vs r (H <= 30, 963 ratios in [-3, 5]) ===
    ax1.set_facecolor(PALE_BG)
    ax1.scatter(c_r, c_len, s=10, color=NAVY, alpha=0.72, edgecolors="none", zorder=2)

    for (fp, fq), lbl, xoff, ha in [
        ((-5, 4), "-5/4 free", -0.10, "right"),
        ((3, 2), "3/2 free", 0.10, "left"),
        ((10, 3), "10/3 free", 0.10, "left"),
    ]:
        xv = fp / fq
        ax1.axvline(xv, color=RED, lw=1.0, ls="--", zorder=3)
        ax1.text(xv + xoff, 17.3, lbl, fontsize=7.5, fontweight="bold", color=RED, ha=ha, va="top")

    # Callout r = -29/23 (15 letters)
    ax1.scatter([-29 / 23], [15], s=32, color=RED, zorder=4)
    ax1.annotate("r = -29/23\n(15 letters)", xy=(-29 / 23, 15), xytext=(-0.75, 13.9),
                 fontsize=7.4, fontweight="bold", color=DARK_NAVY,
                 arrowprops=dict(arrowstyle="->", color=DARK_NAVY, lw=0.85))

    ax1.set_xlim(-3.05, 5.05)
    ax1.set_ylim(1, 17.5)
    ax1.set_xlabel("Invariant ratio $r = (5a - c)/(2a - b)$", fontsize=8.5, color=INK)
    ax1.set_ylabel("Longer word length in smallest collision", fontsize=8.5, color=INK)
    ax1.set_title("A. Word length, height $\\leq 30$ (963 colliding)", fontsize=9.2, fontweight="bold", color=DARK_NAVY, loc="left", pad=6)
    ax1.grid(axis="y", color="#DCE3EA", lw=0.55, zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.tick_params(labelsize=8.0, colors=INK)

    # === Panel B: Log-log M* vs distance to nearest free pole ===
    ax2.set_facecolor(PALE_BG)
    ax2.scatter(a_d, a_m, s=3.5, color=LIGHT_BLUE, alpha=0.55, edgecolors="none",
                label=f"Height $\\leq 100$ ({len(a_m):,})", zorder=2, rasterized=True)
    ax2.scatter(n_d, n_m, s=7.5, color=DARK_NAVY, alpha=0.75, edgecolors="none",
                label=f"Near-free, $q \\leq 300$ ({len(n_m):,})", zorder=3)

    d_grid = np.logspace(math.log10(min(n_d)), math.log10(max(n_d)), 80)
    ax2.plot(d_grid, np.exp(icept) * d_grid ** (-slope), color=GOLD, lw=1.8, zorder=4,
             label=f"Fit $\\ln M^* \\approx {slope:.3f}\\,\\ln(1/d) + {icept:.3f}$")

    # Mark -321/257 (red) and label -86/69
    d_max_n = nearest_dist(-321, 257)
    ax2.scatter([d_max_n], [2176782336], s=32, color=RED, zorder=5)
    # The red point (r = -321/257) is named in the caption; a text label
    # here would sit under the legend.

    d_max_a = nearest_dist(-86, 69)
    ax2.scatter([d_max_a], [30233088], s=26, color=GOLD, edgecolor=DARK_NAVY, lw=0.6, zorder=5)
    ax2.annotate("r = -86/69 ($M^* = 30{,}233{,}088$)", xy=(d_max_a, 30233088),
                 xytext=(60, 6.5e6), fontsize=7.1, color=DARK_NAVY,
                 arrowprops=dict(arrowstyle="->", color=DARK_NAVY, lw=0.8))

    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.invert_xaxis()
    ax2.set_xlim(150, 5e-4)
    ax2.set_ylim(3, 6e9)
    ax2.set_xlabel("Distance $d(r)$ to nearest free pole (closer $\\rightarrow$ right)", fontsize=8.5, color=INK)
    ax2.set_ylabel("Smallest-collision multiplier $M^*$", fontsize=8.5, color=INK)
    ax2.set_title("B. Growth of $M^*$ near the free ratios", fontsize=9.2, fontweight="bold", color=DARK_NAVY, loc="left", pad=6)
    ax2.legend(fontsize=7.1, frameon=True, facecolor="white", edgecolor="#DCE3EA", loc="upper left")
    ax2.grid(True, which="major", color="#DCE3EA", lw=0.5, zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.tick_params(labelsize=8.0, colors=INK)

    args.out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(args.out, dpi=300, bbox_inches="tight", pad_inches=0.08, facecolor="white")
    plt.close(fig)
    print(f"Wrote {args.out.name}: panel A={len(c_r)} pts, panel B={len(a_m)}+{len(n_m)} pts, fit={slope:.3f}*log(1/d)+{icept:.3f}")


if __name__ == "__main__":
    main()
