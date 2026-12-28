#!/usr/bin/env python3
"""Generate 300 DPI backward stick-tiling vs overlapping collision figure."""
import argparse
from fractions import Fraction as F
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
GREEN = "#1E6B45"
RED = "#A62626"
MUTED = "#4A5568"
INK = "#1A1A1A"
PANEL = "#F7F9FB"
RULE = "#CBD5E0"

SLOPE = {"2": 2, "3": 3, "6": 6}
COLORS = {"3": NAVY, "6": GOLD, "2": GREEN}


def inv_piece(word, stick, abc):
    add = {"2": F(abc[0]), "3": F(abc[1]), "6": F(abc[2])}
    lo, hi = stick
    for ch in reversed(word):
        lo, hi = (lo - add[ch]) / SLOPE[ch], (hi - add[ch]) / SLOPE[ch]
    return lo, hi


def main():
    p = argparse.ArgumentParser(description="Generate stick_tiling_vs_collision.png.")
    p.add_argument("-o", "--out", type=Path, default=Path(__file__).resolve().parent / "stick_tiling_vs_collision.png")
    args = p.parse_args()

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica", "DejaVu Sans"],
        "axes.edgecolor": MUTED,
        "axes.linewidth": 0.7,
    })

    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(7.6, 3.05), dpi=300, facecolor="white",
                                   gridspec_kw={"height_ratios": [1.15, 1.0], "hspace": 0.62})

    # === Panel A: Free Klarner triple (0, 2, 3), r = 3/2 on [-1, 0] ===
    stick1 = (F(-1), F(0))
    abc1 = (0, 2, 3)
    ax1.set_facecolor("white")

    y_levels = [3.15, 2.20, 1.25, 0.30]
    bar_h = 0.60

    # Depth 0: whole stick
    ax1.add_patch(patches.Rectangle((-1.0, y_levels[0]), 1.0, bar_h, facecolor="#E2E8F0", edgecolor=MUTED, lw=0.8))
    ax1.text(-0.5, y_levels[0] + bar_h / 2, "Whole stick  I = [-1, 0]   (length 1)", fontsize=8.3,
             fontweight="bold", color=INK, ha="center", va="center")

    # Depth 1: 3 pieces
    for ch, lbl in [("3", "3: [-1, -2/3]  (1/3)"), ("6", "6  (1/6)"), ("2", "2: [-1/2, 0]  (1/2)")]:
        lo, hi = inv_piece(ch, stick1, abc1)
        ax1.add_patch(patches.Rectangle((float(lo), y_levels[1]), float(hi - lo), bar_h,
                                        facecolor=COLORS[ch], edgecolor="white", lw=0.9, alpha=0.92))
        ax1.text(float(lo + hi) / 2, y_levels[1] + bar_h / 2, lbl, fontsize=7.8,
                 fontweight="bold", color="white", ha="center", va="center")

    # Depth 2: 9 pieces
    for w1 in "362":
        for w2 in "362":
            w = w1 + w2
            lo, hi = inv_piece(w, stick1, abc1)
            width = float(hi - lo)
            ax1.add_patch(patches.Rectangle((float(lo), y_levels[2]), width, bar_h,
                                            facecolor=COLORS[w1], edgecolor="white", lw=0.7, alpha=0.72))
            if width >= 0.08:
                ax1.text(float(lo + hi) / 2, y_levels[2] + bar_h / 2, ".".join(w), fontsize=7.2,
                         fontweight="bold", color="white", ha="center", va="center")

    # Depth 3: 27 pieces
    for w1 in "362":
        for w2 in "362":
            for w3 in "362":
                w = w1 + w2 + w3
                lo, hi = inv_piece(w, stick1, abc1)
                width = float(hi - lo)
                ax1.add_patch(patches.Rectangle((float(lo), y_levels[3]), width, bar_h,
                                                facecolor=COLORS[w1], edgecolor="white", lw=0.45, alpha=0.52))
                if width >= 0.075:
                    ax1.text(float(lo + hi) / 2, y_levels[3] + bar_h / 2, ".".join(w), fontsize=6.6,
                             fontweight="bold", color=INK, ha="center", va="center")

    ax1.set_xlim(-1.02, 0.02)
    ax1.set_ylim(0.05, 3.95)
    ax1.set_yticks([y + bar_h / 2 for y in y_levels])
    ax1.set_yticklabels(["Depth 0\n(1 piece)", "Depth 1\n(3 pieces)", "Depth 2\n(9 pieces)", "Depth 3\n(27 pieces)"],
                        fontsize=8.0, color=INK)
    ax1.set_xticks([-1.0, -2 / 3, -0.5, -1 / 3, 0.0])
    ax1.set_xticklabels(["-1", "-2/3", "-1/2", "-1/3", "0"], fontsize=8.0, color=INK)
    ax1.set_title("A. Free triple (0, 2, 3), r = 3/2: disjoint interiors, total length 1 at every depth",
                  fontsize=9.5, fontweight="bold", color=DARK_NAVY, loc="left", pad=6)
    for s in ("top", "right"):
        ax1.spines[s].set_visible(False)

    # === Panel B: Non-free triple (1, 1, 1), r = 4 on [-1, -1/5] ===
    stick2 = (F(-1), F(-1, 5))
    abc2 = (1, 1, 1)
    ax2.set_facecolor("white")

    # Highlight overlap band [-2/3, -3/5] and open gap (-2/5, -1/3)
    ax2.axvspan(-2 / 3, -3 / 5, facecolor=RED, alpha=0.14, zorder=0)
    ax2.axvspan(-2 / 5, -1 / 3, facecolor="#CBD5E0", alpha=0.35, zorder=0)

    # Depth 1 staggered lanes so overlap between piece 2 and piece 3 is clear
    # Lane y=2.15: piece 2 [-1, -3/5]
    lo, hi = inv_piece("2", stick2, abc2)
    ax2.add_patch(patches.Rectangle((float(lo), 2.18), float(hi - lo), 0.50, facecolor=GREEN, edgecolor="white", lw=0.8, alpha=0.90))
    ax2.text(float(lo + hi) / 2, 2.43, "Piece 2: [-1, -3/5]  (len 2/5)", fontsize=7.8, fontweight="bold", color="white", ha="center", va="center")

    # Lane y=1.48: piece 3 [-2/3, -2/5] and piece 6 [-1/3, -1/5]
    lo3, hi3 = inv_piece("3", stick2, abc2)
    ax2.add_patch(patches.Rectangle((float(lo3), 1.48), float(hi3 - lo3), 0.50, facecolor=NAVY, edgecolor="white", lw=0.8, alpha=0.90))
    ax2.text(float(lo3 + hi3) / 2, 1.73, "Piece 3: [-2/3, -2/5]", fontsize=7.6, fontweight="bold", color="white", ha="center", va="center")

    lo6, hi6 = inv_piece("6", stick2, abc2)
    ax2.add_patch(patches.Rectangle((float(lo6), 1.48), float(hi6 - lo6), 0.50, facecolor=GOLD, edgecolor="white", lw=0.8, alpha=0.92))
    ax2.text(float(lo6 + hi6) / 2, 1.73, "Piece 6", fontsize=7.6, fontweight="bold", color="white", ha="center", va="center")

    # Collision pieces 2.6 (depth 2) and 3.2.2 (depth 3) — exact match [-2/3, -3/5]
    lo_c, hi_c = inv_piece("26", stick2, abc2)
    ax2.add_patch(patches.Rectangle((float(lo_c), 0.80), float(hi_c - lo_c), 0.46, facecolor=RED, edgecolor="white", lw=0.8))
    ax2.text(float(hi_c) + 0.015, 1.03, "2.6 = [-2/3, -3/5]  (12x + 7)", fontsize=7.8, fontweight="bold", color=RED, ha="left", va="center")

    lo_c2, hi_c2 = inv_piece("322", stick2, abc2)
    ax2.add_patch(patches.Rectangle((float(lo_c2), 0.20), float(hi_c2 - lo_c2), 0.46, facecolor=RED, edgecolor="white", lw=0.8))
    ax2.text(float(hi_c2) + 0.015, 0.43, "3.2.2 = [-2/3, -3/5]  (12x + 7)  <-- exact collision", fontsize=7.8, fontweight="bold", color=RED, ha="left", va="center")

    # Overlap & gap annotations
    ax2.text((-2 / 3 - 3 / 5) / 2, 2.77, "Overlap\n(len 1/15)", fontsize=7.2, fontweight="bold", color=RED, ha="center", va="bottom")
    ax2.text((-2 / 5 - 1 / 3) / 2, 2.12, "Gap\n(len 1/15)", fontsize=7.2, color=MUTED, ha="center", va="bottom")

    ax2.set_xlim(-1.02, -0.18)
    ax2.set_ylim(0.05, 3.45)
    ax2.set_yticks([2.43, 1.73, 1.03, 0.43])
    ax2.set_yticklabels(["Depth 1 ($g_2$)", "Depth 1 ($g_3, g_6$)", "Depth 2 (2.6)", "Depth 3 (3.2.2)"], fontsize=8.0, color=INK)
    ax2.set_xticks([-1.0, -2 / 3, -0.6, -0.4, -1 / 3, -0.2])
    ax2.set_xticklabels(["-1", "-2/3", "-3/5", "-2/5", "-1/3", "-1/5"], fontsize=8.0, color=INK)
    ax2.set_title("B. Triple (1, 1, 1), r = 4 on [-1, -1/5]: overlap and collision 2.6 = 3.2.2",
                  fontsize=9.5, fontweight="bold", color=DARK_NAVY, loc="left", pad=6)
    for s in ("top", "right"):
        ax2.spines[s].set_visible(False)

    args.out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(args.out, dpi=300, bbox_inches="tight", pad_inches=0.08, facecolor="white")
    plt.close(fig)
    print(f"Wrote {args.out.name}")


if __name__ == "__main__":
    main()
