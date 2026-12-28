#!/usr/bin/env python3
"""Generate the 300 DPI page-1 hero graphic for free-2-3-6-machines.

Printed at 1:1 scale: 6.51 in x 1.70 in (1953 x 510 px, aspect 3.83:1),
with every label at 8 pt or larger. Reads the archived height-100 table
`data/falsifier-allM.txt` beside this figure folder.
"""

# Standard Library
import argparse
from fractions import Fraction as F
import math
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.patches as patches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'data' / 'falsifier-allM.txt'

NAVY = '#1B4F72'
GOLD = '#D49B1A'
GREEN = '#1E6B45'
RED = '#A62626'
MUTED = '#4A5568'
INK = '#1A1A1A'
PALE_BG = '#F7F9FB'

TITLE = 8.6
LABEL = 8.0


def inv_piece(word, stick, abc):
    """Backward cylinder g_w(stick) with g_m(y) = (y - t_m)/m."""
    add = {'2': F(abc[0]), '3': F(abc[1]), '6': F(abc[2])}
    slope = {'2': 2, '3': 3, '6': 6}
    lo, hi = stick
    for ch in reversed(word):
        lo, hi = (lo - add[ch]) / slope[ch], (hi - add[ch]) / slope[ch]
    return float(lo), float(hi)


def read_points(infile: Path) -> tuple[list[float], list[float]]:
    r_vals, m_vals = [], []
    with infile.open(encoding='utf-8') as fh:
        for line in fh:
            num, den, mstar, _ = (int(x) for x in line.split())
            if den == 0:
                continue
            val = num / den
            if -2.5 <= val <= 4.5:
                r_vals.append(val)
                m_vals.append(math.log10(mstar))
    return r_vals, m_vals


def strip_axes(ax) -> None:
    for side in ('top', 'right', 'left'):
        ax.spines[side].set_visible(False)
    ax.set_yticks([])
    ax.tick_params(axis='x', length=2.5, pad=2, colors=MUTED)


def panel_tiling(ax) -> None:
    """Panel A: the free triple (0, 2, 3) tiles [-1, 0] exactly."""
    stick, abc = (F(-1), F(0)), (0, 2, 3)
    cols = {'3': NAVY, '6': GOLD, '2': GREEN}
    for ch, lbl in (('3', '3 (1/3)'), ('6', '6'), ('2', '2 (1/2)')):
        lo, hi = inv_piece(ch, stick, abc)
        ax.add_patch(patches.Rectangle((lo, 0.52), hi - lo, 0.30,
                                       facecolor=cols[ch], edgecolor='white',
                                       lw=0.7, alpha=0.92))
        ax.text((lo + hi) / 2, 0.67, lbl, color='white', fontsize=LABEL,
                fontweight='bold', ha='center', va='center')
    for w1 in '362':
        for w2 in '362':
            lo, hi = inv_piece(w1 + w2, stick, abc)
            ax.add_patch(patches.Rectangle((lo, 0.14), hi - lo, 0.28,
                                           facecolor=cols[w1],
                                           edgecolor='white', lw=0.45,
                                           alpha=0.58))
    ax.text(-0.5, 0.0, '1/3 + 1/6 + 1/2 = 1, disjoint interiors', fontsize=LABEL,
            color=GREEN, ha='center', va='bottom')
    ax.set_title('A. Exact tiling at r = 3/2 (free)', fontsize=TITLE,
                 fontweight='bold', color=INK, pad=3)
    ax.set_xlim(-1.03, 0.03)
    ax.set_ylim(-0.02, 0.9)
    ax.set_xticks([-1.0, -2 / 3, -0.5, 0.0])
    ax.set_xticklabels(['-1', '-2/3', '-1/2', '0'], fontsize=LABEL,
                       color=INK)
    strip_axes(ax)


def panel_overlap(ax) -> None:
    """Panel B: at (1, 1, 1) the pieces overlap and 2.6 = 3.2.2."""
    stick, abc = (F(-1), F(-1, 5)), (1, 1, 1)
    lanes = (('2', 0.60, GREEN), ('3', 0.33, NAVY), ('6', 0.33, GOLD))
    for ch, y0, col in lanes:
        lo, hi = inv_piece(ch, stick, abc)
        ax.add_patch(patches.Rectangle((lo, y0), hi - lo, 0.22,
                                       facecolor=col, edgecolor='white',
                                       lw=0.6, alpha=0.88))
        ax.text((lo + hi) / 2, y0 + 0.11, ch, color='white', fontsize=LABEL,
                fontweight='bold', ha='center', va='center')
    c_lo, c_hi = inv_piece('26', stick, abc)
    ax.axvspan(c_lo, c_hi, ymin=0.17, ymax=0.92, facecolor=RED, alpha=0.18,
               zorder=0)
    ax.add_patch(patches.Rectangle((c_lo, 0.15), c_hi - c_lo, 0.14,
                                   facecolor=RED, edgecolor=RED, lw=0.7))
    ax.text(-0.6, 0.0, '2.6 = 3.2.2 = 12x + 7', fontsize=LABEL,
            fontweight='bold', color=RED, ha='center', va='bottom')
    ax.set_title('B. Overlap at r = 4 (collision)', fontsize=TITLE,
                 fontweight='bold', color=INK, pad=3)
    ax.set_xlim(-1.03, -0.17)
    ax.set_ylim(-0.02, 0.9)
    ax.set_xticks([-1.0, -0.6, -0.2])
    ax.set_xticklabels(['-1', '-3/5', '-1/5'], fontsize=LABEL, color=INK)
    strip_axes(ax)


def panel_landscape(ax, r_vals, m_vals) -> None:
    """Panel C: minimal collision multipliers peak only at three poles."""
    ax.set_facecolor(PALE_BG)
    ax.scatter(r_vals, m_vals, s=1.4, color=NAVY, alpha=0.45,
               edgecolors='none', rasterized=True)
    for pole, lbl, xoff, ha in ((-1.25, '-5/4', -0.1, 'right'),
                                (1.5, '3/2', 0.1, 'left'),
                                (10 / 3, '10/3', 0.1, 'left')):
        ax.axvline(pole, color=RED, lw=0.95, ls='--', zorder=3)
        ax.text(pole + xoff, 7.75, lbl, fontsize=LABEL, fontweight='bold',
                color=RED, ha=ha, va='top')
    ax.set_xlim(-2.5, 4.5)
    ax.set_ylim(0.5, 8.0)
    ax.set_yticks([1, 4, 7])
    ax.set_yticklabels(['$10^1$', '$10^4$', '$10^7$'], fontsize=LABEL,
                       color=INK)
    ax.set_xticks([-2, -1, 0, 1, 2, 3, 4])
    ax.set_xticklabels(['-2', '-1', '0', '1', '2', '3', '4'],
                       fontsize=LABEL, color=INK)
    ax.set_xlabel('ratio $r = (5a - c)/(2a - b)$', fontsize=LABEL,
                  color=INK, labelpad=1.0)
    ax.set_ylabel('min $M^*$', fontsize=LABEL, color=INK, labelpad=1.0)
    ax.set_title('C. Free poles at height $\\leq 100$', fontsize=TITLE,
                 fontweight='bold', color=INK, pad=3)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
    ax.tick_params(length=2.2, pad=1.5, colors=MUTED)
    ax.grid(axis='y', color='#DCE3EA', lw=0.45, zorder=0)


def main() -> None:
    parser = argparse.ArgumentParser(description='Generate the hero figure.')
    parser.add_argument('-i', '--infile', type=Path, default=DATA,
                        help='archived height-100 table')
    parser.add_argument('-o', '--outfile', type=Path,
                        default=HERE / 'hero_free_2_3_6_machines.png',
                        help='output PNG')
    args = parser.parse_args()
    r_vals, m_vals = read_points(args.infile)

    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['Helvetica', 'DejaVu Sans'],
        'axes.edgecolor': MUTED,
        'axes.linewidth': 0.6,
    })
    fig = plt.figure(figsize=(6.51, 1.70), dpi=300, facecolor='white')
    grid = fig.add_gridspec(1, 3, width_ratios=[1.0, 1.0, 1.45], wspace=0.28,
                            left=0.015, right=0.99, top=0.86, bottom=0.23)
    panel_tiling(fig.add_subplot(grid[0, 0]))
    panel_overlap(fig.add_subplot(grid[0, 1]))
    panel_landscape(fig.add_subplot(grid[0, 2]), r_vals, m_vals)
    args.outfile.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(args.outfile, dpi=300, facecolor='white')
    plt.close(fig)
    print(f'Wrote {args.outfile.name} ({len(r_vals)} finite height <= 100 '
          'points in [-2.5, 4.5])')


if __name__ == '__main__':
    main()
