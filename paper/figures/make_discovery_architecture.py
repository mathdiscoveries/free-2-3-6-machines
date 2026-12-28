#!/usr/bin/env python3
"""Generate the compact results-architecture schematic (300 DPI).

Printed at 1:1 scale across the text width (7.0 in x 1.45 in): the
kernel-checked algebraic core, the kernel-checked height-100 closure, and
the computations and open question outside the Lean trust boundary.
"""

# Standard Library
import argparse
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.patches as patches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

HERE = Path(__file__).resolve().parent

NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
GREEN = '#1E6B45'
GREEN_BG = '#EAF5EF'
TINT = '#EDF3F7'
PANEL = '#F2F4F6'
RULE = '#A6BCCB'
BORDER = '#CBD5E0'
INK = '#1A1A1A'

TITLE = 8.2
BODY = 7.4

BOXES = (
    ('Algebraic core (Lean kernel)', NAVY, TINT, RULE, (
        'Thm 1: r = (5a - c)/(2a - b) decides freeness;',
        '   2a = b gives the collision 2.3 = 3.2',
        'Thm 2: Klarner sufficiency over char-0 K',
        'Thm 3: evalAB injective; irrational r free',
        'Prop 4: length-2 loci r in {0, 1, 2, 5/2, inf}',
    )),
    ('Height-100 closure (Lean kernel)', GREEN, GREEN_BG, '#9AC8AE', (
        'Thm 5: H <= 100 free set is {-5/4, 3/2, 10/3}',
        '   via 10 Init-only certificate shards',
        'Prop 6: integer triples, [0, 12]^3 partition,',
        '   reduced-ratio counts at H = 30, 60, 100',
        'Prop 7: nine witnesses; M*(4) = 12 minimal',
    )),
    ('Outside the trust boundary', DARK_NAVY, PANEL, BORDER, (
        'compute.py: hermetic replay of all numbers',
        '   and 5 negative-mutation controls',
        'External C/Python: near-free q <= 300,',
        '   random q <= 1,000, Klarner controls',
        'Open: Conjecture 8, the rational converse',
    )),
)


def draw_box(ax, x, y, w, h, spec) -> None:
    title, head, face, edge, lines = spec
    ax.add_patch(patches.FancyBboxPatch(
        (x, y), w, h, boxstyle='round,pad=0.006,rounding_size=0.02',
        facecolor=face, edgecolor=edge, linewidth=0.9, zorder=2))
    hh = 0.2
    ax.add_patch(patches.FancyBboxPatch(
        (x, y + h - hh), w, hh, boxstyle='round,pad=0.006,rounding_size=0.02',
        facecolor=head, edgecolor=head, linewidth=0.5, zorder=3))
    ax.add_patch(patches.Rectangle((x - 0.006, y + h - hh - 0.01),
                                   w + 0.012, 0.06, facecolor=head,
                                   edgecolor='none', zorder=3))
    ax.text(x + 0.012, y + h - hh / 2, title, color='white', fontsize=TITLE,
            fontweight='bold', va='center', ha='left', zorder=4)
    step = (h - hh - 0.06) / len(lines)
    y_cur = y + h - hh - 0.05
    for line in lines:
        ax.text(x + 0.012, y_cur, line, color=INK, fontsize=BODY, va='top',
                ha='left', zorder=4)
        y_cur -= step


def main() -> None:
    parser = argparse.ArgumentParser(
        description='Generate discovery_architecture.png.')
    parser.add_argument('-o', '--outfile', type=Path,
                        default=HERE / 'discovery_architecture.png',
                        help='output PNG')
    args = parser.parse_args()
    plt.rcParams.update({'font.family': 'sans-serif',
                         'font.sans-serif': ['Helvetica', 'DejaVu Sans']})
    fig, ax = plt.subplots(figsize=(7.0, 1.45), dpi=300, facecolor='white')
    fig.subplots_adjust(left=0.005, right=0.995, top=0.98, bottom=0.03)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    width, gap = 0.313, 0.022
    for i, spec in enumerate(BOXES):
        draw_box(ax, 0.008 + i * (width + gap), 0.02, width, 0.95, spec)
    arrow = dict(arrowstyle='-|>,head_length=0.5,head_width=0.3',
                 color=NAVY, lw=1.2, zorder=5)
    for i in (1, 2):
        x_end = 0.008 + i * (width + gap) - 0.003
        ax.annotate('', xy=(x_end, 0.45), xytext=(x_end - gap + 0.006, 0.45),
                    arrowprops=arrow)
    args.outfile.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(args.outfile, dpi=300, facecolor='white')
    plt.close(fig)
    print(f'Wrote {args.outfile.name}')


if __name__ == '__main__':
    main()
