"""Hermetic replay of discrete checks, table summaries, and live subset in the companion preprint.

Free (2, 3, 6) affine button machines: the buttons f_2(x) = 2x + a,
f_3(x) = 3x + b and f_6(x) = 6x + c act left to right on the line, and a
word w builds the affine map x -> M(w) x + T(w; a, b, c). Uses exact integer
and Fraction arithmetic for all discrete checks and counts, plus floating-point
logarithms and rounding for the Section 4.4 empirical fit and decimal distances.
External sweeps whose raw inputs are not archived (the 400-ratio random sample,
larger no-hit Klarner runs, and the 4-slope probe) are not regenerated here.

Ported from the earlier corroboration script, emitting the selected values,
table bodies, and check outcomes recorded in `numbers.json` through
`ouropen_emit` (retaining the external exclusions above):
  1. The word invariant evalAB, the translation identity, conjugacy
     invariance of r = (5a - c)/(2a - b), and injectivity of evalAB.
  2. The short-word loci (all words of length at most 2).
  3. The six stick orders of (1/2, 1/3, 1/6) on [0, 1], Klarner's six
     integer triples, and the stick geometry of (0, 2, 3) and (1, 1, 1).
  4. The worked collisions at (1, 1, 1) and (1, 0, 8) and the nine witness
     pairs of Table 2; each ratio is derived from its word pair alone.
  5. Reduced-ratio counts, the cube [0, 12]^3, and the word counts f(B).
  6. A live minimal-collision census for heights at most 20 and audits of
     the archived tables in `data/`.
  7. Live short-word kill counts, checked against `data/kills.out`.
  8. The Section 1 box assertions (replayed directly in `box1()` under the
     hermetic AST policy forbidding `.tex` reads or `exec`) and five
     negative-mutation controls.
"""

# Standard Library
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
import math
from pathlib import Path

# First Party
from ouropen_emit import Emitter

DATA = Path(__file__).resolve().parent / 'data'
LETTERS = '236'
SLOPE = {'2': 2, '3': 3, '6': 6}
INF = (1, 0)

# Klarner's six integer triples, as listed by Lagarias (2003), entry 97.
KLARNER_SIX = ((0, 2, 3), (1, 0, 2), (0, 3, 10), (2, 1, 0), (2, 0, 15),
               (1, 6, 0))

# The nine collision witnesses of Proposition 7 and Table 2, written left
# to right with their row roles. Ratios, multipliers and lengths are all
# derived below from the two words.
WITNESSES = (
    ('26', '322', 'worked'),
    ('362623', '23332322', 'worked'),
    ('233333322222222', '36662222263', 'longest_h30'),
    ('233333332232332222', '366662332663', 'longest_h100'),
    ('26666222333336', '633333322266622', 'largest_h100'),
    ('23333332222222323222222', '62222222263326223323', 'random'),
    ('322222222222362362336', '633333222622222222622', 'near_pole'),
    ('366663622323222322', '6222222222336336363', 'near_pole'),
    ('2666626363236322', '633333332222222262233', 'near_pole'),
)


# --- Words, maps and ratios -------------------------------------------------

def compose(word: str, abc) -> tuple[int, Fraction]:
    """Apply the buttons of `word` left to right: x -> M x + T."""
    add = {'2': Fraction(abc[0]), '3': Fraction(abc[1]),
           '6': Fraction(abc[2])}
    m, t = 1, Fraction(0)
    for ch in word:
        m, t = SLOPE[ch] * m, SLOPE[ch] * t + add[ch]
    return m, t


def eval_ab(word: str) -> tuple[int, int, int]:
    """The pure-N invariant (N, A, B), read left to right from (1, 0, 0)."""
    n, a, b = 1, 0, 0
    for ch in word:
        s = SLOPE[ch]
        n, a, b = s * n, s * a + (ch == '3'), s * b + (ch == '6')
    return n, a, b


def proj(p: int, q: int) -> tuple[int, int]:
    """Reduced projective ratio p/q with q >= 0 and infinity as (1, 0)."""
    if q == 0:
        return INF
    g = math.gcd(p, q)
    p, q = p // g, q // g
    return (-p, -q) if q < 0 else (p, q)


def ratio_of(abc) -> tuple[int, int] | None:
    """r = (5a - c)/(2a - b) as a reduced pair; None on the double locus."""
    a, b, c = (Fraction(x) for x in abc)
    num, den = 5 * a - c, 2 * a - b
    if num == 0 and den == 0:
        return None
    if den == 0:
        return INF
    out = num / den
    return out.numerator, out.denominator


def words_up_to(length: int) -> list[str]:
    out, frontier = [''], ['']
    for _ in range(length):
        frontier = [w + ch for w in frontier for ch in LETTERS]
        out.extend(frontier)
    return out


def format_tex_int(n: int) -> str:
    """Group digits in threes, four-digit values included (1{,}959).

    The Lean-pinned statements print 1{,}111 and 2{,}069, so prose and
    tables use the same grouping instead of the emitter's default.
    """
    sign = '-' if n < 0 else ''
    return sign + f'{abs(n):,}'.replace(',', '{,}')


class GroupedEmitter(Emitter):
    """Emitter whose integer values render with `format_tex_int`."""

    def emit(self, key, value, **kwargs):
        plain_int = isinstance(value, int) and not isinstance(value, bool)
        if plain_int and kwargs.get('tex') is None and not kwargs.get('fmt'):
            kwargs['tex'] = format_tex_int(value)
        return super().emit(key, value, **kwargs)


def tex_ratio(pq: tuple[int, int]) -> str:
    """Render p/q; parts below 10^4 stay ungrouped (1353/904), as in
    the Lean-pinned statements."""
    p, q = pq
    if q == 0:
        return r'\infty'

    def part(n: int) -> str:
        return str(n) if abs(n) < 10**4 else format_tex_int(n)

    if q == 1:
        return part(p)
    return f'{part(p)}/{part(q)}'


def dotted(word: str) -> str:
    return '.'.join(word)


def first_collision(abc, bound: int):
    """Smallest collision with M <= bound by multiplier classes.

    Returns (M*, word, word, words scanned below M*) or Nones and the
    number of words scanned when no collision exists up to `bound`.
    """
    add = {'2': abc[0], '3': abc[1], '6': abc[2]}
    classes = []
    two = 1
    while two <= bound:
        val = two
        while val <= bound:
            classes.append(val)
            val *= 3
        two *= 2
    table = {1: {0: ''}}
    scanned = 1
    for n in sorted(classes)[1:]:
        here: dict[int, str] = {}
        for ch in LETTERS:
            m = SLOPE[ch]
            if n % m:
                continue
            prev = n // m
            shift = prev * add[ch]
            for t, rest in table.get(prev, {}).items():
                val = t + shift
                if val in here:
                    return n, here[val], ch + rest, scanned
                here[val] = ch + rest
        scanned += len(here)
        table[n] = here
    return None, None, None, scanned


def inverse_piece(word: str, stick, abc) -> tuple[Fraction, Fraction]:
    """g_w(I) for g_w = g_{w_1} o ... o g_{w_k} and g_m(y) = (y - t_m)/m."""
    add = {'2': Fraction(abc[0]), '3': Fraction(abc[1]),
           '6': Fraction(abc[2])}
    lo, hi = stick
    for ch in reversed(word):
        s = SLOPE[ch]
        lo, hi = (lo - add[ch]) / s, (hi - add[ch]) / s
    return lo, hi


def hull(abc) -> tuple[Fraction, Fraction]:
    fixed = [-Fraction(abc[i]) / (SLOPE[ch] - 1)
             for i, ch in enumerate(LETTERS)]
    return min(fixed), max(fixed)


def reduced_ratios(height: int) -> set[tuple[int, int]]:
    return {proj(p, q) for q in range(height + 1)
            for p in range(-height, height + 1) if math.gcd(p, q) == 1}


@lru_cache(maxsize=None)
def word_count(bound: int) -> int:
    """Exact number of words w with M(w) <= bound."""
    if bound < 1:
        return 0
    return (1 + word_count(bound // 2) + word_count(bound // 3)
            + word_count(bound // 6))


def killed_ratios(max_len: int) -> set[tuple[int, int]]:
    """Projective ratios killed by two distinct words of length <= max_len.

    Words u != v with equal multiplier collide exactly when
    (A_v - A_u)(2a - b) = (B_u - B_v)(5a - c).
    """
    classes: dict[int, set[tuple[int, int]]] = {}
    for w in words_up_to(max_len)[1:]:
        n, a, b = eval_ab(w)
        classes.setdefault(n, set()).add((a, b))
    out: set[tuple[int, int]] = set()
    for pts in classes.values():
        pts_list = sorted(pts)
        for i, (a1, b1) in enumerate(pts_list):
            for a2, b2 in pts_list[i + 1:]:
                out.add(proj(a2 - a1, b1 - b2))
    return out


# --- 1. Invariant, identity and conjugacy -----------------------------------

def check_invariant(e: Emitter) -> list[tuple[int, int]]:
    words = words_up_to(7)
    probes = ((1, 1, 1), (0, 2, 3), (Fraction(-2, 3), 5, Fraction(7, 2)),
              (3, -4, 11))
    ok = True
    for w in words:
        n, a_cnt, b_cnt = eval_ab(w)
        for a, b, c in probes:
            m, t = compose(w, (a, b, c))
            rhs = (n - 1) * Fraction(a) - a_cnt * (2 * Fraction(a) - b)
            rhs -= b_cnt * (5 * Fraction(a) - c)
            ok = ok and m == n and t == rhs
    e.check('translation_identity', ok, 'T = (N-1)a - A(2a-b) - B(5a-c)')
    keys = Counter(eval_ab(w) for w in words)
    e.check('evalab_injective_le7', max(keys.values()) == 1)
    e.emit('evalab_words', len(words),
           note='Words of length <= 7 checked for the identity and '
                'injectivity of evalAB')

    base = (0, 2, 3)
    for u, mu in ((1, 1), (2, 0), (-1, 0), (Fraction(-5, 2), 7)):
        conj = (u * base[0] + mu, u * base[1] + 2 * mu, u * base[2] + 5 * mu)
        e.check(f'conj_{u}_{mu}', ratio_of(conj) == ratio_of(base))
        for w in ('26', '322', '362623'):
            same_base = compose(w, base) == compose('3', base)
            same_conj = compose(w, conj) == compose('3', conj)
            e.check(f'conj_words_{u}_{mu}_{w}', same_base == same_conj)
    e.check('degenerate_loci', ratio_of((0, 0, 1)) == INF
            and ratio_of((1, 2, 5)) is None)
    return list(keys)


# --- 2. Short-word loci ------------------------------------------------------

def check_short_loci(e: Emitter) -> None:
    words = words_up_to(2)
    by_mult: dict[int, list[str]] = {}
    for w in words:
        by_mult.setdefault(compose(w, (0, 0, 0))[0], []).append(w)
    pairs = []
    for m, ws in sorted(by_mult.items()):
        for i, u in enumerate(ws):
            for v in ws[i + 1:]:
                _, a1, b1 = eval_ab(u)
                _, a2, b2 = eval_ab(v)
                pq = proj(a2 - a1, b1 - b2)
                if pq != INF:
                    abc = (0, pq[1], pq[0])
                    e.check(f'short_{u}_{v}', compose(u, abc) == compose(v,
                                                                       abc))
                pairs.append((min(u, v), max(u, v), m, pq))
    loci = {pq for *_, pq in pairs}
    e.check('short_loci_set', loci == {(0, 1), (1, 1), (2, 1), (5, 2), INF})
    crowded = sorted(m for m, ws in by_mult.items() if len(ws) > 1)
    e.check('short_crowded_classes', crowded == [6, 12, 18])
    e.emit('short_words', len(words), note='Words of length <= 2')
    e.emit('short_classes', len(by_mult),
           note='Multiplier classes among words of length <= 2')
    e.emit('short_pairs', len(pairs),
           note='Unordered colliding pairs of length <= 2')
    e.emit('short_loci', len(loci), auxiliary=True,
           note='Projective ratios killed at length <= 2')


# --- 3. Sticks, Klarner's triples and stick geometry -------------------------

def check_sticks(e: Emitter) -> set[tuple[int, int]]:
    rows = []
    order_ratios = []
    for perm in permutations(LETTERS):
        pos, starts = Fraction(0), {}
        for ch in perm:
            starts[ch] = pos
            pos += Fraction(1, SLOPE[ch])
        e.check(f'stick_total_{"".join(perm)}', pos == 1)
        fwd = tuple(-SLOPE[ch] * starts[ch] for ch in LETTERS)
        pieces = [inverse_piece(ch, (Fraction(0), Fraction(1)), fwd)
                  for ch in perm]
        tiles = (pieces[0][0] == 0 and pieces[-1][1] == 1
                 and all(pieces[i][1] == pieces[i + 1][0]
                         for i in range(len(pieces) - 1)))
        e.check(f'stick_tiles_{"".join(perm)}', tiles)
        pq = ratio_of(fwd)
        order_ratios.append(pq)
        # Klarner's representative: the integer triple proportional to fwd.
        partner = [k for k in KLARNER_SIX
                   if ratio_of(k) == pq and any(
                       all(Fraction(k[i]) == s * fwd[i] for i in range(3))
                       for s in (-1, -2, -3))]
        e.check(f'klarner_partner_{"".join(perm)}', len(partner) == 1)
        order = r' \mid '.join(perm)
        fwd_tex = r',\, '.join(tex_ratio((x.numerator, x.denominator))
                               for x in fwd)
        k_tex = ', '.join(str(x) for x in partner[0])
        rows.append((KLARNER_SIX.index(partner[0]),
                     f'${order}$ & $({fwd_tex})$ & $({k_tex})$ & '
                     f'${tex_ratio(pq)}$ \\\\'))
    counts = Counter(order_ratios)
    free = set(counts)
    e.check('six_orders_three_ratios', len(free) == 3
            and set(counts.values()) == {2})
    e.check('klarner_six_ratios',
            Counter(ratio_of(k) for k in KLARNER_SIX) == counts)
    rows.sort()
    e.emit_table('klarner_rows', '\n'.join(row for _, row in rows))

    # (0, 2, 3) on [-1, 0]: depths 1..3 partition the stick exactly.
    stick = hull((0, 2, 3))
    e.check('hull_0_2_3', stick == (-1, 0))
    depth_pieces = []
    for depth in (1, 2, 3):
        ivs = sorted(inverse_piece(w, stick, (0, 2, 3))
                     for w in words_up_to(depth) if len(w) == depth)
        exact = (ivs[0][0] == -1 and ivs[-1][1] == 0
                 and all(ivs[i][1] == ivs[i + 1][0]
                         for i in range(len(ivs) - 1))
                 and sum(hi - lo for lo, hi in ivs) == 1)
        e.check(f'tiling_depth_{depth}', exact)
        depth_pieces.append(len(ivs))
    e.emit('depth3_pieces', depth_pieces[-1],
           note='Disjoint-interior depth-3 pieces of [-1, 0] for (0, 2, 3)')

    # (1, 1, 1) on [-1, -1/5]: overlap, equal gap, coinciding cylinders.
    stick = hull((1, 1, 1))
    g2, g3, g6 = (inverse_piece(ch, stick, (1, 1, 1)) for ch in LETTERS)
    overlap = g2[1] - g3[0]
    gap = g6[0] - g3[1]
    e.check('hull_1_1_1', stick == (-1, Fraction(-1, 5)))
    e.check('overlap_equals_gap', overlap == gap == Fraction(1, 15))
    cyl = inverse_piece('26', stick, (1, 1, 1))
    e.check('cylinders_coincide',
            cyl == inverse_piece('322', stick, (1, 1, 1))
            == (g3[0], g2[1]))
    return free


# --- 4. Worked collisions and witnesses --------------------------------------

def nearest_pole(pq, free):
    r = Fraction(*pq)
    return min((abs(r - Fraction(*f)), f) for f in free)


def check_witnesses(e: Emitter, free, allm, near) -> None:
    # (1, 1, 1): the five multiplier-12 words and the proved minimum.
    m12 = {w: compose(w, (1, 1, 1)) for w in ('26', '62', '223', '232',
                                              '322')}
    e.check('m12_single_class', len({m for m, _ in m12.values()}) == 1)
    e.check('m12_one_repeat', len({t for _, t in m12.values()}) == 4)
    mstar, u, v, below = first_collision((1, 1, 1), 100)
    e.check('r4_minimal_pair', {u, v} == {'26', '322'})
    _, t4 = compose('26', (1, 1, 1))
    e.emit('mstar_r4', mstar, note='M*(4) at (1, 1, 1)')
    e.emit('t_r4', int(t4), note='Translation of 2.6 = 3.2.2 at (1, 1, 1)')
    e.emit('orbit_r4', mstar + int(t4), note='Image of x = 1 at (1, 1, 1)')
    e.emit('below_r4', below, note='Words with M < 12 at (1, 1, 1)')

    mstar, u, v, below = first_collision((1, 0, 8), 5000)
    _, t32 = compose(u, (1, 0, 8))
    e.check('m32_pair', {u, v} == {'362623', '23332322'})
    e.emit('mstar_m32', mstar, note='M*(-3/2) at (1, 0, 8)')
    e.emit('t_m32', int(t32), note='Translation at (1, 0, 8)')
    e.emit('orbit_m32', mstar + int(t32), note='Image of x = 1 at (1, 0, 8)')
    e.emit('below_m32', below, note='Words with M < 1296 at (1, 0, 8)')

    roles = {
        'worked': 'Worked example',
        'longest_h30': r'Longest pair, $H \le 30$',
        'longest_h100': r'Tied longest, $H \le 100$',
        'largest_h100': r'Largest $M^*$, $H \le 100$',
        'random': 'External sample witness',
        'near_pole': 'Near a free pole',
    }
    rows = []
    mults = []
    archived = 0
    for u, v, role in WITNESSES:
        n1, a1, b1 = eval_ab(u)
        n2, a2, b2 = eval_ab(v)
        e.check(f'wit_mult_{u}', u != v and n1 == n2 and b1 != b2)
        p, q = proj(a2 - a1, b1 - b2)
        conjugates = ((0, q, p), (1, q + 2, p + 5),
                      tuple(Fraction(-5, 2) * x for x in (
                          Fraction(7, 3), q + Fraction(14, 3),
                          p + Fraction(35, 3))))
        for abc in conjugates:
            e.check(f'wit_conj_{u}', ratio_of(abc) == (p, q)
                    and compose(u, abc) == compose(v, abc))
        dist, pole = nearest_pole((p, q), free)
        mults.append(n1)
        if (p, q) in allm:
            e.check(f'wit_allm_{u}', allm[(p, q)] == n1)
            archived += 1
        elif (p, q) in near:
            e.check(f'wit_near_{u}', near[(p, q)] == n1)
            archived += 1
        rows.append(
            f'${tex_ratio((p, q))}$ & ${format_tex_int(n1)}$ & '
            f'${len(u)},\\, {len(v)}$ & ${tex_ratio(pole)}$ '
            f'(${float(dist):#.3g}$) & \\texttt{{{u}}} $=$ \\texttt{{{v}}} '
            f'& {roles[role]} \\\\')
    e.emit_table('witness_rows', '\n'.join(rows))
    e.emit('witness_count', len(WITNESSES), note='Witness pairs in Table 2')
    e.emit('max_witness_mult', max(mults),
           note='Largest witness multiplier in Table 2')
    e.emit('witness_archived', archived,
           note='Witness multipliers matching an archived minimal M*')

    # Row roles that the archived tables can confirm.
    e.check('largest_h100_row',
            max((m, pq) for pq, m in allm.items() if pq[1])[1]
            == proj(*eval_ab_ratio(WITNESSES[4])))


def eval_ab_ratio(pair) -> tuple[int, int]:
    _, a1, b1 = eval_ab(pair[0])
    _, a2, b2 = eval_ab(pair[1])
    return a2 - a1, b1 - b2


# --- 5. Counts, cube and word counts -----------------------------------------

def check_counts(e: Emitter, free) -> set[tuple[int, int]]:
    heights = (30, 60, 100)
    sets = {}
    for h in heights:
        s = reduced_ratios(h)
        sets[h] = s
        e.emit(f'count_h{h}', len(s) - 1,
               note=f'Finite reduced ratios of height <= {h}')
        e.emit(f'proj_h{h}', len(s), auxiliary=True,
               note=f'Projective reduced ratios of height <= {h}')
        e.emit(f'nonfree_h{h}', len(s) - len(free),
               note=f'Non-free reduced ratios of height <= {h}')
        e.check(f'free_inside_h{h}', free <= s)
    top = heights[-1]
    e.emit('finite_nonfree_h100', len(sets[top]) - 1 - len(free),
           note='Finite non-Klarner reduced ratios of height <= 100')
    mid = heights[1]
    raw_mid = sum(1 for q in range(mid + 1) for p in range(-mid, mid + 1)
                  if math.gcd(p, q) == 1)
    e.check('dup_infinity', raw_mid == len(sets[mid]) + 1)
    e.emit('bug_h60', raw_mid - len(free),
           note='Non-free count inflated by listing -1/0 and 1/0 separately')

    side = 12
    parts = Counter()
    outside = 0
    for a in range(side + 1):
        for b in range(side + 1):
            for c in range(side + 1):
                pq = ratio_of((a, b, c))
                if pq is None:
                    parts['deg'] += 1
                elif pq == INF:
                    parts['inf'] += 1
                elif pq in free:
                    parts['free'] += 1
                else:
                    parts['fin'] += 1
                    outside += pq not in sets[mid]
    e.check('cube_inside_h60', outside == 0)
    e.emit('cube_total', sum(parts.values()), note='Triples in [0, 12]^3')
    for k in ('deg', 'inf', 'free', 'fin'):
        e.emit(f'cube_{k}', parts[k], note=f'[0, 12]^3 class {k}')

    for exp in (6, 7, 8):
        e.emit(f'wc_1e{exp}', word_count(10**exp),
               note=f'Words with M <= 10^{exp}')
    e.emit('wc_2e7', word_count(2 * 10**7), note='Words with M <= 2 * 10^7')
    return sets[top]


# --- 6. Live census and archived tables --------------------------------------

def read_allm() -> dict[tuple[int, int], int]:
    out = {}
    with (DATA / 'falsifier-allM.txt').open(encoding='utf-8') as fh:
        for line in fh:
            p, q, mstar, _ = (int(x) for x in line.split())
            out[proj(p, q)] = mstar
    return out


def read_near() -> list[tuple[int, int, int]]:
    out = []
    with (DATA / 'falsifier-nearfree.tsv').open(encoding='utf-8') as fh:
        header = next(fh).split()
        assert header == ['p', 'q', 'r0', 'dist', 'Mstar']
        for line in fh:
            p, q, _, _, mstar = line.split()
            out.append((int(p), int(q), int(mstar)))
    return out


def read_census() -> list[tuple[int, int, int, int]]:
    with (DATA / 'census.tsv').open(encoding='utf-8') as fh:
        next(fh)
        return [tuple(int(x) for x in line.split()) for line in fh]


def check_tables(e: Emitter, free, r100, allm, near_rows) -> None:
    e.check('allm_covers_h100', set(allm) | free == r100
            and not set(allm) & free)
    e.emit('allm_rows', len(allm), note='Rows of falsifier-allM.txt')
    finite = {pq: m for pq, m in allm.items() if pq[1]}
    top_m, top_pq = max((m, pq) for pq, m in finite.items())
    e.emit('allm_max', top_m, note='Largest M* at height <= 100')
    e.emit('allm_max_ratio', tex_ratio(top_pq), note='Ratio of allm_max')
    far = [m for pq, m in finite.items()
           if nearest_pole(pq, free)[0] > Fraction(1, 10)]
    e.emit('allm_far_max', max(far),
           note='Largest M* at height <= 100 with d(r) > 1/10')
    m1_fam = [(m, pq) for pq, m in finite.items() if abs(pq[0] + pq[1]) == 1]
    m1_max, m1_pq = max(m1_fam)
    e.check('m1_fam_excludes_pole', (-5, 4) in free and (-5, 4) not in finite)
    e.emit('m1_fam_count', len(m1_fam),
           note='Non-Klarner height <= 100 ratios of the form r = -1 +/- 1/q')
    e.emit('m1_fam_max', m1_max,
           note='Largest M* along r = -1 +/- 1/q at height <= 100 (excluding -5/4)')
    e.emit('m1_fam_ratio', tex_ratio(m1_pq),
           note='Ratio attaining m1_fam_max along r = -1 +/- 1/q at height <= 100')

    # Live census for heights <= 20 against the archived minimal M*.
    live_h = 20
    live = reduced_ratios(live_h)
    agree = 0
    for pq in sorted(live):
        abc = (0, pq[1], pq[0])
        if pq in free:
            hit, _, _, scanned = first_collision(abc, 10**5)
            e.check(f'live_free_{pq}', hit is None
                    and scanned == word_count(10**5))
            continue
        hit, u, v, _ = first_collision(abc, 10**6)
        e.check(f'live_hit_{pq}', hit is not None
                and compose(u, abc) == compose(v, abc))
        agree += allm[pq] == hit
    e.emit('live_height', live_h, note='input_param: live census height')
    e.emit('live_ratios', len(live), note='Projective ratios of height <= 20')
    e.emit_ratio('live_agree', agree, len(live) - len(free),
                 note='Live minimal M* matching falsifier-allM.txt')
    e.check('live_all_agree', agree == len(live) - len(free))

    near = {proj(p, q): m for p, q, m in near_rows}
    e.check('near_distinct', len(near) == len(near_rows))
    qmin = min(q for _, q, _ in near_rows)
    qmax = max(q for _, q, _ in near_rows)
    # Exact sampling rule: for each q in [qmin, qmax] and each Klarner pole r0,
    # take the 4 integer numerators floor(r0*q) - 1 .. floor(r0*q) + 2, then
    # drop exact poles (p/q == r0) and non-primitive pairs (gcd(|p|, q) > 1).
    raw_cands = 0
    expected_near = set()
    for q in range(qmin, qmax + 1):
        for fp, fq in free:
            r0 = Fraction(fp, fq)
            fl = math.floor(r0 * q)
            for p in range(fl - 1, fl + 3):
                raw_cands += 1
                if Fraction(p, q) != r0 and math.gcd(abs(p), q) == 1:
                    expected_near.add(proj(p, q))
    e.check('near_sampling_rule_exact', set(near) == expected_near)
    e.emit('near_raw_candidates', raw_cands,
           note='Raw near-pole candidates before pole and gcd filtering')
    e.emit('near_rows', len(near_rows), note='Rows of falsifier-nearfree.tsv')
    e.emit('near_qmin', qmin,
           note='Smallest denominator in falsifier-nearfree.tsv')
    e.emit('near_qmax', qmax,
           note='Largest denominator in falsifier-nearfree.tsv')
    nm, npq = max((m, proj(p, q)) for p, q, m in near_rows)
    e.emit('near_max', nm, note='Largest near-free M*')
    e.emit('near_max_ratio', tex_ratio(npq), note='Ratio of near_max')
    dist_pairs = [(nearest_pole((p, q), free)[0], proj(p, q))
                  for p, q, _ in near_rows]
    dists = [d for d, _ in dist_pairs]
    min_d, min_dpq = min(dist_pairs)
    e.emit('near_dmin_frac', f'{min_d.numerator}/{min_d.denominator}',
           note='Exact smallest distance to a free pole in the near-free table')
    e.emit('near_dmin_ratio', tex_ratio(min_dpq),
           note='Ratio attaining the smallest near-free distance')
    e.emit('near_dmin', round(float(min_d), 6),
           note='Rounded smallest distance to a free pole in the near-free table')
    xs = [math.log(1 / float(d)) for d in dists]
    ys = [math.log(m) for _, _, m in near_rows]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    slope = (sum((x - mx) * (y - my) for x, y in zip(xs, ys))
             / sum((x - mx) ** 2 for x in xs))
    e.emit('fit_slope', round(slope, 3), note='OLS slope of ln M* on ln(1/d)')
    e.emit('fit_icept', round(my - slope * mx, 3), note='OLS intercept')
    e.emit('fit_slope_2', round(slope, 2), note='OLS slope, two decimals')

    census = read_census()
    coll = [row for row in census if row[2] > 0]
    window_all = [row for row in census
                  if row[1] and -3 <= Fraction(row[0], row[1]) <= 5]
    window = [row for row in coll
              if row[1] and -3 <= Fraction(row[0], row[1]) <= 5]
    e.check('census_window_partition',
            len(window_all) == len(window) + len(free))
    e.check('census_matches_allm',
            all(allm[proj(p, q)] == m for p, q, m, _ in coll))
    e.emit('census_rows', len(census), auxiliary=True,
           note='Rows of census.tsv')
    e.emit('census_coll', len(coll), auxiliary=True,
           note='Colliding rows of census.tsv')
    e.emit('census_window_total', len(window_all),
           note='All finite height <= 30 census rows with -3 <= r <= 5')
    e.emit('census_window', len(window),
           note='Colliding census rows with -3 <= r <= 5')
    longest = max(window, key=lambda row: row[3])
    e.emit('census_longest', longest[3],
           note='Longest smallest-collision word at height <= 30')
    e.check('longest_h30_row',
            proj(longest[0], longest[1]) == proj(*eval_ab_ratio(WITNESSES[2]))
            and longest[3] == len(WITNESSES[2][0]))
    return near


# --- 7. Short-word kills -----------------------------------------------------

def check_kills(e: Emitter, free) -> None:
    archived = {}
    with (DATA / 'kills.out').open(encoding='utf-8') as fh:
        for line in fh:
            parts = line.split()
            if parts and parts[0].isdigit():
                archived[int(parts[0])] = int(parts[1])
    lengths = sorted(archived)
    live = {}
    for length in lengths:
        killed = killed_ratios(length)
        live[length] = killed
        e.check(f'kills_l{length}', len(killed) == archived[length])
        e.emit(f'kills_l{length}', len(killed),
               note=f'Ratios killed by words of length <= {length}')
    last = live[lengths[-1]]
    for f in sorted(free):
        d, pq = min((abs(Fraction(*pq) - Fraction(*f)), pq)
                    for pq in last if pq[1])
        tag = {(3, 2): 'p32', (10, 3): 'p103', (-5, 4): 'm54'}[f]
        e.emit(f'kill_near_{tag}', tex_ratio(pq),
               note=f'Nearest killed ratio to {f} at the longest length')
        e.emit(f'kill_dist_{tag}_frac', f'{d.numerator}/{d.denominator}',
               note=f'Exact distance of nearest killed ratio to {f}')
        e.emit(f'kill_dist_{tag}', round(float(d), 4), fmt='.4f',
               note=f'Rounded distance to {f}')
    e.emit('kills_lmax', lengths[-1], auxiliary=True,
           note='input_param: longest word length')


# --- 8. Box 1 and negative-mutation controls ---------------------------------

def box1() -> bool:
    def run(word, a, b, c):
        m, t = 1, Fraction(0)
        add = {"2": a, "3": b, "6": c}
        for g in word: m, t = int(g) * m, int(g) * t + add[g]
        return m, t
    assert run("26", 1, 1, 1) == run("322", 1, 1, 1) == (12, 7)
    w1, w2 = "362623", "23332322"
    assert run(w1, 1, 0, 8) == run(w2, 1, 0, 8) == (1296, 663)
    u, v = "233333332232332222", "366662332663"
    assert run(u, 0, 79, -99) == run(v, 0, 79, -99)
    return True


def check_controls(e: Emitter) -> None:
    caught = 0
    # 1. The wrong partner 6.2 for 2.6 at (1, 1, 1).
    caught += compose('26', (1, 1, 1)) != compose('62', (1, 1, 1))
    # 2. Perturb (0, 2, 3) to (0, 2, 4): pieces overlap and 6 = 3.2 collides.
    stick = hull((0, 2, 4))
    pcs = {ch: inverse_piece(ch, stick, (0, 2, 4)) for ch in LETTERS}
    overlap = max(min(pcs[x][1], pcs[y][1]) - max(pcs[x][0], pcs[y][0])
                  for x, y in (('2', '3'), ('2', '6'), ('3', '6')))
    caught += overlap > 0 and compose('6', (0, 2, 4)) == compose('32',
                                                                  (0, 2, 4))
    # 3. One-letter mutation of the -99/79 witness.
    u, v = WITNESSES[3][:2]
    caught += compose(u[:-1] + '3', (0, 79, -99)) != compose(v, (0, 79, -99))
    # 4. The duplicate +-1/0 count.
    raw = sum(1 for q in range(61) for p in range(-60, 61)
              if math.gcd(p, q) == 1)
    caught += raw != len(reduced_ratios(60))
    # 5. Perturb r = 3/2 to 31/20: a collision appears.
    hit, u5, v5, _ = first_collision((0, 20, 31), 500000)
    caught += hit is not None and compose(u5, (0, 20, 31)) == compose(
        v5, (0, 20, 31))
    e.emit('mut_mstar', hit, note='M* after perturbing 3/2 to 31/20')
    e.emit('mut_pair', f'{dotted(u5)} = {dotted(v5)}',
           note='Collision after perturbing 3/2 to 31/20')
    e.emit_ratio('controls', caught, 5, sep='/',
                 note='Negative-mutation controls caught')
    e.check('controls_all', caught == 5)


def main() -> None:
    e = GroupedEmitter()
    check_invariant(e)
    check_short_loci(e)
    free = check_sticks(e)
    allm = read_allm()
    near_rows = read_near()
    r100 = check_counts(e, free)
    near = check_tables(e, free, r100, allm, near_rows)
    check_witnesses(e, free, allm, near)
    check_kills(e, free)
    e.check('box1', box1())
    check_controls(e)
    e.save()


if __name__ == '__main__':
    main()
