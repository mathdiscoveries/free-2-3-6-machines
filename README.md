# Free $(2, 3, 6)$ Affine Button Machines: Conjugacy Reduction, Stick Tilings, and Pure-Kernel Height-$100$ Classification

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 7 of 7 proved main results (100%)** and **all 7 of 7 abstract claims (100%)** with **zero external certificates** (`109` compared theorems in `Challenge.lean` / `Solution.lean`; `134/134` axiom-audited public declarations in the companion manuscript's verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/free-2-3-6-machines
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Affine-conjugacy invariant & degenerate locus (`thm_conjugacy_complete`, `main_ratio_decides_freeness`, `not_isFree_of_two_mul_eq`):** Whenever $2a = b$, $2.3 = 3.2$ collides and $S(a, b, c) = \langle 2x+a, 3x+b, 6x+c \rangle$ is not free; for $2a \ne b$, $r = (5a - c)/(2a - b)$ is a complete affine-conjugacy invariant deciding freeness, reducing every rational ratio $p/q$ ($q \ne 0$) to integer normal form $(0, -q, -p)$ and $(0, q, p)$.
- **Klarner's 1982 sufficiency & stick tilings (`thm_klarner_complete`, `main_klarner_sufficiency`, `isFree_of_open_ping_pong`, `klarner_six_all_free`):** Crediting Klarner (1982) for sufficiency, proves via open-interval ping-pong over $\mathbb{Q}$ and conjugacy lifting that every non-degenerate triple over any characteristic-zero field $K$ with $r \in \{-5/4, 3/2, 10/3\}$ is free, verifies all six Klarner integer triples, and verifies all six $[0, 1]$ stick-tiling permutations of $(1/2, 1/3, 1/6)$.
- **Universal invariant & irrational freeness (`thm_irrational_complete`, `evalAB_injective`, `collision_fixes_unique_ratio`, `main_irrational_ratio_free`):** Proves injectivity of the pure-$\mathbb{N}$ invariant `evalAB`, proves every collision at a non-degenerate triple fixes a unique rational ratio, and deduces that every irrational $r \in \mathbb{R} \setminus \mathbb{Q}$ is free.
- **Short-word loci & minimal-multiplier distinct ends (`prop_short_loci_complete`, `short_word_collision_iff`, `minimal_collision_distinct_ends`):** Proves exhaustively that distinct words of length $\le 2$ collide if and only if $r \in \{0, 1, 2, 5/2, \infty\}$, and that any minimal-multiplier collision consists of nonempty words with distinct initial and terminal letters.
- **Complete height-$100$ rational & bounded integer-triple classification (`main_height100_iff`, `prop_int_cube_counts_complete`, `main_int_triples_le_12_iff`, `exact_reduced_ratio_counts`, `exact_triples_le_12_counts`):** Discharges all $12{,}172$ finite reduced non-Klarner ratios with $1 \le q \le 100$ and $-100 \le p \le 100$ via 10 Init-only pure-kernel certificate shards, yielding an unconditional `iff` classification over every characteristic-zero field $K$ for height $\le 100$ ratios and all integer triples with $|5a - c|, |2a - b| \le 100$ (including all $2{,}197$ triples $0 \le a, b, c \le 12$, partitioned $(3, 88, 37, 2{,}069)$), plus exact finite reduced-ratio counts $1{,}111$ ($H \le 30$), $4{,}407$ ($H \le 60$), and $12{,}175$ ($H \le 100$).
- **Worked examples & extremal witnesses (`prop_witnesses_complete`, `example_1_1_1_minimal_mult12`):** Verifies $(1, 1, 1)$ ($r = 4$, $2.6 = 3.2.2 = 12x + 7$, $M^* = 12$ proved minimal, stick overlap $[-2/3, -3/5]$), $(1, 0, 8)$ ($r = -3/2$, $1296x + 663$), and seven extremal collisions up to $M = 725{,}594{,}112$ at $r = -201/161$.

## Verification

```sh
lake build Challenge Solution
```

The global rational converse (`Free236ConverseConjecture`: every rational $r \notin \{-5/4, 3/2, 10/3\}$ collides) remains open. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **David A. Klarner**, *"A sufficient condition for certain semigroups to be free"* ([doi:10.1016/0021-8693(82](https://doi.org/10.1016/0021-8693(82)) — Paywalled primary source read via Lagarias (2003, entry 97) [to check]. Proves the interval-ordering sufficiency criterion and identifies the six free (2, 3, 6) integer triples formalized over arbitrary characteristic-zero fields in Free236Machines/Klarner.lean and Free236Machines/Main.lean (main_klarner_sufficiency).
- **Jeffrey C. Lagarias**, *"The 3x + 1 problem: An annotated bibliography (1963-1999)"* ([arXiv:math/0309224](https://arxiv.org/abs/math/0309224)) — Entry 97 read in full. Records Klarner (1982) and Crampin-Hilton's relation 2.6 = 3.2.2 for <2x + 1, 3x + 1, 6x + 1> formalized in Free236Machines/Examples.lean.
- **Alexander Kalmynin**, *"Klarner's sequences have density 0"* ([arXiv:2611.22034](https://arxiv.org/abs/2611.22034)) — Kalmynin (2026, arXiv:2611.22034) proves asymptotic density zero for orbits of Klarner's six exact triples from any density-zero seed set.
