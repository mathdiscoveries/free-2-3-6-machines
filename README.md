# Free (2, 3, 6) Affine Button Machines: Conjugacy Reduction, Stick Tilings, and Pure-Kernel Height-100 Classification

Lean 4 + Mathlib (`v4.35.0`) formalization of the freeness classification (free generation by the three specified generators) for the ordered affine generator triple $(2x + a, 3x + b, 6x + c)$ generating $S(a, b, c)$ over a field of characteristic zero (`Solution.lean` and the proved `Free236Machines` library have `0 sorry`, `0 native_decide`, and standard axioms only; `Challenge.lean` intentionally holds `7` Palomar Comparator specification `sorry` placeholders).

When $2a = b$ the words $2.3$ and $3.2$ collide. Otherwise $r = (5a - c)/(2a - b)$ is a complete simultaneous affine-conjugacy invariant of nondegenerate generator triples $(2x + a, 3x + b, 6x + c)$ that decides freeness (`thm_conjugacy_complete`). Each $r \in \{-5/4, 3/2, 10/3\}$ is free, as Klarner (1982) showed, matching the six tilings of $[0, 1]$ by lengths $1/2, 1/3, 1/6$ (`thm_klarner_complete`). A collision with $2a \ne b$ fixes a unique rational ratio, so irrational $r$ is free over $\mathbb{R}$ (`thm_irrational_complete`). Every ratio $p/q$ with $|p| \le 100$ and $1 \le q \le 100$ is free exactly at the three Klarner values (`main_height100_iff`). The rational converse (Conjecture 8 of the companion paper) remains open and is not claimed.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/free-2-3-6-machines
- **Repository:** https://github.com/mathdiscoveries/free-2-3-6-machines
- **License:** Apache-2.0

## Prior Work and Antecedents

- **David A. Klarner**, *"A sufficient condition for certain semigroups to be free"* (Journal of Algebra 74 (1982), 140-148, `https://doi.org/10.1016/0021-8693(82)90010-2`). The sufficiency half of Theorem 2 and the six free integer triples; proved again here in `thm_klarner_complete`. Known through Lagarias (2003), entry 97 (read in full) and `Zbl 0472.10055`; the paywalled journal text was not read.
- **Alexander Kolpakov and Alexey Talambutsa**, *"On free semigroups of affine maps on the real line"* (Proc. Amer. Math. Soc. 150 (2022), 2301-2307, `https://doi.org/10.1090/proc/15832`, `https://arxiv.org/abs/2105.09387`). Ping-pong derivation of Klarner-type sufficiency and study of relations above $\sum 1/m_i = 1$; its only $(2, 3, 6)$ case is the relation at $(1, 1, 1)$, with no classification of colliding ratios.
- **Sergei V. Konyagin, Vladimir Yu. Protasov and Alexey L. Talambutsa**, *"Unique expansions in number systems via refinement equations"* (Sbornik: Mathematics 216 (2025), 1614-1627, `https://doi.org/10.4213/sm10292e`, `https://arxiv.org/abs/2502.13066`). Trigonometric-polynomial uniqueness criterion and freeness algorithm for $n$ equal-slope integer affine maps $nx + a_i$ with a digit set containing $0$; under irreducibility and prime $n$, freeness holds iff digits are distinct modulo $n$, whereas composite $n$ admits other free digit sets; unequal slopes $(2, 3, 6)$ are not covered.
- **Jeffrey C. Lagarias**, *"The 3x+1 problem: An annotated bibliography (1963-1999)"* (`https://arxiv.org/abs/math/0309224`), entry 97 (read in full), and *"Erdős, Klarner, and the 3x+1 Problem"* (Amer. Math. Monthly 123 (2016), no. 8, 753-776, `https://doi.org/10.4169/amer.math.monthly.123.8.753`; companion 2015 talk slides and search snippet inspected, paywalled journal text not read).
- **Related background:** Shamazov and Talambutsa (`https://arxiv.org/abs/2507.06875`), Zaitseva (`https://arxiv.org/abs/2008.09170`), Kenyon (*Israel J. Math.* 97 (1997), `https://doi.org/10.1007/BF02774038`; secondary summary only, paywalled journal text unread), Cassaigne and Nicolas (*RAIRO* 46 (2012), `https://doi.org/10.1051/ita/2012010`, `https://arxiv.org/abs/0808.3112`), Kalmynin (`https://arxiv.org/abs/2611.22034`), Aoun and Mallahi-Karai (`https://arxiv.org/abs/2607.05219`), and Klarner, Birget and Satterfield (*Int. J. Algebra Comput.* 1 (1991), `https://doi.org/10.1142/S0218196791000146`; search snippet only).
- **Related background:** Shamazov and Talambutsa (`https://arxiv.org/abs/2507.06875`), Zaitseva (`https://arxiv.org/abs/2008.09170`), Kenyon (*Israel J. Math.* 97 (1997), `https://doi.org/10.1007/BF02774038`; secondary summary only, paywalled journal text unread), Cassaigne and Nicolas (*RAIRO* 46 (2012), `https://doi.org/10.1051/ita/2012010`, `https://arxiv.org/abs/0808.3112`), Kalmynin (`https://arxiv.org/abs/2611.22034`), Kittle and Kogler (`https://arxiv.org/abs/2610.10511`), Hindes (`https://arxiv.org/abs/2612.06467`), Aoun and Mallahi-Karai (`https://arxiv.org/abs/2607.05219`), and Klarner, Birget and Satterfield (*Int. J. Algebra Comput.* 1 (1991), `https://doi.org/10.1142/S0218196791000146`; search snippet only).

## Provenance and Review Status

- **Discovery and formalization:** Generated and checked by AI systems.
- **Referee status:** No human mathematician has yet refereed the proof.
- **Coverage:** 7 of 7 numbered results of the companion paper are proved (134 explicitly queried library theorems checked in `Free236Machines/Verify.lean`, 7 compared theorems in `comparator.json`).

Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

## Build and Check

```bash
lake build
lake build Free236Machines.Sanity
lake env lean Free236Machines/Verify.lean
```

`lake build` compiles `Challenge`, `Solution` and the `Free236Machines` library. `Free236Machines/Verify.lean` prints the axiom footprint of the 134 explicitly queried public library theorems (excluding compiler-generated `*.eq_1` auxiliary equation theorems). `Free236Machines/Sanity.lean` is built separately; its hypothesis-satisfiability witnesses and calibration tests use the same standard axioms only. Independent `Challenge`/`Solution` checking runs through the Palomar comparator against `comparator.json`.

## Layout

- `Challenge.lean`: self-contained definitions and the 7 compared theorem statements (`Free236Machines.*`).
- `Solution.lean`: re-exports the proved library through `public import Free236Machines`.
- `Free236Machines/Defs.lean`, `Conjugacy.lean`, `Klarner.lean`, `Examples.lean`, `Main.lean`: definitions and proofs.
- `Free236Machines/CertChecker.lean`, `CertShard01.lean` to `CertShard10.lean`, `CensusHeight100.lean`: kernel-checked collision certificates for the height-100 classification.
- `Free236Machines/Sanity.lean`: hypothesis-satisfiability witnesses and definition calibration tests.
- `Free236Machines/Verify.lean`: `#print axioms` audit.
- `comparator.json`, `formalization.yaml`: Palomar Registry v0.4 metadata.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
