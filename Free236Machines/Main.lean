/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Free236Machines.Examples
public import Free236Machines.CensusHeight100

/-!
# Main Theorems for Free 2-3-6 Button Machines

Summary entrypoint re-exposing the flagship unconditional pure-kernel Lean 4 results:
1. Ratio invariance & conjugacy completeness (`main_ratio_decides_freeness`,
   `exists_conj_of_ratio_eq`, `not_isFree_of_two_mul_eq`).
2. Klarner's 1982 Sufficiency Theorem ("if" half) over every characteristic-zero field `K`
   and all six Klarner triples (`main_klarner_sufficiency`, `klarner_six_all_free`).
3. Irrational ratio freeness over `ℝ` (`main_irrational_ratio_free`).
4. Complete height-100 rational collision census and `iff` classification for every
   rational ratio of height `≤ 100` (`12,172` finite colliding ratios covered by
   `main_height100_iff`, plus `∞` by `not_isFree_of_two_mul_eq`)
   and every integer triple with `0 ≤ a, b, c ≤ 12` (`main_int_triples_le_12_iff`).
5. Clean formal statement of the open converse conjecture (`Free236ConverseConjecture`).
-/

@[expose] public section

namespace Free236Machines

/-- **Main Theorem 1 (Ratio Decides Freeness):**
Over any field `K`, if `2a ≠ b`, `2a' ≠ b'` and the triples `(a, b, c)` and `(a', b', c')` have
the same ratio `(5a - c)/(2a - b)`, then one is free if and only if the other is. The degenerate
case `2a = b` is `not_isFree_of_two_mul_eq`, and `exists_conj_of_ratio_eq` gives the affine
conjugacy of two nondegenerate triples with equal ratios. -/
theorem main_ratio_decides_freeness {K : Type*} [Field K]
    (a b c a' b' c' : K)
    (hnd : 2 * a ≠ b) (hnd' : 2 * a' ≠ b')
    (hr : ratio a b c = ratio a' b' c') :
    IsFree a b c ↔ IsFree a' b' c' :=
  isFree_iff_of_ratio_eq a b c a' b' c' hnd hnd' hr

/-- **Main Theorem 2 (Klarner 1982, "if" half):**
Over any characteristic-zero field `K`, if `2a ≠ b` and
`(5a - c) / (2a - b) ∈ {3/2, 10/3, -5/4}`, then the buttons `2x + a`, `3x + b`, `6x + c`
are free. -/
theorem main_klarner_sufficiency {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) (hr : IsKlarnerRatio (ratio a b c)) :
    IsFree a b c :=
  klarner_isFree a b c hnd hr

/-- **Main Theorem 3 (Irrational ratios are free):**
Over `ℝ`, if `2a ≠ b` and `(5a - c) / (2a - b)` is irrational, then `(a, b, c)` is free. -/
theorem main_irrational_ratio_free (a b c : ℝ)
    (hnd : 2 * a ≠ b) (hirr : Irrational (ratio a b c)) :
    IsFree a b c :=
  irrational_ratio_isFree a b c hnd hirr

/-- **Main Theorem 4 (Full Height-100 Rational Classification):**
Over any characteristic-zero field `K`, for every non-degenerate `(a, b, c)` whose ratio
equals `p / q` with `1 ≤ q ≤ 100` and `-100 ≤ p ≤ 100`, `(a, b, c)` is free if and only if
`ratio a b c ∈ {3/2, 10/3, -5/4}`. -/
theorem main_height100_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p : ℤ) (q : ℕ)
    (hq1 : 1 ≤ q) (hq100 : q ≤ 100) (hp1 : -100 ≤ p) (hp2 : p ≤ 100)
    (hnd : 2 * a ≠ b) (hr : ratio a b c = (p : K) / (q : K)) :
    IsFree a b c ↔ IsKlarnerRatio (ratio a b c) :=
  height100_classification a b c p q hq1 hq100 hp1 hp2 hnd hr

/-- **Main Theorem 5 (Complete Classification of All 2,197 Integer Triples `0 ≤ a, b, c ≤ 12`):**
Over any characteristic-zero field `K`, an integer triple `(a, b, c)` with `0 ≤ a, b, c ≤ 12`
is free if and only if `2a ≠ b` and `(5a - c)/(2a - b) ∈ {3/2, 10/3, -5/4}`. -/
theorem main_int_triples_le_12_iff {K : Type*} [Field K] [CharZero K]
    (a b c : ℕ) (ha : a ≤ 12) (hb : b ≤ 12) (hc : c ≤ 12) :
    IsFree (a : K) (b : K) (c : K) ↔
      (2 * (a : ℤ) ≠ b) ∧
        (2 * (5 * (a : ℤ) - c) = 3 * (2 * (a : ℤ) - b) ∨
         3 * (5 * (a : ℤ) - c) = 10 * (2 * (a : ℤ) - b) ∨
         4 * (5 * (a : ℤ) - c) = -5 * (2 * (a : ℤ) - b)) :=
  int_triples_le_12_iff a b c ha hb hc

end Free236Machines
