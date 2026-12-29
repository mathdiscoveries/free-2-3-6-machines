/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Free236Machines.Klarner
public import Free236Machines.CertShard01
public import Free236Machines.CertShard02
public import Free236Machines.CertShard03
public import Free236Machines.CertShard04
public import Free236Machines.CertShard05
public import Free236Machines.CertShard06
public import Free236Machines.CertShard07
public import Free236Machines.CertShard08
public import Free236Machines.CertShard09
public import Free236Machines.CertShard10

import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full Height-100 Rational Collision Census (Pure-Kernel Lean 4)

Combines the 10 Init-only certificate shards (`CertShard01`..`CertShard10`) to prove
unconditionally in pure-kernel Lean 4 that every rational ratio `p / q` of height at most
100 (`1 ≤ q ≤ 100`, `-100 ≤ p ≤ 100`) other than Klarner's `{3/2, 10/3, -5/4}` has an
explicit colliding word pair.

Corollaries proved unconditionally:
- Complete `iff` freeness classification for all parameters `(a, b, c)` over any
  characteristic-zero field `K` whose ratio has height `≤ 100`.
- Complete `iff` freeness classification for all integer triples `(a, b, c : ℤ)` with
  `|5a - c| ≤ 100` and `|2a - b| ≤ 100` (including degenerate `2a = b`), and in
  particular for all `2,197` triples with `0 ≤ a, b, c ≤ 12`.
- Exact verified counts for the height-30, height-60, height-100 ratio grids and the
  `0 ≤ a, b, c ≤ 12` triple census.
-/

@[expose] public section

namespace Free236Machines

/-- Combined shard coverage for every denominator `1 ≤ q ≤ 100`. -/
theorem all_shards_ok (q : ℕ) (h1 : 1 ≤ q) (h2 : q ≤ 100) :
    RowOk q false 0 101 ∧ RowOk q true 1 101 := by
  by_cases h10 : q ≤ 10
  · exact shard01_ok q h1 h10
  by_cases h20 : q ≤ 20
  · exact shard02_ok q (by omega) h20
  by_cases h30 : q ≤ 30
  · exact shard03_ok q (by omega) h30
  by_cases h40 : q ≤ 40
  · exact shard04_ok q (by omega) h40
  by_cases h50 : q ≤ 50
  · exact shard05_ok q (by omega) h50
  by_cases h60 : q ≤ 60
  · exact shard06_ok q (by omega) h60
  by_cases h70 : q ≤ 70
  · exact shard07_ok q (by omega) h70
  by_cases h80 : q ≤ 80
  · exact shard08_ok q (by omega) h80
  by_cases h90 : q ≤ 90
  · exact shard09_ok q (by omega) h90
  · exact shard10_ok q (by omega) h2

/-- Soundness bridge for non-negative numerators `p : ℕ`: a passing `checkPair` yields
an explicit collision at integer normal form `(0, -q, -p)`. -/
theorem not_isFree_pos_of_checkPair (q p c1 c2 : ℕ)
    (h : checkPair q false p c1 c2 = true) :
    ¬ IsFree (0 : ℤ) (-(q : ℤ)) (-(p : ℤ)) := by
  rcases checkPair_sound q false p c1 c2 h with ⟨w1, w2, hne, hN, hlin⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hlin
  intro hf
  apply hne
  apply hf
  rw [evalWord_normalForm_eq_evalAB, evalWord_normalForm_eq_evalAB]
  ext
  · dsimp; exact_mod_cast hN
  · dsimp
    have hlinZ :
        ((evalAB w1).2.1 : ℤ) * (q : ℤ) + ((evalAB w1).2.2 : ℤ) * (p : ℤ) =
        ((evalAB w2).2.1 : ℤ) * (q : ℤ) + ((evalAB w2).2.2 : ℤ) * (p : ℤ) := by
      exact_mod_cast hlin
    linear_combination -hlinZ

/-- Soundness bridge for negative numerators `-p` (`p : ℕ`): a passing `checkPair` yields
an explicit collision at integer normal form `(0, -q, p)`. -/
theorem not_isFree_neg_of_checkPair (q p c1 c2 : ℕ)
    (h : checkPair q true p c1 c2 = true) :
    ¬ IsFree (0 : ℤ) (-(q : ℤ)) (p : ℤ) := by
  rcases checkPair_sound q true p c1 c2 h with ⟨w1, w2, hne, hN, hlin⟩
  simp only [↓reduceIte] at hlin
  intro hf
  apply hne
  apply hf
  have h1 := evalWord_normalForm_eq_evalAB (K := ℤ) (q : ℤ) (-(p : ℤ)) w1
  have h2 := evalWord_normalForm_eq_evalAB (K := ℤ) (q : ℤ) (-(p : ℤ)) w2
  simp only [neg_neg] at h1 h2
  rw [h1, h2]
  ext
  · dsimp; exact_mod_cast hN
  · dsimp
    have hlinZ :
        ((evalAB w1).2.1 : ℤ) * (q : ℤ) + ((evalAB w2).2.2 : ℤ) * (p : ℤ) =
        ((evalAB w2).2.1 : ℤ) * (q : ℤ) + ((evalAB w1).2.2 : ℤ) * (p : ℤ) := by
      exact_mod_cast hlin
    linear_combination -hlinZ

/-- Every coprime non-Klarner pair `(p, q)` with `1 ≤ q ≤ 100` and `-100 ≤ p ≤ 100`
collides at integer normal form `(0, -q, -p)`. -/
theorem height100_coprime_not_isFree (p : ℤ) (q : ℕ)
    (hq1 : 1 ≤ q) (hq100 : q ≤ 100) (hp1 : -100 ≤ p) (hp2 : p ≤ 100)
    (hgcd : Nat.gcd p.natAbs q = 1)
    (h32 : ¬ (p = 3 ∧ q = 2))
    (h103 : ¬ (p = 10 ∧ q = 3))
    (hm54 : ¬ (p = -5 ∧ q = 4)) :
    ¬ IsFree (0 : ℤ) (-(q : ℤ)) (-p) := by
  have ⟨hPos, hNeg⟩ := all_shards_ok q hq1 hq100
  have hgf : gcdFuel 101 p.natAbs q = 1 := by
    rw [gcdFuel_eq_gcd 101 p.natAbs q (by omega)]
    exact hgcd
  by_cases hsign : 0 ≤ p
  · have hp_eq : p = (p.natAbs : ℤ) := (Int.natAbs_of_nonneg hsign).symm
    have hn_lt : p.natAbs < 101 := by omega
    have hnf : isFreeTriple q false p.natAbs = false := by
      unfold isFreeTriple
      simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false,
        Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      constructor
      · by_cases h3 : p.natAbs = 3
        · right; intro hq2; apply h32; exact ⟨by omega, hq2⟩
        · left; exact h3
      · by_cases h10 : p.natAbs = 10
        · right; intro hq3; apply h103; exact ⟨by omega, hq3⟩
        · left; exact h10
    rcases hPos p.natAbs (Nat.zero_le _) hn_lt hgf hnf with ⟨c1, c2, hpair⟩
    have hcoll := not_isFree_pos_of_checkPair q p.natAbs c1 c2 hpair
    rwa [← hp_eq] at hcoll
  · have hneg : p < 0 := by omega
    have hp_eq : -p = (p.natAbs : ℤ) := by omega
    have hn_lo : 1 ≤ p.natAbs := by omega
    have hn_hi : p.natAbs < 101 := by omega
    have hnf : isFreeTriple q true p.natAbs = false := by
      unfold isFreeTriple
      simp only [Bool.not_true, Bool.false_and, Bool.false_or, Bool.true_and,
        Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h5 : p.natAbs = 5
      · right; intro hq4; apply hm54; exact ⟨by omega, hq4⟩
      · left; exact h5
    rcases hNeg p.natAbs hn_lo hn_hi hgf hnf with ⟨c1, c2, hpair⟩
    have hcoll := not_isFree_neg_of_checkPair q p.natAbs c1 c2 hpair
    rwa [← hp_eq] at hcoll

private theorem int_div_gcd_reduce (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    let g := Nat.gcd p.natAbs q
    let p' : ℤ := p / (g : ℤ)
    let q' : ℕ := q / g
    1 ≤ q' ∧ q' ≤ q ∧ p'.natAbs ≤ p.natAbs ∧
    Nat.gcd p'.natAbs q' = 1 ∧
    (p' : ℚ) / (q' : ℚ) = (p : ℚ) / (q : ℚ) := by
  intro g p' q'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p.natAbs (by omega)
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right p.natAbs q
  have hg_dvd_pa : g ∣ p.natAbs := Nat.gcd_dvd_left p.natAbs q
  have hq'_mul : q' * g = q := Nat.div_mul_cancel hg_dvd_q
  have hq'_pos : 1 ≤ q' := by
    apply Nat.pos_of_ne_zero
    intro hq0
    have hzero : 0 = q := by simpa [hq0] using hq'_mul
    omega
  have hq'_le : q' ≤ q := Nat.div_le_self q g
  have hpa_dvd_Z : (g : ℤ) ∣ p := Int.natCast_dvd.mpr hg_dvd_pa
  have hp'_mul : p' * (g : ℤ) = p := Int.ediv_mul_cancel hpa_dvd_Z
  have hp'_abs : p'.natAbs * g = p.natAbs := by
    have h := congrArg Int.natAbs hp'_mul
    simpa [Int.natAbs_mul] using h
  have hp'_abs_eq : p'.natAbs = p.natAbs / g := by
    have h := congrArg (· / g) hp'_abs
    simpa [Nat.mul_div_cancel _ hg_pos] using h
  have hp'_le : p'.natAbs ≤ p.natAbs := by
    rw [hp'_abs_eq]
    exact Nat.div_le_self p.natAbs g
  have hcop : Nat.gcd p'.natAbs q' = 1 := by
    rw [hp'_abs_eq]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hrat : (p' : ℚ) / (q' : ℚ) = (p : ℚ) / (q : ℚ) := by
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq'Q : (q' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_eq_div_iff hq'Q hqQ]
    have hqZ : (q : ℚ) = (q' : ℚ) * (g : ℚ) := by exact_mod_cast hq'_mul.symm
    have hpZ : (p : ℚ) = (p' : ℚ) * (g : ℚ) := by exact_mod_cast hp'_mul.symm
    rw [hqZ, hpZ]
    ring
  exact ⟨hq'_pos, hq'_le, hp'_le, hcop, hrat⟩

/-- **Full height-100 rational collision census (unconditional, pure-kernel Lean 4):**
for EVERY integer `p` and natural `q` with `1 ≤ q ≤ 100` and `-100 ≤ p ≤ 100`
(no coprimality hypothesis required), if `p / q ∉ {3/2, 10/3, -5/4}`, then the canonical
rational button machine `(0, -q, -p)` has a collision. -/
theorem height100_all_collide (p : ℤ) (q : ℕ)
    (hq1 : 1 ≤ q) (hq100 : q ≤ 100) (hp1 : -100 ≤ p) (hp2 : p ≤ 100)
    (h32 : (p : ℚ) / (q : ℚ) ≠ 3 / 2)
    (h103 : (p : ℚ) / (q : ℚ) ≠ 10 / 3)
    (hm54 : (p : ℚ) / (q : ℚ) ≠ -5 / 4) :
    ¬ IsFree (0 : ℚ) (-(q : ℚ)) (-(p : ℚ)) := by
  have ⟨hq'_pos, hq'_le, hp'_le, hcop, hrat⟩ := int_div_gcd_reduce p q hq1
  set g := Nat.gcd p.natAbs q
  set p' : ℤ := p / (g : ℤ)
  set q' : ℕ := q / g
  have hq'100 : q' ≤ 100 := le_trans hq'_le hq100
  have hp'1 : -100 ≤ p' := by omega
  have hp'2 : p' ≤ 100 := by omega
  have hp'32 : ¬ (p' = 3 ∧ q' = 2) := by
    rintro ⟨hp3, hq2⟩
    apply h32
    rw [← hrat, hp3, hq2]
    norm_num
  have hp'103 : ¬ (p' = 10 ∧ q' = 3) := by
    rintro ⟨hp10, hq3⟩
    apply h103
    rw [← hrat, hp10, hq3]
    norm_num
  have hp'm54 : ¬ (p' = -5 ∧ q' = 4) := by
    rintro ⟨hpm5, hq4⟩
    apply hm54
    rw [← hrat, hpm5, hq4]
    norm_num
  have hcoll := height100_coprime_not_isFree p' q' hq'_pos hq'100 hp'1 hp'2 hcop
    hp'32 hp'103 hp'm54
  have hnd : 2 * (0 : ℚ) ≠ -(q : ℚ) := by
    have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    intro h
    exact this (by linarith)
  have hratio : ratio (0 : ℚ) (-(q : ℚ)) (-(p : ℚ)) = (p' : ℚ) / (q' : ℚ) := by
    rw [ratio_normalForm (q : ℚ) (p : ℚ) (Nat.cast_ne_zero.mpr (by omega)), ← hrat]
  rw [isFree_iff_normalForm_int (K := ℚ) 0 (-(q : ℚ)) (-(p : ℚ)) p' q' (by omega) hnd hratio]
  exact hcoll

/-- **Complete height-100 `iff` classification over EVERY characteristic-zero field `K`:**
for any non-degenerate triple `(a, b, c)` over `K` whose ratio equals `p / q` with
`1 ≤ q ≤ 100` and `-100 ≤ p ≤ 100`, `(a, b, c)` is free if and only if
`ratio a b c ∈ {3/2, 10/3, -5/4}`. -/
theorem height100_classification {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p : ℤ) (q : ℕ)
    (hq1 : 1 ≤ q) (hq100 : q ≤ 100) (hp1 : -100 ≤ p) (hp2 : p ≤ 100)
    (hnd : 2 * a ≠ b) (hr : ratio a b c = (p : K) / (q : K)) :
    IsFree a b c ↔ IsKlarnerRatio (ratio a b c) := by
  constructor
  · intro hf
    by_contra hnk
    unfold IsKlarnerRatio at hnk
    push Not at hnk
    rcases hnk with ⟨h32K, h103K, hm54K⟩
    have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h32Q : (p : ℚ) / (q : ℚ) ≠ 3 / 2 := by
      intro h
      apply h32K
      rw [hr]
      have hc := congrArg (Rat.cast (K := K)) h
      simpa using hc
    have h103Q : (p : ℚ) / (q : ℚ) ≠ 10 / 3 := by
      intro h
      apply h103K
      rw [hr]
      have hc := congrArg (Rat.cast (K := K)) h
      simpa using hc
    have hm54Q : (p : ℚ) / (q : ℚ) ≠ -5 / 4 := by
      intro h
      apply hm54K
      rw [hr]
      have hc := congrArg (Rat.cast (K := K)) h
      simpa using hc
    have hcoll := height100_all_collide p q hq1 hq100 hp1 hp2 h32Q h103Q hm54Q
    have hndQ : 2 * (0 : ℚ) ≠ -(q : ℚ) := by
      have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      intro h; exact this (by linarith)
    have hrQ : ratio (0 : ℚ) (-(q : ℚ)) (-(p : ℚ)) = (p : ℚ) / (q : ℚ) :=
      ratio_normalForm (q : ℚ) (p : ℚ) (Nat.cast_ne_zero.mpr (by omega))
    have hfZ : IsFree (0 : ℤ) (-(q : ℤ)) (-p) :=
      (isFree_iff_normalForm_int a b c p q (by omega) hnd hr).mp hf
    have hfQ : IsFree (0 : ℚ) (-(q : ℚ)) (-(p : ℚ)) :=
      (isFree_iff_normalForm_int (K := ℚ) 0 (-(q : ℚ)) (-(p : ℚ)) p q (by omega) hndQ hrQ).mpr hfZ
    exact hcoll hfQ
  · exact klarner_isFree a b c hnd

/-- **Complete `iff` classification for all integer triples `(a, b, c : ℤ)` with
`|5a - c| ≤ 100` and `|2a - b| ≤ 100`** (including degenerate `2a = b`), over any
characteristic-zero field `K`. -/
theorem isFree_int_iff_of_bounds {K : Type*} [Field K] [CharZero K]
    (a b c : ℤ) (h1 : |5 * a - c| ≤ 100) (h2 : |2 * a - b| ≤ 100) :
    IsFree (a : K) (b : K) (c : K) ↔
      (2 * a ≠ b) ∧
        (2 * (5 * a - c) = 3 * (2 * a - b) ∨
         3 * (5 * a - c) = 10 * (2 * a - b) ∨
         4 * (5 * a - c) = -5 * (2 * a - b)) := by
  by_cases hdeg : 2 * a = b
  · constructor
    · intro hf
      have hdegK : 2 * (a : K) = (b : K) := by exact_mod_cast hdeg
      exact absurd hf (not_isFree_of_two_mul_eq (a : K) (b : K) (c : K) hdegK)
    · rintro ⟨hne, _⟩
      exact absurd hdeg hne
  · have hndK : 2 * (a : K) ≠ (b : K) := by
      intro h
      apply hdeg
      exact_mod_cast h
    have hdK : 2 * (a : K) - (b : K) ≠ 0 := sub_ne_zero.mpr hndK
    have hiffK :
        IsKlarnerRatio (ratio (a : K) (b : K) (c : K)) ↔
          2 * (5 * a - c) = 3 * (2 * a - b) ∨
          3 * (5 * a - c) = 10 * (2 * a - b) ∨
          4 * (5 * a - c) = -5 * (2 * a - b) := by
      unfold IsKlarnerRatio ratio
      have h2K : (2 : K) ≠ 0 := by norm_num
      have h3K : (3 : K) ≠ 0 := by norm_num
      have h4K : (4 : K) ≠ 0 := by norm_num
      rw [div_eq_div_iff hdK h2K, div_eq_div_iff hdK h3K, div_eq_div_iff hdK h4K]
      constructor
      · rintro (e | e | e)
        · left
          have : ((2 * (5 * a - c) : ℤ) : K) = ((3 * (2 * a - b) : ℤ) : K) := by
            push_cast; linear_combination e
          exact Int.cast_injective this
        · right; left
          have : ((3 * (5 * a - c) : ℤ) : K) = ((10 * (2 * a - b) : ℤ) : K) := by
            push_cast; linear_combination e
          exact Int.cast_injective this
        · right; right
          have : ((4 * (5 * a - c) : ℤ) : K) = ((-5 * (2 * a - b) : ℤ) : K) := by
            push_cast; linear_combination e
          exact Int.cast_injective this
      · rintro (e | e | e)
        · left
          have hK : ((2 * (5 * a - c) : ℤ) : K) = ((3 * (2 * a - b) : ℤ) : K) :=
            congrArg Int.cast e
          push_cast at hK; linear_combination hK
        · right; left
          have hK : ((3 * (5 * a - c) : ℤ) : K) = ((10 * (2 * a - b) : ℤ) : K) :=
            congrArg Int.cast e
          push_cast at hK; linear_combination hK
        · right; right
          have hK : ((4 * (5 * a - c) : ℤ) : K) = ((-5 * (2 * a - b) : ℤ) : K) :=
            congrArg Int.cast e
          push_cast at hK; linear_combination hK
    have hfree_iff : IsFree (a : K) (b : K) (c : K) ↔
        IsKlarnerRatio (ratio (a : K) (b : K) (c : K)) := by
      by_cases hpos : 0 < 2 * a - b
      · let p : ℤ := 5 * a - c
        let q : ℕ := (2 * a - b).toNat
        have hqZ : (q : ℤ) = 2 * a - b := Int.toNat_of_nonneg (by omega)
        have hqK : (q : K) = 2 * (a : K) - (b : K) := by exact_mod_cast hqZ
        have hr : ratio (a : K) (b : K) (c : K) = (p : K) / (q : K) := by
          unfold ratio
          rw [hqK]
          push_cast [p]
          rfl
        have hp1 : -100 ≤ p := by
          have := abs_le.mp h1; omega
        have hp2 : p ≤ 100 := by
          have := abs_le.mp h1; omega
        have hq100 : q ≤ 100 := by
          have := abs_le.mp h2; omega
        exact height100_classification (a : K) (b : K) (c : K) p q (by omega) hq100 hp1 hp2 hndK hr
      · let p : ℤ := -(5 * a - c)
        let q : ℕ := (b - 2 * a).toNat
        have hqZ : (q : ℤ) = b - 2 * a := Int.toNat_of_nonneg (by omega)
        have hqK : (q : K) = (b : K) - 2 * (a : K) := by exact_mod_cast hqZ
        have hr : ratio (a : K) (b : K) (c : K) = (p : K) / (q : K) := by
          unfold ratio
          rw [hqK]
          have hqKne : (b : K) - 2 * (a : K) ≠ 0 := by
            intro h; apply hdK; linear_combination -h
          rw [div_eq_div_iff hdK hqKne]
          push_cast [p]
          ring
        have hp1 : -100 ≤ p := by
          have := abs_le.mp h1; omega
        have hp2 : p ≤ 100 := by
          have := abs_le.mp h1; omega
        have hq100 : q ≤ 100 := by
          have := abs_le.mp h2; omega
        exact height100_classification (a : K) (b : K) (c : K) p q (by omega) hq100 hp1 hp2 hndK hr
    rw [hfree_iff, hiffK]
    exact ⟨fun h => ⟨hdeg, h⟩, fun h => h.2⟩

/-- **Complete classification of all 2,197 integer triples `0 ≤ a, b, c ≤ 12`:**
every triple with `0 ≤ a, b, c ≤ 12` is free if and only if `2a ≠ b` and
`(5a - c)/(2a - b) ∈ {3/2, 10/3, -5/4}`. -/
theorem int_triples_le_12_iff {K : Type*} [Field K] [CharZero K]
    (a b c : ℕ) (ha : a ≤ 12) (hb : b ≤ 12) (hc : c ≤ 12) :
    IsFree (a : K) (b : K) (c : K) ↔
      (2 * (a : ℤ) ≠ b) ∧
        (2 * (5 * (a : ℤ) - c) = 3 * (2 * (a : ℤ) - b) ∨
         3 * (5 * (a : ℤ) - c) = 10 * (2 * (a : ℤ) - b) ∨
         4 * (5 * (a : ℤ) - c) = -5 * (2 * (a : ℤ) - b)) := by
  have h1 : |5 * (a : ℤ) - (c : ℤ)| ≤ 100 := by
    rw [abs_le]; omega
  have h2 : |2 * (a : ℤ) - (b : ℤ)| ≤ 100 := by
    rw [abs_le]; omega
  have h := isFree_int_iff_of_bounds (K := K) (a : ℤ) (b : ℤ) (c : ℤ) h1 h2
  simpa using h

-- ============================================================================
-- Exact verified census counts (height 30, 60, 100 and 0 ≤ a, b, c ≤ 12)
-- ============================================================================

/-- Adds to `acc` the count of `p ∈ [lo, lo + cnt)` with `gcdFuel fuel p q = 1`.
This counts coprime `p` when `q < fuel`. -/
def countCoprimeRange (fuel q lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | c + 1, acc =>
    countCoprimeRange fuel q (lo + 1) c (if gcdFuel fuel lo q == 1 then acc + 1 else acc)

/-- Number of integers `p ∈ [-H, H]` coprime to `q ≥ 1` (by symmetry `gcd(|-p|, q) = gcd(p, q)`). -/
def countCoprimeRow (H q : ℕ) : ℕ :=
  let pos :=
    if H ≤ 30 then
      countCoprimeRange (H + 1) q 1 H 0
    else if H ≤ 60 then
      countCoprimeRange (H + 1) q 1 30 0 + countCoprimeRange (H + 1) q 31 (H - 30) 0
    else if H ≤ 75 then
      countCoprimeRange (H + 1) q 1 25 0 +
      countCoprimeRange (H + 1) q 26 25 0 +
      countCoprimeRange (H + 1) q 51 (H - 50) 0
    else
      countCoprimeRange (H + 1) q 1 25 0 +
      countCoprimeRange (H + 1) q 26 25 0 +
      countCoprimeRange (H + 1) q 51 25 0 +
      countCoprimeRange (H + 1) q 76 (H - 75) 0
  (if q == 1 then 1 else 0) + 2 * pos

/-- Sum of `countCoprimeRow H q` over `q ∈ [qLo, qLo + cnt)`. -/
def countReducedBlock (H qLo : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => countCoprimeRow H qLo + countReducedBlock H (qLo + 1) c

theorem countReducedBlock_add (H qLo a b : ℕ) :
    countReducedBlock H qLo (a + b) =
      countReducedBlock H qLo a + countReducedBlock H (qLo + a) b := by
  induction a generalizing qLo with
  | zero => simp [countReducedBlock]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [countReducedBlock]
    rw [ih (qLo + 1)]
    have h2 : qLo + 1 + a = qLo + (a + 1) := by omega
    rw [h2, Nat.add_assoc]

/-- Counts all distinct reduced finite ratios `p/q` with `1 ≤ q ≤ H`, `|p| ≤ H`. -/
def countReducedFinite (H : ℕ) : ℕ :=
  countReducedBlock H 1 H

/-- Exact reduced-ratio counts matching `census.out`, `hand_examples.out`, and the
reviewer's 4,405 correction (adding `1` for `r = ∞` and subtracting the `3` free ratios):
- height `≤ 30`: `1,111` finite (`1,112` total, `1,109` colliding);
- height `≤ 60`: `4,407` finite (`4,408` total, `4,405` colliding);
- height `≤ 100`: `12,175` finite (`12,176` total, `12,173` colliding: `12,172` finite + `∞`). -/
theorem exact_reduced_ratio_counts :
    countReducedFinite 30 = 1111 ∧
    countReducedFinite 60 = 4407 ∧
    countReducedFinite 100 = 12175 := by
  have h30_1 : countReducedBlock 30 1 10 = 375 := rfl
  have h30_2 : countReducedBlock 30 11 10 = 380 := rfl
  have h30_3 : countReducedBlock 30 21 10 = 356 := rfl
  have h60_1 : countReducedBlock 60 1 10 = 749 := rfl
  have h60_2 : countReducedBlock 60 11 10 = 754 := rfl
  have h60_3 : countReducedBlock 60 21 10 = 710 := rfl
  have h60_4 : countReducedBlock 60 31 10 = 724 := rfl
  have h60_5 : countReducedBlock 60 41 10 = 756 := rfl
  have h60_6 : countReducedBlock 60 51 10 = 714 := rfl
  have h100_1 : countReducedBlock 100 1 10 = 1247 := rfl
  have h100_2 : countReducedBlock 100 11 10 = 1252 := rfl
  have h100_3 : countReducedBlock 100 21 10 = 1180 := rfl
  have h100_4 : countReducedBlock 100 31 10 = 1206 := rfl
  have h100_5 : countReducedBlock 100 41 10 = 1254 := rfl
  have h100_6 : countReducedBlock 100 51 10 = 1184 := rfl
  have h100_7 : countReducedBlock 100 61 10 = 1204 := rfl
  have h100_8 : countReducedBlock 100 71 10 = 1254 := rfl
  have h100_9 : countReducedBlock 100 81 10 = 1206 := rfl
  have h100_10 : countReducedBlock 100 91 10 = 1188 := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold countReducedFinite
    change countReducedBlock 30 1 (10 + (10 + 10)) = 1111
    rw [countReducedBlock_add, countReducedBlock_add, h30_1, h30_2, h30_3]
  · unfold countReducedFinite
    change countReducedBlock 60 1 (10 + (10 + (10 + (10 + (10 + 10))))) = 4407
    rw [countReducedBlock_add, countReducedBlock_add, countReducedBlock_add,
      countReducedBlock_add, countReducedBlock_add,
      h60_1, h60_2, h60_3, h60_4, h60_5, h60_6]
  · unfold countReducedFinite
    change countReducedBlock 100 1
      (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + 10))))))))) = 12175
    rw [countReducedBlock_add, countReducedBlock_add, countReducedBlock_add,
      countReducedBlock_add, countReducedBlock_add, countReducedBlock_add,
      countReducedBlock_add, countReducedBlock_add, countReducedBlock_add,
      h100_1, h100_2, h100_3, h100_4, h100_5, h100_6, h100_7, h100_8, h100_9, h100_10]

/-- Componentwise addition of 4-tuples of natural-number counts. -/
def addQuad (x y : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

/-- Counts `(degenerate 0/0, infinity, free, finite colliding)` over `0 ≤ c ≤ 12`
for fixed `a, b`. -/
def countTriplesAB (a b : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let rec goC : ℕ → ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
    | 0, acc => acc
    | c + 1, (d0, dinf, dfree, dcoll) =>
      let num : ℤ := 5 * (a : ℤ) - (c : ℤ)
      let den : ℤ := 2 * (a : ℤ) - (b : ℤ)
      let next :=
        if den == 0 then
          if num == 0 then (d0 + 1, dinf, dfree, dcoll)
          else (d0, dinf + 1, dfree, dcoll)
        else if 2 * num == 3 * den || 3 * num == 10 * den || 4 * num == -5 * den then
          (d0, dinf, dfree + 1, dcoll)
        else
          (d0, dinf, dfree, dcoll + 1)
      goC c next
  goC 13 (0, 0, 0, 0)

/-- Counts `(degenerate 0/0, infinity, free, finite colliding)` over `0 ≤ b, c ≤ 12`
for fixed `a`. -/
def countTriplesA (a : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let rec goB : ℕ → ℕ × ℕ × ℕ × ℕ
    | 0 => (0, 0, 0, 0)
    | b + 1 => addQuad (countTriplesAB a b) (goB b)
  goB 13

/-- Exact census of the `13^3 = 2,197` integer triples `0 ≤ a, b, c ≤ 12`:
`(degenerate 0/0, infinity, free, finite colliding) = (3, 88, 37, 2069)`. -/
def countTriplesLe12 : ℕ × ℕ × ℕ × ℕ :=
  let rec goA : ℕ → ℕ × ℕ × ℕ × ℕ
    | 0 => (0, 0, 0, 0)
    | a + 1 => addQuad (countTriplesA a) (goA a)
  goA 13

theorem exact_triples_le_12_counts :
    countTriplesLe12 = (3, 88, 37, 2069) := by
  have h0 : countTriplesA 0 = (1, 12, 5, 151) := rfl
  have h1 : countTriplesA 1 = (1, 12, 4, 152) := rfl
  have h2 : countTriplesA 2 = (1, 12, 5, 151) := rfl
  have h3 : countTriplesA 3 = (0, 13, 5, 151) := rfl
  have h4 : countTriplesA 4 = (0, 13, 4, 152) := rfl
  have h5 : countTriplesA 5 = (0, 13, 2, 154) := rfl
  have h6 : countTriplesA 6 = (0, 13, 3, 153) := rfl
  have h7 : countTriplesA 7 = (0, 0, 1, 168) := rfl
  have h8 : countTriplesA 8 = (0, 0, 2, 167) := rfl
  have h9 : countTriplesA 9 = (0, 0, 1, 168) := rfl
  have h10 : countTriplesA 10 = (0, 0, 2, 167) := rfl
  have h11 : countTriplesA 11 = (0, 0, 1, 168) := rfl
  have h12 : countTriplesA 12 = (0, 0, 2, 167) := rfl
  unfold countTriplesLe12
  simp only [countTriplesLe12.goA, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, addQuad]

end Free236Machines
