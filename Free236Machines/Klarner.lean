/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Free236Machines.Conjugacy
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Klarner's 1982 Sufficiency Theorem, Stick Tilings, and Irrational Ratio Freeness

Proves unconditionally in pure-kernel Lean 4:
1. Open-interval ping-pong lemma (`isFree_of_open_ping_pong`) over `ℚ`.
2. Klarner's 1982 Theorem ("if" half) over EVERY characteristic-zero field `K`:
   if `2a ≠ b` and `r ∈ {3/2, 10/3, -5/4}`, then `(a, b, c)` is free.
3. Explicit freeness and exact ratios for all six of Klarner's triples
   `(0,2,3)`, `(1,0,2)`, `(0,3,10)`, `(2,1,0)`, `(2,0,15)`, `(1,6,0)`,
   exact ratios of the six `[0, 1]` stick-tiling triples (`six_stick_orders_ratios`)
   and exact endpoints of the cut of `[-1, 0]` at `(0, 2, 3)` (`stick_cut_0_2_3`).
4. Injectivity of the universal word invariant `evalAB : List Btn → ℕ × ℕ × ℕ`
   (no two distinct words collide at two distinct ratios).
5. Irrationality theorem (`irrational_ratio_isFree`): over `ℝ`, every non-degenerate
   triple `(a, b, c)` with irrational ratio `(5a - c) / (2a - b)` is free.
-/

@[expose] public section

namespace Free236Machines

/-- Backward contraction corresponding to button `btn` for parameters `(a, b, c)` over `ℚ`:
`y ↦ (y - add_btn) / slope_btn`. -/
def invBtn (a b c : ℚ) (btn : Btn) (y : ℚ) : ℚ :=
  (y - btn.add a b c) / btn.slope

/-- Backward contraction of a word `w` pressed left to right:
undoes `w` from right to left so `invWord a b c (btn :: rest) y = invBtn a b c btn (invWord a b c rest y)`. -/
def invWord (a b c : ℚ) : List Btn → ℚ → ℚ
  | [], y => y
  | btn :: bs, y => invBtn a b c btn (invWord a b c bs y)

theorem applyBtn_invBtn (a b c : ℚ) (btn : Btn) (y : ℚ) :
    applyBtn a b c btn (invBtn a b c btn y) = y := by
  unfold applyBtn invBtn Btn.slope
  cases btn <;> ring

theorem invBtn_applyBtn (a b c : ℚ) (btn : Btn) (x : ℚ) :
    invBtn a b c btn (applyBtn a b c btn x) = x := by
  unfold applyBtn invBtn Btn.slope
  cases btn <;> ring

theorem applyWord_invWord (a b c : ℚ) :
    ∀ (w : List Btn) (y : ℚ), applyWord a b c w (invWord a b c w y) = y
  | [], _ => rfl
  | btn :: bs, y => by
    rw [applyWord_cons, invWord, applyBtn_invBtn]
    exact applyWord_invWord a b c bs y

theorem invWord_applyWord (a b c : ℚ) :
    ∀ (w : List Btn) (x : ℚ), invWord a b c w (applyWord a b c w x) = x
  | [], _ => rfl
  | btn :: bs, x => by
    rw [applyWord_cons, invWord, invWord_applyWord a b c bs, invBtn_applyBtn]

theorem invWord_eq_of_evalWord_eq (a b c : ℚ) (w1 w2 : List Btn) (y : ℚ)
    (h : evalWord a b c w1 = evalWord a b c w2) :
    invWord a b c w1 y = invWord a b c w2 y := by
  have happ : applyWord a b c w1 = applyWord a b c w2 :=
    (applyWord_eq_iff_evalWord_eq a b c w1 w2).mpr h
  calc
    invWord a b c w1 y
        = invWord a b c w1 (applyWord a b c w2 (invWord a b c w2 y)) := by
          rw [applyWord_invWord]
    _ = invWord a b c w1 (applyWord a b c w1 (invWord a b c w2 y)) := by
          rw [happ]
    _ = invWord a b c w2 y := invWord_applyWord a b c w1 _

private theorem invWord_mem_open (a b c lo hi : ℚ)
    (hmaps : ∀ btn : Btn, ∀ y, lo < y → y < hi →
      lo < invBtn a b c btn y ∧ invBtn a b c btn y < hi) :
    ∀ (w : List Btn) (y : ℚ), lo < y → y < hi →
      lo < invWord a b c w y ∧ invWord a b c w y < hi
  | [], y, h1, h2 => ⟨h1, h2⟩
  | btn :: bs, y, h1, h2 => by
    have ih := invWord_mem_open a b c lo hi hmaps bs y h1 h2
    exact hmaps btn (invWord a b c bs y) ih.1 ih.2

/-- **Open-interval ping-pong lemma over `ℚ`:** if the three backward contractions
`y ↦ (y - a)/2`, `(y - b)/3`, `(y - c)/6` map a nonempty open interval `(lo, hi)` into
three pairwise disjoint subintervals of `(lo, hi)`, then `(a, b, c)` is free. -/
theorem isFree_of_open_ping_pong (a b c lo hi : ℚ) (hlo : lo < hi)
    (hmaps : ∀ btn : Btn, ∀ y, lo < y → y < hi →
      lo < invBtn a b c btn y ∧ invBtn a b c btn y < hi)
    (hdisj : ∀ btn1 btn2 : Btn, btn1 ≠ btn2 → ∀ y1 y2,
      lo < y1 → y1 < hi → lo < y2 → y2 < hi →
      invBtn a b c btn1 y1 ≠ invBtn a b c btn2 y2) :
    IsFree a b c := by
  have aux : ∀ w1 w2 : List Btn, evalWord a b c w1 = evalWord a b c w2 → w1 = w2 := by
    intro w1
    induction w1 with
    | nil =>
      intro w2 heq
      have hfst : (evalWord a b c []).1 = (evalWord a b c w2).1 := congrArg Prod.fst heq
      rw [evalWord_fst_eq_evalAB, evalWord_fst_eq_evalAB] at hfst
      have h1 : (evalAB w2).1 = 1 := by
        exact_mod_cast hfst.symm
      exact ((evalAB_fst_eq_one_iff w2).mp h1).symm
    | cons btn1 u1 ih =>
      intro w2 heq
      cases w2 with
      | nil =>
        have hfst : (evalWord a b c (btn1 :: u1)).1 = (evalWord a b c []).1 :=
          congrArg Prod.fst heq
        rw [evalWord_fst_eq_evalAB, evalWord_fst_eq_evalAB] at hfst
        have h1 : (evalAB (btn1 :: u1)).1 = 1 := by
          exact_mod_cast hfst
        have hnil := (evalAB_fst_eq_one_iff (btn1 :: u1)).mp h1
        cases hnil
      | cons btn2 u2 =>
        by_cases hb : btn1 = btn2
        · subst hb
          have heq' := (evalWord_left_cancel a b c btn1 u1 u2).mp heq
          exact congrArg (btn1 :: ·) (ih u2 heq')
        · exfalso
          have hmid1 : lo < (lo + hi) / 2 := by linarith
          have hmid2 : (lo + hi) / 2 < hi := by linarith
          have hu1 := invWord_mem_open a b c lo hi hmaps u1 ((lo + hi) / 2) hmid1 hmid2
          have hu2 := invWord_mem_open a b c lo hi hmaps u2 ((lo + hi) / 2) hmid1 hmid2
          have hinv := invWord_eq_of_evalWord_eq a b c (btn1 :: u1) (btn2 :: u2) ((lo + hi) / 2) heq
          exact hdisj btn1 btn2 hb _ _ hu1.1 hu1.2 hu2.1 hu2.2 hinv
  exact aux

/-- Klarner's canonical triple `(0, 2, 3)` (`r = 3/2`) is free over `ℚ`
via ping-pong on `(-1, 0)` with disjoint open images
`(-1, -2/3)`, `(-2/3, -1/2)`, `(-1/2, 0)`. -/
theorem isFree_klarner_0_2_3_rat : IsFree (0 : ℚ) 2 3 := by
  refine isFree_of_open_ping_pong 0 2 3 (-1) 0 (by norm_num) ?_ ?_
  · intro btn y h1 h2
    cases btn <;> simp only [invBtn, Btn.add, Btn.slope] <;> constructor <;> linarith
  · intro btn1 btn2 hne y1 y2 h11 h12 h21 h22
    cases btn1 <;> cases btn2
    · exact absurd rfl hne
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · exact absurd rfl hne
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · exact absurd rfl hne

/-- Klarner's canonical triple `(0, 3, 10)` (`r = 10/3`) is free over `ℚ`
via ping-pong on `(-2, 0)` with disjoint open images
`(-2, -5/3)`, `(-5/3, -1)`, `(-1, 0)`. -/
theorem isFree_klarner_0_3_10_rat : IsFree (0 : ℚ) 3 10 := by
  refine isFree_of_open_ping_pong 0 3 10 (-2) 0 (by norm_num) ?_ ?_
  · intro btn y h1 h2
    cases btn <;> simp only [invBtn, Btn.add, Btn.slope] <;> constructor <;> linarith
  · intro btn1 btn2 hne y1 y2 h11 h12 h21 h22
    cases btn1 <;> cases btn2
    · exact absurd rfl hne
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · exact absurd rfl hne
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · exact absurd rfl hne

/-- Klarner's canonical triple `(2, 0, 15)` (`r = -5/4`) is free over `ℚ`
via ping-pong on `(-3, 0)` with disjoint open images
`(-3, -5/2)`, `(-5/2, -1)`, `(-1, 0)`. -/
theorem isFree_klarner_2_0_15_rat : IsFree (2 : ℚ) 0 15 := by
  refine isFree_of_open_ping_pong 2 0 15 (-3) 0 (by norm_num) ?_ ?_
  · intro btn y h1 h2
    cases btn <;> simp only [invBtn, Btn.add, Btn.slope] <;> constructor <;> linarith
  · intro btn1 btn2 hne y1 y2 h11 h12 h21 h22
    cases btn1 <;> cases btn2
    · exact absurd rfl hne
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · exact absurd rfl hne
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · simp only [invBtn, Btn.add, Btn.slope]; linarith
    · exact absurd rfl hne

/-- **Klarner's Theorem (1982, "if" half) over any characteristic-zero field `K`:**
if `2a ≠ b` and `r = (5a - c) / (2a - b) ∈ {3/2, 10/3, -5/4}`, then the buttons
`2x + a`, `3x + b`, `6x + c` are free. -/
theorem klarner_isFree {K : Type*} [Field K] [CharZero K] (a b c : K)
    (hnd : 2 * a ≠ b) (hr : IsKlarnerRatio (ratio a b c)) :
    IsFree a b c := by
  rcases hr with hr1 | hr2 | hr3
  · have hnd0 : 2 * (0 : K) ≠ 2 := by norm_num
    have hr0 : ratio (0 : K) 2 3 = 3 / 2 := by unfold ratio; norm_num
    rw [isFree_iff_of_ratio_eq a b c 0 2 3 hnd hnd0 (hr1.trans hr0.symm)]
    have hc := (isFree_ratCast_iff (K := K) 0 2 3).mpr isFree_klarner_0_2_3_rat
    simpa using hc
  · have hnd0 : 2 * (0 : K) ≠ 3 := by norm_num
    have hr0 : ratio (0 : K) 3 10 = 10 / 3 := by unfold ratio; norm_num
    rw [isFree_iff_of_ratio_eq a b c 0 3 10 hnd hnd0 (hr2.trans hr0.symm)]
    have hc := (isFree_ratCast_iff (K := K) 0 3 10).mpr isFree_klarner_0_3_10_rat
    simpa using hc
  · have hnd0 : 2 * (2 : K) ≠ 0 := by norm_num
    have hr0 : ratio (2 : K) 0 15 = -5 / 4 := by unfold ratio; norm_num
    rw [isFree_iff_of_ratio_eq a b c 2 0 15 hnd hnd0 (hr3.trans hr0.symm)]
    have hc := (isFree_ratCast_iff (K := K) 2 0 15).mpr isFree_klarner_2_0_15_rat
    simpa using hc

-- Explicit ratios and freeness for all six of Klarner's triples over any `[Field K] [CharZero K]`

theorem klarner_six_ratios {K : Type*} [Field K] [CharZero K] :
    ratio (0 : K) 2 3 = 3 / 2 ∧
    ratio (1 : K) 0 2 = 3 / 2 ∧
    ratio (0 : K) 3 10 = 10 / 3 ∧
    ratio (2 : K) 1 0 = 10 / 3 ∧
    ratio (2 : K) 0 15 = -5 / 4 ∧
    ratio (1 : K) 6 0 = -5 / 4 := by
  unfold ratio
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem klarner_six_all_free {K : Type*} [Field K] [CharZero K] :
    IsFree (0 : K) 2 3 ∧
    IsFree (1 : K) 0 2 ∧
    IsFree (0 : K) 3 10 ∧
    IsFree (2 : K) 1 0 ∧
    IsFree (2 : K) 0 15 ∧
    IsFree (1 : K) 6 0 := by
  have ⟨r1, r2, r3, r4, r5, r6⟩ := klarner_six_ratios (K := K)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact klarner_isFree 0 2 3 (by norm_num) (Or.inl r1)
  · exact klarner_isFree 1 0 2 (by norm_num) (Or.inl r2)
  · exact klarner_isFree 0 3 10 (by norm_num) (Or.inr (Or.inl r3))
  · exact klarner_isFree 2 1 0 (by norm_num) (Or.inr (Or.inl r4))
  · exact klarner_isFree 2 0 15 (by norm_num) (Or.inr (Or.inr r5))
  · exact klarner_isFree 1 6 0 (by norm_num) (Or.inr (Or.inr r6))

/-- The six stick-tiling permutations of a half (`1/2`), a third (`1/3`), and a sixth (`1/6`)
along `[0, 1]` yield exactly the three Klarner ratios `{3/2, 10/3, -5/4}` in mirror pairs. -/
theorem six_stick_orders_ratios :
    ratio (0 : ℚ) (-3 / 2) (-5) = 10 / 3 ∧
    ratio (0 : ℚ) (-2) (-3) = 3 / 2 ∧
    ratio (-2 / 3 : ℚ) 0 (-5) = -5 / 4 ∧
    ratio (-1 : ℚ) 0 (-2) = 3 / 2 ∧
    ratio (-1 / 3 : ℚ) (-2) 0 = -5 / 4 ∧
    ratio (-1 : ℚ) (-1 / 2) 0 = 10 / 3 := by
  unfold ratio
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Exact stick-cut endpoints for Klarner's `(0, 2, 3)` on `[-1, 0]`:
piece `3` is `[-1, -2/3]`, piece `6` is `[-2/3, -1/2]`, piece `2` is `[-1/2, 0]`. -/
theorem stick_cut_0_2_3 :
    (invBtn 0 2 3 .b3 (-1) = -1 ∧ invBtn 0 2 3 .b3 0 = -2 / 3) ∧
    (invBtn 0 2 3 .b6 (-1) = -2 / 3 ∧ invBtn 0 2 3 .b6 0 = -1 / 2) ∧
    (invBtn 0 2 3 .b2 (-1) = -1 / 2 ∧ invBtn 0 2 3 .b2 0 = 0) := by
  unfold invBtn Btn.add Btn.slope
  norm_num

-- ============================================================================
-- Injectivity of `evalAB` and Irrational Ratio Freeness
-- ============================================================================

/-- **No two distinct words have the same `(N, A, B)` triple:**
if `evalAB w1 = evalAB w2`, then `w1` and `w2` would give equal maps at every parameter triple,
in particular at Klarner's free triple `(0, 2, 3)`, forcing `w1 = w2`. -/
theorem evalAB_injective : Function.Injective evalAB := by
  intro w1 w2 h
  apply isFree_klarner_0_2_3_rat
  rw [evalWord_eq_evalAB, evalWord_eq_evalAB, h]

/-- Any collision between two distinct words `w1 ≠ w2` at a non-degenerate triple `(a, b, c)`
over a characteristic-zero field `K` uniquely fixes `ratio a b c` to a rational number. -/
theorem collision_fixes_unique_ratio {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) (w1 w2 : List Btn)
    (hne : w1 ≠ w2) (heq : evalWord a b c w1 = evalWord a b c w2) :
    ((evalAB w1).2.2 : ℤ) ≠ ((evalAB w2).2.2 : ℤ) ∧
    ratio a b c =
      (((evalAB w2).2.1 : ℤ) - ((evalAB w1).2.1 : ℤ) : K) /
        (((evalAB w1).2.2 : ℤ) - ((evalAB w2).2.2 : ℤ) : K) := by
  have hd : 2 * a - b ≠ 0 := sub_ne_zero.mpr hnd
  rw [evalWord_eq_evalAB, evalWord_eq_evalAB] at heq
  have hfst : ((evalAB w1).1 : K) = ((evalAB w2).1 : K) := congrArg Prod.fst heq
  have hN : (evalAB w1).1 = (evalAB w2).1 := Nat.cast_injective hfst
  have hsnd :
      (((evalAB w1).1 : K) - 1) * a -
        ((evalAB w1).2.1 : K) * (2 * a - b) -
        ((evalAB w1).2.2 : K) * (5 * a - c) =
      (((evalAB w2).1 : K) - 1) * a -
        ((evalAB w2).2.1 : K) * (2 * a - b) -
        ((evalAB w2).2.2 : K) * (5 * a - c) := congrArg Prod.snd heq
  rw [hN] at hsnd
  have hlin :
      (((evalAB w1).2.2 : K) - ((evalAB w2).2.2 : K)) * (5 * a - c) =
      (((evalAB w2).2.1 : K) - ((evalAB w1).2.1 : K)) * (2 * a - b) := by
    linear_combination -hsnd
  have hBne : ((evalAB w1).2.2 : ℤ) ≠ ((evalAB w2).2.2 : ℤ) := by
    intro hBeqZ
    have hB : (evalAB w1).2.2 = (evalAB w2).2.2 := by omega
    rw [hB, sub_self, zero_mul] at hlin
    have hAsub : ((evalAB w2).2.1 : K) - ((evalAB w1).2.1 : K) = 0 :=
      (mul_eq_zero.mp hlin.symm).resolve_right hd
    have hAeqK : ((evalAB w1).2.1 : K) = ((evalAB w2).2.1 : K) := by linear_combination -hAsub
    have hA : (evalAB w1).2.1 = (evalAB w2).2.1 := Nat.cast_injective hAeqK
    have hab : evalAB w1 = evalAB w2 := Prod.ext hN (Prod.ext hA hB)
    exact hne (evalAB_injective hab)
  refine ⟨hBne, ?_⟩
  have hBneK : (((evalAB w1).2.2 : ℤ) - ((evalAB w2).2.2 : ℤ) : K) ≠ 0 := by
    have hsub : ((evalAB w1).2.2 : ℤ) - ((evalAB w2).2.2 : ℤ) ≠ 0 := sub_ne_zero.mpr hBne
    exact_mod_cast hsub
  unfold ratio
  rw [div_eq_div_iff hd hBneK]
  push_cast
  linear_combination hlin

/-- **Every irrational ratio is free:** over `ℝ`, if `2a ≠ b` and `r = (5a - c) / (2a - b)`
is irrational, then `(a, b, c)` has no collision at all. -/
theorem irrational_ratio_isFree (a b c : ℝ) (hnd : 2 * a ≠ b)
    (hirr : Irrational (ratio a b c)) :
    IsFree a b c := by
  by_contra hnf
  rw [not_isFree_iff_hasCollision] at hnf
  rcases hnf with ⟨w1, w2, hne, heq⟩
  obtain ⟨_, hrat⟩ := collision_fixes_unique_ratio a b c hnd w1 w2 hne heq
  let q : ℚ := (((evalAB w2).2.1 : ℤ) - ((evalAB w1).2.1 : ℤ) : ℚ) /
    (((evalAB w1).2.2 : ℤ) - ((evalAB w2).2.2 : ℤ) : ℚ)
  have hq : (q : ℝ) = ratio a b c := by
    rw [hrat]
    simp [q]
  exact hirr ⟨q, hq⟩

end Free236Machines
