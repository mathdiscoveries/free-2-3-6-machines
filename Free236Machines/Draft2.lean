/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Free236Machines.Main

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Draft 2 Structural Completions, Extremal Witnesses, and Paper-Claim Bundles

Pure-kernel completions aligning every theorem and proposition of governed Draft 2
1-to-1 with an explicit Lean 4 declaration (`0 sorry`, `0 native_decide`, standard
axioms only):
- Positive-sign canonical forms `(0, 1, r)`, `(0, q, p)`, `(0, 0, 1)`, and degenerate
  conjugacy to `(0, 0, 0)`.
- Exhaustive length-`≤ 2` collision classification (`short_word_collision_iff`) and
  minimal-multiplier distinct initial/terminal letters (`minimal_collision_distinct_ends`).
- Exact `[0, 1]` partition endpoints for all six interval-tiling permutations
  (`six_stick_orders_tile_unit_interval`) and exact `(1, 1, 1)` overlap/gap endpoints
  (`stick_overlap_1_1_1`).
- Pure-kernel verification of all four remaining Table 2 certified collision witnesses
  up to `M = 725,594,112` (`1353/904`, `320/213`, `543/163`, `-201/161`).
- Headline paper-claim bundles (`thm_conjugacy_complete`, `thm_klarner_complete`,
  `thm_irrational_complete`, `prop_short_loci_complete`, `prop_int_cube_counts_complete`,
  `prop_witnesses_complete`).
-/

@[expose] public section

namespace Free236Machines

-- ============================================================================
-- 1. Degenerate conjugacy and positive-sign canonical normal forms
-- ============================================================================

/-- In the doubly degenerate case `2a = b` and `5a = c`, `(a, b, c)` is conjugate to
`(0, 0, 0)` with parameters `u = 1, μ = a` mapping the normal form `(0, 0, 0)` to
`(a, b, c)` via `(u * 0 + μ, u * 0 + 2 * μ, u * 0 + 5 * μ)`. -/
theorem degenerate_conj_zero {K : Type*} [CommRing K] (a b c : K)
    (hb : 2 * a = b) (hc : 5 * a = c) :
    a = 1 * 0 + a ∧ b = 1 * 0 + 2 * a ∧ c = 1 * 0 + 5 * a := by
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination -hb
  · linear_combination -hc

/-- Over a field every `r = ∞` triple (`2a = b`, `5a ≠ c`) is conjugate to `(0, 0, 1)`.
Over a general commutative ring the parameter formulas still hold with
`u = c - 5a ≠ 0`, `μ = a` mapping the normal form `(0, 0, 1)` to `(a, b, c)` via
`(u * 0 + μ, u * 0 + 2 * μ, u * 1 + 5 * μ)`. -/
theorem eq_conj_inf_canonical {K : Type*} [CommRing K] (a b c : K)
    (hb : 2 * a = b) (hc : 5 * a ≠ c) :
    c - 5 * a ≠ 0 ∧
    a = (c - 5 * a) * 0 + a ∧
    b = (c - 5 * a) * 0 + 2 * a ∧
    c = (c - 5 * a) * 1 + 5 * a := by
  refine ⟨sub_ne_zero.mpr (Ne.symm hc), by ring, ?_, by ring⟩
  linear_combination -hb

/-- Positive-sign canonical form `(0, q, p)` has ratio `p / q` whenever `q ≠ 0`. -/
theorem ratio_pos_normalForm {K : Type*} [Field K] (q p : K) (hq : q ≠ 0) :
    ratio (0 : K) q p = p / q := by
  unfold ratio
  have hneg : -q ≠ 0 := neg_ne_zero.mpr hq
  rw [div_eq_div_iff (by simpa using hneg) hq]
  ring

/-- Every non-degenerate triple `(a, b, c)` is conjugate to `(0, 1, ratio a b c)` with
parameters `u = b - 2a ≠ 0`, `μ = a` mapping the normal form `(0, 1, ratio a b c)` to
`(a, b, c)` via `(u * 0 + μ, u * 1 + 2 * μ, u * ratio a b c + 5 * μ)`. -/
theorem eq_conj_pos_canonical {K : Type*} [Field K] (a b c : K) (hnd : 2 * a ≠ b) :
    b - 2 * a ≠ 0 ∧
    a = (b - 2 * a) * 0 + a ∧
    b = (b - 2 * a) * 1 + 2 * a ∧
    c = (b - 2 * a) * ratio a b c + 5 * a := by
  have hd : 2 * a - b ≠ 0 := sub_ne_zero.mpr hnd
  have hsub : b - 2 * a ≠ 0 := sub_ne_zero.mpr (Ne.symm hnd)
  refine ⟨hsub, by ring, by ring, ?_⟩
  unfold ratio
  field_simp [hd]
  ring

/-- Any non-degenerate triple `(a, b, c)` over a characteristic-zero field `K` with
rational ratio `p / q` (`q ≠ 0`) is free iff the positive-sign integer normal form
`(0, q, p)` is free over `ℤ`. -/
theorem isFree_iff_pos_normalForm_int {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p : ℤ) (q : ℕ) (hq : q ≠ 0)
    (hnd : 2 * a ≠ b) (hr : ratio a b c = (p : K) / (q : K)) :
    IsFree a b c ↔ IsFree (0 : ℤ) (q : ℤ) p := by
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hnd' : 2 * (0 : K) ≠ (q : K) := by
    intro h
    exact hqK (by linear_combination -h)
  have hr' : ratio (0 : K) (q : K) (p : K) = (p : K) / (q : K) :=
    ratio_pos_normalForm (q : K) (p : K) hqK
  rw [isFree_iff_of_ratio_eq a b c 0 (q : K) (p : K) hnd hnd' (hr.trans hr'.symm)]
  have hcast :
      IsFree ((0 : ℤ) : K) ((q : ℤ) : K) (p : K) ↔ IsFree (0 : ℤ) (q : ℤ) p :=
    isFree_intCast_iff 0 (q : ℤ) p
  simpa using hcast

-- ============================================================================
-- 2. Exhaustive length-≤ 2 classification and minimal-multiplier distinct ends
-- ============================================================================

private theorem evalABAux_fst_mul :
    ∀ (w : List Btn) (k N A B A' B' : ℕ),
      (evalABAux (k * N, A, B) w).1 = k * (evalABAux (N, A', B') w).1
  | [], _, _, _, _, _, _ => rfl
  | btn :: bs, k, N, A, B, A', B' => by
    cases btn <;> simp only [evalABAux, stepAB]
    · have h1 : 2 * (k * N) = k * (2 * N) := by ring
      rw [h1]; exact evalABAux_fst_mul bs k (2 * N) _ _ _ _
    · have h1 : 3 * (k * N) = k * (3 * N) := by ring
      rw [h1]; exact evalABAux_fst_mul bs k (3 * N) _ _ _ _
    · have h1 : 6 * (k * N) = k * (6 * N) := by ring
      rw [h1]; exact evalABAux_fst_mul bs k (6 * N) _ _ _ _

/-- Prepending a button multiplies the natural-number slope `(evalAB w).1` by `btn.slopeNat`. -/
theorem evalAB_cons_fst (btn : Btn) (w : List Btn) :
    (evalAB (btn :: w)).1 = btn.slopeNat * (evalAB w).1 := by
  cases btn
  · change (evalABAux (2 * 1, 0, 0) w).1 = 2 * (evalABAux (1, 0, 0) w).1
    exact evalABAux_fst_mul w 2 1 0 0 0 0
  · change (evalABAux (3 * 1, 1, 0) w).1 = 3 * (evalABAux (1, 0, 0) w).1
    exact evalABAux_fst_mul w 3 1 1 0 0 0
  · change (evalABAux (6 * 1, 0, 1) w).1 = 6 * (evalABAux (1, 0, 0) w).1
    exact evalABAux_fst_mul w 6 1 0 1 0 0

/-- Appending a button multiplies the natural-number slope `(evalAB w).1` by `btn.slopeNat`. -/
theorem evalAB_concat_fst (w : List Btn) (btn : Btn) :
    (evalAB (w ++ [btn])).1 = btn.slopeNat * (evalAB w).1 := by
  have h := congrArg Prod.fst (evalWord_concat (0 : ℤ) 0 0 w btn)
  rw [evalWord_fst_eq_evalAB] at h
  unfold press at h
  rw [evalWord_fst_eq_evalAB] at h
  cases btn <;> simp only [Btn.slope, Btn.slopeNat] at h ⊢ <;> exact_mod_cast h

/-- Exhaustive enumeration of distinct equal-multiplier word pairs of length `≤ 2`. -/
private theorem eq_mult_pairs_le_2 (w1 w2 : List Btn)
    (hl1 : w1.length ≤ 2) (hl2 : w2.length ≤ 2)
    (hne : w1 ≠ w2) (hN : (evalAB w1).1 = (evalAB w2).1) :
    (w1 = [.b6] ∧ w2 = [.b2, .b3]) ∨ (w1 = [.b2, .b3] ∧ w2 = [.b6]) ∨
    (w1 = [.b6] ∧ w2 = [.b3, .b2]) ∨ (w1 = [.b3, .b2] ∧ w2 = [.b6]) ∨
    (w1 = [.b2, .b3] ∧ w2 = [.b3, .b2]) ∨ (w1 = [.b3, .b2] ∧ w2 = [.b2, .b3]) ∨
    (w1 = [.b2, .b6] ∧ w2 = [.b6, .b2]) ∨ (w1 = [.b6, .b2] ∧ w2 = [.b2, .b6]) ∨
    (w1 = [.b3, .b6] ∧ w2 = [.b6, .b3]) ∨ (w1 = [.b6, .b3] ∧ w2 = [.b3, .b6]) := by
  match w1 with
  | [] =>
    have h1 : (evalAB w2).1 = 1 := hN.symm
    exact absurd ((evalAB_fst_eq_one_iff w2).mp h1).symm hne
  | [x1] =>
    match w2 with
    | [] =>
      have h1 : (evalAB [x1]).1 = 1 := hN
      have := (evalAB_fst_eq_one_iff [x1]).mp h1
      cases this
    | [y1] =>
      cases x1 <;> cases y1 <;> simp_all [evalAB, evalABAux, stepAB]
    | [y1, y2] =>
      cases x1 <;> cases y1 <;> cases y2 <;> simp_all [evalAB, evalABAux, stepAB]
    | _ :: _ :: _ :: _ => simp at hl2
  | [x1, x2] =>
    match w2 with
    | [] =>
      have h1 : (evalAB [x1, x2]).1 = 1 := hN
      have := (evalAB_fst_eq_one_iff [x1, x2]).mp h1
      cases this
    | [y1] =>
      cases x1 <;> cases x2 <;> cases y1 <;> simp_all [evalAB, evalABAux, stepAB]
    | [y1, y2] =>
      cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp_all [evalAB, evalABAux, stepAB]
    | _ :: _ :: _ :: _ => simp at hl2
  | _ :: _ :: _ :: _ => simp at hl1

/-- **Complete length-`≤ 2` collision classification:** for non-degenerate `(a, b, c)` over
any characteristic-zero field `K` under the non-degeneracy guard `2a ≠ b`, two distinct words
of length at most `2` collide if and only if `ratio a b c ∈ {0, 1, 2, 5/2}`. (In the degenerate
case `2a = b`, `2.3 = 3.2` collides by `evalWord_b2_b3_eq_b3_b2_iff`, whereas at `(0, 0, 1)`
totalized `ratio` is `0` while `2.6 ≠ 6.2`.) -/
theorem short_word_collision_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) :
    (∃ w1 w2 : List Btn, w1.length ≤ 2 ∧ w2.length ≤ 2 ∧
      w1 ≠ w2 ∧ evalWord a b c w1 = evalWord a b c w2) ↔
    ratio a b c = 0 ∨ ratio a b c = 1 ∨ ratio a b c = 2 ∨ ratio a b c = 5 / 2 := by
  constructor
  · rintro ⟨w1, w2, hl1, hl2, hne, heq⟩
    have hN : (evalAB w1).1 = (evalAB w2).1 := by
      have hfst := congrArg Prod.fst heq
      rw [evalWord_fst_eq_evalAB, evalWord_fst_eq_evalAB] at hfst
      exact Nat.cast_injective hfst
    rcases eq_mult_pairs_le_2 w1 w2 hl1 hl2 hne hN with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ((collision_b6_b2_b3_iff a b c hnd).mp heq))
    · exact Or.inr (Or.inl ((collision_b6_b2_b3_iff a b c hnd).mp heq.symm))
    · exact Or.inr (Or.inr (Or.inl ((collision_b6_b3_b2_iff a b c hnd).mp heq)))
    · exact Or.inr (Or.inr (Or.inl ((collision_b6_b3_b2_iff a b c hnd).mp heq.symm)))
    · exact absurd ((evalWord_b2_b3_eq_b3_b2_iff a b c).mp heq) hnd
    · exact absurd ((evalWord_b2_b3_eq_b3_b2_iff a b c).mp heq.symm) hnd
    · exact Or.inl ((collision_b2_b6_b6_b2_iff a b c hnd).mp heq)
    · exact Or.inl ((collision_b2_b6_b6_b2_iff a b c hnd).mp heq.symm)
    · exact Or.inr (Or.inr (Or.inr ((collision_b3_b6_b6_b3_iff a b c hnd).mp heq)))
    · exact Or.inr (Or.inr (Or.inr ((collision_b3_b6_b6_b3_iff a b c hnd).mp heq.symm)))
  · rintro (hr | hr | hr | hr)
    · exact ⟨[.b2, .b6], [.b6, .b2], by decide, by decide, by decide,
        (collision_b2_b6_b6_b2_iff a b c hnd).mpr hr⟩
    · exact ⟨[.b6], [.b2, .b3], by decide, by decide, by decide,
        (collision_b6_b2_b3_iff a b c hnd).mpr hr⟩
    · exact ⟨[.b6], [.b3, .b2], by decide, by decide, by decide,
        (collision_b6_b3_b2_iff a b c hnd).mpr hr⟩
    · exact ⟨[.b3, .b6], [.b6, .b3], by decide, by decide, by decide,
        (collision_b3_b6_b6_b3_iff a b c hnd).mpr hr⟩

private theorem getLast?_append_singleton {α : Type*} :
    ∀ (u : List α) (x : α), (u ++ [x]).getLast? = some x
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: rest, x => getLast?_append_singleton (b :: rest) x

private theorem eq_nil_or_append_singleton {α : Type*} :
    ∀ (w : List α), w = [] ∨ ∃ u x, w = u ++ [x]
  | [] => Or.inl rfl
  | [x] => Or.inr ⟨[], x, rfl⟩
  | a :: b :: rest => by
    rcases eq_nil_or_append_singleton (b :: rest) with h | ⟨u, x, h⟩
    · cases h
    · exact Or.inr ⟨a :: u, x, by rw [h]; rfl⟩

/-- **Minimal-multiplier collisions have distinct initial and terminal letters:**
over any characteristic-zero integral domain `K`, any collision `(w1, w2)` minimizing
the multiplier `(evalAB w1).1` consists of nonempty words with distinct first letters
and distinct last letters. -/
theorem minimal_collision_distinct_ends {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (a b c : K) (w1 w2 : List Btn)
    (hne : w1 ≠ w2) (heq : evalWord a b c w1 = evalWord a b c w2)
    (hmin : ∀ u1 u2 : List Btn, u1 ≠ u2 → evalWord a b c u1 = evalWord a b c u2 →
      (evalAB w1).1 ≤ (evalAB u1).1) :
    w1 ≠ [] ∧ w2 ≠ [] ∧ w1.head? ≠ w2.head? ∧ w1.getLast? ≠ w2.getLast? := by
  have hN : (evalAB w1).1 = (evalAB w2).1 := by
    have hfst := congrArg Prod.fst heq
    rw [evalWord_fst_eq_evalAB, evalWord_fst_eq_evalAB] at hfst
    exact Nat.cast_injective hfst
  have hw1 : w1 ≠ [] := by
    rintro rfl
    have h1 : (evalAB w2).1 = 1 := hN.symm
    exact hne ((evalAB_fst_eq_one_iff w2).mp h1).symm
  have hw2 : w2 ≠ [] := by
    rintro rfl
    have h1 : (evalAB w1).1 = 1 := hN
    exact hne ((evalAB_fst_eq_one_iff w1).mp h1)
  have hhead : w1.head? ≠ w2.head? := by
    cases w1 with
    | nil => exact absurd rfl hw1
    | cons c1 u1 =>
      cases w2 with
      | nil => exact absurd rfl hw2
      | cons c2 u2 =>
        intro hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        have hune : u1 ≠ u2 := fun h => hne (congrArg (c1 :: ·) h)
        have hueq : evalWord a b c u1 = evalWord a b c u2 :=
          (evalWord_left_cancel a b c c1 u1 u2).mp heq
        have hle := hmin u1 u2 hune hueq
        rw [evalAB_cons_fst] at hle
        have hpos : 0 < (evalAB u1).1 := evalAB_fst_pos u1
        have hs : 2 ≤ c1.slopeNat := by cases c1 <;> decide
        have hlt : (evalAB u1).1 < c1.slopeNat * (evalAB u1).1 := by nlinarith
        omega
  have hlast : w1.getLast? ≠ w2.getLast? := by
    rcases eq_nil_or_append_singleton w1 with rfl | ⟨u1, c1, rfl⟩
    · exact absurd rfl hw1
    rcases eq_nil_or_append_singleton w2 with rfl | ⟨u2, c2, rfl⟩
    · exact absurd rfl hw2
    intro hl
    rw [getLast?_append_singleton, getLast?_append_singleton, Option.some.injEq] at hl
    subst hl
    have hune : u1 ≠ u2 := fun h => hne (congrArg (· ++ [c1]) h)
    have hueq : evalWord a b c u1 = evalWord a b c u2 :=
      (evalWord_right_cancel a b c c1 u1 u2).mp heq
    have hle := hmin u1 u2 hune hueq
    rw [evalAB_concat_fst] at hle
    have hpos : 0 < (evalAB u1).1 := evalAB_fst_pos u1
    have hs : 2 ≤ c1.slopeNat := by cases c1 <;> decide
    have hlt : (evalAB u1).1 < c1.slopeNat * (evalAB u1).1 := by nlinarith
    omega
  exact ⟨hw1, hw2, hhead, hlast⟩

-- ============================================================================
-- 3. Six [0, 1] interval-tiling endpoints and (1, 1, 1) overlap geometry
-- ============================================================================

/-- Exact `[0, 1]` tiling endpoints for all six interval orders of `(1/2, 1/3, 1/6)`
(Table 1 of the manuscript): each triple maps `[0, 1]` end-to-end into three
adjacent subintervals of lengths `1/2`, `1/3`, `1/6` covering `[0, 1]`. -/
theorem six_stick_orders_tile_unit_interval :
    -- 2 | 6 | 3 : (0, -2, -3), r = 3/2
    (invBtn 0 (-2) (-3) .b2 0 = 0 ∧ invBtn 0 (-2) (-3) .b2 1 = 1 / 2 ∧
     invBtn 0 (-2) (-3) .b6 0 = 1 / 2 ∧ invBtn 0 (-2) (-3) .b6 1 = 2 / 3 ∧
     invBtn 0 (-2) (-3) .b3 0 = 2 / 3 ∧ invBtn 0 (-2) (-3) .b3 1 = 1) ∧
    -- 3 | 6 | 2 : (-1, 0, -2), r = 3/2
    (invBtn (-1) 0 (-2) .b3 0 = 0 ∧ invBtn (-1) 0 (-2) .b3 1 = 1 / 3 ∧
     invBtn (-1) 0 (-2) .b6 0 = 1 / 3 ∧ invBtn (-1) 0 (-2) .b6 1 = 1 / 2 ∧
     invBtn (-1) 0 (-2) .b2 0 = 1 / 2 ∧ invBtn (-1) 0 (-2) .b2 1 = 1) ∧
    -- 2 | 3 | 6 : (0, -3/2, -5), r = 10/3
    (invBtn 0 (-3 / 2) (-5) .b2 0 = 0 ∧ invBtn 0 (-3 / 2) (-5) .b2 1 = 1 / 2 ∧
     invBtn 0 (-3 / 2) (-5) .b3 0 = 1 / 2 ∧ invBtn 0 (-3 / 2) (-5) .b3 1 = 5 / 6 ∧
     invBtn 0 (-3 / 2) (-5) .b6 0 = 5 / 6 ∧ invBtn 0 (-3 / 2) (-5) .b6 1 = 1) ∧
    -- 6 | 3 | 2 : (-1, -1/2, 0), r = 10/3
    (invBtn (-1) (-1 / 2) 0 .b6 0 = 0 ∧ invBtn (-1) (-1 / 2) 0 .b6 1 = 1 / 6 ∧
     invBtn (-1) (-1 / 2) 0 .b3 0 = 1 / 6 ∧ invBtn (-1) (-1 / 2) 0 .b3 1 = 1 / 2 ∧
     invBtn (-1) (-1 / 2) 0 .b2 0 = 1 / 2 ∧ invBtn (-1) (-1 / 2) 0 .b2 1 = 1) ∧
    -- 3 | 2 | 6 : (-2/3, 0, -5), r = -5/4
    (invBtn (-2 / 3) 0 (-5) .b3 0 = 0 ∧ invBtn (-2 / 3) 0 (-5) .b3 1 = 1 / 3 ∧
     invBtn (-2 / 3) 0 (-5) .b2 0 = 1 / 3 ∧ invBtn (-2 / 3) 0 (-5) .b2 1 = 5 / 6 ∧
     invBtn (-2 / 3) 0 (-5) .b6 0 = 5 / 6 ∧ invBtn (-2 / 3) 0 (-5) .b6 1 = 1) ∧
    -- 6 | 2 | 3 : (-1/3, -2, 0), r = -5/4
    (invBtn (-1 / 3) (-2) 0 .b6 0 = 0 ∧ invBtn (-1 / 3) (-2) 0 .b6 1 = 1 / 6 ∧
     invBtn (-1 / 3) (-2) 0 .b2 0 = 1 / 6 ∧ invBtn (-1 / 3) (-2) 0 .b2 1 = 2 / 3 ∧
     invBtn (-1 / 3) (-2) 0 .b3 0 = 2 / 3 ∧ invBtn (-1 / 3) (-2) 0 .b3 1 = 1) := by
  unfold invBtn Btn.add Btn.slope
  norm_num

/-- Exact depth-1 stick endpoints for `(1, 1, 1)` (`r = 4`) on `[-1, -1/5]`:
piece `2` is `[-1, -3/5]`, piece `3` is `[-2/3, -2/5]`, piece `6` is `[-1/3, -1/5]`,
producing overlap `[-2/3, -3/5]` (length `1/15`) and gap `(-2/5, -1/3)` (length `1/15`). -/
theorem stick_overlap_1_1_1 :
    (invBtn 1 1 1 .b2 (-1) = -1 ∧ invBtn 1 1 1 .b2 (-1 / 5) = -3 / 5) ∧
    (invBtn 1 1 1 .b3 (-1) = -2 / 3 ∧ invBtn 1 1 1 .b3 (-1 / 5) = -2 / 5) ∧
    (invBtn 1 1 1 .b6 (-1) = -1 / 3 ∧ invBtn 1 1 1 .b6 (-1 / 5) = -1 / 5) := by
  unfold invBtn Btn.add Btn.slope
  norm_num

-- ============================================================================
-- 4. Four additional Table 2 certified witnesses (all 9 collisions verified in pure-kernel Lean 4)
-- ============================================================================

/-- Word lengths `(14, 15)` for the certified collision witness at `r = -86/69` (upper bound `M = 30,233,088`). -/
theorem extremal_height100_max_mult_lengths :
    wordM86_69A.length = 14 ∧ wordM86_69B.length = 15 :=
  ⟨rfl, rfl⟩

/-- Certified collision witness at `r = 1353/904` (word lengths `23, 20`, common multiplier
`M = 214,990,848`; sample ranking among 400 random ratios is external). -/
def word1353_904A : List Btn :=
  [.b2, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b2, .b2, .b2, .b2,
   .b3, .b2, .b3, .b2, .b2, .b2, .b2, .b2, .b2]

def word1353_904B : List Btn :=
  [.b6, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b6, .b3, .b3, .b2, .b6,
   .b2, .b2, .b3, .b3, .b2, .b3]

theorem extremal_random400_collision :
    word1353_904A.length = 23 ∧
    word1353_904B.length = 20 ∧
    word1353_904A ≠ word1353_904B ∧
    (evalWord (0 : ℤ) (-904) (-1353) word1353_904A).1 = 214990848 ∧
    evalWord (0 : ℤ) (-904) (-1353) word1353_904A =
      evalWord (0 : ℤ) (-904) (-1353) word1353_904B := by
  have hA : evalAB word1353_904A = (214990848, 53674432, 0) := rfl
  have hB : evalAB word1353_904B = (214990848, 10393, 35855352) := rfl
  refine ⟨rfl, rfl, by decide, ?_, ?_⟩
  · rw [evalWord_fst_eq_evalAB, hA]; rfl
  · have h1 := evalWord_normalForm_eq_evalAB (K := ℤ) 904 1353 word1353_904A
    have h2 := evalWord_normalForm_eq_evalAB (K := ℤ) 904 1353 word1353_904B
    rw [h1, h2, hA, hB]
    norm_num

/-- Certified collision witness at `r = 320/213` (near free pole `3/2`; lengths `21, 21`,
`M = 429,981,696`). -/
def word320_213A : List Btn :=
  [.b3, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b3, .b6,
   .b2, .b3, .b6, .b2, .b3, .b3, .b6]

def word320_213B : List Btn :=
  [.b6, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b6, .b2, .b2, .b2, .b2,
   .b2, .b2, .b2, .b2, .b6, .b2, .b2]

theorem extremal_near_3_2_collision :
    word320_213A.length = 21 ∧
    word320_213B.length = 21 ∧
    word320_213A ≠ word320_213B ∧
    (evalWord (0 : ℤ) (-213) (-320) word320_213A).1 = 429981696 ∧
    evalWord (0 : ℤ) (-213) (-320) word320_213A =
      evalWord (0 : ℤ) (-213) (-320) word320_213B := by
  have hA : evalAB word320_213A = (429981696, 143351232, 3997) := rfl
  have hB : evalAB word320_213B = (429981696, 35684352, 71669764) := rfl
  refine ⟨rfl, rfl, by decide, ?_, ?_⟩
  · rw [evalWord_fst_eq_evalAB, hA]; rfl
  · have h1 := evalWord_normalForm_eq_evalAB (K := ℤ) 213 320 word320_213A
    have h2 := evalWord_normalForm_eq_evalAB (K := ℤ) 213 320 word320_213B
    rw [h1, h2, hA, hB]
    norm_num

/-- Certified collision witness at `r = 543/163` (near free pole `10/3`; word lengths `18, 19`,
common multiplier `M = 483,729,408`). -/
def word543_163A : List Btn :=
  [.b3, .b6, .b6, .b6, .b6, .b3, .b6, .b2, .b2, .b3, .b2, .b3, .b2, .b2,
   .b2, .b3, .b2, .b2]

def word543_163B : List Btn :=
  [.b6, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b3, .b3, .b6, .b3,
   .b3, .b6, .b3, .b6, .b3]

theorem extremal_near_10_3_collision :
    word543_163A.length = 18 ∧
    word543_163B.length = 19 ∧
    word543_163A ≠ word543_163B ∧
    (evalWord (0 : ℤ) (-163) (-543) word543_163A).1 = 483729408 ∧
    evalWord (0 : ℤ) (-163) (-543) word543_163A =
      evalWord (0 : ℤ) (-163) (-543) word543_163B := by
  have hA : evalAB word543_163A = (483729408, 161285284, 32230656) := rfl
  have hB : evalAB word543_163B = (483729408, 71299, 80624541) := rfl
  refine ⟨rfl, rfl, by decide, ?_, ?_⟩
  · rw [evalWord_fst_eq_evalAB, hA]; rfl
  · have h1 := evalWord_normalForm_eq_evalAB (K := ℤ) 163 543 word543_163A
    have h2 := evalWord_normalForm_eq_evalAB (K := ℤ) 163 543 word543_163B
    rw [h1, h2, hA, hB]
    norm_num

/-- Certified collision witness at `r = -201/161` (near free pole `-5/4`; lengths `16, 21`,
`M = 725,594,112`). -/
def wordM201_161A : List Btn :=
  [.b2, .b6, .b6, .b6, .b6, .b2, .b6, .b3, .b6, .b3, .b2, .b3, .b6, .b3, .b2, .b2]

def wordM201_161B : List Btn :=
  [.b6, .b3, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b2, .b2, .b2,
   .b2, .b2, .b6, .b2, .b2, .b3, .b3]

theorem extremal_near_m5_4_collision :
    wordM201_161A.length = 16 ∧
    wordM201_161B.length = 21 ∧
    wordM201_161A ≠ wordM201_161B ∧
    (evalWord (0 : ℤ) (-161) 201 wordM201_161A).1 = 725594112 ∧
    evalWord (0 : ℤ) (-161) 201 wordM201_161A =
      evalWord (0 : ℤ) (-161) 201 wordM201_161B := by
  have hA : evalAB wordM201_161A = (725594112, 8284, 72528060) := rfl
  have hB : evalAB wordM201_161B = (725594112, 60438532, 120932388) := rfl
  refine ⟨rfl, rfl, by decide, ?_, ?_⟩
  · rw [evalWord_fst_eq_evalAB, hA]; rfl
  · have h1 := evalWord_normalForm_eq_evalAB (K := ℤ) 161 (-201) wordM201_161A
    have h2 := evalWord_normalForm_eq_evalAB (K := ℤ) 161 (-201) wordM201_161B
    simp only [neg_neg] at h1 h2
    rw [h1, h2, hA, hB]
    norm_num

-- ============================================================================
-- 5. Headline paper-claim bundles (1-to-1 with Draft 2 Theorems & Propositions)
-- ============================================================================

/-- **Theorem 1 bundle (Degenerate Locus and Complete Affine-Conjugacy Invariant):**
over any characteristic-zero field `K`:
1. `2a = b` forces collision `2.3 = 3.2` and non-freeness; if also `5a = c`, all
   generators commute pairwise and `(a, b, c)` is conjugate to `(0, 0, 0)`; if `5a ≠ c`,
   `(a, b, c)` is conjugate to `(0, 0, 1)`.
2. Affine conjugation `(u*a + μ, u*b + 2*μ, u*c + 5*μ)` (`u ≠ 0`) preserves `ratio` and
   `IsFree`; two non-degenerate triples (`2a ≠ b`, `2a' ≠ b'`) have equal `ratio` iff they
   are affine-conjugate, hence share identical freeness; every non-degenerate triple is
   conjugate to `(0, -1, -r)` and `(0, 1, r)`, and every rational ratio `p/q` (`q ≠ 0`)
   reduces to the integer normal form `(0, -q, -p)` (and `(0, q, p)`). -/
theorem thm_conjugacy_complete {K : Type*} [Field K] [CharZero K] :
    (∀ a b c : K, 2 * a = b →
      evalWord a b c [.b2, .b3] = evalWord a b c [.b3, .b2] ∧ ¬ IsFree a b c) ∧
    (∀ a b c : K, 2 * a = b → 5 * a = c →
      (a = 1 * 0 + a ∧ b = 1 * 0 + 2 * a ∧ c = 1 * 0 + 5 * a) ∧
      (∀ btn1 btn2 : Btn, evalWord a b c [btn1, btn2] = evalWord a b c [btn2, btn1])) ∧
    (∀ a b c : K, 2 * a = b → 5 * a ≠ c →
      c - 5 * a ≠ 0 ∧ a = (c - 5 * a) * 0 + a ∧
        b = (c - 5 * a) * 0 + 2 * a ∧ c = (c - 5 * a) * 1 + 5 * a) ∧
    (∀ u μ a b c : K, u ≠ 0 →
      ratio (u * a + μ) (u * b + 2 * μ) (u * c + 5 * μ) = ratio a b c ∧
      (IsFree (u * a + μ) (u * b + 2 * μ) (u * c + 5 * μ) ↔ IsFree a b c)) ∧
    (∀ a b c a' b' c' : K, 2 * a ≠ b → 2 * a' ≠ b' →
      (ratio a b c = ratio a' b' c' ↔
        ∃ u μ : K, u ≠ 0 ∧ a' = u * a + μ ∧ b' = u * b + 2 * μ ∧ c' = u * c + 5 * μ) ∧
      (ratio a b c = ratio a' b' c' → (IsFree a b c ↔ IsFree a' b' c'))) ∧
    (∀ a b c : K, 2 * a ≠ b →
      (a = (2 * a - b) * 0 + a ∧ b = (2 * a - b) * (-1) + 2 * a ∧
        c = (2 * a - b) * (-(ratio a b c)) + 5 * a) ∧
      (b - 2 * a ≠ 0 ∧ a = (b - 2 * a) * 0 + a ∧ b = (b - 2 * a) * 1 + 2 * a ∧
        c = (b - 2 * a) * ratio a b c + 5 * a)) ∧
    (∀ (a b c : K) (p : ℤ) (q : ℕ), q ≠ 0 → 2 * a ≠ b → ratio a b c = (p : K) / (q : K) →
      (IsFree a b c ↔ IsFree (0 : ℤ) (-(q : ℤ)) (-p)) ∧
      (IsFree a b c ↔ IsFree (0 : ℤ) (q : ℤ) p)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c h
    exact ⟨(evalWord_b2_b3_eq_b3_b2_iff a b c).mpr h, not_isFree_of_two_mul_eq a b c h⟩
  · intro a b c hb hc
    exact ⟨degenerate_conj_zero a b c hb hc, commute_all_of_degenerate_zero a b c hb hc⟩
  · intro a b c hb hc
    exact eq_conj_inf_canonical a b c hb hc
  · intro u μ a b c hu
    exact ⟨ratio_conj u μ a b c hu, isFree_conj_iff u μ a b c hu⟩
  · intro a b c a' b' c' hnd hnd'
    refine ⟨⟨exists_conj_of_ratio_eq a b c a' b' c' hnd hnd', ?_⟩,
      isFree_iff_of_ratio_eq a b c a' b' c' hnd hnd'⟩
    rintro ⟨u, μ, hu, rfl, rfl, rfl⟩
    exact (ratio_conj u μ a b c hu).symm
  · intro a b c hnd
    exact ⟨eq_conj_canonical a b c hnd, eq_conj_pos_canonical a b c hnd⟩
  · intro a b c p q hq hnd hr
    exact ⟨isFree_iff_normalForm_int a b c p q hq hnd hr,
      isFree_iff_pos_normalForm_int a b c p q hq hnd hr⟩

/-- **Theorem 2 bundle (Klarner's 1982 Sufficiency, Six Triples, and Interval Tilings):**
over any characteristic-zero field `K`:
1. Every non-degenerate triple with `ratio a b c ∈ {3/2, 10/3, -5/4}` is free.
2. All six Klarner integer triples have those exact ratios and are free.
3. All six interval orders of `(1/2, 1/3, 1/6)` along `[0, 1]` tile `[0, 1]` end-to-end
   and pair into `{3/2, 10/3, -5/4}`, and `(0, 2, 3)` cuts `[-1, 0]` into
   `[-1, -2/3]`, `[-2/3, -1/2]`, `[-1/2, 0]`. -/
theorem thm_klarner_complete {K : Type*} [Field K] [CharZero K] :
    (∀ a b c : K, 2 * a ≠ b → IsKlarnerRatio (ratio a b c) → IsFree a b c) ∧
    (ratio (0 : K) 2 3 = 3 / 2 ∧ ratio (1 : K) 0 2 = 3 / 2 ∧
     ratio (0 : K) 3 10 = 10 / 3 ∧ ratio (2 : K) 1 0 = 10 / 3 ∧
     ratio (2 : K) 0 15 = -5 / 4 ∧ ratio (1 : K) 6 0 = -5 / 4) ∧
    (IsFree (0 : K) 2 3 ∧ IsFree (1 : K) 0 2 ∧
     IsFree (0 : K) 3 10 ∧ IsFree (2 : K) 1 0 ∧
     IsFree (2 : K) 0 15 ∧ IsFree (1 : K) 6 0) ∧
    (ratio (0 : ℚ) (-3 / 2) (-5) = 10 / 3 ∧ ratio (0 : ℚ) (-2) (-3) = 3 / 2 ∧
     ratio (-2 / 3 : ℚ) 0 (-5) = -5 / 4 ∧ ratio (-1 : ℚ) 0 (-2) = 3 / 2 ∧
     ratio (-1 / 3 : ℚ) (-2) 0 = -5 / 4 ∧ ratio (-1 : ℚ) (-1 / 2) 0 = 10 / 3) ∧
    ((invBtn 0 (-2) (-3) .b2 0 = 0 ∧ invBtn 0 (-2) (-3) .b2 1 = 1 / 2 ∧
      invBtn 0 (-2) (-3) .b6 0 = 1 / 2 ∧ invBtn 0 (-2) (-3) .b6 1 = 2 / 3 ∧
      invBtn 0 (-2) (-3) .b3 0 = 2 / 3 ∧ invBtn 0 (-2) (-3) .b3 1 = 1) ∧
     (invBtn (-1) 0 (-2) .b3 0 = 0 ∧ invBtn (-1) 0 (-2) .b3 1 = 1 / 3 ∧
      invBtn (-1) 0 (-2) .b6 0 = 1 / 3 ∧ invBtn (-1) 0 (-2) .b6 1 = 1 / 2 ∧
      invBtn (-1) 0 (-2) .b2 0 = 1 / 2 ∧ invBtn (-1) 0 (-2) .b2 1 = 1) ∧
     (invBtn 0 (-3 / 2) (-5) .b2 0 = 0 ∧ invBtn 0 (-3 / 2) (-5) .b2 1 = 1 / 2 ∧
      invBtn 0 (-3 / 2) (-5) .b3 0 = 1 / 2 ∧ invBtn 0 (-3 / 2) (-5) .b3 1 = 5 / 6 ∧
      invBtn 0 (-3 / 2) (-5) .b6 0 = 5 / 6 ∧ invBtn 0 (-3 / 2) (-5) .b6 1 = 1) ∧
     (invBtn (-1) (-1 / 2) 0 .b6 0 = 0 ∧ invBtn (-1) (-1 / 2) 0 .b6 1 = 1 / 6 ∧
      invBtn (-1) (-1 / 2) 0 .b3 0 = 1 / 6 ∧ invBtn (-1) (-1 / 2) 0 .b3 1 = 1 / 2 ∧
      invBtn (-1) (-1 / 2) 0 .b2 0 = 1 / 2 ∧ invBtn (-1) (-1 / 2) 0 .b2 1 = 1) ∧
     (invBtn (-2 / 3) 0 (-5) .b3 0 = 0 ∧ invBtn (-2 / 3) 0 (-5) .b3 1 = 1 / 3 ∧
      invBtn (-2 / 3) 0 (-5) .b2 0 = 1 / 3 ∧ invBtn (-2 / 3) 0 (-5) .b2 1 = 5 / 6 ∧
      invBtn (-2 / 3) 0 (-5) .b6 0 = 5 / 6 ∧ invBtn (-2 / 3) 0 (-5) .b6 1 = 1) ∧
     (invBtn (-1 / 3) (-2) 0 .b6 0 = 0 ∧ invBtn (-1 / 3) (-2) 0 .b6 1 = 1 / 6 ∧
      invBtn (-1 / 3) (-2) 0 .b2 0 = 1 / 6 ∧ invBtn (-1 / 3) (-2) 0 .b2 1 = 2 / 3 ∧
      invBtn (-1 / 3) (-2) 0 .b3 0 = 2 / 3 ∧ invBtn (-1 / 3) (-2) 0 .b3 1 = 1)) ∧
    ((invBtn 0 2 3 .b3 (-1) = -1 ∧ invBtn 0 2 3 .b3 0 = -2 / 3) ∧
     (invBtn 0 2 3 .b6 (-1) = -2 / 3 ∧ invBtn 0 2 3 .b6 0 = -1 / 2) ∧
     (invBtn 0 2 3 .b2 (-1) = -1 / 2 ∧ invBtn 0 2 3 .b2 0 = 0)) :=
  ⟨klarner_isFree, klarner_six_ratios, klarner_six_all_free,
   six_stick_orders_ratios, six_stick_orders_tile_unit_interval, stick_cut_0_2_3⟩

/-- **Theorem 3 bundle (Universal Linear Invariant, Unique Ratio, and Irrational Freeness):**
1. `evalAB : List Btn → ℕ × ℕ × ℕ` is injective.
2. Over any characteristic-zero field `K`, any collision between distinct words `w1 ≠ w2`
   at a non-degenerate triple uniquely determines `ratio a b c` as an explicit rational number.
3. Over `ℝ`, every non-degenerate triple with irrational `ratio a b c` is free. -/
theorem thm_irrational_complete {K : Type*} [Field K] [CharZero K] :
    Function.Injective evalAB ∧
    (∀ (a b c : K), 2 * a ≠ b → ∀ w1 w2 : List Btn, w1 ≠ w2 →
      evalWord a b c w1 = evalWord a b c w2 →
      ((evalAB w1).2.2 : ℤ) ≠ ((evalAB w2).2.2 : ℤ) ∧
      ratio a b c =
        (((evalAB w2).2.1 : ℤ) - ((evalAB w1).2.1 : ℤ) : K) /
          (((evalAB w1).2.2 : ℤ) - ((evalAB w2).2.2 : ℤ) : K)) ∧
    (∀ (a b c : ℝ), 2 * a ≠ b → Irrational (ratio a b c) → IsFree a b c) :=
  ⟨evalAB_injective, collision_fixes_unique_ratio, irrational_ratio_isFree⟩

/-- **Proposition 4 bundle (Short-Word Loci and Minimal-Multiplier Distinct Ends):**
over any characteristic-zero field `K`:
1. Exact iff characterizations for all five length-`≤ 2` collision pairs (`2.3 = 3.2`,
   `6 = 2.3`, `6 = 3.2`, `2.6 = 6.2`, `3.6 = 6.3`, with the non-degeneracy guard `2a ≠ b`
   on the four ratio characterizations `r ∈ {0, 1, 2, 5/2}`) and exhaustive classification
   showing no other length-`≤ 2` pair collides.
2. Every minimal-multiplier collision consists of two nonempty words with distinct first
   letters and distinct last letters. -/
theorem prop_short_loci_complete {K : Type*} [Field K] [CharZero K] :
    (∀ a b c : K, evalWord a b c [.b2, .b3] = evalWord a b c [.b3, .b2] ↔ 2 * a = b) ∧
    (∀ a b c : K, 2 * a ≠ b →
      (evalWord a b c [.b6] = evalWord a b c [.b2, .b3] ↔ ratio a b c = 1) ∧
      (evalWord a b c [.b6] = evalWord a b c [.b3, .b2] ↔ ratio a b c = 2) ∧
      (evalWord a b c [.b2, .b6] = evalWord a b c [.b6, .b2] ↔ ratio a b c = 0) ∧
      (evalWord a b c [.b3, .b6] = evalWord a b c [.b6, .b3] ↔ ratio a b c = 5 / 2) ∧
      ((∃ w1 w2 : List Btn, w1.length ≤ 2 ∧ w2.length ≤ 2 ∧
          w1 ≠ w2 ∧ evalWord a b c w1 = evalWord a b c w2) ↔
        ratio a b c = 0 ∨ ratio a b c = 1 ∨ ratio a b c = 2 ∨ ratio a b c = 5 / 2)) ∧
    (∀ (a b c : K) (w1 w2 : List Btn),
      w1 ≠ w2 → evalWord a b c w1 = evalWord a b c w2 →
      (∀ u1 u2 : List Btn, u1 ≠ u2 → evalWord a b c u1 = evalWord a b c u2 →
        (evalAB w1).1 ≤ (evalAB u1).1) →
      w1 ≠ [] ∧ w2 ≠ [] ∧ w1.head? ≠ w2.head? ∧ w1.getLast? ≠ w2.getLast?) := by
  refine ⟨evalWord_b2_b3_eq_b3_b2_iff, ?_, minimal_collision_distinct_ends⟩
  intro a b c hnd
  exact ⟨collision_b6_b2_b3_iff a b c hnd,
    collision_b6_b3_b2_iff a b c hnd,
    collision_b2_b6_b6_b2_iff a b c hnd,
    collision_b3_b6_b6_b3_iff a b c hnd,
    short_word_collision_iff a b c hnd⟩

/-- **Proposition 6 bundle (Bounded Integer Triples, `[0, 12]^3` Cube, and Verified Counts):**
over any characteristic-zero field `K`:
1. Complete `iff` classification for every `(a, b, c : ℤ)` with `|5a - c| ≤ 100`, `|2a - b| ≤ 100`.
2. Complete `iff` classification for all `2,197` triples `0 ≤ a, b, c ≤ 12`.
3. Exact finite reduced-ratio counts `1,111` (`H ≤ 30`), `4,407` (`H ≤ 60`), `12,175` (`H ≤ 100`).
4. Exact `[0, 12]^3` partition `(3, 88, 37, 2069)`. -/
theorem prop_int_cube_counts_complete {K : Type*} [Field K] [CharZero K] :
    (∀ a b c : ℤ, |5 * a - c| ≤ 100 → |2 * a - b| ≤ 100 →
      (IsFree (a : K) (b : K) (c : K) ↔
        (2 * a ≠ b) ∧
          (2 * (5 * a - c) = 3 * (2 * a - b) ∨
           3 * (5 * a - c) = 10 * (2 * a - b) ∨
           4 * (5 * a - c) = -5 * (2 * a - b)))) ∧
    (∀ a b c : ℕ, a ≤ 12 → b ≤ 12 → c ≤ 12 →
      (IsFree (a : K) (b : K) (c : K) ↔
        (2 * (a : ℤ) ≠ b) ∧
          (2 * (5 * (a : ℤ) - c) = 3 * (2 * (a : ℤ) - b) ∨
           3 * (5 * (a : ℤ) - c) = 10 * (2 * (a : ℤ) - b) ∨
           4 * (5 * (a : ℤ) - c) = -5 * (2 * (a : ℤ) - b)))) ∧
    (countReducedFinite 30 = 1111 ∧
     countReducedFinite 60 = 4407 ∧
     countReducedFinite 100 = 12175) ∧
    (countTriplesLe12 = (3, 88, 37, 2069)) :=
  ⟨isFree_int_iff_of_bounds, int_triples_le_12_iff,
   exact_reduced_ratio_counts, exact_triples_le_12_counts⟩

/-- **Proposition 7 bundle (Worked Examples and Seven Certified Collision Witnesses):**
1. `(1, 1, 1)` (`r = 4`): `2.6 = 3.2.2 = 12x + 7` (`1 → 19`), complete 5-word multiplier-12
   table, exact stick overlap `[-2/3, -3/5]` and gap `(-2/5, -1/3)`, proved minimality
   `M*(4) = 12`.
2. `(1, 0, 8)` (`r = -3/2`): `3.6.2.6.2.3 = 2.3.3.3.2.3.2.2 = 1296x + 663` (`1 → 1959`).
3. Seven certified collision witnesses up to common multiplier `M = 725,594,112` (`-29/23`,
   `-99/79`, `-86/69`, `1353/904`, `320/213`, `543/163`, `-201/161`; Lean certifies collision
   equality, word lengths, and multipliers, whereas minimality is proved only for `r = 4`
   and census/sample rankings are external). -/
theorem prop_witnesses_complete :
    (ratio (1 : ℚ) 1 1 = 4 ∧
     evalWord (1 : ℤ) 1 1 [.b2, .b6] = (12, 7) ∧
     evalWord (1 : ℤ) 1 1 [.b6, .b2] = (12, 3) ∧
     evalWord (1 : ℤ) 1 1 [.b2, .b2, .b3] = (12, 10) ∧
     evalWord (1 : ℤ) 1 1 [.b2, .b3, .b2] = (12, 9) ∧
     evalWord (1 : ℤ) 1 1 [.b3, .b2, .b2] = (12, 7) ∧
     applyWord (1 : ℤ) 1 1 [.b2, .b6] 1 = 19 ∧
     applyWord (1 : ℤ) 1 1 [.b3, .b2, .b2] 1 = 19 ∧
     (∀ w1 w2 : List Btn, (evalAB w1).1 < 12 →
       evalWord (1 : ℤ) 1 1 w1 = evalWord (1 : ℤ) 1 1 w2 → w1 = w2)) ∧
    ((invBtn 1 1 1 .b2 (-1) = -1 ∧ invBtn 1 1 1 .b2 (-1 / 5) = -3 / 5) ∧
     (invBtn 1 1 1 .b3 (-1) = -2 / 3 ∧ invBtn 1 1 1 .b3 (-1 / 5) = -2 / 5) ∧
     (invBtn 1 1 1 .b6 (-1) = -1 / 3 ∧ invBtn 1 1 1 .b6 (-1 / 5) = -1 / 5) ∧
     (invWord 1 1 1 [.b2, .b6] (-1) = -2 / 3 ∧ invWord 1 1 1 [.b2, .b6] (-1 / 5) = -3 / 5) ∧
     (invWord 1 1 1 [.b3, .b2, .b2] (-1) = -2 / 3 ∧ invWord 1 1 1 [.b3, .b2, .b2] (-1 / 5) = -3 / 5)) ∧
    (ratio (1 : ℚ) 0 8 = -3 / 2 ∧
     evalWord (1 : ℤ) 0 8 word108A = (1296, 663) ∧
     evalWord (1 : ℤ) 0 8 word108B = (1296, 663) ∧
     applyWord (1 : ℤ) 0 8 word108A 1 = 1959 ∧
     applyWord (1 : ℤ) 0 8 word108B 1 = 1959) ∧
    (wordM29_23A.length = 15 ∧ wordM29_23B.length = 11 ∧ wordM29_23A ≠ wordM29_23B ∧
     (evalWord (0 : ℤ) (-23) 29 wordM29_23A).1 = 373248 ∧
     evalWord (0 : ℤ) (-23) 29 wordM29_23A = evalWord (0 : ℤ) (-23) 29 wordM29_23B) ∧
    (wordM99_79A.length = 18 ∧ wordM99_79B.length = 12 ∧ wordM99_79A ≠ wordM99_79B ∧
     (evalWord (0 : ℤ) (-79) 99 wordM99_79A).1 = 15116544 ∧
     evalWord (0 : ℤ) (-79) 99 wordM99_79A = evalWord (0 : ℤ) (-79) 99 wordM99_79B) ∧
    (wordM86_69A.length = 14 ∧ wordM86_69B.length = 15 ∧ wordM86_69A ≠ wordM86_69B ∧
     (evalWord (0 : ℤ) (-69) 86 wordM86_69A).1 = 30233088 ∧
     evalWord (0 : ℤ) (-69) 86 wordM86_69A = evalWord (0 : ℤ) (-69) 86 wordM86_69B) ∧
    (word1353_904A.length = 23 ∧ word1353_904B.length = 20 ∧ word1353_904A ≠ word1353_904B ∧
     (evalWord (0 : ℤ) (-904) (-1353) word1353_904A).1 = 214990848 ∧
     evalWord (0 : ℤ) (-904) (-1353) word1353_904A = evalWord (0 : ℤ) (-904) (-1353) word1353_904B) ∧
    (word320_213A.length = 21 ∧ word320_213B.length = 21 ∧ word320_213A ≠ word320_213B ∧
     (evalWord (0 : ℤ) (-213) (-320) word320_213A).1 = 429981696 ∧
     evalWord (0 : ℤ) (-213) (-320) word320_213A = evalWord (0 : ℤ) (-213) (-320) word320_213B) ∧
    (word543_163A.length = 18 ∧ word543_163B.length = 19 ∧ word543_163A ≠ word543_163B ∧
     (evalWord (0 : ℤ) (-163) (-543) word543_163A).1 = 483729408 ∧
     evalWord (0 : ℤ) (-163) (-543) word543_163A = evalWord (0 : ℤ) (-163) (-543) word543_163B) ∧
    (wordM201_161A.length = 16 ∧ wordM201_161B.length = 21 ∧ wordM201_161A ≠ wordM201_161B ∧
     (evalWord (0 : ℤ) (-161) 201 wordM201_161A).1 = 725594112 ∧
     evalWord (0 : ℤ) (-161) 201 wordM201_161A = evalWord (0 : ℤ) (-161) 201 wordM201_161B) := by
  have ⟨t1, t2, t3, t4, t5⟩ := example_1_1_1_mult12_table (K := ℤ)
  have ⟨o1, o2⟩ := example_1_1_1_orbit_one (K := ℤ)
  have ⟨s1, s2, s3⟩ := stick_overlap_1_1_1
  have ⟨sc1, sc2⟩ := example_1_1_1_stick_collision
  have ⟨c108a, c108b⟩ := example_1_0_8_collision (K := ℤ)
  have ⟨o108a, o108b⟩ := example_1_0_8_orbit_one (K := ℤ)
  have ⟨l86a, l86b⟩ := extremal_height100_max_mult_lengths
  have ⟨ne86, m86, eq86⟩ := extremal_height100_max_mult_collision
  exact ⟨⟨example_1_1_1_ratio, t1, t2, t3, t4, t5, o1, o2, example_1_1_1_minimal_mult12⟩,
    ⟨s1, s2, s3, sc1, sc2⟩,
    ⟨example_1_0_8_ratio, c108a, c108b, o108a, o108b⟩,
    extremal_height30_collision,
    extremal_height100_longest_collision,
    ⟨l86a, l86b, ne86, m86, eq86⟩,
    extremal_random400_collision,
    extremal_near_3_2_collision,
    extremal_near_10_3_collision,
    extremal_near_m5_4_collision⟩

end Free236Machines
