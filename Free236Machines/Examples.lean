/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Free236Machines.Klarner

import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Extremal Census Witnesses

Formalizes every worked example from `free-2-3-6-machines`:
1. `(a, b, c) = (1, 1, 1)` (`r = 4`): Crampin–Hilton collision `2.6 = 3.2.2 = 12x + 7`
   (`1 → 19`), complete multiplier-12 class table, proof that `M* = 12` is minimal,
   and exact stick interval overlap `[-2/3, -3/5]`.
2. `(a, b, c) = (1, 0, 8)` (`r = -3/2`): 6-letter vs 8-letter collision
   `3.6.2.6.2.3 = 2.3.3.3.2.3.2.2 = 1296x + 663` (`1 → 1959`).
3. Extremal census collisions:
   - `r = -29/23`: certified collision witness (word length `15`, common multiplier `M = 373,248`; height-30 ranking external);
   - `r = -99/79`: certified collision witness (word length `18`, common multiplier `M = 15,116,544`; height-100 length ranking external);
   - `r = -86/69`: certified collision witness (common multiplier upper bound `M = 30,233,088`; height-100 extremality external).
-/

@[expose] public section

namespace Free236Machines

-- ============================================================================
-- Worked example 1: (a, b, c) = (1, 1, 1), r = 4 (Crampin–Hilton collision)
-- ============================================================================

theorem example_1_1_1_ratio {K : Type*} [Field K] [CharZero K] :
    ratio (1 : K) 1 1 = 4 := by
  unfold ratio
  norm_num

theorem example_1_1_1_collision {K : Type*} [CommRing K] :
    evalWord (1 : K) 1 1 [.b2, .b6] = (12, 7) ∧
    evalWord (1 : K) 1 1 [.b3, .b2, .b2] = (12, 7) := by
  unfold evalWord press Btn.slope Btn.add
  simp only [List.foldl_cons, List.foldl_nil, Prod.mk.injEq]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

theorem example_1_1_1_orbit_one {K : Type*} [CommRing K] :
    applyWord (1 : K) 1 1 [.b2, .b6] 1 = 19 ∧
    applyWord (1 : K) 1 1 [.b3, .b2, .b2] 1 = 19 := by
  have ⟨h1, h2⟩ := example_1_1_1_collision (K := K)
  rw [applyWord_eq_evalWord, applyWord_eq_evalWord, h1, h2]
  exact ⟨by ring, by ring⟩

theorem example_1_1_1_not_isFree {K : Type*} [CommRing K] :
    ¬ IsFree (1 : K) 1 1 := by
  intro hf
  have ⟨h1, h2⟩ := example_1_1_1_collision (K := K)
  have hne : ([Btn.b2, Btn.b6] : List Btn) ≠ [Btn.b3, Btn.b2, Btn.b2] := by decide
  exact hne (hf (h1.trans h2.symm))

/-- Complete table of the five words with multiplier 12 for `(1, 1, 1)`. -/
theorem example_1_1_1_mult12_table {K : Type*} [CommRing K] :
    evalWord (1 : K) 1 1 [.b2, .b6] = (12, 7) ∧
    evalWord (1 : K) 1 1 [.b6, .b2] = (12, 3) ∧
    evalWord (1 : K) 1 1 [.b2, .b2, .b3] = (12, 10) ∧
    evalWord (1 : K) 1 1 [.b2, .b3, .b2] = (12, 9) ∧
    evalWord (1 : K) 1 1 [.b3, .b2, .b2] = (12, 7) := by
  unfold evalWord press Btn.slope Btn.add
  simp only [List.foldl_cons, List.foldl_nil, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩,
    ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Exact stick interval collision for `(1, 1, 1)` on `[-1, -1/5]`:
both `2.6` and `3.2.2` pull `[-1, -1/5]` back onto `[-2/3, -3/5]`. -/
theorem example_1_1_1_stick_collision :
    (invWord 1 1 1 [.b2, .b6] (-1) = -2 / 3 ∧
     invWord 1 1 1 [.b2, .b6] (-1 / 5) = -3 / 5) ∧
    (invWord 1 1 1 [.b3, .b2, .b2] (-1) = -2 / 3 ∧
     invWord 1 1 1 [.b3, .b2, .b2] (-1 / 5) = -3 / 5) := by
  simp only [invWord, invBtn, Btn.add, Btn.slope]
  norm_num

private theorem evalABAux_fst_ge_two_pow :
    ∀ (w : List Btn) (N A B : ℕ), N * 2 ^ w.length ≤ (evalABAux (N, A, B) w).1
  | [], N, _, _ => by simp [evalABAux]
  | btn :: bs, N, A, B => by
    simp only [evalABAux, List.length_cons, pow_succ]
    cases btn
    · have ih := evalABAux_fst_ge_two_pow bs (2 * N) (2 * A) (2 * B)
      calc
        N * (2 ^ bs.length * 2) = (2 * N) * 2 ^ bs.length := by ring
        _ ≤ _ := ih
    · have ih := evalABAux_fst_ge_two_pow bs (3 * N) (3 * A + 1) (3 * B)
      calc
        N * (2 ^ bs.length * 2) = (2 * N) * 2 ^ bs.length := by ring
        _ ≤ (3 * N) * 2 ^ bs.length := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := ih
    · have ih := evalABAux_fst_ge_two_pow bs (6 * N) (6 * A) (6 * B + 1)
      calc
        N * (2 ^ bs.length * 2) = (2 * N) * 2 ^ bs.length := by ring
        _ ≤ (6 * N) * 2 ^ bs.length := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := ih

private theorem words_mult_lt_12 (w : List Btn) (h : (evalAB w).1 < 12) :
    w = [] ∨ w = [.b2] ∨ w = [.b3] ∨ w = [.b6] ∨
    w = [.b2, .b2] ∨ w = [.b2, .b3] ∨ w = [.b3, .b2] ∨ w = [.b3, .b3] ∨
    w = [.b2, .b2, .b2] := by
  have hlen : 2 ^ w.length < 12 := by
    have hge := evalABAux_fst_ge_two_pow w 1 0 0
    simp only [one_mul] at hge
    exact lt_of_le_of_lt hge h
  match w with
  | [] => left; rfl
  | [b] => cases b <;> simp
  | [x, y] =>
    cases x <;> cases y <;> simp_all [evalAB, evalABAux, stepAB]
  | [x, y, z] =>
    cases x <;> cases y <;> cases z <;> simp_all [evalAB, evalABAux, stepAB]
  | _ :: _ :: _ :: _ :: rest =>
    simp only [List.length_cons, pow_succ] at hlen
    have : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
    omega

/-- Minimality of `M* = 12` for `(1, 1, 1)`: no two distinct words with multiplier `< 12`
collide at `(1, 1, 1)`. -/
theorem example_1_1_1_minimal_mult12 (w1 w2 : List Btn)
    (hlt : (evalAB w1).1 < 12)
    (heq : evalWord (1 : ℤ) 1 1 w1 = evalWord (1 : ℤ) 1 1 w2) :
    w1 = w2 := by
  have hN : (evalAB w1).1 = (evalAB w2).1 := by
    have hfst := congrArg Prod.fst heq
    rw [evalWord_fst_eq_evalAB, evalWord_fst_eq_evalAB] at hfst
    exact_mod_cast hfst
  have hlt2 : (evalAB w2).1 < 12 := by omega
  rcases words_mult_lt_12 w1 hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases words_mult_lt_12 w2 hlt2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | rfl |
    (exfalso;
     rw [evalWord_eq_evalAB, evalWord_eq_evalAB] at heq;
     simp [evalAB, evalABAux, stepAB] at heq)

-- ============================================================================
-- Worked example 2: (a, b, c) = (1, 0, 8), r = -3/2
-- ============================================================================

def word108A : List Btn := [.b3, .b6, .b2, .b6, .b2, .b3]
def word108B : List Btn := [.b2, .b3, .b3, .b3, .b2, .b3, .b2, .b2]

theorem example_1_0_8_ratio {K : Type*} [Field K] [CharZero K] :
    ratio (1 : K) 0 8 = -3 / 2 := by
  unfold ratio
  norm_num

theorem example_1_0_8_collision {K : Type*} [CommRing K] :
    evalWord (1 : K) 0 8 word108A = (1296, 663) ∧
    evalWord (1 : K) 0 8 word108B = (1296, 663) := by
  unfold word108A word108B evalWord press Btn.slope Btn.add
  simp only [List.foldl_cons, List.foldl_nil, Prod.mk.injEq]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

theorem example_1_0_8_orbit_one {K : Type*} [CommRing K] :
    applyWord (1 : K) 0 8 word108A 1 = 1959 ∧
    applyWord (1 : K) 0 8 word108B 1 = 1959 := by
  have ⟨h1, h2⟩ := example_1_0_8_collision (K := K)
  rw [applyWord_eq_evalWord, applyWord_eq_evalWord, h1, h2]
  exact ⟨by ring, by ring⟩

theorem example_1_0_8_not_isFree {K : Type*} [CommRing K] :
    ¬ IsFree (1 : K) 0 8 := by
  intro hf
  have ⟨h1, h2⟩ := example_1_0_8_collision (K := K)
  have hne : word108A ≠ word108B := by decide
  exact hne (hf (h1.trans h2.symm))

-- ============================================================================
-- Certified collision witnesses: r = -29/23, r = -99/79 & -86/69 (census rankings external)
-- ============================================================================

/-- Certified collision witness at `r = -29/23` (word lengths `15, 11`, common multiplier `M = 373,248`; height-30 longest-word ranking and minimality external). -/
def wordM29_23A : List Btn :=
  [.b2, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2]
def wordM29_23B : List Btn :=
  [.b3, .b6, .b6, .b6, .b2, .b2, .b2, .b2, .b2, .b6, .b3]

theorem extremal_height30_collision :
    wordM29_23A.length = 15 ∧
    wordM29_23B.length = 11 ∧
    wordM29_23A ≠ wordM29_23B ∧
    (evalWord (0 : ℤ) (-23) 29 wordM29_23A).1 = 373248 ∧
    evalWord (0 : ℤ) (-23) 29 wordM29_23A = evalWord (0 : ℤ) (-23) 29 wordM29_23B := by
  have hA : evalAB wordM29_23A = (373248, 93184, 0) := rfl
  have hB : evalAB wordM29_23B = (373248, 124417, 24771) := rfl
  refine ⟨rfl, rfl, by decide, ?_, ?_⟩
  · rw [evalWord_fst_eq_evalAB, hA]; rfl
  · have h1 := evalWord_normalForm_eq_evalAB (K := ℤ) 23 (-29) wordM29_23A
    have h2 := evalWord_normalForm_eq_evalAB (K := ℤ) 23 (-29) wordM29_23B
    simp only [neg_neg] at h1 h2
    rw [h1, h2, hA, hB]
    norm_num

/-- Certified collision witness at `r = -99/79` (word lengths `18, 12`, common multiplier `M = 15,116,544`; height-100 ranking external). -/
def wordM99_79A : List Btn :=
  [.b2, .b3, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b3, .b2, .b3, .b3, .b2, .b2, .b2, .b2]
def wordM99_79B : List Btn :=
  [.b3, .b6, .b6, .b6, .b6, .b2, .b3, .b3, .b2, .b6, .b6, .b3]

theorem extremal_height100_longest_collision :
    wordM99_79A.length = 18 ∧
    wordM99_79B.length = 12 ∧
    wordM99_79A ≠ wordM99_79B ∧
    (evalWord (0 : ℤ) (-79) 99 wordM99_79A).1 = 15116544 ∧
    evalWord (0 : ℤ) (-79) 99 wordM99_79A = evalWord (0 : ℤ) (-79) 99 wordM99_79B := by
  have hA : evalAB wordM99_79A = (15116544, 3777760, 0) := rfl
  have hB : evalAB wordM99_79B = (15116544, 5039713, 1007013) := rfl
  refine ⟨rfl, rfl, by decide, ?_, ?_⟩
  · rw [evalWord_fst_eq_evalAB, hA]; rfl
  · have h1 := evalWord_normalForm_eq_evalAB (K := ℤ) 79 (-99) wordM99_79A
    have h2 := evalWord_normalForm_eq_evalAB (K := ℤ) 79 (-99) wordM99_79B
    simp only [neg_neg] at h1 h2
    rw [h1, h2, hA, hB]
    norm_num

/-- Certified collision witness at `r = -86/69` (word lengths `14, 15`, common multiplier upper bound `M = 30,233,088`; census extremality external). -/
def wordM86_69A : List Btn :=
  [.b2, .b6, .b6, .b6, .b6, .b2, .b2, .b2, .b3, .b3, .b3, .b3, .b3, .b6]
def wordM86_69B : List Btn :=
  [.b6, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b6, .b6, .b6, .b2, .b2]

theorem extremal_height100_max_mult_collision :
    wordM86_69A ≠ wordM86_69B ∧
    (evalWord (0 : ℤ) (-69) 86 wordM86_69A).1 = 30233088 ∧
    evalWord (0 : ℤ) (-69) 86 wordM86_69A = evalWord (0 : ℤ) (-69) 86 wordM86_69B := by
  have hA : evalAB wordM86_69A = (30233088, 726, 3020977) := rfl
  have hB : evalAB wordM86_69B = (30233088, 2515968, 5039020) := rfl
  refine ⟨by decide, ?_, ?_⟩
  · rw [evalWord_fst_eq_evalAB, hA]; rfl
  · have h1 := evalWord_normalForm_eq_evalAB (K := ℤ) 69 (-86) wordM86_69A
    have h2 := evalWord_normalForm_eq_evalAB (K := ℤ) 69 (-86) wordM86_69B
    simp only [neg_neg] at h1 h2
    rw [h1, h2, hA, hB]
    norm_num

end Free236Machines
