/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Free236Machines.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine Conjugacy, Ratio Invariance, Degenerate Cases, and Short-Word Collisions

Proves unconditionally over every field `K` (and every commutative ring where
applicable):
- Degenerate case `2a = b`: `2.3 = 3.2` collides, so `(a, b, c)` is never free.
- Affine conjugation `(u*a + μ, u*b + 2*μ, u*c + 5*μ)` (`u ≠ 0`) preserves `ratio`
  and `IsFree`.
- Completeness of the ratio invariant: two non-degenerate triples with equal `ratio`
  are affine-conjugate, hence have identical freeness; every non-degenerate triple
  is conjugate to canonical `(0, -1, -r)`.
- The five pairs of distinct words of length at most two with equal natural multiplier
  have exact collision tests. The last four tests below assume a characteristic-zero field
  and a nondegenerate triple.
-/

@[expose] public section

namespace Free236Machines

/-- The words `2.3` and `3.2` build the same machine iff `2a = b`. -/
theorem evalWord_b2_b3_eq_b3_b2_iff {K : Type*} [CommRing K] (a b c : K) :
    evalWord a b c [.b2, .b3] = evalWord a b c [.b3, .b2] ↔ 2 * a = b := by
  unfold evalWord press Btn.slope Btn.add
  simp only [List.foldl_cons, List.foldl_nil, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h⟩
    have h' : 3 * a + b = 2 * b + a := by linear_combination h
    linear_combination h'
  · intro h
    constructor
    · ring
    · linear_combination h

/-- Every degenerate triple (`2a = b`) has the collision `2.3 = 3.2` and is not free. -/
theorem not_isFree_of_two_mul_eq {K : Type*} [CommRing K] (a b c : K) (h : 2 * a = b) :
    ¬ IsFree a b c := by
  intro hf
  have heq : evalWord a b c [.b2, .b3] = evalWord a b c [.b3, .b2] :=
    (evalWord_b2_b3_eq_b3_b2_iff a b c).mpr h
  have hne : ([Btn.b2, Btn.b3] : List Btn) ≠ [Btn.b3, Btn.b2] := by decide
  exact hne (hf heq)

/-- In the doubly degenerate case `2a = b` and `5a = c`, all three buttons commute pairwise. -/
theorem commute_all_of_degenerate_zero {K : Type*} [CommRing K] (a b c : K)
    (hb : 2 * a = b) (hc : 5 * a = c) (btn1 btn2 : Btn) :
    evalWord a b c [btn1, btn2] = evalWord a b c [btn2, btn1] := by
  cases btn1 <;> cases btn2 <;> try rfl
  all_goals
    unfold evalWord press Btn.slope Btn.add
    simp only [List.foldl_cons, List.foldl_nil, Prod.mk.injEq]
    refine ⟨by ring, ?_⟩
  · linear_combination hb
  · linear_combination hc
  · linear_combination -hb
  · linear_combination 2 * hc - 5 * hb
  · linear_combination -hc
  · linear_combination 5 * hb - 2 * hc

/-- Affine conjugation of button parameters by renaming `x ↦ u * x - μ`. -/
def conjTriple {K : Type*} [CommRing K] (u μ a b c : K) : K × K × K :=
  (u * a + μ, u * b + 2 * μ, u * c + 5 * μ)

/-- Exact action of affine conjugation on word evaluation. -/
theorem evalWord_conj {K : Type*} [CommRing K] (u μ a b c : K) (w : List Btn) :
    evalWord (u * a + μ) (u * b + 2 * μ) (u * c + 5 * μ) w =
      ((evalWord a b c w).1, u * (evalWord a b c w).2 + ((evalWord a b c w).1 - 1) * μ) := by
  rw [evalWord_eq_evalAB, evalWord_eq_evalAB]
  ext
  · rfl
  · dsimp; ring

/-- The map `φ(x) = u * x - μ` intertwines every word's action `applyWord`
and gives a conjugacy when `u` is a unit. -/
theorem applyWord_conj {K : Type*} [CommRing K] (u μ a b c : K) (w : List Btn) (x : K) :
    applyWord (u * a + μ) (u * b + 2 * μ) (u * c + 5 * μ) w (u * x - μ) =
      u * applyWord a b c w x - μ := by
  rw [applyWord_eq_evalWord, applyWord_eq_evalWord, evalWord_conj]
  dsimp
  ring

/-- Affine conjugation preserves `2a - b` up to scaling by `u`. -/
theorem denom_conj {K : Type*} [CommRing K] (u μ a b : K) :
    2 * (u * a + μ) - (u * b + 2 * μ) = u * (2 * a - b) := by
  ring

/-- Affine conjugation preserves `5a - c` up to scaling by `u`. -/
theorem numer_conj {K : Type*} [CommRing K] (u μ a c : K) :
    5 * (u * a + μ) - (u * c + 5 * μ) = u * (5 * a - c) := by
  ring

/-- Affine conjugation (`u ≠ 0`) preserves the ratio `r = (5a - c) / (2a - b)`. -/
theorem ratio_conj {K : Type*} [Field K] (u μ a b c : K) (hu : u ≠ 0) :
    ratio (u * a + μ) (u * b + 2 * μ) (u * c + 5 * μ) = ratio a b c := by
  unfold ratio
  rw [numer_conj, denom_conj]
  exact mul_div_mul_left (5 * a - c) (2 * a - b) hu

/-- Affine conjugation (`u ≠ 0`) preserves exact collisions and freeness. -/
theorem isFree_conj_iff {K : Type*} [Field K] (u μ a b c : K) (hu : u ≠ 0) :
    IsFree (u * a + μ) (u * b + 2 * μ) (u * c + 5 * μ) ↔ IsFree a b c := by
  unfold IsFree Function.Injective
  constructor <;> intro hf w1 w2 hw
  · apply hf
    rw [evalWord_conj, evalWord_conj, hw]
  · apply hf
    rw [evalWord_conj, evalWord_conj] at hw
    rcases Prod.mk.inj hw with ⟨h1, h2⟩
    rw [h1] at h2
    have h3 : u * (evalWord a b c w1).2 = u * (evalWord a b c w2).2 := add_right_cancel h2
    exact Prod.ext h1 (mul_left_cancel₀ hu h3)

/-- Every non-degenerate triple `(a, b, c)` is an affine conjugate of the canonical
representative `(0, -1, -ratio a b c)` via `u = 2a - b`, `μ = a`. -/
theorem eq_conj_canonical {K : Type*} [Field K] (a b c : K) (hnd : 2 * a ≠ b) :
    a = (2 * a - b) * 0 + a ∧
    b = (2 * a - b) * (-1) + 2 * a ∧
    c = (2 * a - b) * (-(ratio a b c)) + 5 * a := by
  have hsub : 2 * a - b ≠ 0 := sub_ne_zero.mpr hnd
  refine ⟨by ring, by ring, ?_⟩
  unfold ratio
  field_simp [hsub]
  ring

/-- A non-degenerate triple `(a, b, c)` is free iff its canonical representative
`(0, -1, -ratio a b c)` is free. -/
theorem isFree_iff_canonical {K : Type*} [Field K] (a b c : K) (hnd : 2 * a ≠ b) :
    IsFree a b c ↔ IsFree (0 : K) (-1) (-(ratio a b c)) := by
  have hsub : 2 * a - b ≠ 0 := sub_ne_zero.mpr hnd
  obtain ⟨ha, hb, hc⟩ := eq_conj_canonical a b c hnd
  have hconj := isFree_conj_iff (2 * a - b) a 0 (-1) (-(ratio a b c)) hsub
  rwa [← ha, ← hb, ← hc] at hconj

/-- Converse of ratio invariance: any two non-degenerate triples with equal `ratio`
are affine conjugates of each other. -/
theorem exists_conj_of_ratio_eq {K : Type*} [Field K] (a b c a' b' c' : K)
    (hnd : 2 * a ≠ b) (hnd' : 2 * a' ≠ b') (hr : ratio a b c = ratio a' b' c') :
    ∃ u μ : K, u ≠ 0 ∧
      a' = u * a + μ ∧ b' = u * b + 2 * μ ∧ c' = u * c + 5 * μ := by
  have hd : 2 * a - b ≠ 0 := sub_ne_zero.mpr hnd
  have hd' : 2 * a' - b' ≠ 0 := sub_ne_zero.mpr hnd'
  refine ⟨(2 * a' - b') / (2 * a - b), a' - (2 * a' - b') / (2 * a - b) * a,
    div_ne_zero hd' hd, by ring, ?_, ?_⟩
  · field_simp [hd]
    ring
  · unfold ratio at hr
    have hcross : (5 * a - c) * (2 * a' - b') = (5 * a' - c') * (2 * a - b) := by
      have := (div_eq_div_iff hd hd').mp hr
      exact this
    field_simp [hd]
    linear_combination hcross

/-- **Ratio decides freeness:** two non-degenerate triples with the same ratio have
identical freeness. -/
theorem isFree_iff_of_ratio_eq {K : Type*} [Field K] (a b c a' b' c' : K)
    (hnd : 2 * a ≠ b) (hnd' : 2 * a' ≠ b') (hr : ratio a b c = ratio a' b' c') :
    IsFree a b c ↔ IsFree a' b' c' := by
  rw [isFree_iff_canonical a b c hnd, isFree_iff_canonical a' b' c' hnd', hr]

/-- Integer normal form `(0, -q, -p)` has ratio `p / q` whenever `q ≠ 0`. -/
theorem ratio_normalForm {K : Type*} [Field K] (q p : K) (hq : q ≠ 0) :
    ratio (0 : K) (-q) (-p) = p / q := by
  unfold ratio
  field_simp [hq]
  ring

/-- Any non-degenerate triple `(a, b, c)` over a characteristic-zero field `K` with
rational ratio `p / q` (`q ≠ 0`) is free iff the integer normal form `(0, -q, -p)` is free
over `ℤ`. -/
theorem isFree_iff_normalForm_int {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p : ℤ) (q : ℕ) (hq : q ≠ 0)
    (hnd : 2 * a ≠ b) (hr : ratio a b c = (p : K) / (q : K)) :
    IsFree a b c ↔ IsFree (0 : ℤ) (-(q : ℤ)) (-p) := by
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hnd' : 2 * (0 : K) ≠ -(q : K) := by
    intro h
    have : (q : K) = 0 := by linear_combination h
    exact hqK this
  have hr' : ratio (0 : K) (-(q : K)) (-(p : K)) = (p : K) / (q : K) :=
    ratio_normalForm (q : K) (p : K) hqK
  rw [isFree_iff_of_ratio_eq a b c 0 (-(q : K)) (-(p : K)) hnd hnd' (hr.trans hr'.symm)]
  have hcast :
      IsFree ((0 : ℤ) : K) ((-(q : ℤ) : ℤ) : K) ((-p : ℤ) : K) ↔
      IsFree (0 : ℤ) (-(q : ℤ)) (-p) :=
    isFree_intCast_iff 0 (-(q : ℤ)) (-p)
  simpa using hcast

-- ============================================================================
-- The four remaining short-word tests over characteristic-zero fields with 2a ≠ b
-- ============================================================================

/-- `6` and `2.3` collide iff `r = 1` (for non-degenerate `2a ≠ b`). -/
theorem collision_b6_b2_b3_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) :
    evalWord a b c [.b6] = evalWord a b c [.b2, .b3] ↔ ratio a b c = 1 := by
  have hd : 2 * a - b ≠ 0 := sub_ne_zero.mpr hnd
  unfold evalWord press Btn.slope Btn.add ratio
  simp only [List.foldl_cons, List.foldl_nil, Prod.mk.injEq]
  rw [div_eq_one_iff_eq hd]
  constructor
  · rintro ⟨_, h⟩
    linear_combination -h
  · intro h
    exact ⟨by ring, by linear_combination -h⟩

/-- `6` and `3.2` collide iff `r = 2` (for non-degenerate `2a ≠ b`). -/
theorem collision_b6_b3_b2_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) :
    evalWord a b c [.b6] = evalWord a b c [.b3, .b2] ↔ ratio a b c = 2 := by
  have hd : 2 * a - b ≠ 0 := sub_ne_zero.mpr hnd
  unfold evalWord press Btn.slope Btn.add ratio
  simp only [List.foldl_cons, List.foldl_nil, Prod.mk.injEq]
  rw [div_eq_iff hd]
  constructor
  · rintro ⟨_, h⟩
    linear_combination -h
  · intro h
    exact ⟨by ring, by linear_combination -h⟩

/-- `2.6` and `6.2` collide iff `r = 0` (for non-degenerate `2a ≠ b`). -/
theorem collision_b2_b6_b6_b2_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) :
    evalWord a b c [.b2, .b6] = evalWord a b c [.b6, .b2] ↔ ratio a b c = 0 := by
  have hd : 2 * a - b ≠ 0 := sub_ne_zero.mpr hnd
  unfold evalWord press Btn.slope Btn.add ratio
  simp only [List.foldl_cons, List.foldl_nil, Prod.mk.injEq]
  rw [div_eq_zero_iff]
  constructor
  · rintro ⟨_, h⟩
    left
    linear_combination h
  · rintro (h | h)
    · exact ⟨by ring, by linear_combination h⟩
    · exact absurd h hd

/-- `3.6` and `6.3` collide iff `r = 5/2` (for non-degenerate `2a ≠ b`). -/
theorem collision_b3_b6_b6_b3_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) :
    evalWord a b c [.b3, .b6] = evalWord a b c [.b6, .b3] ↔ ratio a b c = 5 / 2 := by
  have hd : 2 * a - b ≠ 0 := sub_ne_zero.mpr hnd
  have h2 : (2 : K) ≠ 0 := by norm_num
  unfold evalWord press Btn.slope Btn.add ratio
  simp only [List.foldl_cons, List.foldl_nil, Prod.mk.injEq]
  rw [div_eq_div_iff hd h2]
  constructor
  · rintro ⟨_, h⟩
    linear_combination h
  · intro h
    exact ⟨by ring, by linear_combination h⟩

end Free236Machines
