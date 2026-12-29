/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Solution
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum

/-!
Hypothesis-satisfiability witnesses for every quantified compared theorem of `Challenge.lean`,
premise witnesses for the internal hypotheses of the bundles, and affirmative
and negative (planted-mutant) tests for the 43 back-translated public Challenge
definitions (`Btn.slopeNat` is recorded as source-inspected in `fidelity.json`
without a dedicated Sanity test).
-/

@[expose] public section

namespace Free236Machines.Sanity

open Free236Machines

/-! ## Hypothesis-satisfiability witnesses -/

theorem thm_conjugacy_complete_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K), True :=
  ⟨ℚ, inferInstance, inferInstance, trivial⟩

theorem thm_klarner_complete_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K), True :=
  ⟨ℚ, inferInstance, inferInstance, trivial⟩

theorem thm_irrational_complete_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K), True :=
  ⟨ℚ, inferInstance, inferInstance, trivial⟩

theorem prop_short_loci_complete_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K), True :=
  ⟨ℚ, inferInstance, inferInstance, trivial⟩

theorem prop_int_cube_counts_complete_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K), True :=
  ⟨ℚ, inferInstance, inferInstance, trivial⟩

/-- `(a, b, c) = (0, -2, -3)` has ratio `3 / 2` with `p = 3`, `q = 2`. -/
theorem main_height100_iff_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (a b c : K) (p : ℤ) (q : ℕ)
      (_ : 1 ≤ q) (_ : q ≤ 100) (_ : -100 ≤ p) (_ : p ≤ 100)
      (_ : 2 * a ≠ b) (_ : ratio a b c = (p : K) / (q : K)), True :=
  ⟨ℚ, inferInstance, inferInstance, 0, -2, -3, 3, 2, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num [ratio], trivial⟩

/-! ## Premise witnesses for internal hypotheses -/

/-- The irrational-ratio clause of Theorem 3 has an instance: `(0, -1, -√2)`. -/
theorem irrational_premise_witness :
    ∃ a b c : ℝ, 2 * a ≠ b ∧ Irrational (ratio a b c) := by
  refine ⟨0, -1, -Real.sqrt 2, by norm_num, ?_⟩
  have h : ratio (0 : ℝ) (-1) (-Real.sqrt 2) = Real.sqrt 2 := by
    norm_num [ratio]
  rw [h]
  exact irrational_sqrt_two

/-- Theorem 3 has a collision instance at `(1, 1, 1)` with `2.6 = 3.2.2`.
Only the collision premises are witnessed here. The minimality required by Proposition 4(2)
follows separately from `example_1_1_1_minimal_mult12` over `ℤ` and injectivity of `ℤ → ℚ`. -/
theorem collision_premise_witness :
    ∃ (a b c : ℚ) (w1 w2 : List Btn),
      2 * a ≠ b ∧ w1 ≠ w2 ∧ evalWord a b c w1 = evalWord a b c w2 := by
  obtain ⟨h1, h2⟩ := example_1_1_1_collision (K := ℚ)
  exact ⟨1, 1, 1, [.b2, .b6], [.b3, .b2, .b2], by norm_num, by decide,
    h1.trans h2.symm⟩

/-- Theorem 5 is not trivially true: a non-Klarner ratio of height 4 within the height-100 range
gives a non-free triple, a Klarner ratio a free one. -/
theorem height100_both_sides :
    ¬ IsFree (1 : ℚ) 1 1 ∧ IsFree (0 : ℚ) 2 3 :=
  ⟨example_1_1_1_not_isFree, isFree_klarner_0_2_3_rat⟩

/-! ## Definition tests: buttons and machines -/

theorem btn_slope_affirm : (Btn.slope .b6 : ℤ) = 6 := by norm_num [Btn.slope]
theorem btn_slope_negate : (Btn.slope .b2 : ℤ) ≠ 3 := by norm_num [Btn.slope]

theorem btn_add_affirm : Btn.add (1 : ℤ) 2 3 .b6 = 3 := by norm_num [Btn.add]
theorem btn_add_negate : Btn.add (1 : ℤ) 2 3 .b2 ≠ 2 := by norm_num [Btn.add]

theorem press_affirm : press (1 : ℤ) 1 1 (1, 0) .b2 = (2, 1) := by
  norm_num [press, Btn.slope, Btn.add]
theorem press_negate : press (1 : ℤ) 1 1 (1, 0) .b2 ≠ (2, 0) := by
  norm_num [press, Btn.slope, Btn.add]

theorem evalWord_affirm : evalWord (1 : ℤ) 1 1 [.b2, .b6] = (12, 7) := by
  norm_num [evalWord, press, Btn.slope, Btn.add]
theorem evalWord_negate : evalWord (1 : ℤ) 1 1 [.b6, .b2] ≠ (12, 7) := by
  norm_num [evalWord, press, Btn.slope, Btn.add]

theorem applyBtn_affirm : applyBtn (1 : ℤ) 1 1 .b3 1 = 4 := by
  norm_num [applyBtn, Btn.slope, Btn.add]
theorem applyBtn_negate : applyBtn (1 : ℤ) 1 1 .b3 1 ≠ 5 := by
  norm_num [applyBtn, Btn.slope, Btn.add]

theorem applyWord_affirm : applyWord (1 : ℤ) 1 1 [.b2, .b6] 1 = 19 := by
  norm_num [applyWord, applyBtn, Btn.slope, Btn.add]
theorem applyWord_negate : applyWord (1 : ℤ) 1 1 [.b6, .b2] 1 ≠ 19 := by
  norm_num [applyWord, applyBtn, Btn.slope, Btn.add]

theorem isFree_affirm : IsFree (0 : ℚ) 2 3 := isFree_klarner_0_2_3_rat
theorem isFree_negate : ¬ IsFree (1 : ℚ) 1 1 := example_1_1_1_not_isFree

theorem ratio_affirm : ratio (0 : ℚ) 2 3 = 3 / 2 := by norm_num [ratio]
theorem ratio_negate : ratio (1 : ℚ) 1 1 ≠ 3 / 2 := by norm_num [ratio]

theorem isKlarnerRatio_affirm : IsKlarnerRatio (10 / 3 : ℚ) :=
  Or.inr (Or.inl rfl)
theorem isKlarnerRatio_negate : ¬ IsKlarnerRatio (4 : ℚ) := by
  norm_num [IsKlarnerRatio]

/-! ## Definition tests: natural-number invariants and inverses -/

theorem stepAB_affirm : stepAB 1 0 0 .b3 = (3, 1, 0) := by decide
theorem stepAB_negate : stepAB 1 0 0 .b3 ≠ (3, 0, 1) := by decide

theorem evalABAux_affirm : evalABAux (1, 0, 0) [.b2, .b6] = (12, 0, 1) := by decide
theorem evalABAux_negate : evalABAux (1, 0, 0) [.b2, .b6] ≠ (12, 1, 0) := by decide

theorem evalAB_affirm : evalAB [.b3, .b2, .b2] = (12, 4, 0) := by decide
theorem evalAB_negate : evalAB [.b2, .b6] ≠ evalAB [.b6, .b2] := by decide

theorem gcdFuel_affirm : gcdFuel 10 12 18 = 6 := by decide
theorem gcdFuel_negate : gcdFuel 10 12 18 ≠ 3 := by decide

theorem invBtn_affirm : invBtn 0 (-2) (-3) .b6 1 = 2 / 3 := by
  norm_num [invBtn, Btn.slope, Btn.add]
theorem invBtn_negate : invBtn 0 (-2) (-3) .b6 1 ≠ 1 / 2 := by
  norm_num [invBtn, Btn.slope, Btn.add]

theorem invWord_affirm : invWord 1 1 1 [.b2, .b6] (-1) = -2 / 3 := by
  norm_num [invWord, invBtn, Btn.slope, Btn.add]
theorem invWord_negate : invWord 1 1 1 [.b2, .b6] (-1) ≠ -3 / 5 := by
  norm_num [invWord, invBtn, Btn.slope, Btn.add]

/-! ## Definition tests: reduced-ratio counts -/

/-- `p ∈ [1, 6]` coprime to `6`: `1` and `5`. -/
theorem countCoprimeRange_affirm : countCoprimeRange 7 6 1 6 0 = 2 := by decide
theorem countCoprimeRange_negate : countCoprimeRange 7 6 1 6 0 ≠ 3 := by decide

/-- `p ∈ [-3, 3]` coprime to `2`: `±1`, `±3`. -/
theorem countCoprimeRow_affirm : countCoprimeRow 3 2 = 4 := by decide
theorem countCoprimeRow_negate : countCoprimeRow 3 2 ≠ 7 := by decide

/-- At least one row per branch (`H ≤ 30`, `≤ 60`, `≤ 75`, `> 75`).
`61` and `74` exercise the `≤ 75` branch. -/
theorem countCoprimeRow_branches_affirm :
    countCoprimeRow 25 4 = 26 ∧ countCoprimeRow 45 3 = 60 ∧ countCoprimeRow 61 1 = 123 ∧
      countCoprimeRow 74 2 = 74 ∧ countCoprimeRow 80 1 = 161 := by decide
/-- `p ∈ [-61, 61]` with `q = 1` is `123` integers, not `151`
(which would wrongly include both signs of every integer in `[62, 75]`). -/
theorem countCoprimeRow_61_negate : countCoprimeRow 61 1 ≠ 151 := by decide

theorem countReducedBlock_affirm : countReducedBlock 1 1 1 = 3 := by decide
theorem countReducedBlock_negate : countReducedBlock 1 1 1 ≠ 2 := by decide

/-- Height `2`: `-2, -1, 0, 1, 2` and `±1/2`. -/
theorem countReducedFinite_affirm : countReducedFinite 2 = 7 := by decide
theorem countReducedFinite_negate : countReducedFinite 2 ≠ 5 := by decide

theorem countReducedFinite_30_negate : countReducedFinite 30 ≠ 1110 := by
  rw [(prop_int_cube_counts_complete (K := ℚ)).2.2.1.1]
  decide

/-! ## Definition tests: the `[0, 12]^3` census -/

theorem addQuad_affirm : addQuad (1, 2, 3, 4) (10, 20, 30, 40) = (11, 22, 33, 44) := by
  decide
theorem addQuad_negate : addQuad (1, 2, 3, 4) (10, 20, 30, 40) ≠ (11, 22, 33, 45) := by
  decide

/-- `(a, b) = (0, 0)`: `c = 0` is `0/0`, the other twelve are `∞`. -/
theorem countTriplesAB_affirm : countTriplesAB 0 0 = (1, 12, 0, 0) := by decide
theorem countTriplesAB_negate : countTriplesAB 0 0 ≠ (0, 13, 0, 0) := by decide

theorem countTriplesAB_goC_affirm :
    countTriplesAB.goC 0 0 1 (0, 0, 0, 0) = (1, 0, 0, 0) := by decide
theorem countTriplesAB_goC_negate :
    countTriplesAB.goC 0 0 1 (0, 0, 0, 0) ≠ (0, 1, 0, 0) := by decide

theorem countTriplesA_affirm : countTriplesA 0 = (1, 12, 5, 151) := by decide
theorem countTriplesA_negate : countTriplesA 0 ≠ (1, 12, 4, 152) := by decide

theorem countTriplesA_goB_affirm : countTriplesA.goB 0 0 = (0, 0, 0, 0) := by decide
theorem countTriplesA_goB_negate : countTriplesA.goB 0 1 ≠ (0, 0, 0, 0) := by decide

theorem countTriplesLe12_affirm : countTriplesLe12 = (3, 88, 37, 2069) :=
  (prop_int_cube_counts_complete (K := ℚ)).2.2.2
theorem countTriplesLe12_negate : countTriplesLe12 ≠ (3, 88, 38, 2068) := by
  rw [countTriplesLe12_affirm]
  decide

theorem countTriplesLe12_goA_affirm : countTriplesLe12.goA 0 = (0, 0, 0, 0) := by decide
theorem countTriplesLe12_goA_negate : countTriplesLe12.goA 1 ≠ (0, 0, 0, 0) := by decide

/-! ## Definition tests: collision words -/

theorem word108_affirm : word108A.length = 6 ∧ word108B.length = 8 := by decide
theorem word108_negate : word108A ≠ word108B := by decide

theorem wordM29_23_affirm : wordM29_23A.length = 15 ∧ wordM29_23B.length = 11 := by
  decide
theorem wordM29_23_negate : wordM29_23A ≠ wordM29_23B := by decide

theorem wordM99_79_affirm : wordM99_79A.length = 18 ∧ wordM99_79B.length = 12 := by
  decide
theorem wordM99_79_negate : wordM99_79A ≠ wordM99_79B := by decide

theorem wordM86_69_affirm : wordM86_69A.length = 14 ∧ wordM86_69B.length = 15 := by
  decide
theorem wordM86_69_negate : wordM86_69A ≠ wordM86_69B := by decide

theorem word1353_904_affirm :
    word1353_904A.length = 23 ∧ word1353_904B.length = 20 := by decide
theorem word1353_904_negate : word1353_904A ≠ word1353_904B := by decide

theorem word320_213_affirm : word320_213A.length = 21 ∧ word320_213B.length = 21 := by
  decide
theorem word320_213_negate : word320_213A ≠ word320_213B := by decide

theorem word543_163_affirm : word543_163A.length = 18 ∧ word543_163B.length = 19 := by
  decide
theorem word543_163_negate : word543_163A ≠ word543_163B := by decide

theorem wordM201_161_affirm :
    wordM201_161A.length = 16 ∧ wordM201_161B.length = 21 := by decide
theorem wordM201_161_negate : wordM201_161A ≠ wordM201_161B := by decide

end Free236Machines.Sanity
