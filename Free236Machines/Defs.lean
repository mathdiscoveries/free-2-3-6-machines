/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Free236Machines.CertChecker
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.CharZero.Defs

import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Free 2-3-6 Button Machines

Faithful formalization of the three affine buttons `2x + a`, `3x + b`, `6x + c`,
word evaluation (pressed left to right), functional action, freeness, the
conjugacy invariant ratio `r = (5a - c) / (2a - b)`, Klarner's three free ratios
`{3/2, 10/3, -5/4}`, and the open converse conjecture statement.
-/

@[expose] public section

namespace Free236Machines

/-- Natural-number slope of a button: `2`, `3`, or `6`. -/
def Btn.slopeNat : Btn → ℕ
  | .b2 => 2
  | .b3 => 3
  | .b6 => 6

/-- Ring slope of a button: `2`, `3`, or `6`. -/
def Btn.slope {K : Type*} [CommRing K] : Btn → K
  | .b2 => 2
  | .b3 => 3
  | .b6 => 6

/-- Translation constant of a button for parameters `(a, b, c)`. -/
def Btn.add {K : Type*} (a b c : K) : Btn → K
  | .b2 => a
  | .b3 => b
  | .b6 => c

/-- Press one button after the affine machine `(N, T)` (`x ↦ N * x + T`). -/
def press {K : Type*} [CommRing K] (a b c : K) (m : K × K) (btn : Btn) : K × K :=
  (btn.slope * m.1, btn.slope * m.2 + btn.add a b c)

/-- Composition of affine machines `(n2, t2) ∘ (n1, t1)` acting as
`x ↦ n2 * (n1 * x + t1) + t2`. -/
def affineComp {K : Type*} [CommRing K] (m1 m2 : K × K) : K × K :=
  (m2.1 * m1.1, m2.1 * m1.2 + m2.2)

/-- Evaluate a button word `w` pressed left to right starting from the identity `x ↦ x`. -/
def evalWord {K : Type*} [CommRing K] (a b c : K) (w : List Btn) : K × K :=
  w.foldl (press a b c) (1, 0)

/-- Action of a single button on `x : K`. -/
def applyBtn {K : Type*} [CommRing K] (a b c : K) (btn : Btn) (x : K) : K :=
  btn.slope * x + btn.add a b c

/-- Action of a button word pressed left to right on `x : K`. -/
def applyWord {K : Type*} [CommRing K] (a b c : K) (w : List Btn) (x : K) : K :=
  w.foldl (fun y btn => applyBtn a b c btn y) x

/-- A choice of parameters `(a, b, c)` is **free** if distinct words always build
distinct affine machines `(N, T)`. -/
def IsFree {K : Type*} [CommRing K] (a b c : K) : Prop :=
  Function.Injective (evalWord a b c)

/-- A **collision** is a pair of distinct words building the same affine machine. -/
def HasCollision {K : Type*} [CommRing K] (a b c : K) : Prop :=
  ∃ w1 w2 : List Btn, w1 ≠ w2 ∧ evalWord a b c w1 = evalWord a b c w2

/-- The conjugacy invariant ratio `r = (5a - c) / (2a - b)` for non-degenerate `(a, b, c)`. -/
def ratio {K : Type*} [Field K] (a b c : K) : K :=
  (5 * a - c) / (2 * a - b)

/-- Klarner's three free ratios: `3/2`, `10/3`, and `-5/4`. -/
def IsKlarnerRatio {K : Type*} [Field K] (r : K) : Prop :=
  r = 3 / 2 ∨ r = 10 / 3 ∨ r = -5 / 4

/-- Statement of the open converse conjecture (not claimed proved):
over `ℚ`, the buttons `2x + a`, `3x + b`, `6x + c` are free if and only if
`2a ≠ b` and `(5a - c) / (2a - b) ∈ {3/2, 10/3, -5/4}`. -/
def Free236ConverseConjecture : Prop :=
  ∀ (a b c : ℚ), IsFree a b c ↔ (2 * a ≠ b ∧ IsKlarnerRatio (ratio a b c))

theorem not_isFree_iff_hasCollision {K : Type*} [CommRing K] (a b c : K) :
    ¬ IsFree a b c ↔ HasCollision a b c := by
  unfold IsFree HasCollision Function.Injective
  push Not
  constructor
  · rintro ⟨w1, w2, heq, hne⟩
    exact ⟨w1, w2, hne, heq⟩
  · rintro ⟨w1, w2, hne, heq⟩
    exact ⟨w1, w2, heq, hne⟩

theorem affineComp_assoc {K : Type*} [CommRing K] (m1 m2 m3 : K × K) :
    affineComp (affineComp m1 m2) m3 = affineComp m1 (affineComp m2 m3) := by
  unfold affineComp
  ext <;> dsimp <;> ring

theorem affineComp_one_right {K : Type*} [CommRing K] (m : K × K) :
    affineComp m (1, 0) = m := by
  unfold affineComp
  ext <;> dsimp <;> ring

theorem affineComp_one_left {K : Type*} [CommRing K] (m : K × K) :
    affineComp (1, 0) m = m := by
  unfold affineComp
  ext <;> dsimp <;> ring

theorem press_eq_affineComp {K : Type*} [CommRing K] (a b c : K) (m : K × K) (btn : Btn) :
    press a b c m btn = affineComp m (btn.slope, btn.add a b c) := rfl

theorem evalWord_nil {K : Type*} [CommRing K] (a b c : K) :
    evalWord a b c [] = (1, 0) := rfl

private theorem foldl_press_eq {K : Type*} [CommRing K] (a b c : K) :
    ∀ (w : List Btn) (m : K × K),
      w.foldl (press a b c) m = affineComp m (evalWord a b c w)
  | [], m => by simp [evalWord, affineComp_one_right]
  | btn :: bs, m => by
    simp only [List.foldl_cons, evalWord]
    rw [foldl_press_eq a b c bs (press a b c m btn)]
    rw [foldl_press_eq a b c bs (press a b c (1, 0) btn)]
    rw [press_eq_affineComp, press_eq_affineComp, affineComp_one_left, affineComp_assoc]

theorem evalWord_append {K : Type*} [CommRing K] (a b c : K) (w1 w2 : List Btn) :
    evalWord a b c (w1 ++ w2) = affineComp (evalWord a b c w1) (evalWord a b c w2) := by
  unfold evalWord
  rw [List.foldl_append]
  exact foldl_press_eq a b c w2 (w1.foldl (press a b c) (1, 0))

theorem evalWord_cons {K : Type*} [CommRing K] (a b c : K) (btn : Btn) (w : List Btn) :
    evalWord a b c (btn :: w) = affineComp (btn.slope, btn.add a b c) (evalWord a b c w) := by
  change evalWord a b c ([btn] ++ w) = _
  rw [evalWord_append]
  simp [evalWord, press]

theorem evalWord_concat {K : Type*} [CommRing K] (a b c : K) (w : List Btn) (btn : Btn) :
    evalWord a b c (w ++ [btn]) = press a b c (evalWord a b c w) btn := by
  unfold evalWord
  simp [List.foldl_append]

theorem applyWord_nil {K : Type*} [CommRing K] (a b c x : K) :
    applyWord a b c [] x = x := rfl

theorem applyWord_cons {K : Type*} [CommRing K] (a b c : K) (btn : Btn) (w : List Btn) (x : K) :
    applyWord a b c (btn :: w) x = applyWord a b c w (applyBtn a b c btn x) := rfl

theorem applyWord_append {K : Type*} [CommRing K] (a b c : K) (w1 w2 : List Btn) (x : K) :
    applyWord a b c (w1 ++ w2) x = applyWord a b c w2 (applyWord a b c w1 x) := by
  unfold applyWord
  rw [List.foldl_append]

theorem applyWord_eq_evalWord {K : Type*} [CommRing K] (a b c : K) :
    ∀ (w : List Btn) (x : K),
      applyWord a b c w x = (evalWord a b c w).1 * x + (evalWord a b c w).2
  | [], x => by simp [applyWord, evalWord]
  | btn :: bs, x => by
    rw [applyWord_cons, applyWord_eq_evalWord a b c bs, evalWord_cons]
    unfold applyBtn affineComp
    dsimp
    ring

theorem applyWord_eq_iff_evalWord_eq {K : Type*} [CommRing K] (a b c : K) (w1 w2 : List Btn) :
    applyWord a b c w1 = applyWord a b c w2 ↔ evalWord a b c w1 = evalWord a b c w2 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rw [applyWord_eq_evalWord, applyWord_eq_evalWord] at h0 h1
    simp only [mul_zero, zero_add, mul_one] at h0 h1
    ext
    · rw [h0] at h1
      exact add_right_cancel h1
    · exact h0
  · intro h
    funext x
    rw [applyWord_eq_evalWord, applyWord_eq_evalWord, h]

theorem isFree_iff_applyWord_injective {K : Type*} [CommRing K] (a b c : K) :
    IsFree a b c ↔ Function.Injective (applyWord a b c) := by
  unfold IsFree Function.Injective
  constructor <;> intro h w1 w2 hw
  · exact h ((applyWord_eq_iff_evalWord_eq a b c w1 w2).mp hw)
  · exact h ((applyWord_eq_iff_evalWord_eq a b c w1 w2).mpr hw)

private theorem evalABAux_fst_pos :
    ∀ (w : List Btn) (N A B : ℕ), 0 < N → 0 < (evalABAux (N, A, B) w).1
  | [], N, _, _, hN => hN
  | b :: bs, N, A, B, hN => by
    cases b <;> exact evalABAux_fst_pos bs _ _ _ (by omega)

theorem evalAB_fst_pos (w : List Btn) : 0 < (evalAB w).1 :=
  evalABAux_fst_pos w 1 0 0 (by omega)

private theorem evalABAux_fst_ge :
    ∀ (w : List Btn) (N A B : ℕ), N ≤ (evalABAux (N, A, B) w).1
  | [], _, _, _ => le_rfl
  | b :: bs, N, A, B => by
    cases b <;> exact le_trans (by omega) (evalABAux_fst_ge bs _ _ _)

theorem evalAB_fst_eq_one_iff (w : List Btn) : (evalAB w).1 = 1 ↔ w = [] := by
  constructor
  · intro h
    cases w with
    | nil => rfl
    | cons b bs =>
      cases b
      · have hge := evalABAux_fst_ge bs 2 0 0
        change (evalABAux (2, 0, 0) bs).1 = 1 at h
        omega
      · have hge := evalABAux_fst_ge bs 3 1 0
        change (evalABAux (3, 1, 0) bs).1 = 1 at h
        omega
      · have hge := evalABAux_fst_ge bs 6 0 1
        change (evalABAux (6, 0, 1) bs).1 = 1 at h
        omega
  · rintro rfl; rfl

private theorem foldl_press_general_eq_evalABAux {K : Type*} [CommRing K] (a b c : K) :
    ∀ (w : List Btn) (N A B : ℕ),
      w.foldl (press a b c)
        ((N : K), ((N : K) - 1) * a - (A : K) * (2 * a - b) - (B : K) * (5 * a - c)) =
      let r := evalABAux (N, A, B) w
      ((r.1 : K), ((r.1 : K) - 1) * a - (r.2.1 : K) * (2 * a - b) - (r.2.2 : K) * (5 * a - c))
  | [], _, _, _ => rfl
  | btn :: bs, N, A, B => by
    simp only [List.foldl_cons, evalABAux]
    cases btn
    · have hstep :
          press a b c
            ((N : K), ((N : K) - 1) * a - (A : K) * (2 * a - b) - (B : K) * (5 * a - c)) .b2 =
          (((2 * N : ℕ) : K),
            (((2 * N : ℕ) : K) - 1) * a - ((2 * A : ℕ) : K) * (2 * a - b) -
              ((2 * B : ℕ) : K) * (5 * a - c)) := by
        unfold press Btn.slope Btn.add
        ext <;> dsimp <;> push_cast <;> ring
      rw [hstep]
      exact foldl_press_general_eq_evalABAux a b c bs (2 * N) (2 * A) (2 * B)
    · have hstep :
          press a b c
            ((N : K), ((N : K) - 1) * a - (A : K) * (2 * a - b) - (B : K) * (5 * a - c)) .b3 =
          (((3 * N : ℕ) : K),
            (((3 * N : ℕ) : K) - 1) * a - ((3 * A + 1 : ℕ) : K) * (2 * a - b) -
              ((3 * B : ℕ) : K) * (5 * a - c)) := by
        unfold press Btn.slope Btn.add
        ext <;> dsimp <;> push_cast <;> ring
      rw [hstep]
      exact foldl_press_general_eq_evalABAux a b c bs (3 * N) (3 * A + 1) (3 * B)
    · have hstep :
          press a b c
            ((N : K), ((N : K) - 1) * a - (A : K) * (2 * a - b) - (B : K) * (5 * a - c)) .b6 =
          (((6 * N : ℕ) : K),
            (((6 * N : ℕ) : K) - 1) * a - ((6 * A : ℕ) : K) * (2 * a - b) -
              ((6 * B + 1 : ℕ) : K) * (5 * a - c)) := by
        unfold press Btn.slope Btn.add
        ext <;> dsimp <;> push_cast <;> ring
      rw [hstep]
      exact foldl_press_general_eq_evalABAux a b c bs (6 * N) (6 * A) (6 * B + 1)

/-- Exact universal representation of `evalWord a b c w` in terms of the pure-`ℕ`
triple `evalAB w = (N, A, B)`. -/
theorem evalWord_eq_evalAB {K : Type*} [CommRing K] (a b c : K) (w : List Btn) :
    evalWord a b c w =
      (((evalAB w).1 : K),
        (((evalAB w).1 : K) - 1) * a -
          ((evalAB w).2.1 : K) * (2 * a - b) -
          ((evalAB w).2.2 : K) * (5 * a - c)) := by
  have h := foldl_press_general_eq_evalABAux a b c w 1 0 0
  simpa [evalWord, evalAB] using h

theorem evalWord_fst_eq_evalAB {K : Type*} [CommRing K] (a b c : K) (w : List Btn) :
    (evalWord a b c w).1 = ((evalAB w).1 : K) := by
  rw [evalWord_eq_evalAB]

theorem evalWord_normalForm_eq_evalAB {K : Type*} [CommRing K] (q p : K) (w : List Btn) :
    evalWord (0 : K) (-q) (-p) w =
      (((evalAB w).1 : K),
        -(((evalAB w).2.1 : K) * q + ((evalAB w).2.2 : K) * p)) := by
  rw [evalWord_eq_evalAB]
  ext
  · rfl
  · dsimp; ring

theorem evalWord_fst_ne_zero {K : Type*} [CommRing K] [CharZero K] (a b c : K) (w : List Btn) :
    (evalWord a b c w).1 ≠ 0 := by
  rw [evalWord_fst_eq_evalAB]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (evalAB_fst_pos w))

theorem btn_slope_ne_zero {K : Type*} [CommRing K] [CharZero K] (btn : Btn) :
    (btn.slope : K) ≠ 0 := by
  cases btn <;> simp [Btn.slope]

theorem evalWord_left_cancel {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (a b c : K) (btn : Btn) (w1 w2 : List Btn) :
    evalWord a b c (btn :: w1) = evalWord a b c (btn :: w2) ↔
      evalWord a b c w1 = evalWord a b c w2 := by
  constructor
  · intro h
    rw [evalWord_cons, evalWord_cons] at h
    unfold affineComp at h
    have h1 : (evalWord a b c w1).1 * btn.slope = (evalWord a b c w2).1 * btn.slope :=
      congrArg Prod.fst h
    have h2 : (evalWord a b c w1).1 * btn.add a b c + (evalWord a b c w1).2 =
        (evalWord a b c w2).1 * btn.add a b c + (evalWord a b c w2).2 :=
      congrArg Prod.snd h
    have hN : (evalWord a b c w1).1 = (evalWord a b c w2).1 :=
      mul_right_cancel₀ (btn_slope_ne_zero btn) h1
    rw [hN] at h2
    exact Prod.ext hN (add_left_cancel h2)
  · intro h
    rw [evalWord_cons, evalWord_cons, h]

theorem evalWord_right_cancel {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (a b c : K) (btn : Btn) (w1 w2 : List Btn) :
    evalWord a b c (w1 ++ [btn]) = evalWord a b c (w2 ++ [btn]) ↔
      evalWord a b c w1 = evalWord a b c w2 := by
  constructor
  · intro h
    rw [evalWord_concat, evalWord_concat] at h
    unfold press at h
    have h1 : btn.slope * (evalWord a b c w1).1 = btn.slope * (evalWord a b c w2).1 :=
      congrArg Prod.fst h
    have h2 : btn.slope * (evalWord a b c w1).2 + btn.add a b c =
        btn.slope * (evalWord a b c w2).2 + btn.add a b c :=
      congrArg Prod.snd h
    have hN : (evalWord a b c w1).1 = (evalWord a b c w2).1 :=
      mul_left_cancel₀ (btn_slope_ne_zero btn) h1
    have hT : (evalWord a b c w1).2 = (evalWord a b c w2).2 :=
      mul_left_cancel₀ (btn_slope_ne_zero btn) (add_right_cancel h2)
    exact Prod.ext hN hT
  · intro h
    rw [evalWord_concat, evalWord_concat, h]

theorem evalWord_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b c : R) (w : List Btn) :
    evalWord (f a) (f b) (f c) w = (f (evalWord a b c w).1, f (evalWord a b c w).2) := by
  rw [evalWord_eq_evalAB, evalWord_eq_evalAB]
  ext
  · simp
  · simp only [map_sub, map_mul, map_natCast, map_one, map_ofNat]

theorem isFree_map_of_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (a b c : R) :
    IsFree (f a) (f b) (f c) ↔ IsFree a b c := by
  unfold IsFree Function.Injective
  constructor <;> intro h w1 w2 hw
  · apply h
    rw [evalWord_map_ringHom, evalWord_map_ringHom, hw]
  · apply h
    rw [evalWord_map_ringHom, evalWord_map_ringHom] at hw
    exact Prod.ext (hf (congrArg Prod.fst hw)) (hf (congrArg Prod.snd hw))

theorem isFree_intCast_iff {K : Type*} [CommRing K] [CharZero K] (a b c : ℤ) :
    IsFree (a : K) (b : K) (c : K) ↔ IsFree a b c :=
  isFree_map_of_injective (Int.castRingHom K) Int.cast_injective a b c

theorem isFree_ratCast_iff {K : Type*} [Field K] [CharZero K] (a b c : ℚ) :
    IsFree (a : K) (b : K) (c : K) ↔ IsFree a b c :=
  isFree_map_of_injective (Rat.castHom K) Rat.cast_injective a b c

end Free236Machines
