/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

namespace Free236Machines

inductive Btn : Type where
  | b2 : Btn
  | b3 : Btn
  | b6 : Btn

def stepAB (N A B : Nat) : Btn → Nat × Nat × Nat
  | .b2 => (2 * N, 2 * A, 2 * B)
  | .b3 => (3 * N, 3 * A + 1, 3 * B)
  | .b6 => (6 * N, 6 * A, 6 * B + 1)

def evalABAux (acc : Nat × Nat × Nat) : List Btn → Nat × Nat × Nat
  | [] => acc
  | b :: bs => evalABAux (stepAB acc.1 acc.2.1 acc.2.2 b) bs

def evalAB (w : List Btn) : Nat × Nat × Nat :=
  evalABAux (1, 0, 0) w

def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b => if b == 0 then a else gcdFuel fuel b (a % b)

def Btn.slopeNat (btn : Btn) : ℕ :=
  Btn.casesOn (motive := fun _ => ℕ) btn 2 3 6

def Btn.slope {K : Type*} [CommRing K] (btn : Btn) : K :=
  Btn.casesOn (motive := fun _ => K) btn 2 3 6

def Btn.add {K : Type*} (a b c : K) (btn : Btn) : K :=
  Btn.casesOn (motive := fun _ => K) btn a b c

def press {K : Type*} [CommRing K] (a b c : K) (m : K × K) (btn : Btn) : K × K :=
  (btn.slope * m.1, btn.slope * m.2 + btn.add a b c)

def affineComp {K : Type*} [CommRing K] (m1 m2 : K × K) : K × K :=
  (m2.1 * m1.1, m2.1 * m1.2 + m2.2)

def evalWord {K : Type*} [CommRing K] (a b c : K) (w : List Btn) : K × K :=
  w.foldl (press a b c) (1, 0)

def applyBtn {K : Type*} [CommRing K] (a b c : K) (btn : Btn) (x : K) : K :=
  btn.slope * x + btn.add a b c

def applyWord {K : Type*} [CommRing K] (a b c : K) (w : List Btn) (x : K) : K :=
  w.foldl (fun y btn => applyBtn a b c btn y) x

def IsFree {K : Type*} [CommRing K] (a b c : K) : Prop :=
  Function.Injective (evalWord a b c)

def HasCollision {K : Type*} [CommRing K] (a b c : K) : Prop :=
  ∃ w1 w2 : List Btn, w1 ≠ w2 ∧ evalWord a b c w1 = evalWord a b c w2

def ratio {K : Type*} [Field K] (a b c : K) : K :=
  (5 * a - c) / (2 * a - b)

def IsKlarnerRatio {K : Type*} [Field K] (r : K) : Prop :=
  r = 3 / 2 ∨ r = 10 / 3 ∨ r = -5 / 4

def invBtn (a b c : ℚ) (btn : Btn) (y : ℚ) : ℚ :=
  (y - btn.add a b c) / btn.slope

def invWord (a b c : ℚ) : List Btn → ℚ → ℚ
  | [], y => y
  | btn :: bs, y => invBtn a b c btn (invWord a b c bs y)

def word108A : List Btn := [.b3, .b6, .b2, .b6, .b2, .b3]
def word108B : List Btn := [.b2, .b3, .b3, .b3, .b2, .b3, .b2, .b2]

def wordM29_23A : List Btn :=
  [.b2, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2]
def wordM29_23B : List Btn :=
  [.b3, .b6, .b6, .b6, .b2, .b2, .b2, .b2, .b2, .b6, .b3]

def wordM99_79A : List Btn :=
  [.b2, .b3, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b3, .b2, .b3, .b3, .b2, .b2, .b2, .b2]
def wordM99_79B : List Btn :=
  [.b3, .b6, .b6, .b6, .b6, .b2, .b3, .b3, .b2, .b6, .b6, .b3]

def wordM86_69A : List Btn :=
  [.b2, .b6, .b6, .b6, .b6, .b2, .b2, .b2, .b3, .b3, .b3, .b3, .b3, .b6]
def wordM86_69B : List Btn :=
  [.b6, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b6, .b6, .b6, .b2, .b2]

def word1353_904A : List Btn :=
  [.b2, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b2, .b2, .b2, .b2,
   .b3, .b2, .b3, .b2, .b2, .b2, .b2, .b2, .b2]
def word1353_904B : List Btn :=
  [.b6, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b6, .b3, .b3, .b2, .b6,
   .b2, .b2, .b3, .b3, .b2, .b3]

def word320_213A : List Btn :=
  [.b3, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b3, .b6,
   .b2, .b3, .b6, .b2, .b3, .b3, .b6]
def word320_213B : List Btn :=
  [.b6, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b6, .b2, .b2, .b2, .b2,
   .b2, .b2, .b2, .b2, .b6, .b2, .b2]

def word543_163A : List Btn :=
  [.b3, .b6, .b6, .b6, .b6, .b3, .b6, .b2, .b2, .b3, .b2, .b3, .b2, .b2,
   .b2, .b3, .b2, .b2]
def word543_163B : List Btn :=
  [.b6, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b3, .b3, .b6, .b3,
   .b3, .b6, .b3, .b6, .b3]

def wordM201_161A : List Btn :=
  [.b2, .b6, .b6, .b6, .b6, .b2, .b6, .b3, .b6, .b3, .b2, .b3, .b6, .b3, .b2, .b2]
def wordM201_161B : List Btn :=
  [.b6, .b3, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b2, .b2, .b2,
   .b2, .b2, .b6, .b2, .b2, .b3, .b3]

def countCoprimeRange (fuel q lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | c + 1, acc =>
    countCoprimeRange fuel q (lo + 1) c (if gcdFuel fuel lo q == 1 then acc + 1 else acc)

def countCoprimeRow (H q : ℕ) : ℕ :=
  let pos :=
    if H ≤ 30 then
      countCoprimeRange (H + 1) q 1 H 0
    else if H ≤ 60 then
      countCoprimeRange (H + 1) q 1 30 0 + countCoprimeRange (H + 1) q 31 (H - 30) 0
    else
      countCoprimeRange (H + 1) q 1 25 0 +
      countCoprimeRange (H + 1) q 26 25 0 +
      countCoprimeRange (H + 1) q 51 25 0 +
      countCoprimeRange (H + 1) q 76 (H - 75) 0
  (if q == 1 then 1 else 0) + 2 * pos

def countReducedBlock (H qLo : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => countCoprimeRow H qLo + countReducedBlock H (qLo + 1) c

def countReducedFinite (H : ℕ) : ℕ :=
  countReducedBlock H 1 H

def addQuad (x y : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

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

def countTriplesA (a : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let rec goB : ℕ → ℕ × ℕ × ℕ × ℕ
    | 0 => (0, 0, 0, 0)
    | b + 1 => addQuad (countTriplesAB a b) (goB b)
  goB 13

def countTriplesLe12 : ℕ × ℕ × ℕ × ℕ :=
  let rec goA : ℕ → ℕ × ℕ × ℕ × ℕ
    | 0 => (0, 0, 0, 0)
    | a + 1 => addQuad (countTriplesA a) (goA a)
  goA 13

-- Defs.lean (28 theorems)
theorem not_isFree_iff_hasCollision {K : Type*} [CommRing K] (a b c : K) :
    ¬ IsFree a b c ↔ HasCollision a b c := by sorry

theorem affineComp_assoc {K : Type*} [CommRing K] (m1 m2 m3 : K × K) :
    affineComp (affineComp m1 m2) m3 = affineComp m1 (affineComp m2 m3) := by sorry

theorem affineComp_one_right {K : Type*} [CommRing K] (m : K × K) :
    affineComp m (1, 0) = m := by sorry

theorem affineComp_one_left {K : Type*} [CommRing K] (m : K × K) :
    affineComp (1, 0) m = m := by sorry

theorem press_eq_affineComp {K : Type*} [CommRing K] (a b c : K) (m : K × K) (btn : Btn) :
    press a b c m btn = affineComp m (btn.slope, btn.add a b c) := by sorry

theorem evalWord_nil {K : Type*} [CommRing K] (a b c : K) :
    evalWord a b c [] = (1, 0) := by sorry

theorem evalWord_append {K : Type*} [CommRing K] (a b c : K) (w1 w2 : List Btn) :
    evalWord a b c (w1 ++ w2) = affineComp (evalWord a b c w1) (evalWord a b c w2) := by sorry

theorem evalWord_cons {K : Type*} [CommRing K] (a b c : K) (btn : Btn) (w : List Btn) :
    evalWord a b c (btn :: w) = affineComp (btn.slope, btn.add a b c) (evalWord a b c w) := by sorry

theorem evalWord_concat {K : Type*} [CommRing K] (a b c : K) (w : List Btn) (btn : Btn) :
    evalWord a b c (w ++ [btn]) = press a b c (evalWord a b c w) btn := by sorry

theorem applyWord_nil {K : Type*} [CommRing K] (a b c x : K) :
    applyWord a b c [] x = x := by sorry

theorem applyWord_cons {K : Type*} [CommRing K] (a b c : K) (btn : Btn) (w : List Btn) (x : K) :
    applyWord a b c (btn :: w) x = applyWord a b c w (applyBtn a b c btn x) := by sorry

theorem applyWord_append {K : Type*} [CommRing K] (a b c : K) (w1 w2 : List Btn) (x : K) :
    applyWord a b c (w1 ++ w2) x = applyWord a b c w2 (applyWord a b c w1 x) := by sorry

theorem applyWord_eq_evalWord {K : Type*} [CommRing K] (a b c : K) :
    ∀ (w : List Btn) (x : K),
      applyWord a b c w x = (evalWord a b c w).1 * x + (evalWord a b c w).2 := by sorry

theorem applyWord_eq_iff_evalWord_eq {K : Type*} [CommRing K] (a b c : K) (w1 w2 : List Btn) :
    applyWord a b c w1 = applyWord a b c w2 ↔ evalWord a b c w1 = evalWord a b c w2 := by sorry

theorem isFree_iff_applyWord_injective {K : Type*} [CommRing K] (a b c : K) :
    IsFree a b c ↔ Function.Injective (applyWord a b c) := by sorry

theorem evalAB_fst_pos (w : List Btn) : 0 < (evalAB w).1 := by sorry

theorem evalAB_fst_eq_one_iff (w : List Btn) : (evalAB w).1 = 1 ↔ w = [] := by sorry

theorem evalWord_eq_evalAB {K : Type*} [CommRing K] (a b c : K) (w : List Btn) :
    evalWord a b c w =
      (((evalAB w).1 : K),
        (((evalAB w).1 : K) - 1) * a -
          ((evalAB w).2.1 : K) * (2 * a - b) -
          ((evalAB w).2.2 : K) * (5 * a - c)) := by sorry

theorem evalWord_fst_eq_evalAB {K : Type*} [CommRing K] (a b c : K) (w : List Btn) :
    (evalWord a b c w).1 = ((evalAB w).1 : K) := by sorry

theorem evalWord_normalForm_eq_evalAB {K : Type*} [CommRing K] (q p : K) (w : List Btn) :
    evalWord (0 : K) (-q) (-p) w =
      (((evalAB w).1 : K),
        -(((evalAB w).2.1 : K) * q + ((evalAB w).2.2 : K) * p)) := by sorry

theorem evalWord_fst_ne_zero {K : Type*} [CommRing K] [CharZero K] (a b c : K) (w : List Btn) :
    (evalWord a b c w).1 ≠ 0 := by sorry

theorem btn_slope_ne_zero {K : Type*} [CommRing K] [CharZero K] (btn : Btn) :
    (btn.slope : K) ≠ 0 := by sorry

theorem evalWord_left_cancel {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (a b c : K) (btn : Btn) (w1 w2 : List Btn) :
    evalWord a b c (btn :: w1) = evalWord a b c (btn :: w2) ↔
      evalWord a b c w1 = evalWord a b c w2 := by sorry

theorem evalWord_right_cancel {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (a b c : K) (btn : Btn) (w1 w2 : List Btn) :
    evalWord a b c (w1 ++ [btn]) = evalWord a b c (w2 ++ [btn]) ↔
      evalWord a b c w1 = evalWord a b c w2 := by sorry

theorem evalWord_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b c : R) (w : List Btn) :
    evalWord (f a) (f b) (f c) w = (f (evalWord a b c w).1, f (evalWord a b c w).2) := by sorry

theorem isFree_map_of_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (a b c : R) :
    IsFree (f a) (f b) (f c) ↔ IsFree a b c := by sorry

theorem isFree_intCast_iff {K : Type*} [CommRing K] [CharZero K] (a b c : ℤ) :
    IsFree (a : K) (b : K) (c : K) ↔ IsFree a b c := by sorry

theorem isFree_ratCast_iff {K : Type*} [Field K] [CharZero K] (a b c : ℚ) :
    IsFree (a : K) (b : K) (c : K) ↔ IsFree a b c := by sorry

-- Conjugacy.lean (19 theorems)
theorem evalWord_b2_b3_eq_b3_b2_iff {K : Type*} [CommRing K] (a b c : K) :
    evalWord a b c [.b2, .b3] = evalWord a b c [.b3, .b2] ↔ 2 * a = b := by sorry

theorem not_isFree_of_two_mul_eq {K : Type*} [CommRing K] (a b c : K) (h : 2 * a = b) :
    ¬ IsFree a b c := by sorry

theorem commute_all_of_degenerate_zero {K : Type*} [CommRing K] (a b c : K)
    (hb : 2 * a = b) (hc : 5 * a = c) (btn1 btn2 : Btn) :
    evalWord a b c [btn1, btn2] = evalWord a b c [btn2, btn1] := by sorry

theorem evalWord_conj {K : Type*} [CommRing K] (u μ a b c : K) (w : List Btn) :
    evalWord (u * a + μ) (u * b + 2 * μ) (u * c + 5 * μ) w =
      ((evalWord a b c w).1, u * (evalWord a b c w).2 + ((evalWord a b c w).1 - 1) * μ) := by sorry

theorem applyWord_conj {K : Type*} [CommRing K] (u μ a b c : K) (w : List Btn) (x : K) :
    applyWord (u * a + μ) (u * b + 2 * μ) (u * c + 5 * μ) w (u * x - μ) =
      u * applyWord a b c w x - μ := by sorry

theorem denom_conj {K : Type*} [CommRing K] (u μ a b : K) :
    2 * (u * a + μ) - (u * b + 2 * μ) = u * (2 * a - b) := by sorry

theorem numer_conj {K : Type*} [CommRing K] (u μ a c : K) :
    5 * (u * a + μ) - (u * c + 5 * μ) = u * (5 * a - c) := by sorry

theorem ratio_conj {K : Type*} [Field K] (u μ a b c : K) (hu : u ≠ 0) :
    ratio (u * a + μ) (u * b + 2 * μ) (u * c + 5 * μ) = ratio a b c := by sorry

theorem isFree_conj_iff {K : Type*} [Field K] (u μ a b c : K) (hu : u ≠ 0) :
    IsFree (u * a + μ) (u * b + 2 * μ) (u * c + 5 * μ) ↔ IsFree a b c := by sorry

theorem eq_conj_canonical {K : Type*} [Field K] (a b c : K) (hnd : 2 * a ≠ b) :
    a = (2 * a - b) * 0 + a ∧
    b = (2 * a - b) * (-1) + 2 * a ∧
    c = (2 * a - b) * (-(ratio a b c)) + 5 * a := by sorry

theorem isFree_iff_canonical {K : Type*} [Field K] (a b c : K) (hnd : 2 * a ≠ b) :
    IsFree a b c ↔ IsFree (0 : K) (-1) (-(ratio a b c)) := by sorry

theorem exists_conj_of_ratio_eq {K : Type*} [Field K] (a b c a' b' c' : K)
    (hnd : 2 * a ≠ b) (hnd' : 2 * a' ≠ b') (hr : ratio a b c = ratio a' b' c') :
    ∃ u μ : K, u ≠ 0 ∧
      a' = u * a + μ ∧ b' = u * b + 2 * μ ∧ c' = u * c + 5 * μ := by sorry

theorem isFree_iff_of_ratio_eq {K : Type*} [Field K] (a b c a' b' c' : K)
    (hnd : 2 * a ≠ b) (hnd' : 2 * a' ≠ b') (hr : ratio a b c = ratio a' b' c') :
    IsFree a b c ↔ IsFree a' b' c' := by sorry

theorem ratio_normalForm {K : Type*} [Field K] (q p : K) (hq : q ≠ 0) :
    ratio (0 : K) (-q) (-p) = p / q := by sorry

theorem isFree_iff_normalForm_int {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p : ℤ) (q : ℕ) (hq : q ≠ 0)
    (hnd : 2 * a ≠ b) (hr : ratio a b c = (p : K) / (q : K)) :
    IsFree a b c ↔ IsFree (0 : ℤ) (-(q : ℤ)) (-p) := by sorry

theorem collision_b6_b2_b3_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) :
    evalWord a b c [.b6] = evalWord a b c [.b2, .b3] ↔ ratio a b c = 1 := by sorry

theorem collision_b6_b3_b2_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) :
    evalWord a b c [.b6] = evalWord a b c [.b3, .b2] ↔ ratio a b c = 2 := by sorry

theorem collision_b2_b6_b6_b2_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) :
    evalWord a b c [.b2, .b6] = evalWord a b c [.b6, .b2] ↔ ratio a b c = 0 := by sorry

theorem collision_b3_b6_b6_b3_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) :
    evalWord a b c [.b3, .b6] = evalWord a b c [.b6, .b3] ↔ ratio a b c = 5 / 2 := by sorry

-- Klarner.lean (17 theorems)
theorem applyBtn_invBtn (a b c : ℚ) (btn : Btn) (y : ℚ) :
    applyBtn a b c btn (invBtn a b c btn y) = y := by sorry

theorem invBtn_applyBtn (a b c : ℚ) (btn : Btn) (x : ℚ) :
    invBtn a b c btn (applyBtn a b c btn x) = x := by sorry

theorem applyWord_invWord (a b c : ℚ) :
    ∀ (w : List Btn) (y : ℚ), applyWord a b c w (invWord a b c w y) = y := by sorry

theorem invWord_applyWord (a b c : ℚ) :
    ∀ (w : List Btn) (x : ℚ), invWord a b c w (applyWord a b c w x) = x := by sorry

theorem invWord_eq_of_evalWord_eq (a b c : ℚ) (w1 w2 : List Btn) (y : ℚ)
    (h : evalWord a b c w1 = evalWord a b c w2) :
    invWord a b c w1 y = invWord a b c w2 y := by sorry

theorem isFree_of_open_ping_pong (a b c lo hi : ℚ) (hlo : lo < hi)
    (hmaps : ∀ btn : Btn, ∀ y, lo < y → y < hi →
      lo < invBtn a b c btn y ∧ invBtn a b c btn y < hi)
    (hdisj : ∀ btn1 btn2 : Btn, btn1 ≠ btn2 → ∀ y1 y2,
      lo < y1 → y1 < hi → lo < y2 → y2 < hi →
      invBtn a b c btn1 y1 ≠ invBtn a b c btn2 y2) :
    IsFree a b c := by sorry

theorem isFree_klarner_0_2_3_rat : IsFree (0 : ℚ) 2 3 := by sorry

theorem isFree_klarner_0_3_10_rat : IsFree (0 : ℚ) 3 10 := by sorry

theorem isFree_klarner_2_0_15_rat : IsFree (2 : ℚ) 0 15 := by sorry

theorem klarner_isFree {K : Type*} [Field K] [CharZero K] (a b c : K)
    (hnd : 2 * a ≠ b) (hr : IsKlarnerRatio (ratio a b c)) :
    IsFree a b c := by sorry

theorem klarner_six_ratios {K : Type*} [Field K] [CharZero K] :
    ratio (0 : K) 2 3 = 3 / 2 ∧
    ratio (1 : K) 0 2 = 3 / 2 ∧
    ratio (0 : K) 3 10 = 10 / 3 ∧
    ratio (2 : K) 1 0 = 10 / 3 ∧
    ratio (2 : K) 0 15 = -5 / 4 ∧
    ratio (1 : K) 6 0 = -5 / 4 := by sorry

theorem klarner_six_all_free {K : Type*} [Field K] [CharZero K] :
    IsFree (0 : K) 2 3 ∧
    IsFree (1 : K) 0 2 ∧
    IsFree (0 : K) 3 10 ∧
    IsFree (2 : K) 1 0 ∧
    IsFree (2 : K) 0 15 ∧
    IsFree (1 : K) 6 0 := by sorry

theorem six_stick_orders_ratios :
    ratio (0 : ℚ) (-3 / 2) (-5) = 10 / 3 ∧
    ratio (0 : ℚ) (-2) (-3) = 3 / 2 ∧
    ratio (-2 / 3 : ℚ) 0 (-5) = -5 / 4 ∧
    ratio (-1 : ℚ) 0 (-2) = 3 / 2 ∧
    ratio (-1 / 3 : ℚ) (-2) 0 = -5 / 4 ∧
    ratio (-1 : ℚ) (-1 / 2) 0 = 10 / 3 := by sorry

theorem stick_cut_0_2_3 :
    (invBtn 0 2 3 .b3 (-1) = -1 ∧ invBtn 0 2 3 .b3 0 = -2 / 3) ∧
    (invBtn 0 2 3 .b6 (-1) = -2 / 3 ∧ invBtn 0 2 3 .b6 0 = -1 / 2) ∧
    (invBtn 0 2 3 .b2 (-1) = -1 / 2 ∧ invBtn 0 2 3 .b2 0 = 0) := by sorry

theorem evalAB_injective : Function.Injective evalAB := by sorry

theorem collision_fixes_unique_ratio {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) (w1 w2 : List Btn)
    (hne : w1 ≠ w2) (heq : evalWord a b c w1 = evalWord a b c w2) :
    ((evalAB w1).2.2 : ℤ) ≠ ((evalAB w2).2.2 : ℤ) ∧
    ratio a b c =
      (((evalAB w2).2.1 : ℤ) - ((evalAB w1).2.1 : ℤ) : K) /
        (((evalAB w1).2.2 : ℤ) - ((evalAB w2).2.2 : ℤ) : K) := by sorry

theorem irrational_ratio_isFree (a b c : ℝ) (hnd : 2 * a ≠ b)
    (hirr : Irrational (ratio a b c)) :
    IsFree a b c := by sorry

-- Examples.lean (14 theorems)
theorem example_1_1_1_ratio {K : Type*} [Field K] [CharZero K] :
    ratio (1 : K) 1 1 = 4 := by sorry

theorem example_1_1_1_collision {K : Type*} [CommRing K] :
    evalWord (1 : K) 1 1 [.b2, .b6] = (12, 7) ∧
    evalWord (1 : K) 1 1 [.b3, .b2, .b2] = (12, 7) := by sorry

theorem example_1_1_1_orbit_one {K : Type*} [CommRing K] :
    applyWord (1 : K) 1 1 [.b2, .b6] 1 = 19 ∧
    applyWord (1 : K) 1 1 [.b3, .b2, .b2] 1 = 19 := by sorry

theorem example_1_1_1_not_isFree {K : Type*} [CommRing K] :
    ¬ IsFree (1 : K) 1 1 := by sorry

theorem example_1_1_1_mult12_table {K : Type*} [CommRing K] :
    evalWord (1 : K) 1 1 [.b2, .b6] = (12, 7) ∧
    evalWord (1 : K) 1 1 [.b6, .b2] = (12, 3) ∧
    evalWord (1 : K) 1 1 [.b2, .b2, .b3] = (12, 10) ∧
    evalWord (1 : K) 1 1 [.b2, .b3, .b2] = (12, 9) ∧
    evalWord (1 : K) 1 1 [.b3, .b2, .b2] = (12, 7) := by sorry

theorem example_1_1_1_stick_collision :
    (invWord 1 1 1 [.b2, .b6] (-1) = -2 / 3 ∧
     invWord 1 1 1 [.b2, .b6] (-1 / 5) = -3 / 5) ∧
    (invWord 1 1 1 [.b3, .b2, .b2] (-1) = -2 / 3 ∧
     invWord 1 1 1 [.b3, .b2, .b2] (-1 / 5) = -3 / 5) := by sorry

theorem example_1_1_1_minimal_mult12 (w1 w2 : List Btn)
    (hlt : (evalAB w1).1 < 12)
    (heq : evalWord (1 : ℤ) 1 1 w1 = evalWord (1 : ℤ) 1 1 w2) :
    w1 = w2 := by sorry

theorem example_1_0_8_ratio {K : Type*} [Field K] [CharZero K] :
    ratio (1 : K) 0 8 = -3 / 2 := by sorry

theorem example_1_0_8_collision {K : Type*} [CommRing K] :
    evalWord (1 : K) 0 8 word108A = (1296, 663) ∧
    evalWord (1 : K) 0 8 word108B = (1296, 663) := by sorry

theorem example_1_0_8_orbit_one {K : Type*} [CommRing K] :
    applyWord (1 : K) 0 8 word108A 1 = 1959 ∧
    applyWord (1 : K) 0 8 word108B 1 = 1959 := by sorry

theorem example_1_0_8_not_isFree {K : Type*} [CommRing K] :
    ¬ IsFree (1 : K) 0 8 := by sorry

theorem extremal_height30_collision :
    wordM29_23A.length = 15 ∧
    wordM29_23B.length = 11 ∧
    wordM29_23A ≠ wordM29_23B ∧
    (evalWord (0 : ℤ) (-23) 29 wordM29_23A).1 = 373248 ∧
    evalWord (0 : ℤ) (-23) 29 wordM29_23A = evalWord (0 : ℤ) (-23) 29 wordM29_23B := by sorry

theorem extremal_height100_longest_collision :
    wordM99_79A.length = 18 ∧
    wordM99_79B.length = 12 ∧
    wordM99_79A ≠ wordM99_79B ∧
    (evalWord (0 : ℤ) (-79) 99 wordM99_79A).1 = 15116544 ∧
    evalWord (0 : ℤ) (-79) 99 wordM99_79A = evalWord (0 : ℤ) (-79) 99 wordM99_79B := by sorry

theorem extremal_height100_max_mult_collision :
    wordM86_69A ≠ wordM86_69B ∧
    (evalWord (0 : ℤ) (-69) 86 wordM86_69A).1 = 30233088 ∧
    evalWord (0 : ℤ) (-69) 86 wordM86_69A = evalWord (0 : ℤ) (-69) 86 wordM86_69B := by sorry

-- CensusHeight100.lean (7 mathematical theorems)
theorem height100_coprime_not_isFree (p : ℤ) (q : ℕ)
    (hq1 : 1 ≤ q) (hq100 : q ≤ 100) (hp1 : -100 ≤ p) (hp2 : p ≤ 100)
    (hgcd : Nat.gcd p.natAbs q = 1)
    (h32 : ¬ (p = 3 ∧ q = 2))
    (h103 : ¬ (p = 10 ∧ q = 3))
    (hm54 : ¬ (p = -5 ∧ q = 4)) :
    ¬ IsFree (0 : ℤ) (-(q : ℤ)) (-p) := by sorry

theorem height100_all_collide (p : ℤ) (q : ℕ)
    (hq1 : 1 ≤ q) (hq100 : q ≤ 100) (hp1 : -100 ≤ p) (hp2 : p ≤ 100)
    (h32 : (p : ℚ) / (q : ℚ) ≠ 3 / 2)
    (h103 : (p : ℚ) / (q : ℚ) ≠ 10 / 3)
    (hm54 : (p : ℚ) / (q : ℚ) ≠ -5 / 4) :
    ¬ IsFree (0 : ℚ) (-(q : ℚ)) (-(p : ℚ)) := by sorry

theorem height100_classification {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p : ℤ) (q : ℕ)
    (hq1 : 1 ≤ q) (hq100 : q ≤ 100) (hp1 : -100 ≤ p) (hp2 : p ≤ 100)
    (hnd : 2 * a ≠ b) (hr : ratio a b c = (p : K) / (q : K)) :
    IsFree a b c ↔ IsKlarnerRatio (ratio a b c) := by sorry

theorem isFree_int_iff_of_bounds {K : Type*} [Field K] [CharZero K]
    (a b c : ℤ) (h1 : |5 * a - c| ≤ 100) (h2 : |2 * a - b| ≤ 100) :
    IsFree (a : K) (b : K) (c : K) ↔
      (2 * a ≠ b) ∧
        (2 * (5 * a - c) = 3 * (2 * a - b) ∨
         3 * (5 * a - c) = 10 * (2 * a - b) ∨
         4 * (5 * a - c) = -5 * (2 * a - b)) := by sorry

theorem int_triples_le_12_iff {K : Type*} [Field K] [CharZero K]
    (a b c : ℕ) (ha : a ≤ 12) (hb : b ≤ 12) (hc : c ≤ 12) :
    IsFree (a : K) (b : K) (c : K) ↔
      (2 * (a : ℤ) ≠ b) ∧
        (2 * (5 * (a : ℤ) - c) = 3 * (2 * (a : ℤ) - b) ∨
         3 * (5 * (a : ℤ) - c) = 10 * (2 * (a : ℤ) - b) ∨
         4 * (5 * (a : ℤ) - c) = -5 * (2 * (a : ℤ) - b)) := by sorry

theorem exact_reduced_ratio_counts :
    countReducedFinite 30 = 1111 ∧
    countReducedFinite 60 = 4407 ∧
    countReducedFinite 100 = 12175 := by sorry

theorem exact_triples_le_12_counts :
    countTriplesLe12 = (3, 88, 37, 2069) := by sorry

-- Main.lean (5 theorems)
theorem main_ratio_decides_freeness {K : Type*} [Field K]
    (a b c a' b' c' : K)
    (hnd : 2 * a ≠ b) (hnd' : 2 * a' ≠ b')
    (hr : ratio a b c = ratio a' b' c') :
    IsFree a b c ↔ IsFree a' b' c' := by sorry

theorem main_klarner_sufficiency {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) (hr : IsKlarnerRatio (ratio a b c)) :
    IsFree a b c := by sorry

theorem main_irrational_ratio_free (a b c : ℝ)
    (hnd : 2 * a ≠ b) (hirr : Irrational (ratio a b c)) :
    IsFree a b c := by sorry

theorem main_height100_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p : ℤ) (q : ℕ)
    (hq1 : 1 ≤ q) (hq100 : q ≤ 100) (hp1 : -100 ≤ p) (hp2 : p ≤ 100)
    (hnd : 2 * a ≠ b) (hr : ratio a b c = (p : K) / (q : K)) :
    IsFree a b c ↔ IsKlarnerRatio (ratio a b c) := by sorry

theorem main_int_triples_le_12_iff {K : Type*} [Field K] [CharZero K]
    (a b c : ℕ) (ha : a ≤ 12) (hb : b ≤ 12) (hc : c ≤ 12) :
    IsFree (a : K) (b : K) (c : K) ↔
      (2 * (a : ℤ) ≠ b) ∧
        (2 * (5 * (a : ℤ) - c) = 3 * (2 * (a : ℤ) - b) ∨
         3 * (5 * (a : ℤ) - c) = 10 * (2 * (a : ℤ) - b) ∨
         4 * (5 * (a : ℤ) - c) = -5 * (2 * (a : ℤ) - b)) := by sorry

-- Draft2.lean (22 theorems)
theorem degenerate_conj_zero {K : Type*} [CommRing K] (a b c : K)
    (hb : 2 * a = b) (hc : 5 * a = c) :
    a = 1 * 0 + a ∧ b = 1 * 0 + 2 * a ∧ c = 1 * 0 + 5 * a := by sorry

theorem eq_conj_inf_canonical {K : Type*} [CommRing K] (a b c : K)
    (hb : 2 * a = b) (hc : 5 * a ≠ c) :
    c - 5 * a ≠ 0 ∧
    a = (c - 5 * a) * 0 + a ∧
    b = (c - 5 * a) * 0 + 2 * a ∧
    c = (c - 5 * a) * 1 + 5 * a := by sorry

theorem ratio_pos_normalForm {K : Type*} [Field K] (q p : K) (hq : q ≠ 0) :
    ratio (0 : K) q p = p / q := by sorry

theorem eq_conj_pos_canonical {K : Type*} [Field K] (a b c : K) (hnd : 2 * a ≠ b) :
    b - 2 * a ≠ 0 ∧
    a = (b - 2 * a) * 0 + a ∧
    b = (b - 2 * a) * 1 + 2 * a ∧
    c = (b - 2 * a) * ratio a b c + 5 * a := by sorry

theorem isFree_iff_pos_normalForm_int {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p : ℤ) (q : ℕ) (hq : q ≠ 0)
    (hnd : 2 * a ≠ b) (hr : ratio a b c = (p : K) / (q : K)) :
    IsFree a b c ↔ IsFree (0 : ℤ) (q : ℤ) p := by sorry

theorem evalAB_cons_fst (btn : Btn) (w : List Btn) :
    (evalAB (btn :: w)).1 = btn.slopeNat * (evalAB w).1 := by sorry

theorem evalAB_concat_fst (w : List Btn) (btn : Btn) :
    (evalAB (w ++ [btn])).1 = btn.slopeNat * (evalAB w).1 := by sorry

theorem short_word_collision_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hnd : 2 * a ≠ b) :
    (∃ w1 w2 : List Btn, w1.length ≤ 2 ∧ w2.length ≤ 2 ∧
      w1 ≠ w2 ∧ evalWord a b c w1 = evalWord a b c w2) ↔
    ratio a b c = 0 ∨ ratio a b c = 1 ∨ ratio a b c = 2 ∨ ratio a b c = 5 / 2 := by sorry

theorem minimal_collision_distinct_ends {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (a b c : K) (w1 w2 : List Btn)
    (hne : w1 ≠ w2) (heq : evalWord a b c w1 = evalWord a b c w2)
    (hmin : ∀ u1 u2 : List Btn, u1 ≠ u2 → evalWord a b c u1 = evalWord a b c u2 →
      (evalAB w1).1 ≤ (evalAB u1).1) :
    w1 ≠ [] ∧ w2 ≠ [] ∧ w1.head? ≠ w2.head? ∧ w1.getLast? ≠ w2.getLast? := by sorry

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
     invBtn (-1 / 3) (-2) 0 .b3 0 = 2 / 3 ∧ invBtn (-1 / 3) (-2) 0 .b3 1 = 1) := by sorry

theorem stick_overlap_1_1_1 :
    (invBtn 1 1 1 .b2 (-1) = -1 ∧ invBtn 1 1 1 .b2 (-1 / 5) = -3 / 5) ∧
    (invBtn 1 1 1 .b3 (-1) = -2 / 3 ∧ invBtn 1 1 1 .b3 (-1 / 5) = -2 / 5) ∧
    (invBtn 1 1 1 .b6 (-1) = -1 / 3 ∧ invBtn 1 1 1 .b6 (-1 / 5) = -1 / 5) := by sorry

theorem extremal_height100_max_mult_lengths :
    wordM86_69A.length = 14 ∧ wordM86_69B.length = 15 := by sorry

theorem extremal_random400_collision :
    word1353_904A.length = 23 ∧
    word1353_904B.length = 20 ∧
    word1353_904A ≠ word1353_904B ∧
    (evalWord (0 : ℤ) (-904) (-1353) word1353_904A).1 = 214990848 ∧
    evalWord (0 : ℤ) (-904) (-1353) word1353_904A =
      evalWord (0 : ℤ) (-904) (-1353) word1353_904B := by sorry

theorem extremal_near_3_2_collision :
    word320_213A.length = 21 ∧
    word320_213B.length = 21 ∧
    word320_213A ≠ word320_213B ∧
    (evalWord (0 : ℤ) (-213) (-320) word320_213A).1 = 429981696 ∧
    evalWord (0 : ℤ) (-213) (-320) word320_213A =
      evalWord (0 : ℤ) (-213) (-320) word320_213B := by sorry

theorem extremal_near_10_3_collision :
    word543_163A.length = 18 ∧
    word543_163B.length = 19 ∧
    word543_163A ≠ word543_163B ∧
    (evalWord (0 : ℤ) (-163) (-543) word543_163A).1 = 483729408 ∧
    evalWord (0 : ℤ) (-163) (-543) word543_163A =
      evalWord (0 : ℤ) (-163) (-543) word543_163B := by sorry

theorem extremal_near_m5_4_collision :
    wordM201_161A.length = 16 ∧
    wordM201_161B.length = 21 ∧
    wordM201_161A ≠ wordM201_161B ∧
    (evalWord (0 : ℤ) (-161) 201 wordM201_161A).1 = 725594112 ∧
    evalWord (0 : ℤ) (-161) 201 wordM201_161A =
      evalWord (0 : ℤ) (-161) 201 wordM201_161B := by sorry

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
      (IsFree a b c ↔ IsFree (0 : ℤ) (q : ℤ) p)) := by sorry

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
     (invBtn 0 2 3 .b2 (-1) = -1 / 2 ∧ invBtn 0 2 3 .b2 0 = 0)) := by sorry

theorem thm_irrational_complete {K : Type*} [Field K] [CharZero K] :
    Function.Injective evalAB ∧
    (∀ (a b c : K), 2 * a ≠ b → ∀ w1 w2 : List Btn, w1 ≠ w2 →
      evalWord a b c w1 = evalWord a b c w2 →
      ((evalAB w1).2.2 : ℤ) ≠ ((evalAB w2).2.2 : ℤ) ∧
      ratio a b c =
        (((evalAB w2).2.1 : ℤ) - ((evalAB w1).2.1 : ℤ) : K) /
          (((evalAB w1).2.2 : ℤ) - ((evalAB w2).2.2 : ℤ) : K)) ∧
    (∀ (a b c : ℝ), 2 * a ≠ b → Irrational (ratio a b c) → IsFree a b c) := by sorry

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
      w1 ≠ [] ∧ w2 ≠ [] ∧ w1.head? ≠ w2.head? ∧ w1.getLast? ≠ w2.getLast?) := by sorry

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
    (countTriplesLe12 = (3, 88, 37, 2069)) := by sorry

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
     evalWord (0 : ℤ) (-161) 201 wordM201_161A = evalWord (0 : ℤ) (-161) 201 wordM201_161B) := by sorry

end Free236Machines
