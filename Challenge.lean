/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Palomar Challenge: Free 2-3-6 Affine Button Machines

Statements for comparison. Three buttons act on a characteristic-zero field
`K` by `x ↦ 2x + a`, `x ↦ 3x + b` and `x ↦ 6x + c`. A word of buttons,
pressed left to right, builds an affine map `x ↦ N x + T`; the parameters
`(a, b, c)` are free when distinct words always build distinct maps. The
ratio `r = (5a - c) / (2a - b)` governs freeness.

Definitions:
* `Btn`, `Btn.slope`, `Btn.add`, `press`, `evalWord`, `applyBtn`,
  `applyWord`: the buttons, one press, a word's affine map and its action.
* `IsFree a b c`: `evalWord a b c` is injective on button words.
* `ratio a b c = (5a - c) / (2a - b)` and `IsKlarnerRatio r`:
  `r ∈ {3/2, 10/3, -5/4}`.
* `stepAB`, `evalABAux`, `evalAB`: the natural-number invariants `(N, A, B)`
  of a word.
* `invBtn`, `invWord`: backward contractions over `ℚ`.
* `gcdFuel`, `countCoprimeRange`, `countCoprimeRow`, `countReducedBlock`,
  `countReducedFinite`: the count of reduced finite ratios of height at most
  `H`.
* `addQuad`, `countTriplesAB`, `countTriplesA`, `countTriplesLe12`: the
  census of integer triples `0 ≤ a, b, c ≤ 12`.
* `word108A` … `wordM201_161B`: the explicit collision words.

Statements (seven numbered results of the companion paper):
1. `thm_conjugacy_complete` (Theorem 1): the degenerate case and the ratio
   as a complete affine-conjugacy invariant.
2. `thm_klarner_complete` (Theorem 2): Klarner sufficiency, the six Klarner
   triples, and the interval tilings.
3. `thm_irrational_complete` (Theorem 3): `evalAB` is injective, a collision with `2a ≠ b`
   fixes the ratio, and an irrational ratio over `ℝ` gives freeness.
4. `prop_short_loci_complete` (Proposition 4): collisions between words of
   length at most two, and the distinct ends of a minimal collision.
5. `main_height100_iff` (Theorem 5): every ratio `p/q` with `1 ≤ q ≤ 100`
   and `|p| ≤ 100` gives freeness exactly at the three Klarner ratios.
6. `prop_int_cube_counts_complete` (Proposition 6): bounded integer triples
   and the verified counts.
7. `prop_witnesses_complete` (Proposition 7): worked examples and explicit
   certified collision witnesses (Lean proves collision pairs, lengths, and
   common multipliers; multiplier minimality is formalized only for `r = 4`,
   while census/sample rankings reside in companion external searches).
-/

@[expose] public section

namespace Free236Machines


/-- The three button labels of a 2-3-6 affine button machine:
`b2` (`x ↦ 2x + a`), `b3` (`x ↦ 3x + b`), and `b6` (`x ↦ 6x + c`). -/
inductive Btn : Type where
  | b2 : Btn
  | b3 : Btn
  | b6 : Btn
  deriving DecidableEq, Repr, BEq

/-- One-step update of `(N, A, B)` where at `(a, b, c) = (0, -q, -p)` the machine
is `x ↦ N * x - (A * q + B * p)`. The three arguments of `Btn.casesOn` are the
`b2`, `b3` and `b6` cases. -/
def stepAB (N A B : Nat) (b : Btn) : Nat × Nat × Nat :=
  b.casesOn (motive := fun _ => Nat × Nat × Nat)
    (2 * N, 2 * A, 2 * B) (3 * N, 3 * A + 1, 3 * B) (6 * N, 6 * A, 6 * B + 1)

/-- Accumulator-form evaluation of `(N, A, B)` for a button word pressed left to right. -/
def evalABAux (acc : Nat × Nat × Nat) : List Btn → Nat × Nat × Nat
  | [] => acc
  | b :: bs => evalABAux (stepAB acc.1 acc.2.1 acc.2.2 b) bs

/-- Exact natural-number invariants `(N, A, B)` of a word `w`, satisfying
`evalWord (0 : K) (-q) (-p) w = (N, -(A * q + B * p))` in every commutative ring `K`. -/
def evalAB (w : List Btn) : Nat × Nat × Nat :=
  evalABAux (1, 0, 0) w

/-- Natural-number slope of a button: `2`, `3`, or `6`. Unused below; it fixes the
auxiliary matcher name for `Btn.slope` and `Btn.add`. -/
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

/-- The conjugacy invariant ratio `r = (5a - c) / (2a - b)` for non-degenerate `(a, b, c)`. -/
def ratio {K : Type*} [Field K] (a b c : K) : K :=
  (5 * a - c) / (2 * a - b)

/-- Klarner's three free ratios: `3/2`, `10/3`, and `-5/4`. -/
def IsKlarnerRatio {K : Type*} [Field K] (r : K) : Prop :=
  r = 3 / 2 ∨ r = 10 / 3 ∨ r = -5 / 4

/-- Fueled Euclidean GCD for fast pure-kernel reduction without `WellFounded.fix`. -/
def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b => if b == 0 then a else gcdFuel fuel b (a % b)

/-- Backward contraction corresponding to button `btn` for parameters `(a, b, c)` over `ℚ`:
`y ↦ (y - add_btn) / slope_btn`. -/
def invBtn (a b c : ℚ) (btn : Btn) (y : ℚ) : ℚ :=
  (y - btn.add a b c) / btn.slope

/-- Backward contraction of a word `w` pressed left to right:
undoes `w` from right to left so `invWord a b c (btn :: rest) y = invBtn a b c btn (invWord a b c rest y)`. -/
def invWord (a b c : ℚ) : List Btn → ℚ → ℚ
  | [], y => y
  | btn :: bs, y => invBtn a b c btn (invWord a b c bs y)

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

/-- Counts all distinct reduced finite ratios `p/q` with `1 ≤ q ≤ H`, `|p| ≤ H`. -/
def countReducedFinite (H : ℕ) : ℕ :=
  countReducedBlock H 1 H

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

def word108A : List Btn := [.b3, .b6, .b2, .b6, .b2, .b3]

def word108B : List Btn := [.b2, .b3, .b3, .b3, .b2, .b3, .b2, .b2]

/-- Certified collision witness at `r = -29/23` (word lengths `15, 11`, common multiplier `M = 373,248`; height-30 longest-word ranking and minimality external). -/
def wordM29_23A : List Btn :=
  [.b2, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2]

def wordM29_23B : List Btn :=
  [.b3, .b6, .b6, .b6, .b2, .b2, .b2, .b2, .b2, .b6, .b3]

/-- Certified collision witness at `r = -99/79` (word lengths `18, 12`, common multiplier `M = 15,116,544`; ranked longest in the companion external height-100 search). -/
def wordM99_79A : List Btn :=
  [.b2, .b3, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b3, .b2, .b3, .b3, .b2, .b2, .b2, .b2]

def wordM99_79B : List Btn :=
  [.b3, .b6, .b6, .b6, .b6, .b2, .b3, .b3, .b2, .b6, .b6, .b3]

/-- Certified collision witness at `r = -86/69` (word lengths `14, 15`, common multiplier `M = 30,233,088`, giving an upper bound on least multiplier; census extremality is external). -/
def wordM86_69A : List Btn :=
  [.b2, .b6, .b6, .b6, .b6, .b2, .b2, .b2, .b3, .b3, .b3, .b3, .b3, .b6]

def wordM86_69B : List Btn :=
  [.b6, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b6, .b6, .b6, .b2, .b2]

/-- Certified collision witness at `r = 1353/904` (word lengths `23, 20`, common multiplier
`M = 214,990,848`; sample ranking among 400 random ratios is external). -/
def word1353_904A : List Btn :=
  [.b2, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b2, .b2, .b2, .b2,
   .b3, .b2, .b3, .b2, .b2, .b2, .b2, .b2, .b2]

def word1353_904B : List Btn :=
  [.b6, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b6, .b3, .b3, .b2, .b6,
   .b2, .b2, .b3, .b3, .b2, .b3]

/-- Certified collision witness at `r = 320/213` (near free pole `3/2`; lengths `21, 21`,
`M = 429,981,696`). -/
def word320_213A : List Btn :=
  [.b3, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b3, .b6,
   .b2, .b3, .b6, .b2, .b3, .b3, .b6]

def word320_213B : List Btn :=
  [.b6, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b6, .b2, .b2, .b2, .b2,
   .b2, .b2, .b2, .b2, .b6, .b2, .b2]

/-- Certified collision witness at `r = 543/163` (near free pole `10/3`; word lengths `18, 19`,
common multiplier `M = 483,729,408`). -/
def word543_163A : List Btn :=
  [.b3, .b6, .b6, .b6, .b6, .b3, .b6, .b2, .b2, .b3, .b2, .b3, .b2, .b2,
   .b2, .b3, .b2, .b2]

def word543_163B : List Btn :=
  [.b6, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b2, .b3, .b3, .b6, .b3,
   .b3, .b6, .b3, .b6, .b3]

/-- Certified collision witness at `r = -201/161` (near free pole `-5/4`; lengths `16, 21`,
`M = 725,594,112`). -/
def wordM201_161A : List Btn :=
  [.b2, .b6, .b6, .b6, .b6, .b2, .b6, .b3, .b6, .b3, .b2, .b3, .b6, .b3, .b2, .b2]

def wordM201_161B : List Btn :=
  [.b6, .b3, .b3, .b3, .b3, .b3, .b3, .b3, .b2, .b2, .b2, .b2, .b2, .b2,
   .b2, .b2, .b6, .b2, .b2, .b3, .b3]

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
  sorry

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
     (invBtn 0 2 3 .b2 (-1) = -1 / 2 ∧ invBtn 0 2 3 .b2 0 = 0)) := by
  sorry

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
    (∀ (a b c : ℝ), 2 * a ≠ b → Irrational (ratio a b c) → IsFree a b c) := by
  sorry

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
  sorry

/-- **Theorem 5 (Full Height-100 Rational Classification):**
Over any characteristic-zero field `K`, for every non-degenerate `(a, b, c)` whose ratio
equals `p / q` with `1 ≤ q ≤ 100` and `-100 ≤ p ≤ 100`, `(a, b, c)` is free if and only if
`ratio a b c ∈ {3/2, 10/3, -5/4}`. -/
theorem main_height100_iff {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p : ℤ) (q : ℕ)
    (hq1 : 1 ≤ q) (hq100 : q ≤ 100) (hp1 : -100 ≤ p) (hp2 : p ≤ 100)
    (hnd : 2 * a ≠ b) (hr : ratio a b c = (p : K) / (q : K)) :
    IsFree a b c ↔ IsKlarnerRatio (ratio a b c) := by
  sorry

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
    (countTriplesLe12 = (3, 88, 37, 2069)) := by
  sorry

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
  sorry

end Free236Machines
