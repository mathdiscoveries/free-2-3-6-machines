/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Pure-Kernel Collision Certificate Checker for Free 2-3-6 Button Machines

Init-only module defining the three-button alphabet `Btn` (`2x + a`, `3x + b`, `6x + c`),
the natural-number linear evaluation `evalAB`, compact base-4 word codes, and the
fueled kernel checker `checkRange` used to verify the complete height-100 rational
collision census (12,172 finite reduced ratios) with zero `set_option` and zero
Mathlib overhead in the certificate shards.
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

-- `Btn.casesOn` rather than `match`: this module then creates no matcher on `Btn`,
-- so a one-file restatement of these definitions names its matchers as here.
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

/-- Decode a base-4 packed natural number (LSB-first digits `1 = b2`, `2 = b3`, `3 = b6`,
terminated by `0`) within `fuel` steps. Returns `none` on a zero digit in a nonzero residual code
or if the residual code is still nonzero after the last step. -/
def decodeCodeAux : Nat → Nat → Option (List Btn)
  | 0, code => if code == 0 then some [] else none
  | fuel + 1, code =>
    if code == 0 then some []
    else
      match code % 4 with
      | 1 => (decodeCodeAux fuel (code / 4)).map (Btn.b2 :: ·)
      | 2 => (decodeCodeAux fuel (code / 4)).map (Btn.b3 :: ·)
      | 3 => (decodeCodeAux fuel (code / 4)).map (Btn.b6 :: ·)
      | _ => none

/-- Fast pure-`Nat` evaluation of a base-4 packed word code starting from accumulator `(N, A, B)`.
Returns `(0, 0, 0)` on an invalid digit or if fuel runs out with a nonzero residual code. -/
def evalABCode : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, code, N, A, B => if code == 0 then (N, A, B) else (0, 0, 0)
  | fuel + 1, code, N, A, B =>
    if code == 0 then (N, A, B)
    else
      match code % 4 with
      | 1 => evalABCode fuel (code / 4) (2 * N) (2 * A) (2 * B)
      | 2 => evalABCode fuel (code / 4) (3 * N) (3 * A + 1) (3 * B)
      | 3 => evalABCode fuel (code / 4) (6 * N) (6 * A) (6 * B + 1)
      | _ => (0, 0, 0)

/-- Fueled Euclidean GCD for fast pure-kernel reduction without `WellFounded.fix`. -/
def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b => if b == 0 then a else gcdFuel fuel b (a % b)

/-- Returns `true` iff `(isNeg, p, q)` is one of the three reduced Klarner free ratios
`3/2`, `10/3`, or `-5/4`. -/
def isFreeTriple (q : Nat) (isNeg : Bool) (p : Nat) : Bool :=
  (!isNeg && p == 3 && q == 2) ||
  (!isNeg && p == 10 && q == 3) ||
  (isNeg && p == 5 && q == 4)

/-- Checks whether two distinct packed word codes `(c1, c2)` (length `≤ 20`) decode to
two valid distinct words that collide at normal form `(0, -q, ±p)`. -/
def checkPair (q : Nat) (isNeg : Bool) (p c1 c2 : Nat) : Bool :=
  if c1 == c2 then false
  else
    let r1 := evalABCode 20 c1 1 0 0
    let r2 := evalABCode 20 c2 1 0 0
    r1.1 != 0 && r1.1 == r2.1 &&
      if isNeg then
        r1.2.1 * q + r2.2.2 * p == r2.2.1 * q + r1.2.2 * p
      else
        r1.2.1 * q + r1.2.2 * p == r2.2.1 * q + r2.2.2 * p

/-- Verifies a contiguous numerator range `[lo, lo + count)` for denominator `q ≤ 100`
and sign `isNeg`, consuming one `(c1, c2)` witness per coprime non-Klarner numerator. -/
def checkRange (q : Nat) (isNeg : Bool) (lo : Nat) : Nat → List (Nat × Nat) → Bool
  | 0, _ => true
  | count + 1, wits =>
    if gcdFuel 101 lo q != 1 || isFreeTriple q isNeg lo then
      checkRange q isNeg (lo + 1) count wits
    else
      match wits with
      | [] => false
      | (c1, c2) :: rest =>
        if checkPair q isNeg lo c1 c2 then
          checkRange q isNeg (lo + 1) count rest
        else
          false

/-- Specification predicate: every coprime non-Klarner numerator `p ∈ [lo, hi)` for
denominator `q` and sign `isNeg` admits a passing `checkPair` witness. -/
def RowOk (q : Nat) (isNeg : Bool) (lo hi : Nat) : Prop :=
  ∀ p, lo ≤ p → p < hi →
    gcdFuel 101 p q = 1 →
    isFreeTriple q isNeg p = false →
    ∃ c1 c2, checkPair q isNeg p c1 c2 = true

theorem gcdFuel_eq_gcd : ∀ fuel a b, b < fuel → gcdFuel fuel a b = Nat.gcd a b
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, a, b, h => by
    unfold gcdFuel
    by_cases hb : b = 0
    · subst hb
      simp
    · have hbeq : (b == 0) = false := beq_false_of_ne hb
      have hmod : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have hlt : a % b < fuel := by omega
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [gcdFuel_eq_gcd fuel b (a % b) hlt]
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]

private theorem decodeCodeAux_succ_of_ne_zero (fuel code : Nat) (hc : code ≠ 0) (w : List Btn)
    (h : decodeCodeAux (fuel + 1) code = some w) :
    ∃ b rest,
      w = b :: rest ∧
      decodeCodeAux fuel (code / 4) = some rest ∧
      ((code % 4 = 1 ∧ b = .b2) ∨ (code % 4 = 2 ∧ b = .b3) ∨ (code % 4 = 3 ∧ b = .b6)) := by
  unfold decodeCodeAux at h
  have hf : (code == 0) = false := beq_false_of_ne hc
  rw [hf] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hmod : code % 4 = 0 ∨ code % 4 = 1 ∨ code % 4 = 2 ∨ code % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · rw [hm] at h; cases h
  · rw [hm] at h
    cases hd : decodeCodeAux fuel (code / 4) with
    | none => simp [hd] at h
    | some rest =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      exact ⟨.b2, rest, h.symm, rfl, Or.inl ⟨hm, rfl⟩⟩
  · rw [hm] at h
    cases hd : decodeCodeAux fuel (code / 4) with
    | none => simp [hd] at h
    | some rest =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      exact ⟨.b3, rest, h.symm, rfl, Or.inr (Or.inl ⟨hm, rfl⟩)⟩
  · rw [hm] at h
    cases hd : decodeCodeAux fuel (code / 4) with
    | none => simp [hd] at h
    | some rest =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      exact ⟨.b6, rest, h.symm, rfl, Or.inr (Or.inr ⟨hm, rfl⟩)⟩

theorem decodeCodeAux_injective :
    ∀ fuel c1 c2 w,
      decodeCodeAux fuel c1 = some w →
      decodeCodeAux fuel c2 = some w →
      c1 = c2
  | 0, c1, c2, _, h1, h2 => by
    unfold decodeCodeAux at h1 h2
    by_cases hc1 : c1 = 0
    · by_cases hc2 : c2 = 0
      · exact hc1.trans hc2.symm
      · simp [beq_false_of_ne hc2] at h2
    · simp [beq_false_of_ne hc1] at h1
  | fuel + 1, c1, c2, w, h1, h2 => by
    by_cases hc1 : c1 = 0
    · subst hc1
      simp only [decodeCodeAux, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h1
      subst h1
      by_cases hc2 : c2 = 0
      · exact hc2.symm
      · rcases decodeCodeAux_succ_of_ne_zero fuel c2 hc2 [] h2 with ⟨_, _, hw, _, _⟩
        cases hw
    · by_cases hc2 : c2 = 0
      · subst hc2
        simp only [decodeCodeAux, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h2
        subst h2
        rcases decodeCodeAux_succ_of_ne_zero fuel c1 hc1 [] h1 with ⟨_, _, hw, _, _⟩
        cases hw
      · rcases decodeCodeAux_succ_of_ne_zero fuel c1 hc1 w h1 with ⟨btn1, r1, hw1, hd1, hm1⟩
        rcases decodeCodeAux_succ_of_ne_zero fuel c2 hc2 w h2 with ⟨btn2, r2, hw2, hd2, hm2⟩
        have hcons : btn1 :: r1 = btn2 :: r2 := hw1.symm.trans hw2
        injection hcons with hb hr
        subst hb; subst hr
        have hdiv : c1 / 4 = c2 / 4 := decodeCodeAux_injective fuel (c1 / 4) (c2 / 4) r1 hd1 hd2
        have hmod : c1 % 4 = c2 % 4 := by
          rcases hm1 with ⟨m1, e1⟩ | ⟨m1, e1⟩ | ⟨m1, e1⟩ <;>
          rcases hm2 with ⟨m2, e2⟩ | ⟨m2, e2⟩ | ⟨m2, e2⟩ <;>
          subst e1 <;> first | exact m1.trans m2.symm | cases e2
        omega

theorem evalABCode_sound :
    ∀ fuel code N A B,
      (evalABCode fuel code N A B).1 ≠ 0 →
      ∃ w : List Btn,
        decodeCodeAux fuel code = some w ∧
        evalABAux (N, A, B) w = evalABCode fuel code N A B
  | 0, code, N, A, B, hnz => by
    unfold evalABCode at hnz ⊢
    unfold decodeCodeAux
    by_cases hc : code = 0
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨[], rfl, rfl⟩
    · simp [beq_false_of_ne hc] at hnz
  | fuel + 1, code, N, A, B, hnz => by
    unfold evalABCode at hnz ⊢
    unfold decodeCodeAux
    by_cases hc : code = 0
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨[], rfl, rfl⟩
    · have hf : (code == 0) = false := beq_false_of_ne hc
      rw [hf] at hnz ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hnz ⊢
      have hmod : code % 4 = 0 ∨ code % 4 = 1 ∨ code % 4 = 2 ∨ code % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · rw [hm] at hnz; exact absurd rfl hnz
      · rw [hm] at hnz ⊢
        rcases evalABCode_sound fuel (code / 4) (2 * N) (2 * A) (2 * B) hnz with ⟨w, hw, hev⟩
        exact ⟨.b2 :: w, by simp [hw], hev⟩
      · rw [hm] at hnz ⊢
        rcases evalABCode_sound fuel (code / 4) (3 * N) (3 * A + 1) (3 * B) hnz with ⟨w, hw, hev⟩
        exact ⟨.b3 :: w, by simp [hw], hev⟩
      · rw [hm] at hnz ⊢
        rcases evalABCode_sound fuel (code / 4) (6 * N) (6 * A) (6 * B + 1) hnz with ⟨w, hw, hev⟩
        exact ⟨.b6 :: w, by simp [hw], hev⟩

theorem checkPair_sound (q : Nat) (isNeg : Bool) (p c1 c2 : Nat)
    (h : checkPair q isNeg p c1 c2 = true) :
    ∃ w1 w2 : List Btn,
      w1 ≠ w2 ∧
      (evalAB w1).1 = (evalAB w2).1 ∧
      (if isNeg then
        (evalAB w1).2.1 * q + (evalAB w2).2.2 * p = (evalAB w2).2.1 * q + (evalAB w1).2.2 * p
      else
        (evalAB w1).2.1 * q + (evalAB w1).2.2 * p = (evalAB w2).2.1 * q + (evalAB w2).2.2 * p) := by
  unfold checkPair at h
  by_cases hceq : c1 = c2
  · simp [hceq] at h
  · have hcf : (c1 == c2) = false := beq_false_of_ne hceq
    rw [hcf] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at h
    rcases h with ⟨⟨hnz1, hN⟩, hlin⟩
    have hnz2 : (evalABCode 20 c2 1 0 0).1 ≠ 0 := by rw [← hN]; exact hnz1
    rcases evalABCode_sound 20 c1 1 0 0 hnz1 with ⟨w1, hdec1, hev1⟩
    rcases evalABCode_sound 20 c2 1 0 0 hnz2 with ⟨w2, hdec2, hev2⟩
    refine ⟨w1, w2, ?_, ?_, ?_⟩
    · intro hweq
      subst hweq
      exact hceq (decodeCodeAux_injective 20 c1 c2 w1 hdec1 hdec2)
    · simpa [evalAB, hev1, hev2] using hN
    · cases isNeg
      · simp only [Bool.false_eq_true, ↓reduceIte] at hlin ⊢
        have hlin' := beq_iff_eq.mp hlin
        simpa [evalAB, hev1, hev2] using hlin'
      · simp only [↓reduceIte] at hlin ⊢
        have hlin' := beq_iff_eq.mp hlin
        simpa [evalAB, hev1, hev2] using hlin'

theorem checkRange_sound (q : Nat) (isNeg : Bool) :
    ∀ count lo wits,
      checkRange q isNeg lo count wits = true →
      ∀ p, lo ≤ p → p < lo + count →
        gcdFuel 101 p q = 1 →
        isFreeTriple q isNeg p = false →
        ∃ c1 c2, checkPair q isNeg p c1 c2 = true
  | 0, _, _, _, _, hlo, hhi, _, _ => by omega
  | count + 1, lo, wits, hchk, p, hlo, hhi, hgcd, hnf => by
    unfold checkRange at hchk
    by_cases hskip : (gcdFuel 101 lo q != 1 || isFreeTriple q isNeg lo) = true
    · rw [hskip] at hchk
      simp only [↓reduceIte] at hchk
      by_cases hpeq : p = lo
      · subst hpeq
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hskip
        rcases hskip with hne | hft
        · exact absurd hgcd hne
        · rw [hnf] at hft; cases hft
      · exact checkRange_sound q isNeg count (lo + 1) wits hchk p (by omega) (by omega) hgcd hnf
    · have hsf : (gcdFuel 101 lo q != 1 || isFreeTriple q isNeg lo) = false :=
        Bool.eq_false_iff.mpr hskip
      rw [hsf] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      cases wits with
      | nil => cases hchk
      | cons pair rest =>
        rcases pair with ⟨c1, c2⟩
        dsimp only at hchk
        by_cases hcp : checkPair q isNeg lo c1 c2 = true
        · rw [hcp] at hchk
          simp only [↓reduceIte] at hchk
          by_cases hpeq : p = lo
          · subst hpeq
            exact ⟨c1, c2, hcp⟩
          · exact checkRange_sound q isNeg count (lo + 1) rest hchk p (by omega) (by omega) hgcd hnf
        · have hcpf : checkPair q isNeg lo c1 c2 = false := Bool.eq_false_iff.mpr hcp
          rw [hcpf] at hchk
          simp at hchk

theorem rowOk_of_checkRange (q : Nat) (isNeg : Bool) (lo count : Nat) (wits : List (Nat × Nat))
    (h : checkRange q isNeg lo count wits = true) :
    RowOk q isNeg lo (lo + count) :=
  checkRange_sound q isNeg count lo wits h

theorem rowOk_append (q : Nat) (isNeg : Bool) (lo mid hi : Nat)
    (h1 : RowOk q isNeg lo mid) (h2 : RowOk q isNeg mid hi) :
    RowOk q isNeg lo hi := by
  intro p hlo hhi hg hf
  by_cases hlt : p < mid
  · exact h1 p hlo hlt hg hf
  · exact h2 p (by omega) hhi hg hf

theorem rowOk_quad (q : Nat) (isNeg : Bool) (a b c d e : Nat)
    (h1 : RowOk q isNeg a b) (h2 : RowOk q isNeg b c)
    (h3 : RowOk q isNeg c d) (h4 : RowOk q isNeg d e) :
    RowOk q isNeg a e :=
  rowOk_append q isNeg a c e
    (rowOk_append q isNeg a b c h1 h2)
    (rowOk_append q isNeg c d e h3 h4)

end Free236Machines
