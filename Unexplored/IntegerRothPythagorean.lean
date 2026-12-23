/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 1 (M01 / F01 / B16): Zero-Mathlib Unconditional Quantitative Integer Roth's
Theorem `r_3(N) = O(N / log log N)` via Pythagorean Rational Unit-Circle Stepping,
plus Explicit Quantitative Integer Varnavides Supersaturation (1959).
-/

import Unexplored.QRatAndCQ

namespace Unexplored
namespace IntegerRoth

open Unexplored

/-! ## Section 0: Reusable `Q` & `CQ` Analytic Helpers -/

instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ ·) (· ≤ ·) where
  trans := Q.le_trans

instance : Trans (· < · : Q → Q → Prop) (· ≤ ·) (· < ·) where
  trans := Q.lt_of_lt_of_le

instance : Trans (· ≤ · : Q → Q → Prop) (· < ·) (· < ·) where
  trans := Q.lt_of_le_of_lt

theorem q_lt_trichotomy (x y : Q) : x < y ∨ x = y ∨ y < x := by
  rcases Q.le_total x y with hxy | hyx
  · rcases Classical.em (x = y) with heq | hne
    · exact Or.inr (Or.inl heq)
    · exact Or.inl ⟨hxy, hne⟩
  · rcases Classical.em (y = x) with heq | hne
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr ⟨hyx, hne⟩)

theorem q_not_le_of_lt {x y : Q} (h : x < y) : ¬ (y ≤ x) := fun hle =>
  h.2 (Q.le_antisymm h.1 hle)

theorem q_sub_pos {x y : Q} : (0 : Q) < y - x ↔ x < y := by
  constructor
  · intro h
    refine ⟨Q.sub_nonneg.mp h.1, fun heq => h.2 ?_⟩
    rw [heq, Q.sub_self]
  · intro h
    refine ⟨Q.sub_nonneg.mpr h.1, fun heq => h.2 ?_⟩
    have h1 := congrArg (· + x) heq.symm
    rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at h1
    exact h1.symm

theorem q_add_nonneg {x y : Q} (hx : (0 : Q) ≤ x) (hy : (0 : Q) ≤ y) : (0 : Q) ≤ x + y := by
  have h := Q.add_le_add hx hy; rwa [Q.add_zero] at h

theorem q_mul_mul_mul_comm (a b c d : Q) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Q.mul_assoc, ← Q.mul_assoc b c d, Q.mul_comm b c, Q.mul_assoc c b d, ← Q.mul_assoc]

theorem cq_pow_one_base (n : Nat) : (1 : CQ) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [CQ.pow_succ, ih, CQ.one_mul]

theorem q_pow_one_base (n : Nat) : (1 : Q) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Q.pow_succ, ih, Q.one_mul]

theorem cq_sub_mul (a b c : CQ) : (a - b) * c = a * c - b * c := by
  have h : a - b = a + (-b) := by
    apply CQ.ext
    · change a.re - b.re = a.re + (-b.re); exact Q.sub_eq_add_neg _ _
    · change a.im - b.im = a.im + (-b.im); exact Q.sub_eq_add_neg _ _
  have h2 : a * c - b * c = a * c + (-(b * c)) := by
    apply CQ.ext
    · change (a * c).re - (b * c).re = (a * c).re + -((b * c).re); exact Q.sub_eq_add_neg _ _
    · change (a * c).im - (b * c).im = (a * c).im + -((b * c).im); exact Q.sub_eq_add_neg _ _
  have hneg : (-b) * c = -(b * c) := by
    apply CQ.ext
    · change (-b.re) * c.re - (-b.im) * c.im = -(b.re * c.re - b.im * c.im)
      rw [Q.neg_mul, Q.neg_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    · change (-b.re) * c.im + (-b.im) * c.re = -(b.re * c.im + b.im * c.re)
      rw [Q.neg_mul, Q.neg_mul, Q.neg_add]
  rw [h, CQ.right_distrib, hneg, h2]

theorem q_inv_pos {x : Q} (hx : (0 : Q) < x) : (0 : Q) < Q.inv x := by
  rcases q_lt_trichotomy (Q.inv x) 0 with hneg | hzero | hpos
  · exfalso
    have hneg_pos : (0 : Q) < -Q.inv x := by
      have h1 := Q.neg_le_neg hneg.1; rw [Q.neg_zero] at h1
      refine ⟨h1, fun heq => hneg.2 (by have := congrArg (- ·) heq; rw [Q.neg_zero, Q.neg_neg] at this; exact this.symm)⟩
    have hmul := Q.mul_pos hx hneg_pos
    rw [Q.mul_neg, Q.mul_inv_cancel (Ne.symm hx.2)] at hmul
    have h1 := Q.neg_le_neg hmul.1; rw [Q.neg_neg, Q.neg_zero] at h1
    exact q_not_le_of_lt (Q.ofNat_pos (a := 1) (by omega)) h1
  · exfalso
    have h1 := Q.mul_inv_cancel (Ne.symm hx.2)
    rw [hzero, Q.mul_zero] at h1
    exact (Q.ofNat_pos (a := 1) (by omega)).2 h1
  · exact hpos

theorem q_div_pos {x y : Q} (hx : (0 : Q) < x) (hy : (0 : Q) < y) : (0 : Q) < x / y :=
  Q.mul_pos hx (q_inv_pos hy)

theorem q_div_nonneg {x y : Q} (hx : (0 : Q) ≤ x) (hy : (0 : Q) < y) : (0 : Q) ≤ x / y :=
  Q.mul_nonneg hx (q_inv_pos hy).1

theorem q_le_div_iff {a b c : Q} (hc : (0 : Q) < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := Q.mul_le_mul_of_nonneg_right h hc.1
    rwa [Q.div_mul_cancel (Ne.symm hc.2)] at h1
  · intro h
    have h1 := Q.div_le_div_of_nonneg_right h hc
    rwa [Q.mul_div_cancel (Ne.symm hc.2)] at h1

theorem q_div_le_iff {a b c : Q} (hc : (0 : Q) < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := Q.mul_le_mul_of_nonneg_right h hc.1
    rwa [Q.div_mul_cancel (Ne.symm hc.2)] at h1
  · intro h
    have h1 := Q.div_le_div_of_nonneg_right h hc
    rwa [Q.mul_div_cancel (Ne.symm hc.2)] at h1

theorem q_div_mul_div (a b c d : Q) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := by
    intro hz
    have h1 := congrArg (· * Q.inv d) hz
    rw [Q.zero_mul, Q.mul_assoc, Q.mul_inv_cancel hd, Q.mul_one] at h1
    exact hb h1
  have hmul : ((a / b) * (c / d)) * (b * d) = a * c := by
    calc ((a / b) * (c / d)) * (b * d)
        = ((a / b) * b) * ((c / d) * d) := by
            rw [Q.mul_assoc, ← Q.mul_assoc (c / d) b d, Q.mul_comm (c / d) b,
                Q.mul_assoc b (c / d) d, ← Q.mul_assoc (a / b) b]
      _ = a * c := by rw [Q.div_mul_cancel hb, Q.div_mul_cancel hd]
  have hdiv := congrArg (· / (b * d)) hmul
  rwa [Q.mul_div_cancel hbd] at hdiv

theorem q_sub_div (a b c : Q) : a / c - b / c = (a - b) / c :=
  (Q.sub_mul a b (Q.inv c)).symm

theorem q_add_div (a b c : Q) : a / c + b / c = (a + b) / c :=
  (Q.right_distrib a b (Q.inv c)).symm

theorem q_div_le_div_of_le_left {a b c : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : (0 : Q) < c := Q.lt_of_lt_of_le hb hbc
  rw [q_div_le_iff hc]
  have h1 : a ≤ (a / b) * c := by
    calc a = (a / b) * b := (Q.div_mul_cancel (Ne.symm hb.2)).symm
      _ ≤ (a / b) * c := Q.mul_le_mul_of_nonneg_left hbc (q_div_nonneg ha hb)
  exact h1

theorem q_ofNat_sub_ofNat {a b : Nat} (h : b ≤ a) :
    Q.ofNat a - Q.ofNat b = Q.ofNat (a - b) := by
  have hadd : Q.ofNat (a - b) + Q.ofNat b = Q.ofNat a := by
    rw [← Q.ofNat_add, Nat.sub_add_cancel h]
  rw [← hadd, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]

theorem q_sq_le_sq_of_nonneg {x y : Q} (hx : (0 : Q) ≤ x) (hxy : x ≤ y) :
    x * x ≤ y * y :=
  Q.mul_le_mul hxy hxy hx (Q.le_trans hx hxy)

theorem q_le_of_sq_le_sq {x y : Q} (hy : (0 : Q) ≤ y) (hsq : x * x ≤ y * y) : x ≤ y := by
  rcases Q.le_total x y with h | h
  · exact h
  · rcases Classical.em (x = y) with heq | hne
    · rw [heq]; exact Q.le_refl y
    · exfalso
      have hlt : y < x := ⟨h, fun he => hne he.symm⟩
      have hxpos : (0 : Q) < x := Q.lt_of_le_of_lt hy hlt
      have h1 : y * y ≤ y * x := Q.mul_le_mul_of_nonneg_left hlt.1 hy
      have h2 : y * x < x * x := by
        have hd := Q.mul_pos (q_sub_pos.mpr hlt) hxpos
        rw [Q.sub_mul] at hd
        exact q_sub_pos.mp hd
      exact q_not_le_of_lt (Q.lt_of_le_of_lt h1 h2) hsq

theorem q_neg_le_of_sq_le_sq {x y : Q} (hy : (0 : Q) ≤ y) (hsq : x * x ≤ y * y) : -y ≤ x := by
  have h := q_le_of_sq_le_sq hy (by rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] : (-x) * (-x) ≤ y * y)
  have := Q.neg_le_neg h; rwa [Q.neg_neg] at this

theorem q_re_sq_le_normSq (z : CQ) : z.re * z.re ≤ CQ.normSq z := by
  unfold CQ.normSq
  have := Q.add_le_add_left (Q.sq_nonneg z.im) (z.re * z.re)
  rwa [Q.add_zero] at this

theorem q_im_sq_le_normSq (z : CQ) : z.im * z.im ≤ CQ.normSq z := by
  unfold CQ.normSq
  have := Q.add_le_add_right (Q.sq_nonneg z.re) (z.im * z.im)
  rwa [Q.zero_add] at this

/-- Elementary square-root-free linearizer: `x ≤ c/2 + x²/(2c)` for any `c > 0`. -/
theorem q_le_half_add_sq_div {x c : Q} (hc : (0 : Q) < c) :
    x ≤ c / Q.ofNat 2 + (x * x) / (Q.ofNat 2 * c) := by
  have h2c : (0 : Q) < Q.ofNat 2 * c := Q.mul_pos (Q.ofNat_pos (a := 2) (by omega)) hc
  have h2 : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
  have hsq : Q.ofNat 2 * (c * x) ≤ c * c + x * x := Q.two_mul_le_sq_add_sq c x
  have hdiv := Q.div_le_div_of_nonneg_right hsq h2c
  have hl : (Q.ofNat 2 * (c * x)) / (Q.ofNat 2 * c) = x := by
    rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat 2 * c) x, Q.mul_div_cancel (Ne.symm h2c.2)]
  have hr : (c * c + x * x) / (Q.ofNat 2 * c) = c / Q.ofNat 2 + (x * x) / (Q.ofNat 2 * c) := by
    rw [← q_add_div]
    congr 1
    have hmul : (c / Q.ofNat 2) * (Q.ofNat 2 * c) = c * c := by
      rw [← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h2.2)]
    have hd := congrArg (· / (Q.ofNat 2 * c)) hmul
    rw [Q.mul_div_cancel (Ne.symm h2c.2)] at hd
    exact hd.symm
  rwa [hl, hr] at hdiv

theorem q_one_sub_sq (x : Q) : (1 - x) * (1 + x) = 1 - x * x := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change ((1 * a.den + (-a.num) * 1) * (1 * a.den + a.num * 1)) * (1 * (a.den * a.den)) =
         (1 * (a.den * a.den) + (-(a.num * a.num)) * 1) * ((1 * a.den) * (1 * a.den))
  grind

/-- Helper: `1 - x ≤ y²` whenever `0 ≤ x` and `x² + y² = 1`. -/
theorem one_sub_re_le_im_sq {x y : Q} (hx : (0 : Q) ≤ x) (hunit : x * x + y * y = 1) :
    1 - x ≤ y * y := by
  rcases Q.le_total x 1 with hle | hge
  · have h1mx : (0 : Q) ≤ 1 - x := Q.sub_nonneg.mpr hle
    have h1px : (1 : Q) ≤ 1 + x := by
      have := Q.add_le_add_left hx (1 : Q); rwa [Q.add_zero] at this
    calc 1 - x = (1 - x) * 1 := (Q.mul_one _).symm
      _ ≤ (1 - x) * (1 + x) := Q.mul_le_mul_of_nonneg_left h1px h1mx
      _ = 1 - x * x := q_one_sub_sq x
      _ = y * y := by
          rw [← hunit, Q.add_comm (x * x), Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
  · have hneg : 1 - x ≤ 0 := by
      have := Q.sub_nonneg.mpr hge
      have h2 := Q.neg_le_neg this
      rw [Q.neg_zero] at h2
      have h3 : -(x - 1) = 1 - x := by
        rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm, ← Q.sub_eq_add_neg]
      rwa [h3] at h2
    exact Q.le_trans hneg (Q.sq_nonneg y)

theorem normSq_one_sub_unit {z : CQ} (hz : CQ.normSq z = 1) :
    CQ.normSq (1 - z) = Q.ofNat 2 * (1 - z.re) := by
  unfold CQ.normSq at *
  change (1 - z.re) * (1 - z.re) + (0 - z.im) * (0 - z.im) = Q.ofNat 2 * (1 - z.re)
  rw [Q.sub_sq, Q.one_mul, Q.one_mul, show (0 : Q) - z.im = -z.im from by rw [Q.sub_eq_add_neg, Q.zero_add]]
  rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
  have h1 : (1 + z.re * z.re + -(Q.ofNat 2 * z.re)) + z.im * z.im =
            1 + (z.re * z.re + z.im * z.im) + -(Q.ofNat 2 * z.re) := by
    rw [Q.add_assoc 1, Q.add_assoc 1, Q.add_assoc (z.re * z.re), Q.add_comm (-(Q.ofNat 2 * z.re)),
        ← Q.add_assoc (z.re * z.re), ← Q.add_assoc 1]
  rw [h1, hz, Q.mul_sub, Q.mul_one, Q.ofNat_two, Q.sub_eq_add_neg]

theorem normSq_neg_cq (z : CQ) : CQ.normSq (-z) = CQ.normSq z := by
  unfold CQ.normSq; change (-z.re) * (-z.re) + (-z.im) * (-z.im) = _
  rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.neg_mul, Q.mul_neg, Q.neg_neg]

theorem normSq_sub_comm_cq (z w : CQ) : CQ.normSq (z - w) = CQ.normSq (w - z) := by
  have h : z - w = -(w - z) := by
    apply CQ.ext
    · change z.re - w.re = -(w.re - z.re)
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
    · change z.im - w.im = -(w.im - z.im)
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
  rw [h, normSq_neg_cq]

theorem cq_sub_add_cancel (a b : CQ) : (a - b) + b = a := by
  apply CQ.ext
  · change (a.re - b.re) + b.re = a.re
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
  · change (a.im - b.im) + b.im = a.im
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]

/-! ## Section 1: Finite Subset Cardinality, 3-AP-Freeness, and Subprogression Pullback -/

def countIn : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, A => countIn n A + if A n then 1 else 0

theorem countIn_zero (A : Nat → Bool) : countIn 0 A = 0 := rfl
theorem countIn_succ (n : Nat) (A : Nat → Bool) :
    countIn (n + 1) A = countIn n A + if A n then 1 else 0 := rfl

theorem countIn_le (n : Nat) (A : Nat → Bool) : countIn n A ≤ n := by
  induction n with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    rw [countIn_succ]
    cases A n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem countIn_congr {n : Nat} {A B : Nat → Bool} (h : ∀ x, x < n → A x = B x) :
    countIn n A = countIn n B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countIn_succ, countIn_succ, ih (fun x hx => h x (by omega)), h n (by omega)]

theorem qSum_indicator (n : Nat) (A : Nat → Bool) :
    Q.qSum n (fun x => if A x then (1 : Q) else 0) = Q.ofNat (countIn n A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Q.qSum_succ, countIn_succ, ih, Q.ofNat_add]
    cases A n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl

def ThreeAPFree (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z : Nat, x < N → y < N → z < N →
    A x = true → A y = true → A z = true → x + z = 2 * y → x = y

theorem threeAPFree_subprog {N M a d : Nat} {A : Nat → Bool}
    (hA : ThreeAPFree N A) (hd : 0 < d) (hbound : ∀ j, j < M → a + j * d < N) :
    ThreeAPFree M (fun j => A (a + j * d)) := by
  intro x y z hx hy hz hAx hAy hAz heq
  have h1 := hA (a + x * d) (a + y * d) (a + z * d)
    (hbound x hx) (hbound y hy) (hbound z hz) hAx hAy hAz (by
      have hmul : (x + z) * d = (2 * y) * d := congrArg (· * d) heq
      have hdist : x * d + z * d = 2 * (y * d) := by
        rw [← Nat.add_mul, hmul, Nat.mul_assoc]
      omega)
  have hxd : x * d = y * d := by omega
  exact Nat.eq_of_mul_eq_mul_right hd hxd

theorem countIn_add (a b : Nat) (A : Nat → Bool) :
    countIn (a + b) A = countIn a A + countIn b (fun j => A (a + j)) := by
  induction b with
  | zero => rw [Nat.add_zero, countIn_zero, Nat.add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, countIn_succ, countIn_succ, ih, Nat.add_assoc]

theorem not_threeAPFree_of_full {N : Nat} {A : Nat → Bool} (hN : 3 ≤ N) (hfull : N ≤ countIn N A) :
    ¬ ThreeAPFree N A := by
  have hall : ∀ x, x < N → A x = true := by
    intro x hx
    cases hAx : A x with
    | true => rfl
    | false =>
      have hlt : countIn N A < N := by
        have hsplit : N = (x + 1) + (N - (x + 1)) := by omega
        have hc := countIn_add (x + 1) (N - (x + 1)) A
        rw [← hsplit, countIn_succ, hAx] at hc
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
        have h1 := countIn_le x A
        have h2 := countIn_le (N - (x + 1)) (fun j => A (x + 1 + j))
        omega
      omega
  intro hfree
  have h01 := hfree 0 1 2 (by omega) (by omega) (by omega)
    (hall 0 (by omega)) (hall 1 (by omega)) (hall 2 (by omega)) (by omega)
  omega

/-! ## Section 2: Pythagorean Rational Unit-Circle Stepping & Approximate Roots of Unity -/

def pythUnit (t : Q) : CQ :=
  ⟨(1 - t * t) / (1 + t * t), (Q.ofNat 2 * t) / (1 + t * t)⟩

theorem one_add_sq_pos (t : Q) : (0 : Q) < 1 + t * t := by
  have h1 : (0 : Q) < 1 := Q.ofNat_pos (a := 1) (by omega)
  have h2 : (0 : Q) ≤ t * t := Q.sq_nonneg t
  have h3 := Q.add_le_add_left h2 (1 : Q)
  rw [Q.add_zero] at h3
  exact Q.lt_of_lt_of_le h1 h3

theorem one_add_sq_ne_zero (t : Q) : 1 + t * t ≠ 0 :=
  Ne.symm (one_add_sq_pos t).2

theorem normSq_pythUnit (t : Q) : CQ.normSq (pythUnit t) = 1 := by
  unfold CQ.normSq pythUnit; simp only
  let d := 1 + t * t
  have hd : d ≠ 0 := one_add_sq_ne_zero t
  have hmul : (((1 - t * t) / d) * ((1 - t * t) / d) +
               ((Q.ofNat 2 * t) / d) * ((Q.ofNat 2 * t) / d)) * (d * d) = 1 * (d * d) := by
    have hdiv : ∀ a : Q, ((a / d) * (a / d)) * (d * d) = a * a := by
      intro a
      rw [q_mul_mul_mul_comm, Q.div_mul_cancel hd]
    rw [Q.right_distrib, hdiv, hdiv, Q.one_mul, Q.sub_sq, Q.ofNat_two]
    dsimp only [d]
    have hl : ((1 + 1) * t) * ((1 + 1) * t) = (1 + 1) * ((1 + 1) * (t * t)) := by
      rw [q_mul_mul_mul_comm, Q.mul_assoc]
    have hr : (1 + t * t) * (1 + t * t) = 1 * 1 + (t * t) * (t * t) + (1 + 1) * (1 * (t * t)) := by
      rw [← Q.ofNat_two, Q.add_sq]
    rw [hl, hr, Q.one_mul, Q.one_mul, Q.add_assoc, Q.right_distrib 1 1 ((1 + 1) * (t * t)), Q.one_mul,
        ← Q.add_assoc (-((1 + 1) * (t * t))), Q.neg_add_cancel, Q.zero_add]
  have hdd : d * d ≠ 0 := Ne.symm (Q.mul_pos (one_add_sq_pos t) (one_add_sq_pos t)).2
  have hdiv := congrArg (· / (d * d)) hmul
  rwa [Q.mul_div_cancel hdd, Q.mul_div_cancel hdd] at hdiv

theorem pythUnit_zero : pythUnit 0 = 1 := by
  apply CQ.ext
  · unfold pythUnit; simp only [Q.zero_mul, Q.add_zero]
    have h1 : (1 : Q) - 0 = 1 := by rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
    rw [h1]
    have hne : (1 : Q) ≠ 0 := Ne.symm (Q.ofNat_pos (a := 1) (by omega)).2
    calc (1 : Q) / 1 = (1 * 1) / 1 := by rw [Q.one_mul]
      _ = 1 := Q.mul_div_cancel hne
  · unfold pythUnit; simp only [Q.mul_zero, Q.add_zero]; exact Q.zero_mul _

theorem pythUnit_one : pythUnit 1 = CQ.I := by
  apply CQ.ext
  · unfold pythUnit CQ.I; simp only [Q.one_mul, Q.sub_self]; exact Q.zero_mul _
  · unfold pythUnit CQ.I; simp only [Q.mul_one]
    rw [← Q.ofNat_two]
    exact Q.mul_inv_cancel (Ne.symm (Q.ofNat_pos (a := 2) (by omega)).2)

theorem pythUnit_re_nonneg {t : Q} (ht0 : (0 : Q) ≤ t) (ht1 : t ≤ 1) :
    (0 : Q) ≤ (pythUnit t).re := by
  unfold pythUnit; simp only
  have htsq : t * t ≤ 1 := by
    calc t * t ≤ 1 * 1 := Q.mul_le_mul ht1 ht1 ht0 (Q.ofNat_nonneg 1)
      _ = 1 := Q.one_mul 1
  exact q_div_nonneg (Q.sub_nonneg.mpr htsq) (one_add_sq_pos t)

theorem pythUnit_im_nonneg {t : Q} (ht0 : (0 : Q) ≤ t) :
    (0 : Q) ≤ (pythUnit t).im :=
  q_div_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 2) ht0) (one_add_sq_pos t)

theorem pythUnit_im_pos {t : Q} (ht0 : (0 : Q) < t) :
    (0 : Q) < (pythUnit t).im :=
  q_div_pos (Q.mul_pos (Q.ofNat_pos (a := 2) (by omega)) ht0) (one_add_sq_pos t)

theorem normSq_pythUnit_sub_le (s t : Q) :
    CQ.normSq (pythUnit t - pythUnit s) ≤ Q.ofNat 4 * ((t - s) * (t - s)) := by
  let ds := 1 + s * s
  let dt := 1 + t * t
  have hds_pos : (0 : Q) < ds := one_add_sq_pos s
  have hdt_pos : (0 : Q) < dt := one_add_sq_pos t
  have hds_ge1 : (1 : Q) ≤ ds := by
    have := Q.add_le_add_left (Q.sq_nonneg s) (1 : Q); rwa [Q.add_zero] at this
  have hdt_ge1 : (1 : Q) ≤ dt := by
    have := Q.add_le_add_left (Q.sq_nonneg t) (1 : Q); rwa [Q.add_zero] at this
  have hprod_ge1 : (1 : Q) ≤ ds * dt := by
    calc (1 : Q) = 1 * 1 := (Q.one_mul 1).symm
      _ ≤ ds * dt := Q.mul_le_mul hds_ge1 hdt_ge1 (Q.ofNat_nonneg 1) hds_pos.1
  have hprod_pos : (0 : Q) < ds * dt := Q.mul_pos hds_pos hdt_pos
  have hprod_ne : ds * dt ≠ 0 := Ne.symm hprod_pos.2
  have hds_ne : ds ≠ 0 := Ne.symm hds_pos.2
  have hdt_ne : dt ≠ 0 := Ne.symm hdt_pos.2
  have hexact : CQ.normSq (pythUnit t - pythUnit s) * (ds * dt) =
                Q.ofNat 4 * ((t - s) * (t - s)) := by
    have hmul2 : CQ.normSq (pythUnit t - pythUnit s) * ((ds * dt) * (ds * dt)) =
                 (Q.ofNat 4 * ((t - s) * (t - s))) * (ds * dt) := by
      have hsub_div : ∀ a b : Q, (a / dt - b / ds) * (ds * dt) = a * ds - b * dt := by
        intro a b; rw [Q.sub_mul]
        congr 1
        · rw [Q.mul_comm ds dt, ← Q.mul_assoc, Q.div_mul_cancel hdt_ne]
        · rw [← Q.mul_assoc, Q.div_mul_cancel hds_ne]
      have hsq_clear : ∀ x : Q, (x * x) * ((ds * dt) * (ds * dt)) = (x * (ds * dt)) * (x * (ds * dt)) :=
        fun x => q_mul_mul_mul_comm x x (ds * dt) (ds * dt)
      unfold CQ.normSq pythUnit
      change (((1 - t * t) / dt - (1 - s * s) / ds) * ((1 - t * t) / dt - (1 - s * s) / ds) +
              ((Q.ofNat 2 * t) / dt - (Q.ofNat 2 * s) / ds) * ((Q.ofNat 2 * t) / dt - (Q.ofNat 2 * s) / ds)) *
             ((ds * dt) * (ds * dt)) = _
      rw [Q.right_distrib, hsq_clear, hsq_clear, hsub_div, hsub_div]
      have h1 : (1 - t * t) * ds - (1 - s * s) * dt = -(Q.ofNat 2 * ((t - s) * (t + s))) := by
        dsimp only [ds, dt]
        refine Quotient.inductionOn₂ s t (fun a b => Quotient.sound ?_)
        change (((1 * (b.den * b.den) + (-(b.num * b.num)) * 1) * (1 * (a.den * a.den) + (a.num * a.num) * 1)) *
                ((1 * (a.den * a.den) * (1 * (b.den * b.den)))) +
                (-((1 * (a.den * a.den) + (-(a.num * a.num)) * 1) * (1 * (b.den * b.den) + (b.num * b.num) * 1))) *
                ((1 * (b.den * b.den) * (1 * (a.den * a.den))))) *
               (1 * ((b.den * a.den) * (b.den * a.den))) =
               (-((2 : Int) * ((b.num * a.den + (-a.num) * b.den) * (b.num * a.den + a.num * b.den)))) *
               (((1 * (b.den * b.den) * (1 * (a.den * a.den))) * (1 * (a.den * a.den) * (1 * (b.den * b.den)))))
        grind
      have h2 : (Q.ofNat 2 * t) * ds - (Q.ofNat 2 * s) * dt = Q.ofNat 2 * ((t - s) * (1 - s * t)) := by
        dsimp only [ds, dt]
        refine Quotient.inductionOn₂ s t (fun a b => Quotient.sound ?_)
        change ((((2 : Int) * b.num) * (1 * (a.den * a.den) + (a.num * a.num) * 1)) *
                ((1 * a.den) * (1 * (b.den * b.den))) +
                (-(((2 : Int) * a.num) * (1 * (b.den * b.den) + (b.num * b.num) * 1))) *
                ((1 * b.den) * (1 * (a.den * a.den)))) *
               (1 * ((b.den * a.den) * (1 * (a.den * b.den)))) =
               ((2 : Int) * ((b.num * a.den + (-a.num) * b.den) * (1 * (a.den * b.den) + (-(a.num * b.num)) * 1))) *
               (((1 * b.den) * (1 * (a.den * a.den))) * ((1 * a.den) * (1 * (b.den * b.den))))
        grind
      have h3 : (t + s) * (t + s) + (1 - s * t) * (1 - s * t) = ds * dt := by
        dsimp only [ds, dt]
        refine Quotient.inductionOn₂ s t (fun a b => Quotient.sound ?_)
        change (((b.num * a.den + a.num * b.den) * (b.num * a.den + a.num * b.den)) *
                ((1 * (a.den * b.den)) * (1 * (a.den * b.den))) +
                ((1 * (a.den * b.den) + (-(a.num * b.num)) * 1) * (1 * (a.den * b.den) + (-(a.num * b.num)) * 1)) *
                ((b.den * a.den) * (b.den * a.den))) *
               ((1 * (a.den * a.den)) * (1 * (b.den * b.den))) =
               ((1 * (a.den * a.den) + (a.num * a.num) * 1) * (1 * (b.den * b.den) + (b.num * b.num) * 1)) *
               (((b.den * a.den) * (b.den * a.den)) * ((1 * (a.den * b.den)) * (1 * (a.den * b.den))))
        grind
      rw [h1, h2, Q.neg_mul, Q.mul_neg, Q.neg_neg]
      have h4 : Q.ofNat 2 * Q.ofNat 2 = Q.ofNat 4 := (Q.ofNat_mul 2 2).symm
      have hf : ∀ x y : Q, (Q.ofNat 2 * (x * y)) * (Q.ofNat 2 * (x * y)) =
                           (Q.ofNat 4 * (x * x)) * (y * y) := by
        intro x y; rw [← h4]
        calc (Q.ofNat 2 * (x * y)) * (Q.ofNat 2 * (x * y))
            = (Q.ofNat 2 * Q.ofNat 2) * ((x * y) * (x * y)) := by
                rw [Q.mul_assoc, ← Q.mul_assoc (x * y) (Q.ofNat 2), Q.mul_comm (x * y) (Q.ofNat 2),
                    Q.mul_assoc (Q.ofNat 2), ← Q.mul_assoc]
          _ = (Q.ofNat 2 * Q.ofNat 2) * ((x * x) * (y * y)) := by
                congr 1; rw [Q.mul_assoc, ← Q.mul_assoc y x y, Q.mul_comm y x, Q.mul_assoc x y y, ← Q.mul_assoc]
          _ = ((Q.ofNat 2 * Q.ofNat 2) * (x * x)) * (y * y) := (Q.mul_assoc _ _ _).symm
      rw [hf, hf, ← Q.left_distrib, h3]
    have hdiv := congrArg (· / (ds * dt)) hmul2
    rwa [← Q.mul_assoc, Q.mul_div_cancel hprod_ne, Q.mul_div_cancel hprod_ne] at hdiv
  calc CQ.normSq (pythUnit t - pythUnit s)
      = CQ.normSq (pythUnit t - pythUnit s) * 1 := (Q.mul_one _).symm
    _ ≤ CQ.normSq (pythUnit t - pythUnit s) * (ds * dt) :=
        Q.mul_le_mul_of_nonneg_left hprod_ge1 (CQ.normSq_nonneg _)
    _ = Q.ofNat 4 * ((t - s) * (t - s)) := hexact

theorem normSq_pow_sub_le {u v : CQ} (hu : CQ.normSq u = 1) (hv : CQ.normSq v = 1) (k : Nat) :
    CQ.normSq (u ^ k - v ^ k) ≤ Q.ofNat (k * k) * CQ.normSq (u - v) := by
  have hfac : u ^ k - v ^ k = (u - v) * CQ.cqSum k (fun j => u ^ j * v ^ (k - 1 - j)) := by
    induction k with
    | zero =>
      rw [CQ.pow_zero, CQ.pow_zero, CQ.cqSum_zero, CQ.mul_zero]
      apply CQ.ext <;> exact Q.sub_self _
    | succ k ih =>
      rw [CQ.cqSum_succ, CQ.left_distrib]
      have hcongr : CQ.cqSum k (fun j => u ^ j * v ^ (k - j)) =
                    CQ.cqSum k (fun j => u ^ j * v ^ (k - 1 - j)) * v := by
        rw [← CQ.cqSum_mul_right]
        refine CQ.cqSum_congr (fun j hj => ?_)
        have hkj : k - j = (k - 1 - j) + 1 := by omega
        rw [hkj, CQ.pow_succ, CQ.mul_assoc]
      have hterm : k - k = 0 := Nat.sub_self k
      simp only [Nat.add_sub_cancel, hterm, CQ.pow_zero, CQ.mul_one]
      rw [hcongr, ← CQ.mul_assoc, ← ih, CQ.pow_succ, CQ.pow_succ]
      rw [cq_sub_mul, CQ.mul_comm (u - v) (u ^ k), CQ.mul_sub]
      apply CQ.ext
      · change (u ^ k * u).re - (v ^ k * v).re = ((u ^ k * v).re - (v ^ k * v).re) + ((u ^ k * u).re - (u ^ k * v).re)
        simp only [Q.sub_eq_add_neg]
        rw [Q.add_comm ((u ^ k * v).re + -((v ^ k * v).re)), Q.add_assoc,
            ← Q.add_assoc (-((u ^ k * v).re)), Q.neg_add_cancel, Q.zero_add]
      · change (u ^ k * u).im - (v ^ k * v).im = ((u ^ k * v).im - (v ^ k * v).im) + ((u ^ k * u).im - (u ^ k * v).im)
        simp only [Q.sub_eq_add_neg]
        rw [Q.add_comm ((u ^ k * v).im + -((v ^ k * v).im)), Q.add_assoc,
            ← Q.add_assoc (-((u ^ k * v).im)), Q.neg_add_cancel, Q.zero_add]
  rw [hfac, CQ.normSq_mul]
  have hsum := CQ.normSq_cqSum_le k (fun j => u ^ j * v ^ (k - 1 - j))
  have hterm : Q.qSum k (fun j => CQ.normSq (u ^ j * v ^ (k - 1 - j))) = Q.ofNat k := by
    have h1 : ∀ j, j < k → CQ.normSq (u ^ j * v ^ (k - 1 - j)) = 1 := by
      intro j _
      rw [CQ.normSq_mul, CQ.normSq_pow, CQ.normSq_pow, hu, hv]
      have hp1 : ∀ n : Nat, (1 : Q) ^ n = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [Q.pow_succ, ih, Q.one_mul]
      rw [hp1, hp1, Q.one_mul]
    rw [Q.qSum_congr h1, Q.qSum_const, Q.mul_one]
  rw [hterm, ← Q.ofNat_mul] at hsum
  rw [Q.mul_comm (Q.ofNat (k * k))]
  exact Q.mul_le_mul_of_nonneg_left hsum (CQ.normSq_nonneg _)

/-- Discrete crossing lemma on a finite range `0 .. M`: if `P 0` holds and `¬ P M`,
    there exists `j < M` with `P j ∧ ¬ P (j + 1)`. -/
theorem discrete_crossing (M : Nat) (P : Nat → Prop) (h0 : P 0) (hM : ¬ P M) :
    ∃ j, j < M ∧ P j ∧ ¬ P (j + 1) := by
  induction M with
  | zero => exact absurd h0 hM
  | succ M ih =>
    cases Classical.em (P M) with
    | inl hPM => exact ⟨M, Nat.lt_succ_self M, hPM, hM⟩
    | inr hnotPM =>
      obtain ⟨j, hj, hPj, hnot⟩ := ih hnotPM
      exact ⟨j, Nat.lt_succ_of_lt hj, hPj, hnot⟩

/-- Smallest witness lemma: if `∃ k ≤ m, Q k`, there is a smallest `k0 ≤ m` with `Q k0`. -/
theorem smallest_witness (m : Nat) (P : Nat → Prop) (hex : ∃ k, k ≤ m ∧ P k) :
    ∃ k0, k0 ≤ m ∧ P k0 ∧ ∀ j, j < k0 → ¬ P j := by
  induction m with
  | zero =>
    obtain ⟨k, hk, hPk⟩ := hex
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, Nat.le_refl 0, hPk, fun j hj => by omega⟩
  | succ m ih =>
    cases Classical.em (∃ k, k ≤ m ∧ P k) with
    | inl hexm =>
      obtain ⟨k0, hk0, hPk0, hmin⟩ := ih hexm
      exact ⟨k0, Nat.le_succ_of_le hk0, hPk0, hmin⟩
    | inr hnone =>
      obtain ⟨k, hk, hPk⟩ := hex
      have hkeq : k = m + 1 := by
        cases Nat.lt_or_eq_of_le hk with
        | inl hlt => exact absurd ⟨k, by omega, hPk⟩ hnone
        | inr heq => exact heq
      subst hkeq
      exact ⟨m + 1, Nat.le_refl _, hPk, fun j hj hPj => hnone ⟨j, by omega, hPj⟩⟩

/-- Potential-function upper bound on step size: if unit `u` stays in the open-left first
    quadrant for `k = 1 .. m` (`m ≥ 4`), then `u.im ≤ 4 / m` and `|u - 1|² ≤ 32 / m²`. -/
theorem first_quadrant_im_upper {u : CQ} {m : Nat} (hm : 4 ≤ m)
    (hu : CQ.normSq u = 1) (hquad : ∀ k, 1 ≤ k → k ≤ m → (0 : Q) < (u ^ k).re ∧ (0 : Q) ≤ (u ^ k).im) :
    u.im ≤ Q.ofNat 4 / Q.ofNat m ∧ CQ.normSq (u - 1) ≤ Q.ofNat 32 / Q.ofNat (m * m) := by
  have hm_pos : (0 : Q) < Q.ofNat m := Q.ofNat_pos (by omega)
  have hu1 := hquad 1 (by omega) (by omega)
  rw [CQ.pow_one] at hu1
  have ha_pos : (0 : Q) < u.re := hu1.1
  have hb_nn : (0 : Q) ≤ u.im := hu1.2
  have hunit : u.re * u.re + u.im * u.im = 1 := hu
  -- Step 1: Show `u.im ≤ 1 / 2` because `(u^4).re > 0`!
  have hb_half : u.im ≤ (1 : Q) / Q.ofNat 2 := by
    rcases Q.le_total u.im ((1 : Q) / Q.ofNat 2) with h | h
    · exact h
    · exfalso
      have h2pos : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
      -- Check `u^2` and `u^4`:
      have hu2_re : (u ^ 2).re = 1 - Q.ofNat 2 * (u.im * u.im) := by
        rw [CQ.pow_succ, CQ.pow_one]
        change u.re * u.re - u.im * u.im = 1 - Q.ofNat 2 * (u.im * u.im)
        have ha2 : u.re * u.re = 1 - u.im * u.im := by
          rw [← hunit, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        rw [ha2, Q.ofNat_two, Q.right_distrib, Q.one_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.sub_eq_add_neg, Q.neg_add, Q.add_assoc]
      have hu2_pos : (0 : Q) < (u ^ 2).re := (hquad 2 (by omega) (by omega)).1
      have hu4_pos : (0 : Q) < (u ^ 4).re := (hquad 4 (by omega) (by omega)).1
      -- `u^4 = (u^2)^2`, and `normSq (u^2) = 1`, so `(u^4).re = 2 * ((u^2).re)^2 - 1`
      have hu4_re : (u ^ 4).re = Q.ofNat 2 * ((u ^ 2).re * (u ^ 2).re) - 1 := by
        have h4eq : u ^ 4 = (u ^ 2) * (u ^ 2) := by rw [show (4 : Nat) = 2 + 2 from rfl, CQ.pow_add]
        rw [h4eq]
        change (u ^ 2).re * (u ^ 2).re - (u ^ 2).im * (u ^ 2).im = _
        have hns2 : (u ^ 2).re * (u ^ 2).re + (u ^ 2).im * (u ^ 2).im = 1 := by
          have := CQ.normSq_pow u 2; rw [hu, Q.pow_two, Q.one_mul] at this; exact this
        have him2 : (u ^ 2).im * (u ^ 2).im = 1 - (u ^ 2).re * (u ^ 2).re := by
          rw [← hns2, Q.add_comm ((u ^ 2).re * _), Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        rw [him2, Q.ofNat_two, Q.right_distrib, Q.one_mul]
        simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
        rw [Q.add_comm (-(1 : Q)), ← Q.add_assoc]
      -- From `u.im ≥ 1/2`, `u.im^2 ≥ 1/4`, so `(u^2).re = 1 - 2*u.im^2 ≤ 1/2`!
      have hbsq : (1 : Q) / Q.ofNat 4 ≤ u.im * u.im := by
        have hmul := Q.mul_le_mul h h (q_div_nonneg (Q.ofNat_nonneg 1) h2pos) hb_nn
        rw [q_div_mul_div 1 (Q.ofNat 2) 1 (Q.ofNat 2) (Ne.symm h2pos.2) (Ne.symm h2pos.2),
            Q.one_mul, ← Q.ofNat_mul] at hmul
        exact hmul
      have hu2_le : (u ^ 2).re ≤ (1 : Q) / Q.ofNat 2 := by
        rw [hu2_re]
        have h2b : (1 : Q) / Q.ofNat 2 ≤ Q.ofNat 2 * (u.im * u.im) := by
          have h1 := Q.mul_le_mul_of_nonneg_left hbsq (Q.ofNat_nonneg 2)
          have h24 : Q.ofNat 2 * ((1 : Q) / Q.ofNat 4) = (1 : Q) / Q.ofNat 2 := by
            have h4pos : (0 : Q) < Q.ofNat 4 := Q.ofNat_pos (a := 4) (by omega)
            have h4eq : Q.ofNat 4 = Q.ofNat 2 * Q.ofNat 2 := (Q.ofNat_mul 2 2).symm
            have hm : (Q.ofNat 2 * ((1 : Q) / Q.ofNat 4)) * Q.ofNat 2 = 1 := by
              rw [Q.mul_assoc, Q.mul_comm ((1 : Q) / Q.ofNat 4), ← Q.mul_assoc, ← h4eq,
                  Q.mul_comm (Q.ofNat 4), Q.div_mul_cancel (Ne.symm h4pos.2)]
            have hd := congrArg (· / Q.ofNat 2) hm
            rwa [Q.mul_div_cancel (Ne.symm h2pos.2)] at hd
          rwa [h24] at h1
        have hsub : 1 - Q.ofNat 2 * (u.im * u.im) ≤ 1 - (1 : Q) / Q.ofNat 2 := by
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]; exact Q.add_le_add_left (Q.neg_le_neg h2b) 1
        have hhalf : 1 - (1 : Q) / Q.ofNat 2 = (1 : Q) / Q.ofNat 2 := by
          have hm : (1 - (1 : Q) / Q.ofNat 2) * Q.ofNat 2 = 1 := by
            rw [Q.sub_mul, Q.one_mul, Q.div_mul_cancel (Ne.symm h2pos.2), Q.ofNat_two,
                Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
          have hd := congrArg (· / Q.ofNat 2) hm
          rwa [Q.mul_div_cancel (Ne.symm h2pos.2)] at hd
        rwa [hhalf] at hsub
      -- Therefore `((u^2).re)^2 ≤ 1/4`, so `(u^4).re = 2*((u^2).re)^2 - 1 ≤ -1/2 < 0`!
      have hu2_sq : (u ^ 2).re * (u ^ 2).re ≤ (1 : Q) / Q.ofNat 4 := by
        have hmul := Q.mul_le_mul hu2_le hu2_le hu2_pos.1 (q_div_nonneg (Q.ofNat_nonneg 1) h2pos)
        rwa [q_div_mul_div 1 (Q.ofNat 2) 1 (Q.ofNat 2) (Ne.symm h2pos.2) (Ne.symm h2pos.2),
             Q.one_mul, ← Q.ofNat_mul] at hmul
      have hu4_le : (u ^ 4).re ≤ 0 := by
        rw [hu4_re]
        have h2u : Q.ofNat 2 * ((u ^ 2).re * (u ^ 2).re) ≤ 1 := by
          have h1 := Q.mul_le_mul_of_nonneg_left hu2_sq (Q.ofNat_nonneg 2)
          have h4pos : (0 : Q) < Q.ofNat 4 := Q.ofNat_pos (a := 4) (by omega)
          have h2le1 : Q.ofNat 2 * ((1 : Q) / Q.ofNat 4) ≤ 1 := by
            have hmul : Q.ofNat 2 * ((1 : Q) / Q.ofNat 4) = Q.ofNat 2 / Q.ofNat 4 := by
              change Q.ofNat 2 * (1 * Q.inv (Q.ofNat 4)) = Q.ofNat 2 * Q.inv (Q.ofNat 4)
              rw [Q.one_mul]
            rw [hmul, q_div_le_iff h4pos, Q.one_mul]; exact Q.ofNat_le_ofNat (by omega)
          exact Q.le_trans h1 h2le1
        have hsub := Q.add_le_add_right h2u (-(1 : Q))
        rw [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at hsub
        exact hsub
      exact q_not_le_of_lt hu4_pos hu4_le
  -- Step 2: Linear potential `Φ(z) = z.im - z.re` increases by `≥ u.im / 2` per step!
  have hstep : ∀ k, k < m →
      ((u ^ (k + 1)).im - (u ^ (k + 1)).re) - ((u ^ k).im - (u ^ k).re) ≥ u.im / Q.ofNat 2 := by
    intro k hk
    have hzk_re : (0 : Q) ≤ (u ^ k).re := by
      cases k with
      | zero => rw [CQ.pow_zero]; exact Q.ofNat_nonneg 1
      | succ k' => exact (hquad (k' + 1) (by omega) (by omega)).1.1
    have hzk_im : (0 : Q) ≤ (u ^ k).im := by
      cases k with
      | zero => rw [CQ.pow_zero]; exact Q.le_refl 0
      | succ k' => exact (hquad (k' + 1) (by omega) (by omega)).2
    have hzk_ns : (u ^ k).re * (u ^ k).re + (u ^ k).im * (u ^ k).im = 1 := by
      have := CQ.normSq_pow u k; rw [hu] at this
      have hp1 : ∀ n : Nat, (1 : Q) ^ n = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [Q.pow_succ, ih, Q.one_mul]
      rw [hp1] at this; exact this
    let x := (u ^ k).re
    let y := (u ^ k).im
    -- Exact identity: `Φ(z*u) - Φ(z) = (x + y) * u.im + (x - y) * (1 - u.re)`
    have hdiff : ((u ^ (k + 1)).im - (u ^ (k + 1)).re) - (y - x) =
                 (x + y) * u.im + (x - y) * (1 - u.re) := by
      rw [CQ.pow_succ]
      change ((x * u.im + y * u.re) - (x * u.re - y * u.im)) - (y - x) =
             (x + y) * u.im + (x - y) * (1 - u.re)
      refine Quotient.inductionOn₂ x y (fun ax ay => ?_)
      refine Quotient.inductionOn₂ u.re u.im (fun aa ab => Quotient.sound ?_)
      change (((((ax.num * ab.num) * (ay.den * aa.den) + (ay.num * aa.num) * (ax.den * ab.den)) *
                ((ax.den * aa.den) * (ay.den * ab.den)) +
                (-((ax.num * aa.num) * (ay.den * ab.den) + (-(ay.num * ab.num)) * (ax.den * aa.den))) *
                ((ax.den * ab.den) * (ay.den * aa.den))) *
               (ay.den * ax.den) +
               (-(ay.num * ax.den + (-ax.num) * ay.den)) *
               (((ax.den * ab.den) * (ay.den * aa.den)) * ((ax.den * aa.den) * (ay.den * ab.den)))) *
              (((ax.den * ay.den) * ab.den) * ((ax.den * ay.den) * (1 * aa.den)))) =
             ((((ax.num * ay.den + ay.num * ax.den) * ab.num) * ((ax.den * ay.den) * (1 * aa.den)) +
               ((ax.num * ay.den + (-ay.num) * ax.den) * (1 * aa.den + (-aa.num) * 1)) * ((ax.den * ay.den) * ab.den)) *
              ((((ax.den * ab.den) * (ay.den * aa.den)) * ((ax.den * aa.den) * (ay.den * ab.den))) * (ay.den * ax.den)))
      grind
    rw [hdiff]
    -- `x + y ≥ 1` because `(x + y)^2 = 1 + 2xy ≥ 1`
    have hxy_ge1 : (1 : Q) ≤ x + y := by
      have hsq : (1 : Q) * 1 ≤ (x + y) * (x + y) := by
        rw [Q.one_mul, Q.add_sq, hzk_ns]
        have := Q.add_le_add_left (Q.mul_nonneg (Q.ofNat_nonneg 2) (Q.mul_nonneg hzk_re hzk_im)) (1 : Q)
        rwa [Q.add_zero] at this
      exact q_le_of_sq_le_sq (q_add_nonneg hzk_re hzk_im) hsq
    -- `-(1) ≤ x - y` because `(x - y)^2 = 1 - 2xy ≤ 1`
    have hxmy_ge : -(1 : Q) ≤ x - y := by
      have hsq : (x - y) * (x - y) ≤ (1 : Q) * 1 := by
        rw [Q.one_mul, Q.sub_sq, hzk_ns]
        have hnn := Q.mul_nonneg (Q.ofNat_nonneg 2) (Q.mul_nonneg hzk_re hzk_im)
        have := Q.add_le_add_left (Q.neg_le_neg hnn) (1 : Q)
        rwa [Q.neg_zero, Q.add_zero] at this
      exact q_neg_le_of_sq_le_sq (Q.ofNat_nonneg 1) hsq
    -- `0 ≤ 1 - u.re ≤ u.im * u.im`
    have h1ma_nn : (0 : Q) ≤ 1 - u.re := by
      have ha_le1 : u.re ≤ 1 := q_le_of_sq_le_sq (Q.ofNat_nonneg 1) (by
        rw [Q.one_mul]; exact Q.le_trans (q_re_sq_le_normSq u) (by rw [hu]; exact Q.le_refl 1))
      exact Q.sub_nonneg.mpr ha_le1
    have h1ma_le : 1 - u.re ≤ u.im * u.im := one_sub_re_le_im_sq ha_pos.1 hunit
    -- Combine: `(x+y)*b + (x-y)*(1-a) ≥ 1*b + (-1)*(b^2) = b*(1 - b) ≥ b/2`!
    have hterm1 : u.im ≤ (x + y) * u.im := by
      have := Q.mul_le_mul_of_nonneg_right hxy_ge1 hb_nn; rwa [Q.one_mul] at this
    have hterm2 : -(u.im * u.im) ≤ (x - y) * (1 - u.re) := by
      calc -(u.im * u.im) ≤ -(1 - u.re) := Q.neg_le_neg h1ma_le
        _ = -(1 : Q) * (1 - u.re) := by rw [Q.neg_mul, Q.one_mul]
        _ ≤ (x - y) * (1 - u.re) := Q.mul_le_mul_of_nonneg_right hxmy_ge h1ma_nn
    have hcomb := Q.add_le_add hterm1 hterm2
    have h2pos : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
    have hble : u.im / Q.ofNat 2 ≤ u.im + -(u.im * u.im) := by
      -- `u.im * u.im ≤ u.im / 2` since `u.im ≤ 1/2`!
      have hbsq_le : u.im * u.im ≤ u.im / Q.ofNat 2 := by
        have := Q.mul_le_mul_of_nonneg_left hb_half hb_nn
        have hrw : u.im * ((1 : Q) / Q.ofNat 2) = u.im / Q.ofNat 2 := by
          change u.im * (1 * Q.inv (Q.ofNat 2)) = u.im * Q.inv (Q.ofNat 2); rw [Q.one_mul]
        rwa [hrw] at this
      have hhalf2 : u.im / Q.ofNat 2 + u.im / Q.ofNat 2 = u.im := by
        rw [q_add_div]
        have hm : u.im + u.im = u.im * Q.ofNat 2 := by
          rw [Q.ofNat_two, Q.left_distrib, Q.mul_one]
        rw [hm, Q.mul_div_cancel (Ne.symm h2pos.2)]
      have hsub := Q.add_le_add_left (Q.neg_le_neg hbsq_le) u.im
      have hl : u.im + -(u.im / Q.ofNat 2) = u.im / Q.ofNat 2 := by
        conv => lhs; arg 1; rw [← hhalf2]
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rwa [hl] at hsub
    exact Q.le_trans hble hcomb
  -- Step 3: Telescope `Φ(u^m) - Φ(1) ≥ m * (u.im / 2)`!
  have htelesc : ∀ k, k ≤ m → Q.ofNat k * (u.im / Q.ofNat 2) ≤ ((u ^ k).im - (u ^ k).re) - ((0 : Q) - 1) := by
    intro k hk
    induction k with
    | zero =>
      rw [CQ.pow_zero, Q.ofNat_zero, Q.zero_mul]
      change (0 : Q) ≤ ((0 : Q) - 1) - ((0 : Q) - 1)
      rw [Q.sub_self]; exact Q.le_refl 0
    | succ k ih =>
      have hk' : k < m := by omega
      have h1 := ih (by omega)
      have h2 := hstep k hk'
      have hadd := Q.add_le_add h1 h2
      have hLHS : Q.ofNat k * (u.im / Q.ofNat 2) + u.im / Q.ofNat 2 =
                  Q.ofNat (k + 1) * (u.im / Q.ofNat 2) := by
        rw [Q.ofNat_add, Q.right_distrib, show Q.ofNat 1 = 1 from rfl, Q.one_mul]
      have hRHS : (((u ^ k).im - (u ^ k).re) - ((0 : Q) - 1)) +
                  (((u ^ (k + 1)).im - (u ^ (k + 1)).re) - ((u ^ k).im - (u ^ k).re)) =
                  ((u ^ (k + 1)).im - (u ^ (k + 1)).re) - ((0 : Q) - 1) := by
        simp only [Q.sub_eq_add_neg]
        rw [Q.add_comm ((u ^ k).im + -(u ^ k).re + -((0 : Q) + -1)), Q.add_assoc,
            ← Q.add_assoc (-((u ^ k).im + -(u ^ k).re)), Q.neg_add_cancel, Q.zero_add]
      rwa [hLHS, hRHS] at hadd
  have htm := htelesc m (Nat.le_refl m)
  -- And `Φ(u^m) - Φ(1) = (u^m).im - (u^m).re + 1 ≤ 2`!
  have hzm_im_le1 : (u ^ m).im ≤ 1 := by
    have hns : CQ.normSq (u ^ m) = 1 := by
      rw [CQ.normSq_pow, hu]
      have hp1 : ∀ n : Nat, (1 : Q) ^ n = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [Q.pow_succ, ih, Q.one_mul]
      exact hp1 m
    exact q_le_of_sq_le_sq (Q.ofNat_nonneg 1) (by
      rw [Q.one_mul]; exact Q.le_trans (q_im_sq_le_normSq (u ^ m)) (by rw [hns]; exact Q.le_refl 1))
  have hzm_re_nn : (0 : Q) ≤ (u ^ m).re := (hquad m (by omega) (Nat.le_refl m)).1.1
  have hphi_le2 : ((u ^ m).im - (u ^ m).re) - ((0 : Q) - 1) ≤ Q.ofNat 2 := by
    have h1 : (u ^ m).im - (u ^ m).re ≤ 1 := by
      rw [Q.sub_eq_add_neg]
      have := Q.add_le_add hzm_im_le1 (Q.neg_le_neg hzm_re_nn)
      rwa [Q.neg_zero, Q.add_zero] at this
    have h2 : -((0 : Q) - 1) = 1 := by
      rw [Q.sub_eq_add_neg, Q.zero_add, Q.neg_neg]
    rw [Q.sub_eq_add_neg, h2, Q.ofNat_two]
    exact Q.add_le_add_right h1 1
  have hmb : Q.ofNat m * (u.im / Q.ofNat 2) ≤ Q.ofNat 2 := Q.le_trans htm hphi_le2
  have h2pos : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
  have him_ub : u.im ≤ Q.ofNat 4 / Q.ofNat m := by
    rw [q_le_div_iff hm_pos, Q.mul_comm]
    have hmul2 := Q.mul_le_mul_of_nonneg_right hmb h2pos.1
    have hL : (Q.ofNat m * (u.im / Q.ofNat 2)) * Q.ofNat 2 = Q.ofNat m * u.im := by
      rw [Q.mul_assoc, Q.div_mul_cancel (Ne.symm h2pos.2)]
    have hR : Q.ofNat 2 * Q.ofNat 2 = Q.ofNat 4 := (Q.ofNat_mul 2 2).symm
    rwa [hL, hR] at hmul2
  refine ⟨him_ub, ?_⟩
  -- `|u - 1|² = |1 - u|² = 2*(1 - u.re) ≤ 2*u.im² ≤ 2*(16 / m²) = 32 / m²`!
  rw [normSq_sub_comm_cq, normSq_one_sub_unit hu]
  have h1ma : 1 - u.re ≤ u.im * u.im := one_sub_re_le_im_sq ha_pos.1 hunit
  have hbsq : u.im * u.im ≤ Q.ofNat 16 / Q.ofNat (m * m) := by
    have h := Q.mul_le_mul him_ub him_ub hb_nn (q_div_nonneg (Q.ofNat_nonneg 4) hm_pos)
    rwa [q_div_mul_div (Q.ofNat 4) (Q.ofNat m) (Q.ofNat 4) (Q.ofNat m)
          (Ne.symm hm_pos.2) (Ne.symm hm_pos.2), ← Q.ofNat_mul, ← Q.ofNat_mul] at h
  have h2b := Q.mul_le_mul_of_nonneg_left (Q.le_trans h1ma hbsq) (Q.ofNat_nonneg 2)
  have hmul : Q.ofNat 2 * (Q.ofNat 16 / Q.ofNat (m * m)) = Q.ofNat 32 / Q.ofNat (m * m) := by
    change Q.ofNat 2 * (Q.ofNat 16 * Q.inv (Q.ofNat (m * m))) = Q.ofNat 32 * Q.inv (Q.ofNat (m * m))
    rw [← Q.mul_assoc, ← Q.ofNat_mul]
  rwa [hmul] at h2b

/-- MAIN PYTHAGOREAN STEPPING THEOREM: For every `m ≥ 4` and `E ≥ 40 * m`,
    there exists a Gaussian-rational unit vector `ω ∈ Q[i]` with:
    1. `|ω|² = 1` (exact)
    2. `|ω^(4m) - 1|² ≤ 32 / E²`
    3. `|ω - 1|² ≤ 32 / m²`
    4. `∀ 1 ≤ r < 4m, 1 / (64 m²) ≤ |1 - ω^r|²`. -/
theorem exists_pythagorean_root_of_unity (m E : Nat) (hm : 4 ≤ m) (hE : 48 * m ≤ E) :
    ∃ w : CQ,
      CQ.normSq w = 1 ∧
      CQ.normSq (w ^ (4 * m) - 1) ≤ Q.ofNat 32 / Q.ofNat (E * E) ∧
      CQ.normSq (w - 1) ≤ Q.ofNat 32 / Q.ofNat (m * m) ∧
      ∀ r : Nat, 1 ≤ r → r < 4 * m →
        (1 : Q) / Q.ofNat (64 * m * m) ≤ CQ.normSq (1 - w ^ r) := by
  let M := 2 * m * E
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hM_qpos : (0 : Q) < Q.ofNat M := Q.ofNat_pos hM_pos
  have hE_qpos : (0 : Q) < Q.ofNat E := Q.ofNat_pos (by omega)
  have hm_qpos : (0 : Q) < Q.ofNat m := Q.ofNat_pos (by omega)
  let t : Nat → Q := fun j => Q.ofNat j / Q.ofNat M
  let P : Nat → Prop := fun j =>
    ∀ k : Nat, 1 ≤ k → k ≤ m → (0 : Q) < (pythUnit (t j) ^ k).re ∧ (0 : Q) ≤ (pythUnit (t j) ^ k).im
  have hP0 : P 0 := by
    intro k _ _
    have ht0 : t 0 = 0 := by dsimp only [t]; rw [Q.ofNat_zero]; exact Q.zero_mul _
    rw [ht0, pythUnit_zero, cq_pow_one_base k]
    exact ⟨Q.ofNat_pos (a := 1) (by omega), Q.le_refl 0⟩
  have hnotPM : ¬ P M := by
    intro hPM
    have ht1 : t M = 1 := by
      dsimp only [t]; exact Q.mul_inv_cancel (Ne.symm hM_qpos.2)
    have h1 := (hPM 1 (by omega) (by omega)).1
    rw [ht1, pythUnit_one, CQ.pow_one] at h1
    exact h1.2 rfl
  obtain ⟨j0, hj0_lt, hPj0, hnotPj0⟩ := discrete_crossing M P hP0 hnotPM
  let u := pythUnit (t j0)
  let v := pythUnit (t (j0 + 1))
  have hu_ns : CQ.normSq u = 1 := normSq_pythUnit (t j0)
  have hv_ns : CQ.normSq v = 1 := normSq_pythUnit (t (j0 + 1))
  -- Step bound: `|v - u|² ≤ 4 / M² = 1 / (m² E²)`!
  have hvu_diff : CQ.normSq (v - u) ≤ (1 : Q) / Q.ofNat (m * m * (E * E)) := by
    have hlip := normSq_pythUnit_sub_le (t j0) (t (j0 + 1))
    have htdiff : t (j0 + 1) - t j0 = (1 : Q) / Q.ofNat M := by
      dsimp only [t]; rw [q_sub_div, q_ofNat_sub_ofNat (Nat.le_succ j0), show j0 + 1 - j0 = 1 by omega]; rfl
    rw [htdiff] at hlip
    have hsq : ((1 : Q) / Q.ofNat M) * ((1 : Q) / Q.ofNat M) = (1 : Q) / Q.ofNat (M * M) := by
      rw [q_div_mul_div 1 (Q.ofNat M) 1 (Q.ofNat M) (Ne.symm hM_qpos.2) (Ne.symm hM_qpos.2),
          Q.one_mul, ← Q.ofNat_mul]
    rw [hsq] at hlip
    have hM2 : M * M = 4 * (m * m * (E * E)) := by dsimp only [M]; grind
    have hrw : Q.ofNat 4 * ((1 : Q) / Q.ofNat (M * M)) = (1 : Q) / Q.ofNat (m * m * (E * E)) := by
      have hme_nat : 0 < m * m * (E * E) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
      have hme_pos : (0 : Q) < Q.ofNat (m * m * (E * E)) := Q.ofNat_pos hme_nat
      have hMM_pos : (0 : Q) < Q.ofNat (M * M) := Q.ofNat_pos (Nat.mul_pos hM_pos hM_pos)
      have hmul : (Q.ofNat 4 * ((1 : Q) / Q.ofNat (M * M))) * Q.ofNat (m * m * (E * E)) = 1 := by
        calc (Q.ofNat 4 * ((1 : Q) / Q.ofNat (M * M))) * Q.ofNat (m * m * (E * E))
            = (Q.ofNat 4 * Q.ofNat (m * m * (E * E))) * ((1 : Q) / Q.ofNat (M * M)) := by
                rw [Q.mul_assoc, Q.mul_comm ((1 : Q) / Q.ofNat (M * M)), ← Q.mul_assoc]
          _ = Q.ofNat (M * M) * ((1 : Q) / Q.ofNat (M * M)) := by rw [← Q.ofNat_mul, ← hM2]
          _ = 1 := by
                rw [Q.mul_comm, Q.div_mul_cancel (Ne.symm hMM_pos.2)]
      have hdiv := congrArg (· / Q.ofNat (m * m * (E * E))) hmul
      rwa [Q.mul_div_cancel (Ne.symm hme_pos.2)] at hdiv
    rwa [hrw] at hlip
  -- Helper: `(1 : Q) ^ n = 1` and `normSq (z^k) = 1` for unit `z`.
  have hpow1 : ∀ n : Nat, (1 : Q) ^ n = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Q.pow_succ, ih, Q.one_mul]
  have hu_pow_ns : ∀ k : Nat, CQ.normSq (u ^ k) = 1 := fun k => by rw [CQ.normSq_pow, hu_ns, hpow1]
  have hv_pow_ns : ∀ k : Nat, CQ.normSq (v ^ k) = 1 := fun k => by rw [CQ.normSq_pow, hv_ns, hpow1]
  -- Extract smallest `k0 ∈ [1, m]` where `v^k0` leaves `{re > 0 ∧ im ≥ 0}`!
  have hex_bad : ∃ k, k ≤ m ∧ (1 ≤ k ∧ ¬ ((0 : Q) < (v ^ k).re ∧ (0 : Q) ≤ (v ^ k).im)) := by
    apply Classical.byContradiction
    intro hnone
    apply hnotPj0
    intro k hk1 hkm
    apply Classical.byContradiction
    intro hbad
    exact hnone ⟨k, hkm, hk1, hbad⟩
  obtain ⟨k0, hk0_le, ⟨hk0_ge1, hk0_bad⟩, hk0_min⟩ := smallest_witness m _ hex_bad
  -- `v` has `v.re ≥ 0` and `v.im > 0`
  have ht1_pos : (0 : Q) < t (j0 + 1) := q_div_pos (Q.ofNat_pos (by omega)) hM_qpos
  have ht1_le1 : t (j0 + 1) ≤ 1 := by
    dsimp only [t]; rw [q_div_le_iff hM_qpos, Q.one_mul]; exact Q.ofNat_le_ofNat (by omega)
  have hv_re_nn : (0 : Q) ≤ v.re := pythUnit_re_nonneg ht1_pos.1 ht1_le1
  have hv_im_pos : (0 : Q) < v.im := pythUnit_im_pos ht1_pos
  -- Previous power `v^(k0 - 1)` is in `{re > 0 ∧ im ≥ 0}`!
  have hprev_v : (0 : Q) < (v ^ (k0 - 1)).re ∧ (0 : Q) ≤ (v ^ (k0 - 1)).im := by
    cases hk0_eq : k0 - 1 with
    | zero =>
      rw [CQ.pow_zero]; exact ⟨Q.ofNat_pos (a := 1) (by omega), Q.le_refl 0⟩
    | succ k' =>
      have hk'lt : k' + 1 < k0 := by omega
      have hnotbad := hk0_min (k' + 1) hk'lt
      apply Classical.byContradiction
      intro hnb; exact hnotbad ⟨by omega, hnb⟩
  -- Therefore `(v^k0).im > 0`, which forces `(v^k0).re ≤ 0`!
  have hvk0_im_pos : (0 : Q) < (v ^ k0).im := by
    have hk0_s : k0 = (k0 - 1) + 1 := by omega
    rw [hk0_s, CQ.pow_succ]
    change (0 : Q) < (v ^ (k0 - 1)).re * v.im + (v ^ (k0 - 1)).im * v.re
    have h1 := Q.mul_pos hprev_v.1 hv_im_pos
    have h2 := Q.mul_nonneg hprev_v.2 hv_re_nn
    have h3 := Q.add_le_add_left h2 ((v ^ (k0 - 1)).re * v.im)
    rw [Q.add_zero] at h3
    exact Q.lt_of_lt_of_le h1 h3
  have hvk0_re_le0 : (v ^ k0).re ≤ 0 := by
    rcases q_lt_trichotomy (v ^ k0).re 0 with hlt | heq | hgt
    · exact hlt.1
    · rw [heq]; exact Q.le_refl 0
    · exact absurd ⟨hgt, hvk0_im_pos.1⟩ hk0_bad
  -- Cleanly get `|v^k0 - u^k0|^2 ≤ 1 / E^2`
  have hdiff_k0 : CQ.normSq (u ^ k0 - v ^ k0) ≤ (1 : Q) / Q.ofNat (E * E) := by
    rw [normSq_sub_comm_cq]
    have h1 := normSq_pow_sub_le hv_ns hu_ns k0
    have h2 := Q.mul_le_mul_of_nonneg_left hvu_diff (Q.ofNat_nonneg (k0 * k0))
    have h3 : Q.ofNat (k0 * k0) * ((1 : Q) / Q.ofNat (m * m * (E * E))) ≤ (1 : Q) / Q.ofNat (E * E) := by
      have hkm2 : k0 * k0 ≤ m * m := Nat.mul_le_mul hk0_le hk0_le
      have hme_pos : (0 : Q) < Q.ofNat (m * m * (E * E)) :=
        Q.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)))
      have hE2_pos : (0 : Q) < Q.ofNat (E * E) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
      have hm2_pos : (0 : Q) < Q.ofNat (m * m) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
      have hl : Q.ofNat (k0 * k0) * ((1 : Q) / Q.ofNat (m * m * (E * E))) =
                Q.ofNat (k0 * k0) / Q.ofNat (m * m * (E * E)) := by
        change Q.ofNat (k0 * k0) * (1 * Q.inv _) = Q.ofNat (k0 * k0) * Q.inv _; rw [Q.one_mul]
      rw [hl, q_div_le_iff hme_pos]
      have hr : ((1 : Q) / Q.ofNat (E * E)) * Q.ofNat (m * m * (E * E)) = Q.ofNat (m * m) := by
        rw [Q.ofNat_mul (m * m) (E * E), Q.mul_comm (Q.ofNat (m * m)), ← Q.mul_assoc,
            Q.div_mul_cancel (Ne.symm hE2_pos.2), Q.one_mul]
      rw [hr]; exact Q.ofNat_le_ofNat hkm2
    exact Q.le_trans (Q.le_trans h1 h2) h3
  -- From `(v^k0).re ≤ 0 < (u^k0).re`, deduce `(u^k0).re ≤ 1 / E`!
  have huk0_quad := hPj0 k0 hk0_ge1 hk0_le
  have huk0_re_le : (u ^ k0).re ≤ (1 : Q) / Q.ofNat E := by
    have hle_diff : (u ^ k0).re ≤ (u ^ k0 - v ^ k0).re := by
      change (u ^ k0).re ≤ (u ^ k0).re - (v ^ k0).re
      rw [Q.sub_eq_add_neg]
      have hnn : (0 : Q) ≤ -(v ^ k0).re := by
        have := Q.neg_le_neg hvk0_re_le0; rwa [Q.neg_zero] at this
      have := Q.add_le_add_left hnn (u ^ k0).re; rwa [Q.add_zero] at this
    have hsq : (u ^ k0).re * (u ^ k0).re ≤ ((1 : Q) / Q.ofNat E) * ((1 : Q) / Q.ofNat E) := by
      calc (u ^ k0).re * (u ^ k0).re
          ≤ (u ^ k0 - v ^ k0).re * (u ^ k0 - v ^ k0).re := q_sq_le_sq_of_nonneg huk0_quad.1.1 hle_diff
        _ ≤ CQ.normSq (u ^ k0 - v ^ k0) := q_re_sq_le_normSq _
        _ ≤ (1 : Q) / Q.ofNat (E * E) := hdiff_k0
        _ = ((1 : Q) / Q.ofNat E) * ((1 : Q) / Q.ofNat E) := by
            rw [q_div_mul_div 1 (Q.ofNat E) 1 (Q.ofNat E) (Ne.symm hE_qpos.2) (Ne.symm hE_qpos.2),
                Q.one_mul, ← Q.ofNat_mul]
    exact q_le_of_sq_le_sq (q_div_nonneg (Q.ofNat_nonneg 1) hE_qpos) hsq
  -- Hence `(u^k0).im ≥ 1 / 2`!
  have h2pos : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
  have h4pos : (0 : Q) < Q.ofNat 4 := Q.ofNat_pos (a := 4) (by omega)
  have huk0_im_ge : (1 : Q) / Q.ofNat 2 ≤ (u ^ k0).im := by
    have h1E_le_half : (1 : Q) / Q.ofNat E ≤ (1 : Q) / Q.ofNat 2 :=
      q_div_le_div_of_le_left (Q.ofNat_nonneg 1) h2pos (Q.ofNat_le_ofNat (by omega))
    have hre_half : (u ^ k0).re ≤ (1 : Q) / Q.ofNat 2 := Q.le_trans huk0_re_le h1E_le_half
    have hre_sq : (u ^ k0).re * (u ^ k0).re ≤ (1 : Q) / Q.ofNat 4 := by
      have h := q_sq_le_sq_of_nonneg huk0_quad.1.1 hre_half
      rwa [q_div_mul_div 1 (Q.ofNat 2) 1 (Q.ofNat 2) (Ne.symm h2pos.2) (Ne.symm h2pos.2),
           Q.one_mul, ← Q.ofNat_mul] at h
    have him_sq : ((1 : Q) / Q.ofNat 2) * ((1 : Q) / Q.ofNat 2) ≤ (u ^ k0).im * (u ^ k0).im := by
      rw [q_div_mul_div 1 (Q.ofNat 2) 1 (Q.ofNat 2) (Ne.symm h2pos.2) (Ne.symm h2pos.2),
          Q.one_mul, ← Q.ofNat_mul]
      have hns : (u ^ k0).re * (u ^ k0).re + (u ^ k0).im * (u ^ k0).im = 1 := hu_pow_ns k0
      have him_eq : (u ^ k0).im * (u ^ k0).im = 1 - (u ^ k0).re * (u ^ k0).re := by
        rw [← hns, Q.add_comm ((u ^ k0).re * _), Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [him_eq, q_div_le_iff h4pos]
      have h4_re : Q.ofNat 4 * ((u ^ k0).re * (u ^ k0).re) ≤ 1 := by
        have h1 := Q.mul_le_mul_of_nonneg_left hre_sq (Q.ofNat_nonneg 4)
        rw [Q.mul_comm (Q.ofNat 4) ((1 : Q) / Q.ofNat 4), Q.div_mul_cancel (Ne.symm h4pos.2)] at h1
        exact h1
      rw [Q.sub_mul, Q.one_mul, Q.mul_comm ((u ^ k0).re * _)]
      have hsub := Q.add_le_add_left (Q.neg_le_neg h4_re) (Q.ofNat 4)
      rw [← Q.sub_eq_add_neg, show (1 : Q) = Q.ofNat 1 from rfl, q_ofNat_sub_ofNat (by omega)] at hsub
      exact Q.le_trans (Q.ofNat_le_ofNat (a := 1) (b := 3) (by omega)) hsub
    exact q_le_of_sq_le_sq huk0_quad.2 him_sq
  -- Lower bound on `u.im`: `1 / (4 * m) ≤ u.im`!
  have hu1_quad := hPj0 1 (by omega) (by omega)
  rw [CQ.pow_one] at hu1_quad
  have hu_im_ge : (1 : Q) / Q.ofNat (4 * m) ≤ u.im := by
    -- `1/4 ≤ (u^k0).im² ≤ |u^k0 - 1|² ≤ k0² * |u - 1|² = k0² * 2*(1 - u.re) ≤ 2 * m² * u.im²`
    have h14 : (1 : Q) / Q.ofNat 4 ≤ Q.ofNat (2 * m * m) * (u.im * u.im) := by
      have h1 : (1 : Q) / Q.ofNat 4 ≤ (u ^ k0).im * (u ^ k0).im := by
        have h := q_sq_le_sq_of_nonneg (q_div_nonneg (show (0 : Q) ≤ 1 from Q.ofNat_nonneg 1) h2pos) huk0_im_ge
        rwa [q_div_mul_div 1 (Q.ofNat 2) 1 (Q.ofNat 2) (Ne.symm h2pos.2) (Ne.symm h2pos.2),
             Q.one_mul, ← Q.ofNat_mul] at h
      have h2 : (u ^ k0).im * (u ^ k0).im ≤ CQ.normSq (u ^ k0 - 1) := by
        have him : (u ^ k0 - 1).im = (u ^ k0).im := by
          change (u ^ k0).im - 0 = (u ^ k0).im
          rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
        rw [← him]; exact q_im_sq_le_normSq _
      have h3 : CQ.normSq (u ^ k0 - 1) ≤ Q.ofNat (k0 * k0) * CQ.normSq (u - 1) := by
        have := normSq_pow_sub_le hu_ns CQ.normSq_one k0
        rwa [cq_pow_one_base k0] at this
      have h4 : CQ.normSq (u - 1) ≤ Q.ofNat 2 * (u.im * u.im) := by
        rw [normSq_sub_comm_cq, normSq_one_sub_unit hu_ns]
        exact Q.mul_le_mul_of_nonneg_left (one_sub_re_le_im_sq hu1_quad.1.1 hu_ns) (Q.ofNat_nonneg 2)
      have h5 : Q.ofNat (k0 * k0) * CQ.normSq (u - 1) ≤ Q.ofNat (2 * m * m) * (u.im * u.im) := by
        calc Q.ofNat (k0 * k0) * CQ.normSq (u - 1)
            ≤ Q.ofNat (k0 * k0) * (Q.ofNat 2 * (u.im * u.im)) :=
              Q.mul_le_mul_of_nonneg_left h4 (Q.ofNat_nonneg _)
          _ = Q.ofNat (2 * (k0 * k0)) * (u.im * u.im) := by
              rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat (k0 * k0)), ← Q.ofNat_mul]
          _ ≤ Q.ofNat (2 * m * m) * (u.im * u.im) := by
              have hle : 2 * (k0 * k0) ≤ 2 * m * m := by
                have := Nat.mul_le_mul hk0_le hk0_le; grind
              exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le_ofNat hle) (Q.sq_nonneg u.im)
      exact Q.le_trans (Q.le_trans h1 h2) (Q.le_trans h3 h5)
    have h4m_pos : (0 : Q) < Q.ofNat (4 * m) := Q.ofNat_pos (by omega)
    have hsq : ((1 : Q) / Q.ofNat (4 * m)) * ((1 : Q) / Q.ofNat (4 * m)) ≤ u.im * u.im := by
      rw [q_div_mul_div 1 (Q.ofNat (4 * m)) 1 (Q.ofNat (4 * m)) (Ne.symm h4m_pos.2) (Ne.symm h4m_pos.2),
          Q.one_mul, ← Q.ofNat_mul]
      have h16m_pos : (0 : Q) < Q.ofNat ((4 * m) * (4 * m)) :=
        Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
      rw [q_div_le_iff h16m_pos]
      have h4_14 : (1 : Q) ≤ Q.ofNat 4 * (Q.ofNat (2 * m * m) * (u.im * u.im)) := by
        have h := Q.mul_le_mul_of_nonneg_left h14 (Q.ofNat_nonneg 4)
        rwa [Q.mul_comm (Q.ofNat 4), Q.div_mul_cancel (Ne.symm h4pos.2)] at h
      have hcoef : Q.ofNat 4 * Q.ofNat (2 * m * m) ≤ Q.ofNat ((4 * m) * (4 * m)) := by
        rw [← Q.ofNat_mul]; exact Q.ofNat_le_ofNat (by grind)
      calc (1 : Q) ≤ Q.ofNat 4 * (Q.ofNat (2 * m * m) * (u.im * u.im)) := h4_14
        _ = (Q.ofNat 4 * Q.ofNat (2 * m * m)) * (u.im * u.im) := (Q.mul_assoc _ _ _).symm
        _ ≤ Q.ofNat ((4 * m) * (4 * m)) * (u.im * u.im) :=
            Q.mul_le_mul_of_nonneg_right hcoef (Q.sq_nonneg u.im)
        _ = u.im * u.im * Q.ofNat ((4 * m) * (4 * m)) := Q.mul_comm _ _
    exact q_le_of_sq_le_sq hu1_quad.2 hsq
  -- Step: Prove `k0 = m`! If `k0 < m`, `(u^(k0+1)).re < 0`, contradicting `hPj0 (k0+1)`!
  have hk0_eq_m : k0 = m := by
    cases Nat.lt_or_eq_of_le hk0_le with
    | inr heq => exact heq
    | inl hlt =>
      exfalso
      have hnext := (hPj0 (k0 + 1) (by omega) (by omega)).1
      rw [CQ.pow_succ] at hnext
      change (0 : Q) < (u ^ k0).re * u.re - (u ^ k0).im * u.im at hnext
      have hu_re_le1 : u.re ≤ 1 := q_le_of_sq_le_sq (Q.ofNat_nonneg 1) (by
        rw [Q.one_mul]; exact Q.le_trans (q_re_sq_le_normSq u) (by rw [hu_ns]; exact Q.le_refl 1))
      have ht1 : (u ^ k0).re * u.re ≤ (1 : Q) / Q.ofNat E := by
        calc (u ^ k0).re * u.re ≤ (u ^ k0).re * 1 := Q.mul_le_mul_of_nonneg_left hu_re_le1 huk0_quad.1.1
          _ = (u ^ k0).re := Q.mul_one _
          _ ≤ (1 : Q) / Q.ofNat E := huk0_re_le
      have h4m_pos : (0 : Q) < Q.ofNat (4 * m) := Q.ofNat_pos (by omega)
      have h8m_pos : (0 : Q) < Q.ofNat (8 * m) := Q.ofNat_pos (by omega)
      have ht2 : (1 : Q) / Q.ofNat (8 * m) ≤ (u ^ k0).im * u.im := by
        have h := Q.mul_le_mul huk0_im_ge hu_im_ge (q_div_nonneg (show (0 : Q) ≤ 1 from Q.ofNat_nonneg 1) h4m_pos) huk0_quad.2
        rw [q_div_mul_div 1 (Q.ofNat 2) 1 (Q.ofNat (4 * m)) (Ne.symm h2pos.2) (Ne.symm h4m_pos.2),
            Q.one_mul, ← Q.ofNat_mul, show 2 * (4 * m) = 8 * m by omega] at h
        exact h
      have h1E_le_8m : (1 : Q) / Q.ofNat E ≤ (1 : Q) / Q.ofNat (8 * m) :=
        q_div_le_div_of_le_left (Q.ofNat_nonneg 1) h8m_pos (Q.ofNat_le_ofNat (by omega))
      have hle0 : (u ^ k0).re * u.re - (u ^ k0).im * u.im ≤ 0 := by
        have hsub := Q.add_le_add (Q.le_trans ht1 h1E_le_8m) (Q.neg_le_neg ht2)
        rwa [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at hsub
      exact q_not_le_of_lt hnext hle0
  -- Substitute `k0 = m`! Now `|u^m - I|^2 ≤ 2 / E^2`!
  subst k0
  have hum_I : CQ.normSq (u ^ m - CQ.I) ≤ Q.ofNat 2 / Q.ofNat (E * E) := by
    have hns_m : (u ^ m).re * (u ^ m).re + (u ^ m).im * (u ^ m).im = 1 := hu_pow_ns m
    have h1 : CQ.normSq (u ^ m - CQ.I) = Q.ofNat 2 * (1 - (u ^ m).im) := by
      unfold CQ.normSq CQ.I
      change ((u ^ m).re - 0) * ((u ^ m).re - 0) + ((u ^ m).im - 1) * ((u ^ m).im - 1) = _
      have hz : (u ^ m).re - 0 = (u ^ m).re := by rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
      rw [hz, Q.sub_sq, Q.one_mul, Q.mul_one]
      have hre : (u ^ m).re * (u ^ m).re + ((u ^ m).im * (u ^ m).im + 1 + -(Q.ofNat 2 * (u ^ m).im)) =
                 ((u ^ m).re * (u ^ m).re + (u ^ m).im * (u ^ m).im) + 1 + -(Q.ofNat 2 * (u ^ m).im) := by
        rw [← Q.add_assoc, ← Q.add_assoc]
      rw [hre, hns_m, ← Q.ofNat_two, Q.mul_sub, Q.mul_one, Q.sub_eq_add_neg]
    rw [h1]
    have h2 : 1 - (u ^ m).im ≤ (u ^ m).re * (u ^ m).re :=
      one_sub_re_le_im_sq huk0_quad.2 (by rw [Q.add_comm]; exact hns_m)
    have h3 : (u ^ m).re * (u ^ m).re ≤ (1 : Q) / Q.ofNat (E * E) := by
      have h := q_sq_le_sq_of_nonneg huk0_quad.1.1 huk0_re_le
      rwa [q_div_mul_div 1 (Q.ofNat E) 1 (Q.ofNat E) (Ne.symm hE_qpos.2) (Ne.symm hE_qpos.2),
           Q.one_mul, ← Q.ofNat_mul] at h
    have h4 := Q.mul_le_mul_of_nonneg_left (Q.le_trans h2 h3) (Q.ofNat_nonneg 2)
    have hrw : Q.ofNat 2 * ((1 : Q) / Q.ofNat (E * E)) = Q.ofNat 2 / Q.ofNat (E * E) := by
      change Q.ofNat 2 * (1 * Q.inv _) = Q.ofNat 2 * Q.inv _; rw [Q.one_mul]
    rwa [hrw] at h4
  -- Hence `|u^(4m) - 1|^2 ≤ 16 * |u^m - I|^2 ≤ 32 / E^2`!
  have hu4m : CQ.normSq (u ^ (4 * m) - 1) ≤ Q.ofNat 32 / Q.ofNat (E * E) := by
    have hI4 : CQ.I ^ 4 = 1 := by
      rw [show (4 : Nat) = 2 + 2 from rfl, CQ.pow_add, CQ.pow_succ, CQ.pow_one]
      have hI2 : CQ.I * CQ.I = -(1 : CQ) := by
        apply CQ.ext
        · change (0 : Q) * 0 - 1 * 1 = -1; rw [Q.zero_mul, Q.one_mul, Q.sub_eq_add_neg, Q.zero_add]
        · change (0 : Q) * 1 + 1 * 0 = -0; rw [Q.zero_mul, Q.mul_zero, Q.add_zero, Q.neg_zero]
      rw [hI2]
      apply CQ.ext
      · change (-1 : Q) * (-1) - (-0) * (-0) = 1
        rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.one_mul, Q.neg_zero, Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
      · change (-1 : Q) * (-0) + (-0) * (-1) = 0
        rw [Q.neg_zero, Q.mul_zero, Q.zero_mul, Q.add_zero]
    have hI_ns : CQ.normSq CQ.I = 1 := by
      unfold CQ.normSq CQ.I; simp only [Q.zero_mul, Q.one_mul, Q.zero_add]
    have hpow : u ^ (4 * m) = (u ^ m) ^ 4 := by rw [Nat.mul_comm, CQ.pow_mul]
    rw [hpow, ← hI4]
    have h1 := normSq_pow_sub_le (hu_pow_ns m) hI_ns 4
    have h2 := Q.mul_le_mul_of_nonneg_left hum_I (Q.ofNat_nonneg (4 * 4))
    have hrw : Q.ofNat (4 * 4) * (Q.ofNat 2 / Q.ofNat (E * E)) = Q.ofNat 32 / Q.ofNat (E * E) := by
      change Q.ofNat 16 * (Q.ofNat 2 * Q.inv _) = Q.ofNat 32 * Q.inv _
      rw [← Q.mul_assoc, ← Q.ofNat_mul]
    rw [hrw] at h2
    exact Q.le_trans h1 h2
  -- Upper bound on `|u - 1|² ≤ 32 / m²` from `first_quadrant_im_upper`!
  have hup := (first_quadrant_im_upper hm hu_ns hPj0).2
  -- Lower bound on `|1 - u^r|² ≥ 1 / (64 m²)` for ALL `1 ≤ r < 4m`!
  have hlower : ∀ r : Nat, 1 ≤ r → r < 4 * m →
      (1 : Q) / Q.ofNat (64 * m * m) ≤ CQ.normSq (1 - u ^ r) := by
    -- Sub-claim A: for `1 ≤ s ≤ m`, `(u^s).re ≤ u.re`, so `|1 - u^s|² ≥ |1 - u|² ≥ 1 / (16 m²)`!
    have hquad1 : ∀ s : Nat, 1 ≤ s → s ≤ m → (1 : Q) / Q.ofNat (16 * m * m) ≤ CQ.normSq (1 - u ^ s) := by
      have hmon : ∀ s : Nat, 1 ≤ s → s ≤ m → (u ^ s).re ≤ u.re := by
        intro s hs1 hsm
        induction s with
        | zero => omega
        | succ s ih =>
          cases s with
          | zero => rw [CQ.pow_one]; exact Q.le_refl _
          | succ s' =>
            have hprev_re : (u ^ (s' + 1)).re ≤ u.re := ih (by omega) (by omega)
            have hprev_q := hPj0 (s' + 1) (by omega) (by omega)
            rw [CQ.pow_succ]
            change (u ^ (s' + 1)).re * u.re - (u ^ (s' + 1)).im * u.im ≤ u.re
            have h1 : (u ^ (s' + 1)).re * u.re ≤ u.re := by
              have hu_le1 : u.re ≤ 1 := q_le_of_sq_le_sq (Q.ofNat_nonneg 1) (by
                rw [Q.one_mul]; exact Q.le_trans (q_re_sq_le_normSq u) (by rw [hu_ns]; exact Q.le_refl 1))
              have hp_le1 : (u ^ (s' + 1)).re ≤ 1 := Q.le_trans hprev_re hu_le1
              have := Q.mul_le_mul_of_nonneg_right hp_le1 hu1_quad.1.1
              rwa [Q.one_mul] at this
            have h2 : (0 : Q) ≤ (u ^ (s' + 1)).im * u.im := Q.mul_nonneg hprev_q.2 hu1_quad.2
            rw [Q.sub_eq_add_neg]
            have h3 := Q.add_le_add h1 (Q.neg_le_neg h2)
            rwa [Q.neg_zero, Q.add_zero] at h3
      intro s hs1 hsm
      have hre_le := hmon s hs1 hsm
      have h1 : CQ.normSq (1 - u) ≤ CQ.normSq (1 - u ^ s) := by
        rw [normSq_one_sub_unit hu_ns, normSq_one_sub_unit (hu_pow_ns s)]
        have hsub : 1 - u.re ≤ 1 - (u ^ s).re := by
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]; exact Q.add_le_add_left (Q.neg_le_neg hre_le) 1
        exact Q.mul_le_mul_of_nonneg_left hsub (Q.ofNat_nonneg 2)
      have h2 : (1 : Q) / Q.ofNat (16 * m * m) ≤ CQ.normSq (1 - u) := by
        have him : u.im * u.im ≤ CQ.normSq (1 - u) := by
          have hneg : (1 - u).im = -u.im := by change (0 : Q) - u.im = -u.im; rw [Q.sub_eq_add_neg, Q.zero_add]
          have := q_im_sq_le_normSq (1 - u)
          rwa [hneg, Q.neg_mul, Q.mul_neg, Q.neg_neg] at this
        have h4m_pos : (0 : Q) < Q.ofNat (4 * m) := Q.ofNat_pos (by omega)
        have hsq := q_sq_le_sq_of_nonneg (q_div_nonneg (show (0 : Q) ≤ 1 from Q.ofNat_nonneg 1) h4m_pos) hu_im_ge
        rw [q_div_mul_div 1 (Q.ofNat (4 * m)) 1 (Q.ofNat (4 * m)) (Ne.symm h4m_pos.2) (Ne.symm h4m_pos.2),
            Q.one_mul, ← Q.ofNat_mul, show (4 * m) * (4 * m) = 16 * m * m by grind] at hsq
        exact Q.le_trans hsq him
      exact Q.le_trans h2 h1
    -- Helper: `1 / (64 m²) ≤ 1 / (16 m²)` and `1 / (64 m²) ≤ 1`!
    have h64_le_16 : (1 : Q) / Q.ofNat (64 * m * m) ≤ (1 : Q) / Q.ofNat (16 * m * m) :=
      q_div_le_div_of_le_left (Q.ofNat_nonneg 1)
        (Q.ofNat_pos (by have := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m); grind))
        (Q.ofNat_le_ofNat (by grind))
    have h64_le_1 : (1 : Q) / Q.ofNat (64 * m * m) ≤ 1 := by
      have hp : (0 : Q) < Q.ofNat (64 * m * m) :=
        Q.ofNat_pos (by have := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m); grind)
      rw [q_div_le_iff hp, Q.one_mul]
      exact Q.ofNat_le_ofNat (by have := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m); grind)
    have hge1_of_re_le_half : ∀ z : CQ, CQ.normSq z = 1 → z.re ≤ (1 : Q) / Q.ofNat 2 → (1 : Q) ≤ CQ.normSq (1 - z) := by
      intro z hz hre
      rw [normSq_one_sub_unit hz]
      have h1 : (1 : Q) / Q.ofNat 2 ≤ 1 - z.re := by
        have hsub := Q.add_le_add_left (Q.neg_le_neg hre) (1 : Q)
        rw [← Q.sub_eq_add_neg] at hsub
        have hhalf : 1 - (1 : Q) / Q.ofNat 2 = (1 : Q) / Q.ofNat 2 := by
          have hm : (1 - (1 : Q) / Q.ofNat 2) * Q.ofNat 2 = 1 := by
            rw [Q.sub_mul, Q.one_mul, Q.div_mul_cancel (Ne.symm h2pos.2), Q.ofNat_two,
                Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
          have hd := congrArg (· / Q.ofNat 2) hm
          rwa [Q.mul_div_cancel (Ne.symm h2pos.2)] at hd
        rwa [hhalf] at hsub
      have hmul := Q.mul_le_mul_of_nonneg_left h1 (Q.ofNat_nonneg 2)
      rwa [Q.mul_comm (Q.ofNat 2), Q.div_mul_cancel (Ne.symm h2pos.2)] at hmul
    intro r hr1 hrlt
    by_cases h1 : r ≤ m
    · exact Q.le_trans h64_le_16 (hquad1 r hr1 h1)
    · by_cases h2 : r ≤ 2 * m
      · -- Quadrant 2: `r = m + s`, `1 ≤ s ≤ m`
        let s := r - m
        have hrs : r = m + s := by omega
        have hs1 : 1 ≤ s := by omega
        have hsm : s ≤ m := by omega
        have hre_le : (u ^ r).re ≤ (1 : Q) / Q.ofNat 2 := by
          have h1d : u ^ r = (u ^ m - CQ.I) * u ^ s + CQ.I * u ^ s := by
            rw [← CQ.right_distrib, cq_sub_add_cancel, ← CQ.pow_add, ← hrs]
          rw [h1d]
          change ((u ^ m - CQ.I) * u ^ s).re + (CQ.I * u ^ s).re ≤ (1 : Q) / Q.ofNat 2
          have hIus_re : (CQ.I * u ^ s).re ≤ 0 := by
            change (0 : Q) * (u ^ s).re - 1 * (u ^ s).im ≤ 0
            rw [Q.zero_mul, Q.one_mul, Q.sub_eq_add_neg, Q.zero_add]
            have := Q.neg_le_neg (hPj0 s hs1 hsm).2; rwa [Q.neg_zero] at this
          have herr_re : ((u ^ m - CQ.I) * u ^ s).re ≤ (1 : Q) / Q.ofNat 2 := by
            have hns : CQ.normSq ((u ^ m - CQ.I) * u ^ s) ≤ (1 : Q) / Q.ofNat 4 := by
              rw [CQ.normSq_mul, hu_pow_ns s, Q.mul_one]
              have h2E : Q.ofNat 2 / Q.ofNat (E * E) ≤ (1 : Q) / Q.ofNat 4 := by
                have hE2p : (0 : Q) < Q.ofNat (E * E) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
                rw [q_div_le_iff hE2p]
                have hm1 : (1 : Q) / Q.ofNat 4 * Q.ofNat (E * E) = Q.ofNat (E * E) / Q.ofNat 4 := by
                  change (1 * Q.inv _) * _ = _ * Q.inv _; rw [Q.one_mul, Q.mul_comm]
                rw [hm1, q_le_div_iff h4pos, ← Q.ofNat_mul]
                exact Q.ofNat_le_ofNat (Nat.mul_le_mul (by omega : 2 ≤ E) (by omega : 4 ≤ E))
              exact Q.le_trans hum_I h2E
            have hsq : ((u ^ m - CQ.I) * u ^ s).re * ((u ^ m - CQ.I) * u ^ s).re ≤
                       ((1 : Q) / Q.ofNat 2) * ((1 : Q) / Q.ofNat 2) := by
              rw [q_div_mul_div 1 (Q.ofNat 2) 1 (Q.ofNat 2) (Ne.symm h2pos.2) (Ne.symm h2pos.2),
                  Q.one_mul, ← Q.ofNat_mul]
              exact Q.le_trans (q_re_sq_le_normSq _) hns
            exact q_le_of_sq_le_sq (q_div_nonneg (Q.ofNat_nonneg 1) h2pos) hsq
          have hadd := Q.add_le_add herr_re hIus_re
          rwa [Q.add_zero] at hadd
        exact Q.le_trans h64_le_1 (hge1_of_re_le_half (u ^ r) (hu_pow_ns r) hre_le)
      · by_cases h3 : r ≤ 3 * m
        · -- Quadrant 3: `r = 2m + s`, `1 ≤ s ≤ m`
          let s := r - 2 * m
          have hrs : r = 2 * m + s := by omega
          have hs1 : 1 ≤ s := by omega
          have hsm : s ≤ m := by omega
          have hI2 : CQ.I ^ 2 = -(1 : CQ) := by
            rw [CQ.pow_succ, CQ.pow_one]
            apply CQ.ext
            · change (0 : Q) * 0 - 1 * 1 = -1; rw [Q.zero_mul, Q.one_mul, Q.sub_eq_add_neg, Q.zero_add]
            · change (0 : Q) * 1 + 1 * 0 = -0; rw [Q.zero_mul, Q.mul_zero, Q.add_zero, Q.neg_zero]
          have hI_ns : CQ.normSq CQ.I = 1 := by
            unfold CQ.normSq CQ.I; simp only [Q.zero_mul, Q.one_mul, Q.zero_add]
          have hu2m_err : CQ.normSq (u ^ (2 * m) - CQ.I ^ 2) ≤ Q.ofNat 8 / Q.ofNat (E * E) := by
            rw [show 2 * m = m * 2 by omega, CQ.pow_mul]
            have h1 := normSq_pow_sub_le (hu_pow_ns m) hI_ns 2
            have h2 := Q.mul_le_mul_of_nonneg_left hum_I (Q.ofNat_nonneg (2 * 2))
            have hrw : Q.ofNat (2 * 2) * (Q.ofNat 2 / Q.ofNat (E * E)) = Q.ofNat 8 / Q.ofNat (E * E) := by
              change Q.ofNat 4 * (Q.ofNat 2 * Q.inv _) = Q.ofNat 8 * Q.inv _
              rw [← Q.mul_assoc, ← Q.ofNat_mul]
            rw [hrw] at h2
            exact Q.le_trans h1 h2
          have hre_le : (u ^ r).re ≤ (1 : Q) / Q.ofNat 2 := by
            have h1d : u ^ r = (u ^ (2 * m) - CQ.I ^ 2) * u ^ s + CQ.I ^ 2 * u ^ s := by
              rw [← CQ.right_distrib, cq_sub_add_cancel, ← CQ.pow_add, ← hrs]
            rw [h1d]
            change ((u ^ (2 * m) - CQ.I ^ 2) * u ^ s).re + (CQ.I ^ 2 * u ^ s).re ≤ (1 : Q) / Q.ofNat 2
            have hneg_re : (CQ.I ^ 2 * u ^ s).re ≤ 0 := by
              rw [hI2]
              change (-1 : Q) * (u ^ s).re - (-0) * (u ^ s).im ≤ 0
              rw [Q.neg_mul, Q.one_mul, Q.neg_zero, Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
              have := Q.neg_le_neg (hPj0 s hs1 hsm).1.1; rwa [Q.neg_zero] at this
            have herr_re : ((u ^ (2 * m) - CQ.I ^ 2) * u ^ s).re ≤ (1 : Q) / Q.ofNat 2 := by
              have hns : CQ.normSq ((u ^ (2 * m) - CQ.I ^ 2) * u ^ s) ≤ (1 : Q) / Q.ofNat 4 := by
                rw [CQ.normSq_mul, hu_pow_ns s, Q.mul_one]
                have h8E : Q.ofNat 8 / Q.ofNat (E * E) ≤ (1 : Q) / Q.ofNat 4 := by
                  have hE2p : (0 : Q) < Q.ofNat (E * E) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
                  rw [q_div_le_iff hE2p]
                  have hm1 : (1 : Q) / Q.ofNat 4 * Q.ofNat (E * E) = Q.ofNat (E * E) / Q.ofNat 4 := by
                    change (1 * Q.inv _) * _ = _ * Q.inv _; rw [Q.one_mul, Q.mul_comm]
                  rw [hm1, q_le_div_iff h4pos, ← Q.ofNat_mul]
                  exact Q.ofNat_le_ofNat (Nat.mul_le_mul (by omega : 8 ≤ E) (by omega : 4 ≤ E))
                exact Q.le_trans hu2m_err h8E
              have hsq : ((u ^ (2 * m) - CQ.I ^ 2) * u ^ s).re * ((u ^ (2 * m) - CQ.I ^ 2) * u ^ s).re ≤
                         ((1 : Q) / Q.ofNat 2) * ((1 : Q) / Q.ofNat 2) := by
                rw [q_div_mul_div 1 (Q.ofNat 2) 1 (Q.ofNat 2) (Ne.symm h2pos.2) (Ne.symm h2pos.2),
                    Q.one_mul, ← Q.ofNat_mul]
                exact Q.le_trans (q_re_sq_le_normSq _) hns
              exact q_le_of_sq_le_sq (q_div_nonneg (Q.ofNat_nonneg 1) h2pos) hsq
            have hadd := Q.add_le_add herr_re hneg_re
            rwa [Q.add_zero] at hadd
          exact Q.le_trans h64_le_1 (hge1_of_re_le_half (u ^ r) (hu_pow_ns r) hre_le)
        · -- Quadrant 4: `3m < r < 4m`, set `t = 4m - r ∈ [1, m - 1]`
          let q := 4 * m - r
          have hq1 : 1 ≤ q := by omega
          have hqm : q ≤ m := by omega
          have hqr : q + r = 4 * m := by omega
          have hid : (1 : CQ) - u ^ q = u ^ q * (u ^ r - 1) + (1 - u ^ (4 * m)) := by
            have hmul : u ^ q * (u ^ r - 1) = u ^ (4 * m) - u ^ q := by
              rw [CQ.mul_sub, ← CQ.pow_add, hqr, CQ.mul_one]
            rw [hmul]
            apply CQ.ext
            · change (1 : Q) - (u ^ q).re = ((u ^ (4 * m)).re - (u ^ q).re) + (1 - (u ^ (4 * m)).re)
              simp only [Q.sub_eq_add_neg]
              rw [Q.add_comm ((u ^ (4 * m)).re + -(u ^ q).re), Q.add_assoc,
                  ← Q.add_assoc (-(u ^ (4 * m)).re), Q.neg_add_cancel, Q.zero_add]
            · change (0 : Q) - (u ^ q).im = ((u ^ (4 * m)).im - (u ^ q).im) + (0 - (u ^ (4 * m)).im)
              simp only [Q.sub_eq_add_neg]
              rw [Q.zero_add, Q.zero_add, Q.add_comm ((u ^ (4 * m)).im + -(u ^ q).im), ← Q.add_assoc,
                  Q.neg_add_cancel, Q.zero_add]
          have htri := CQ.normSq_add_le (u ^ q * (u ^ r - 1)) (1 - u ^ (4 * m))
          rw [← hid, CQ.normSq_mul, hu_pow_ns q, Q.one_mul, normSq_sub_comm_cq (u ^ r) 1,
              normSq_sub_comm_cq 1 (u ^ (4 * m))] at htri
          -- `1/(16 m²) ≤ |1 - u^q|² ≤ 2|1 - u^r|² + 2|u^(4m) - 1|²`, and `2|u^(4m) - 1|² ≤ 1/(32 m²)`!
          have h16 := hquad1 q hq1 hqm
          have herr2 : Q.ofNat 2 * CQ.normSq (u ^ (4 * m) - 1) ≤ (1 : Q) / Q.ofNat (32 * m * m) := by
            have h1 := Q.mul_le_mul_of_nonneg_left hu4m (Q.ofNat_nonneg 2)
            have hrw : Q.ofNat 2 * (Q.ofNat 32 / Q.ofNat (E * E)) = Q.ofNat 64 / Q.ofNat (E * E) := by
              change Q.ofNat 2 * (Q.ofNat 32 * Q.inv _) = Q.ofNat 64 * Q.inv _
              rw [← Q.mul_assoc, ← Q.ofNat_mul]
            rw [hrw] at h1
            have hE2p : (0 : Q) < Q.ofNat (E * E) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
            have h32p : (0 : Q) < Q.ofNat (32 * m * m) :=
              Q.ofNat_pos (by have := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m); grind)
            have h64_32 : Q.ofNat 64 / Q.ofNat (E * E) ≤ (1 : Q) / Q.ofNat (32 * m * m) := by
              rw [q_div_le_iff hE2p]
              have hm1 : (1 : Q) / Q.ofNat (32 * m * m) * Q.ofNat (E * E) =
                         Q.ofNat (E * E) / Q.ofNat (32 * m * m) := by
                change (1 * Q.inv _) * _ = _ * Q.inv _; rw [Q.one_mul, Q.mul_comm]
              rw [hm1, q_le_div_iff h32p, ← Q.ofNat_mul]
              have h64_32_nat : 64 * (32 * m * m) ≤ E * E := by
                have hsq1 : (48 * m) * (48 * m) ≤ E * E := Nat.mul_le_mul hE hE
                have hsq2 : 64 * (32 * m * m) ≤ (48 * m) * (48 * m) := by
                  have hA : 64 * (32 * m * m) = 2048 * (m * m) := by
                    rw [Nat.mul_assoc 32 m m, ← Nat.mul_assoc 64 32 (m * m)]
                  have hB : (48 * m) * (48 * m) = 2304 * (m * m) := by
                    rw [Nat.mul_assoc 48 m (48 * m), Nat.mul_left_comm m 48 m, ← Nat.mul_assoc 48 48 (m * m)]
                  rw [hA, hB]
                  exact Nat.mul_le_mul_right (m * m) (by omega)
                exact Nat.le_trans hsq2 hsq1
              exact Q.ofNat_le_ofNat h64_32_nat
            exact Q.le_trans h1 h64_32
          have h32_le : (1 : Q) / Q.ofNat (32 * m * m) ≤ Q.ofNat 2 * CQ.normSq (1 - u ^ r) := by
            have hsum := Q.le_trans h16 (Q.le_trans htri (Q.add_le_add_left herr2 _))
            have hsplit : (1 : Q) / Q.ofNat (16 * m * m) =
                          (1 : Q) / Q.ofNat (32 * m * m) + (1 : Q) / Q.ofNat (32 * m * m) := by
              rw [q_add_div]
              have h32p : (0 : Q) < Q.ofNat (32 * m * m) :=
                Q.ofNat_pos (by have := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m); grind)
              have h16p : (0 : Q) < Q.ofNat (16 * m * m) :=
                Q.ofNat_pos (by have := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m); grind)
              have hmul : ((1 : Q) / Q.ofNat (16 * m * m)) * Q.ofNat (32 * m * m) = 1 + 1 := by
                have h32eq : Q.ofNat (32 * m * m) = Q.ofNat (16 * m * m) * Q.ofNat 2 := by
                  rw [← Q.ofNat_mul]; congr 1; grind
                rw [h32eq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h16p.2), Q.one_mul, Q.ofNat_two]
              have hd := congrArg (· / Q.ofNat (32 * m * m)) hmul
              rwa [Q.mul_div_cancel (Ne.symm h32p.2)] at hd
            rw [hsplit] at hsum
            have hsub := Q.add_le_add_right hsum (-((1 : Q) / Q.ofNat (32 * m * m)))
            rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hsub
          have hdiv := Q.div_le_div_of_nonneg_right h32_le h2pos
          rw [Q.mul_comm (Q.ofNat 2), Q.mul_div_cancel (Ne.symm h2pos.2)] at hdiv
          have h64eq : ((1 : Q) / Q.ofNat (32 * m * m)) / Q.ofNat 2 = (1 : Q) / Q.ofNat (64 * m * m) := by
            have h32p : (0 : Q) < Q.ofNat (32 * m * m) :=
              Q.ofNat_pos (by have := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m); grind)
            have hrw : ((1 : Q) / Q.ofNat (32 * m * m)) / Q.ofNat 2 =
                       ((1 : Q) / Q.ofNat (32 * m * m)) * ((1 : Q) / Q.ofNat 2) := by
              change _ * Q.inv (Q.ofNat 2) = _ * (1 * Q.inv (Q.ofNat 2)); rw [Q.one_mul]
            rw [hrw, q_div_mul_div 1 (Q.ofNat (32 * m * m)) 1 (Q.ofNat 2) (Ne.symm h32p.2) (Ne.symm h2pos.2),
                Q.one_mul, ← Q.ofNat_mul, show 32 * m * m * 2 = 64 * m * m by grind]
          rwa [h64eq] at hdiv
  exact ⟨u, hu_ns, hu4m, hup, hlower⟩

end IntegerRoth
end Unexplored

