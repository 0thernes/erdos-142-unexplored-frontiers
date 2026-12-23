/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 1 (M01 / F01 / B16): Unconditional Quantitative Integer Roth's Theorem
`r_3(N) = O(N / log log N)` + Explicit Double-Exponential Rate + Quantitative
Integer Varnavides Supersaturation (1959), built on `IntegerRothPythagorean`.
-/

import Unexplored.IntegerRothPythagorean

namespace Unexplored
namespace IntegerRoth

open Unexplored

/-! ## Section 3: Approximate Orthogonality & Parseval in `Q[i]` -/

theorem cq_mul_conj_self (z : CQ) : z * CQ.conj z = CQ.ofQ (CQ.normSq z) := by
  apply CQ.ext
  · change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
    rw [Q.mul_neg, Q.sub_eq_add_neg, Q.neg_neg]
  · change z.re * (-z.im) + z.im * z.re = 0
    rw [Q.mul_neg, Q.mul_comm z.im z.re, Q.neg_add_cancel]

theorem cq_mul_conj_unit {w : CQ} (hw : CQ.normSq w = 1) : w * CQ.conj w = 1 := by
  rw [cq_mul_conj_self, hw]; rfl

theorem cq_conj_pow (z : CQ) : ∀ k : Nat, CQ.conj (z ^ k) = (CQ.conj z) ^ k
  | 0 => by
      rw [CQ.pow_zero, CQ.pow_zero]
      apply CQ.ext
      · rfl
      · change -(0 : Q) = 0; exact Q.neg_zero
  | k + 1 => by rw [CQ.pow_succ, CQ.pow_succ, CQ.conj_mul, cq_conj_pow z k]

theorem cq_pow_mul_conj_pow {w : CQ} (hw : CQ.normSq w = 1) (a b : Nat) :
    w ^ a * CQ.conj (w ^ b) = if b ≤ a then w ^ (a - b) else CQ.conj (w ^ (b - a)) := by
  have hcancel : ∀ k : Nat, w ^ k * CQ.conj (w ^ k) = 1 := fun k => by
    rw [cq_mul_conj_self, CQ.normSq_pow, hw, q_pow_one_base]; rfl
  by_cases hba : b ≤ a
  · simp only [hba, ↓reduceIte]
    have hab : a = (a - b) + b := by omega
    conv => lhs; arg 1; rw [hab, CQ.pow_add]
    rw [CQ.mul_assoc, hcancel b, CQ.mul_one]
  · simp only [hba, ↓reduceIte]
    have hab : b = (b - a) + a := by omega
    conv => lhs; arg 2; rw [hab, CQ.pow_add, CQ.conj_mul]
    rw [CQ.mul_comm (CQ.conj (w ^ (b - a))), ← CQ.mul_assoc, hcancel a, CQ.one_mul]

theorem cq_conj_cqSum (n : Nat) (f : Nat → CQ) :
    CQ.conj (CQ.cqSum n f) = CQ.cqSum n (fun i => CQ.conj (f i)) := by
  induction n with
  | zero =>
    rw [CQ.cqSum_zero, CQ.cqSum_zero]
    apply CQ.ext
    · rfl
    · change -(0 : Q) = 0; exact Q.neg_zero
  | succ n ih =>
    rw [CQ.cqSum_succ, CQ.cqSum_succ, ← ih]
    apply CQ.ext
    · rfl
    · change -((CQ.cqSum n f).im + (f n).im) = -(CQ.cqSum n f).im + -(f n).im
      exact Q.neg_add _ _

theorem cq_ofQ_mul (x : Q) (z : CQ) : CQ.ofQ x * z = ⟨x * z.re, x * z.im⟩ := by
  apply CQ.ext
  · change x * z.re - 0 * z.im = x * z.re
    rw [Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  · change x * z.im + 0 * z.re = x * z.im
    rw [Q.zero_mul, Q.add_zero]

theorem cq_cqSum_ofQ (n : Nat) (f : Nat → Q) :
    CQ.cqSum n (fun i => CQ.ofQ (f i)) = CQ.ofQ (Q.qSum n f) := by
  apply CQ.ext
  · rw [CQ.cqSum_re]; rfl
  · rw [CQ.cqSum_im]
    change Q.qSum n (fun _ => (0 : Q)) = 0
    rw [Q.qSum_const, Q.mul_zero]

/-- Exact approximate orthogonality for any Pythagorean root `w`:
    for `1 ≤ d < 4m = P`, `|∑_{r<P} w^(r*d)|² ≤ 128 * P^4 / E²`. -/
theorem approx_orthog_exact {w : CQ} {m E : Nat} (hm : 4 ≤ m) (hE : 48 * m ≤ E)
    (hw1 : CQ.normSq w = 1)
    (hw4m : CQ.normSq (w ^ (4 * m) - 1) ≤ Q.ofNat 32 / Q.ofNat (E * E))
    (hwlow : ∀ r, 1 ≤ r → r < 4 * m → (1 : Q) / Q.ofNat (64 * m * m) ≤ CQ.normSq (1 - w ^ r))
    {d : Nat} (hd1 : 1 ≤ d) (hdlt : d < 4 * m) :
    CQ.normSq (CQ.cqSum (4 * m) (fun r => w ^ (r * d))) ≤
    Q.ofNat (128 * (4 * m) * (4 * m) * (4 * m) * (4 * m)) / Q.ofNat (E * E) := by
  let P := 4 * m
  have hgeom := CQ.geom_sum_cq (w ^ d) P
  have hsum_eq : CQ.cqSum P (fun r => (w ^ d) ^ r) = CQ.cqSum P (fun r => w ^ (r * d)) :=
    CQ.cqSum_congr (fun r _ => by rw [← CQ.pow_mul, Nat.mul_comm])
  rw [hsum_eq] at hgeom
  have hns_eq : CQ.normSq (1 - w ^ d) * CQ.normSq (CQ.cqSum P (fun r => w ^ (r * d))) =
                CQ.normSq (1 - (w ^ P) ^ d) := by
    rw [← CQ.normSq_mul, hgeom, ← CQ.pow_mul, Nat.mul_comm d P, CQ.pow_mul]
  have hwP_ns : CQ.normSq (w ^ P) = 1 := by rw [CQ.normSq_pow, hw1, q_pow_one_base]
  have hE2p : (0 : Q) < Q.ofNat (E * E) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hnum : CQ.normSq (1 - (w ^ P) ^ d) ≤ Q.ofNat (32 * P * P) / Q.ofNat (E * E) := by
    rw [normSq_sub_comm_cq]
    have h1 : CQ.normSq ((w ^ P) ^ d - 1) ≤ Q.ofNat (d * d) * CQ.normSq (w ^ P - 1) := by
      have := normSq_pow_sub_le hwP_ns CQ.normSq_one d
      rwa [cq_pow_one_base d] at this
    have h2 := Q.mul_le_mul_of_nonneg_left hw4m (Q.ofNat_nonneg (d * d))
    have hdd : d * d ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
    have h3 : Q.ofNat (d * d) * (Q.ofNat 32 / Q.ofNat (E * E)) ≤
              Q.ofNat (32 * P * P) / Q.ofNat (E * E) := by
      have hrw : Q.ofNat (d * d) * (Q.ofNat 32 / Q.ofNat (E * E)) =
                 Q.ofNat (d * d * 32) / Q.ofNat (E * E) := by
        change Q.ofNat (d * d) * (Q.ofNat 32 * Q.inv _) = Q.ofNat (d * d * 32) * Q.inv _
        rw [← Q.mul_assoc, ← Q.ofNat_mul]
      rw [hrw]
      exact Q.div_le_div_of_nonneg_right (Q.ofNat_le_ofNat (by
        have h32 : d * d * 32 = 32 * (d * d) := Nat.mul_comm _ _
        have h32P : 32 * P * P = 32 * (P * P) := Nat.mul_assoc 32 P P
        rw [h32, h32P]; exact Nat.mul_le_mul_left 32 hdd)) hE2p
    exact Q.le_trans (Q.le_trans h1 h2) h3
  have hden := hwlow d hd1 hdlt
  have h64p : (0 : Q) < Q.ofNat (64 * m * m) :=
    Q.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hmul1 : ((1 : Q) / Q.ofNat (64 * m * m)) * CQ.normSq (CQ.cqSum P (fun r => w ^ (r * d))) ≤
               Q.ofNat (32 * P * P) / Q.ofNat (E * E) :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_right hden (CQ.normSq_nonneg _)) (by rwa [hns_eq])
  have hmul2 := Q.mul_le_mul_of_nonneg_left hmul1 (Q.ofNat_nonneg (64 * m * m))
  have hL : Q.ofNat (64 * m * m) * (((1 : Q) / Q.ofNat (64 * m * m)) * CQ.normSq (CQ.cqSum P (fun r => w ^ (r * d)))) =
            CQ.normSq (CQ.cqSum P (fun r => w ^ (r * d))) := by
    rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat (64 * m * m)), Q.div_mul_cancel (Ne.symm h64p.2), Q.one_mul]
  have hR : Q.ofNat (64 * m * m) * (Q.ofNat (32 * P * P) / Q.ofNat (E * E)) =
            Q.ofNat (128 * P * P * P * P) / Q.ofNat (E * E) := by
    change Q.ofNat (64 * m * m) * (Q.ofNat (32 * P * P) * Q.inv _) = _ * Q.inv _
    rw [← Q.mul_assoc, ← Q.ofNat_mul]
    congr 2
    dsimp only [P]
    have h64 : 64 * m * m = 4 * ((4 * m) * (4 * m)) := by
      rw [Nat.mul_assoc 4 m (4 * m), Nat.mul_left_comm m 4 m, ← Nat.mul_assoc 4 4 (m * m),
          ← Nat.mul_assoc 4 (4 * 4) (m * m), ← Nat.mul_assoc 64 m m]
    rw [h64, Nat.mul_assoc 32 (4 * m) (4 * m)]
    have : 4 * (4 * m * (4 * m)) * (32 * (4 * m * (4 * m))) =
           4 * 32 * ((4 * m * (4 * m)) * (4 * m * (4 * m))) := by
      rw [Nat.mul_assoc 4, Nat.mul_left_comm (4 * m * (4 * m)) 32, ← Nat.mul_assoc 4 32]
    rw [this]; simp only [Nat.mul_assoc]; rw [← Nat.mul_assoc 4 32]
  rwa [hL, hR] at hmul2

/-- Generalized off-diagonal orthogonality for `w^(r*a) * conj(w^(r*b))` when `a ≠ b` and `|a - b| < P`. -/
theorem approx_orthog_diff {w : CQ} {m E : Nat} (hm : 4 ≤ m) (hE : 48 * m ≤ E)
    (hw1 : CQ.normSq w = 1)
    (hw4m : CQ.normSq (w ^ (4 * m) - 1) ≤ Q.ofNat 32 / Q.ofNat (E * E))
    (hwlow : ∀ r, 1 ≤ r → r < 4 * m → (1 : Q) / Q.ofNat (64 * m * m) ≤ CQ.normSq (1 - w ^ r))
    {a b : Nat} (hne : a ≠ b) (hab : a < b + 4 * m) (hba : b < a + 4 * m) :
    CQ.normSq (CQ.cqSum (4 * m) (fun r => w ^ (r * a) * CQ.conj (w ^ (r * b)))) ≤
    Q.ofNat (128 * (4 * m) * (4 * m) * (4 * m) * (4 * m)) / Q.ofNat (E * E) := by
  by_cases hle : b ≤ a
  · have hcon : CQ.cqSum (4 * m) (fun r => w ^ (r * a) * CQ.conj (w ^ (r * b))) =
                CQ.cqSum (4 * m) (fun r => w ^ (r * (a - b))) := by
      refine CQ.cqSum_congr (fun r _ => ?_)
      rw [cq_pow_mul_conj_pow hw1 (r * a) (r * b)]
      have hrl : r * b ≤ r * a := Nat.mul_le_mul_left r hle
      simp only [hrl, ↓reduceIte, ← Nat.mul_sub]
    rw [hcon]
    exact approx_orthog_exact hm hE hw1 hw4m hwlow (by omega) (by omega)
  · have hcon : CQ.cqSum (4 * m) (fun r => w ^ (r * a) * CQ.conj (w ^ (r * b))) =
                CQ.conj (CQ.cqSum (4 * m) (fun r => w ^ (r * (b - a)))) := by
      rw [cq_conj_cqSum]
      refine CQ.cqSum_congr (fun r _ => ?_)
      rw [cq_pow_mul_conj_pow hw1 (r * a) (r * b)]
      cases r with
      | zero =>
        simp only [Nat.zero_mul, Nat.le_refl, ↓reduceIte, Nat.sub_self, CQ.pow_zero]
        apply CQ.ext
        · rfl
        · change (0 : Q) = -(0 : Q); exact Q.neg_zero.symm
      | succ r' =>
        have hnot : ¬ ((r' + 1) * b ≤ (r' + 1) * a) := by
          intro hle2
          have hba' : b ≤ a := Nat.le_of_mul_le_mul_left hle2 (by omega)
          exact hle hba'
        simp only [hnot, ↓reduceIte, ← Nat.mul_sub]
    rw [hcon, CQ.normSq_conj]
    exact approx_orthog_exact hm hE hw1 hw4m hwlow (by omega) (by omega)

/-- Approximate Parseval for any `Bool` indicator `B` on `[0, S)` with dilation `c ∈ {1, 2}`
    provided `c * S < 4 * m = P` and `E ≥ 64 * P^4`:
    `∑_{r<P} |∑_{x<S} 1_B(x) w^(r*c*x)|² ≤ P * |B| + 1`. -/
theorem approx_parseval_indicator {w : CQ} {m E S c : Nat} (hm : 4 ≤ m)
    (hc : 1 ≤ c) (hcS : c * S ≤ 4 * m) (hS : S ≤ 4 * m)
    (hE : 64 * (4 * m) * (4 * m) * (4 * m) * (4 * m) ≤ E)
    (hw1 : CQ.normSq w = 1)
    (hw4m : CQ.normSq (w ^ (4 * m) - 1) ≤ Q.ofNat 32 / Q.ofNat (E * E))
    (hwlow : ∀ r, 1 ≤ r → r < 4 * m → (1 : Q) / Q.ofNat (64 * m * m) ≤ CQ.normSq (1 - w ^ r))
    (B : Nat → Bool) :
    Q.qSum (4 * m) (fun r => CQ.normSq (CQ.cqSum S (fun x => if B x then w ^ (r * (c * x)) else 0))) ≤
    Q.ofNat (4 * m * countIn S B) + 1 := by
  let P := 4 * m
  have hP_ge16 : 16 ≤ P := by dsimp only [P]; omega
  have hP_pos : 0 < P := by omega
  have hE48 : 48 * m ≤ E := by
    have h1 : 48 * m ≤ 64 * P := by dsimp only [P]; omega
    have h2 : 64 * P ≤ 64 * P * P := Nat.le_mul_of_pos_right _ hP_pos
    have h3 : 64 * P * P ≤ 64 * P * P * P := Nat.le_mul_of_pos_right _ hP_pos
    have h4 : 64 * P * P * P ≤ 64 * P * P * P * P := Nat.le_mul_of_pos_right _ hP_pos
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans h1 h2) h3) (Nat.le_trans h4 hE)
  -- Rewrite `normSq (∑_x g(r, x))` as `(∑_x ∑_y g(r, x) * conj(g(r, y))).re`, then swap `r` inside!
  let g : Nat → Nat → CQ := fun r x => if B x then w ^ (r * (c * x)) else 0
  have hns_expand : ∀ r : Nat, CQ.normSq (CQ.cqSum S (g r)) =
      Q.qSum S (fun x => Q.qSum S (fun y => (g r x * CQ.conj (g r y)).re)) := by
    intro r
    have h1 : CQ.ofQ (CQ.normSq (CQ.cqSum S (g r))) = CQ.cqSum S (g r) * CQ.conj (CQ.cqSum S (g r)) :=
      (cq_mul_conj_self _).symm
    have hre := congrArg CQ.re h1
    change CQ.normSq (CQ.cqSum S (g r)) = (CQ.cqSum S (g r) * CQ.conj (CQ.cqSum S (g r))).re at hre
    rw [hre, cq_conj_cqSum, ← CQ.cqSum_mul_right]
    have h2 : CQ.cqSum S (fun x => g r x * CQ.cqSum S (fun y => CQ.conj (g r y))) =
              CQ.cqSum S (fun x => CQ.cqSum S (fun y => g r x * CQ.conj (g r y))) :=
      CQ.cqSum_congr (fun x _ => (CQ.cqSum_mul_left S (g r x) _).symm)
    rw [h2, CQ.cqSum_re]
    exact Q.qSum_congr (fun x _ => CQ.cqSum_re S _)
  rw [Q.qSum_congr (fun r _ => hns_expand r), Q.qSum_swap]
  have hswap2 : Q.qSum S (fun x => Q.qSum P (fun r => Q.qSum S (fun y => (g r x * CQ.conj (g r y)).re))) =
                Q.qSum S (fun x => Q.qSum S (fun y => (CQ.cqSum P (fun r => g r x * CQ.conj (g r y))).re)) := by
    refine Q.qSum_congr (fun x _ => ?_)
    rw [Q.qSum_swap]
    exact Q.qSum_congr (fun y _ => (CQ.cqSum_re P _).symm)
  rw [hswap2]
  -- Bound each `(x, y)` term: if `x = y` and `B x`, equals `P`; if `x ≠ y`, `≤ 1 / P²`!
  have hP2_pos : (0 : Q) < Q.ofNat (P * P) := Q.ofNat_pos (Nat.mul_pos hP_pos hP_pos)
  have hterm_le : ∀ x, x < S → ∀ y, y < S →
      (CQ.cqSum P (fun r => g r x * CQ.conj (g r y))).re ≤
      (if x = y then (if B x then Q.ofNat P else 0) else (1 : Q) / Q.ofNat (P * P)) := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      cases hBx : B x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hz : CQ.cqSum P (fun r => g r x * CQ.conj (g r x)) = 0 := by
          have hc0 : ∀ r, r < P → g r x * CQ.conj (g r x) = 0 := fun r _ => by
            dsimp only [g]; rw [hBx]; simp only [Bool.false_eq_true, ↓reduceIte, CQ.zero_mul]
          rw [CQ.cqSum_congr hc0]
          have : CQ.cqSum P (fun _ => (0 : CQ)) = CQ.ofQ (Q.qSum P (fun _ => 0)) := cq_cqSum_ofQ P _
          rw [this, Q.qSum_const, Q.mul_zero]; rfl
        rw [hz]; exact Q.le_refl 0
      | true =>
        simp only [↓reduceIte]
        have h1 : CQ.cqSum P (fun r => g r x * CQ.conj (g r x)) = CQ.ofQ (Q.ofNat P) := by
          have hc1 : ∀ r, r < P → g r x * CQ.conj (g r x) = CQ.ofQ 1 := fun r _ => by
            dsimp only [g]; rw [hBx]; simp only [↓reduceIte]
            rw [cq_mul_conj_self, CQ.normSq_pow, hw1, q_pow_one_base]
          rw [CQ.cqSum_congr hc1, cq_cqSum_ofQ, Q.qSum_const, Q.mul_one]
        rw [h1]; exact Q.le_refl _
    · simp only [hxy, ↓reduceIte]
      cases hBx : B x with
      | false =>
        have hz : CQ.cqSum P (fun r => g r x * CQ.conj (g r y)) = 0 := by
          have hc0 : ∀ r, r < P → g r x * CQ.conj (g r y) = 0 := fun r _ => by
            dsimp only [g]; rw [hBx]; simp only [Bool.false_eq_true, ↓reduceIte, CQ.zero_mul]
          rw [CQ.cqSum_congr hc0, show (0 : CQ) = CQ.ofQ 0 from rfl, cq_cqSum_ofQ, Q.qSum_const, Q.mul_zero]
        rw [hz]; exact q_div_nonneg (Q.ofNat_nonneg 1) hP2_pos
      | true =>
        cases hBy : B y with
        | false =>
          have hz : CQ.cqSum P (fun r => g r x * CQ.conj (g r y)) = 0 := by
            have hc0 : ∀ r, r < P → g r x * CQ.conj (g r y) = 0 := fun r _ => by
              dsimp only [g]; rw [hBy]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hcz : CQ.conj (0 : CQ) = 0 := by apply CQ.ext; rfl; exact Q.neg_zero
              rw [hcz, CQ.mul_zero]
            rw [CQ.cqSum_congr hc0, show (0 : CQ) = CQ.ofQ 0 from rfl, cq_cqSum_ofQ, Q.qSum_const, Q.mul_zero]
          rw [hz]; exact q_div_nonneg (Q.ofNat_nonneg 1) hP2_pos
        | true =>
          have hcon : CQ.cqSum P (fun r => g r x * CQ.conj (g r y)) =
                      CQ.cqSum P (fun r => w ^ (r * (c * x)) * CQ.conj (w ^ (r * (c * y)))) :=
            CQ.cqSum_congr (fun r _ => by dsimp only [g]; rw [hBx, hBy]; simp only [↓reduceIte])
          rw [hcon]
          have hcx_lt : c * x < P := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by omega)) hcS
          have hcy_lt : c * y < P := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hy (by omega)) hcS
          have hne_c : c * x ≠ c * y := fun h => hxy (Nat.eq_of_mul_eq_mul_left (by omega) h)
          have horth := approx_orthog_diff hm hE48 hw1 hw4m hwlow hne_c (by omega) (by omega)
          -- `normSq ≤ 128 * P^4 / E^2 ≤ 1 / (P^4)` (since `E ≥ 64 P^4`, `E^2 ≥ 4096 P^8`, `128 / 4096 = 1/32 ≤ 1`!)
          have hns_le : CQ.normSq (CQ.cqSum P (fun r => w ^ (r * (c * x)) * CQ.conj (w ^ (r * (c * y))))) ≤
                        (1 : Q) / Q.ofNat (P * P * (P * P)) := by
            have hE2p : (0 : Q) < Q.ofNat (E * E) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
            have hP4p : (0 : Q) < Q.ofNat (P * P * (P * P)) :=
              Q.ofNat_pos (Nat.mul_pos (Nat.mul_pos hP_pos hP_pos) (Nat.mul_pos hP_pos hP_pos))
            have hbound : Q.ofNat (128 * P * P * P * P) / Q.ofNat (E * E) ≤ (1 : Q) / Q.ofNat (P * P * (P * P)) := by
              rw [q_div_le_iff hE2p]
              have hm1 : (1 : Q) / Q.ofNat (P * P * (P * P)) * Q.ofNat (E * E) =
                         Q.ofNat (E * E) / Q.ofNat (P * P * (P * P)) := by
                change (1 * Q.inv _) * _ = _ * Q.inv _; rw [Q.one_mul, Q.mul_comm]
              rw [hm1, q_le_div_iff hP4p, ← Q.ofNat_mul]
              have hnat : 128 * P * P * P * P * (P * P * (P * P)) ≤ E * E := by
                have hP4 : P * P * (P * P) = P * P * P * P := by simp only [Nat.mul_assoc]
                have hsqE : (64 * P * P * P * P) * (64 * P * P * P * P) ≤ E * E := Nat.mul_le_mul hE hE
                have hL : 128 * P * P * P * P * (P * P * (P * P)) = 128 * ((P * P * P * P) * (P * P * P * P)) := by
                  rw [hP4]; simp only [Nat.mul_assoc]
                have hR : (64 * P * P * P * P) * (64 * P * P * P * P) = 4096 * ((P * P * P * P) * (P * P * P * P)) := by
                  have h64 : 64 * P * P * P * P = 64 * (P * P * P * P) := by simp only [Nat.mul_assoc]
                  rw [h64, Nat.mul_assoc 64, Nat.mul_left_comm (P * P * P * P) 64, ← Nat.mul_assoc 64 64]
                exact Nat.le_trans (by rw [hL, hR]; exact Nat.mul_le_mul_right _ (by omega : 128 ≤ 4096)) hsqE
              exact Q.ofNat_le_ofNat hnat
            exact Q.le_trans horth hbound
          -- From `re² ≤ normSq ≤ 1 / P^4 = (1/P²)²`, conclude `re ≤ 1 / P²`!
          have hsq : (CQ.cqSum P (fun r => w ^ (r * (c * x)) * CQ.conj (w ^ (r * (c * y))))).re *
                     (CQ.cqSum P (fun r => w ^ (r * (c * x)) * CQ.conj (w ^ (r * (c * y))))).re ≤
                     ((1 : Q) / Q.ofNat (P * P)) * ((1 : Q) / Q.ofNat (P * P)) := by
            rw [q_div_mul_div 1 (Q.ofNat (P * P)) 1 (Q.ofNat (P * P)) (Ne.symm hP2_pos.2) (Ne.symm hP2_pos.2),
                Q.one_mul, ← Q.ofNat_mul]
            exact Q.le_trans (q_re_sq_le_normSq _) hns_le
          exact q_le_of_sq_le_sq (q_div_nonneg (Q.ofNat_nonneg 1) hP2_pos) hsq
  -- Sum the upper bound over `x < S, y < S`!
  have hsum_le : Q.qSum S (fun x => Q.qSum S (fun y => (CQ.cqSum P (fun r => g r x * CQ.conj (g r y))).re)) ≤
                 Q.qSum S (fun x => Q.qSum S (fun y =>
                   (if x = y then (if B x then Q.ofNat P else 0) else 0) + (1 : Q) / Q.ofNat (P * P))) := by
    refine Q.qSum_le_qSum (fun x hx => Q.qSum_le_qSum (fun y hy => ?_))
    have h1 := hterm_le x hx y hy
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte] at h1 ⊢
      have hnn := q_div_nonneg (Q.ofNat_nonneg 1) hP2_pos
      have := Q.add_le_add_left hnn (if B y then Q.ofNat P else 0)
      rw [Q.add_zero] at this
      exact Q.le_trans h1 this
    · simp only [hxy, ↓reduceIte, Q.zero_add] at h1 ⊢
      exact h1
  -- Evaluate the RHS double sum!
  have hrhs_diag : ∀ x, x < S →
      Q.qSum S (fun y => if x = y then (if B x then Q.ofNat P else 0) else 0) =
      (if B x then Q.ofNat P else 0) := by
    intro x hx
    -- Split `qSum S` at `x`
    have hsplit : ∀ k,
        Q.qSum k (fun y => if x = y then (if B x then Q.ofNat P else 0) else 0) =
        if x < k then (if B x then Q.ofNat P else 0) else 0 := by
      intro k
      induction k with
      | zero => simp only [Q.qSum_zero, Nat.not_lt_zero, ↓reduceIte]
      | succ k ih =>
        rw [Q.qSum_succ, ih]
        by_cases hxk : x < k
        · have hne : x ≠ k := by omega
          have hxk1 : x < k + 1 := by omega
          simp only [hxk, hne, hxk1, ↓reduceIte, Q.add_zero]
        · by_cases heq : x = k
          · subst heq
            have hlt1 : x < x + 1 := Nat.lt_succ_self x
            have hnotlt : ¬ (x < x) := Nat.lt_irrefl x
            simp only [hnotlt, hlt1, ↓reduceIte, Q.zero_add]
          · have hxk1 : ¬ (x < k + 1) := by omega
            simp only [hxk, heq, hxk1, ↓reduceIte, Q.add_zero]
    have hs := hsplit S
    simp only [hx, ↓reduceIte] at hs
    exact hs
  have hrhs_eval :
      Q.qSum S (fun x => Q.qSum S (fun y =>
        (if x = y then (if B x then Q.ofNat P else 0) else 0) + (1 : Q) / Q.ofNat (P * P))) =
      Q.ofNat (P * countIn S B) + Q.ofNat (S * S) * ((1 : Q) / Q.ofNat (P * P)) := by
    have h1 : Q.qSum S (fun x => Q.qSum S (fun y =>
                (if x = y then (if B x then Q.ofNat P else 0) else 0) + (1 : Q) / Q.ofNat (P * P))) =
              Q.qSum S (fun x => (if B x then Q.ofNat P else 0) + Q.ofNat S * ((1 : Q) / Q.ofNat (P * P))) :=
      Q.qSum_congr (fun x hx => by rw [Q.qSum_add, hrhs_diag x hx, Q.qSum_const])
    rw [h1, Q.qSum_add, Q.qSum_const, ← Q.mul_assoc, ← Q.ofNat_mul]
    congr 1
    have h2 : Q.qSum S (fun x => if B x then Q.ofNat P else 0) =
              Q.ofNat P * Q.qSum S (fun x => if B x then (1 : Q) else 0) := by
      rw [← Q.qSum_mul_left]
      exact Q.qSum_congr (fun x _ => by cases B x <;> simp only [Bool.false_eq_true, ↓reduceIte, Q.mul_one, Q.mul_zero])
    rw [h2, qSum_indicator, ← Q.ofNat_mul]
  rw [hrhs_eval] at hsum_le
  have hSS_le : Q.ofNat (S * S) * ((1 : Q) / Q.ofNat (P * P)) ≤ 1 := by
    have hrw : Q.ofNat (S * S) * ((1 : Q) / Q.ofNat (P * P)) = Q.ofNat (S * S) / Q.ofNat (P * P) := by
      change Q.ofNat (S * S) * (1 * Q.inv _) = Q.ofNat (S * S) * Q.inv _; rw [Q.one_mul]
    rw [hrw, q_div_le_iff hP2_pos, Q.one_mul]
    exact Q.ofNat_le_ofNat (Nat.mul_le_mul hS hS)
  exact Q.le_trans hsum_le (Q.add_le_add_left hSS_le _)

/-! ## Section 4: Finite Pigeonhole, Dirichlet Step, and Roth's Density Increment -/

/-- Exact finite Pigeonhole Principle: any `f : {0 .. K} → {0 .. K - 1}` has a collision. -/
theorem nat_pigeonhole : ∀ K : Nat, ∀ f : Nat → Nat,
    (∀ j, j ≤ K → f j < K) → ∃ j1 j2, j1 < j2 ∧ j2 ≤ K ∧ f j1 = f j2
  | 0, f, hf => by have := hf 0 (Nat.le_refl 0); omega
  | K + 1, f, hf => by
    -- Check whether two indices in `0 .. K+1` hit `K`!
    by_cases hex1 : ∃ j1, j1 ≤ K + 1 ∧ f j1 = K
    · obtain ⟨j1, hj1, hfj1⟩ := hex1
      by_cases hex2 : ∃ j2, j2 ≤ K + 1 ∧ j2 ≠ j1 ∧ f j2 = K
      · obtain ⟨j2, hj2, hne, hfj2⟩ := hex2
        by_cases hlt : j1 < j2
        · exact ⟨j1, j2, hlt, hj2, hfj1.trans hfj2.symm⟩
        · exact ⟨j2, j1, by omega, hj1, hfj2.trans hfj1.symm⟩
      · -- Exactly one index `j1` maps to `K`; delete `j1` and apply IH to `K`!
        let g : Nat → Nat := fun j => if j < j1 then f j else f (j + 1)
        have hg : ∀ j, j ≤ K → g j < K := by
          intro j hj
          dsimp only [g]
          by_cases hlt : j < j1
          · simp only [hlt, ↓reduceIte]
            have hbound := hf j (by omega)
            have hneK : f j ≠ K := fun hEq => hex2 ⟨j, by omega, by omega, hEq⟩
            omega
          · simp only [hlt, ↓reduceIte]
            have hbound := hf (j + 1) (by omega)
            have hneK : f (j + 1) ≠ K := fun hEq => hex2 ⟨j + 1, by omega, by omega, hEq⟩
            omega
        obtain ⟨a, b, hab, hbK, hgab⟩ := nat_pigeonhole K g hg
        dsimp only [g] at hgab
        by_cases ha : a < j1 <;> by_cases hb : b < j1
        · simp only [ha, hb, ↓reduceIte] at hgab; exact ⟨a, b, hab, by omega, hgab⟩
        · simp only [ha, hb, ↓reduceIte] at hgab; exact ⟨a, b + 1, by omega, by omega, hgab⟩
        · omega
        · simp only [ha, hb, ↓reduceIte] at hgab; exact ⟨a + 1, b + 1, by omega, by omega, hgab⟩
    · -- No index in `0 .. K+1` hits `K`, so restrict to `0 .. K`!
      have hg : ∀ j, j ≤ K → f j < K := by
        intro j hj
        have hbound := hf j (by omega)
        have hneK : f j ≠ K := fun hEq => hex1 ⟨j, by omega, hEq⟩
        omega
      obtain ⟨a, b, hab, hbK, hfab⟩ := nat_pigeonhole K f hg
      exact ⟨a, b, hab, by omega, hfab⟩

/-- Finite averaging / maximum principle in `Q`: if `n * B ≤ ∑_{i<n} f(i)` with `n > 0`,
    then `∃ i < n, B ≤ f(i)`. -/
theorem qSum_exists_ge_avg {n : Nat} (hn : 0 < n) (f : Nat → Q) (B : Q)
    (hsum : Q.ofNat n * B ≤ Q.qSum n f) : ∃ i, i < n ∧ B ≤ f i := by
  apply Classical.byContradiction
  intro hnone
  have hlt : ∀ i, i < n → f i < B := by
    intro i hi
    rcases q_lt_trichotomy (f i) B with h | heq | hgt
    · exact h
    · exact absurd ⟨i, hi, heq ▸ Q.le_refl B⟩ hnone
    · exact absurd ⟨i, hi, hgt.1⟩ hnone
  -- Prove `qSum n f < Q.ofNat n * B` by induction on `n ≥ 1`
  have hstrict : ∀ k, 0 < k → (∀ i, i < k → f i < B) → Q.qSum k f < Q.ofNat k * B := by
    intro k hk hlt'
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        rw [Q.qSum_succ, Q.qSum_zero, Q.zero_add, show Q.ofNat 1 = 1 from rfl, Q.one_mul]
        exact hlt' 0 (by omega)
      | succ k' =>
        have h1 := ih (by omega) (fun i hi => hlt' i (by omega))
        have h2 := hlt' (k' + 1) (by omega)
        rw [Q.qSum_succ, Q.ofNat_add, Q.right_distrib, show Q.ofNat 1 = 1 from rfl, Q.one_mul]
        have hle := Q.add_le_add h1.1 h2.1
        refine ⟨hle, fun heq => h2.2 ?_⟩
        -- If `a + b = c + d` with `a ≤ c` and `b ≤ d`, then `b = d`!
        have hle_b : f (k' + 1) ≤ B := h2.1
        have hge_b : B ≤ f (k' + 1) := by
          have hsub1 : Q.qSum (k' + 1) f ≤ Q.ofNat (k' + 1) * B := h1.1
          have hsub2 := Q.add_le_add_right hsub1 (f (k' + 1))
          rw [heq] at hsub2
          have hcan := Q.add_le_add_left hsub2 (-(Q.ofNat (k' + 1) * B))
          rwa [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] at hcan
        exact Q.le_antisymm hle_b hge_b
  exact q_not_le_of_lt (hstrict n hn hlt) hsum

/-- Weighted averaging principle: if `∑_{i<n} a_i * b_i ≥ M * ∑_{i<n} b_i` with `b_i ≥ 0`
    and `0 < ∑ b_i`, then `∃ i < n, M ≤ a_i`. -/
theorem qSum_weighted_exists_ge {n : Nat} (a b : Nat → Q) (M : Q)
    (hb : ∀ i, i < n → (0 : Q) ≤ b i) (hsum_pos : (0 : Q) < Q.qSum n b)
    (hge : M * Q.qSum n b ≤ Q.qSum n (fun i => a i * b i)) :
    ∃ i, i < n ∧ M ≤ a i := by
  apply Classical.byContradiction
  intro hnone
  have hlt_a : ∀ i, i < n → a i < M := by
    intro i hi
    rcases q_lt_trichotomy (a i) M with h | heq | hgt
    · exact h
    · exact absurd ⟨i, hi, heq ▸ Q.le_refl M⟩ hnone
    · exact absurd ⟨i, hi, hgt.1⟩ hnone
  have hle_all : Q.qSum n (fun i => a i * b i) ≤ M * Q.qSum n b := by
    rw [← Q.qSum_mul_left]
    exact Q.qSum_le_qSum (fun i hi => Q.mul_le_mul_of_nonneg_right (hlt_a i hi).1 (hb i hi))
  -- Wait: we also need strict inequality because `∑ b_i > 0 ⇒ ∃ i0, b_{i0} > 0`!
  have hex_pos : ∃ i0, i0 < n ∧ (0 : Q) < b i0 := by
    apply Classical.byContradiction
    intro hno
    have hzero : Q.qSum n b = 0 := by
      have hz : ∀ i, i < n → b i = 0 := fun i hi => by
        rcases q_lt_trichotomy (b i) 0 with h | heq | hgt
        · exact absurd (hb i hi) (q_not_le_of_lt h)
        · exact heq
        · exact absurd ⟨i, hi, hgt⟩ hno
      rw [Q.qSum_congr hz, Q.qSum_const, Q.mul_zero]
    exact hsum_pos.2 hzero.symm
  obtain ⟨i0, hi0, hbi0⟩ := hex_pos
  have hdiff_pos : (0 : Q) < Q.qSum n (fun i => (M - a i) * b i) := by
    have hsplit : ∀ k, i0 < k → k ≤ n → (0 : Q) < Q.qSum k (fun i => (M - a i) * b i) := by
      intro k hik hkn
      induction k with
      | zero => omega
      | succ k ih =>
        rw [Q.qSum_succ]
        have hnn : (0 : Q) ≤ (M - a k) * b k :=
          Q.mul_nonneg (Q.sub_nonneg.mpr (hlt_a k (by omega)).1) (hb k (by omega))
        by_cases hlt : i0 < k
        · have h1 := ih hlt (by omega)
          have h2 := Q.add_le_add_left hnn (Q.qSum k (fun i => (M - a i) * b i))
          rw [Q.add_zero] at h2
          exact Q.lt_of_lt_of_le h1 h2
        · have heq : k = i0 := by omega
          subst heq
          have h1 : (0 : Q) ≤ Q.qSum k (fun i => (M - a i) * b i) :=
            Q.qSum_nonneg (fun i hi => Q.mul_nonneg (Q.sub_nonneg.mpr (hlt_a i (by omega)).1) (hb i (by omega)))
          have h2 : (0 : Q) < (M - a k) * b k := Q.mul_pos (q_sub_pos.mpr (hlt_a k hi0)) hbi0
          have h3 := Q.add_le_add_right h1 ((M - a k) * b k)
          rw [Q.zero_add] at h3
          exact Q.lt_of_lt_of_le h2 h3
    exact hsplit n hi0 (Nat.le_refl n)
  have hsub_eq : Q.qSum n (fun i => (M - a i) * b i) =
                 M * Q.qSum n b - Q.qSum n (fun i => a i * b i) := by
    have h1 : Q.qSum n (fun i => (M - a i) * b i) =
              Q.qSum n (fun i => M * b i + -(a i * b i)) :=
      Q.qSum_congr (fun i _ => by rw [Q.sub_mul, Q.sub_eq_add_neg])
    rw [h1, Q.qSum_add, Q.qSum_mul_left, Q.qSum_neg, ← Q.sub_eq_add_neg]
  rw [hsub_eq] at hdiff_pos
  exact q_not_le_of_lt (q_sub_pos.mp hdiff_pos) hge

/-- Exact Dirichlet step bound via Pigeonhole in `Z / P Z`:
    for any `r0 < P = 4m` and `K ≥ 1` with `E ≥ 8 * K * K`, there exists `d ∈ [1, K]`
    such that `|w^(r0 * d) - 1|² ≤ 2048 / K²`. -/
theorem dirichlet_step_bound {w : CQ} {m E K r0 : Nat} (hm : 4 ≤ m) (hK : 1 ≤ K)
    (hr0 : r0 < 4 * m) (hE : 8 * K * K ≤ E)
    (hw1 : CQ.normSq w = 1)
    (hw4m : CQ.normSq (w ^ (4 * m) - 1) ≤ Q.ofNat 32 / Q.ofNat (E * E))
    (hwup : CQ.normSq (w - 1) ≤ Q.ofNat 32 / Q.ofNat (m * m)) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ K ∧ CQ.normSq (w ^ (r0 * d) - 1) ≤ Q.ofNat 2048 / Q.ofNat (K * K) := by
  let P := 4 * m
  have hP_pos : 0 < P := by dsimp only [P]; omega
  let W := P / K + 1
  have hW_pos : 0 < W := Nat.succ_pos _
  have hWK : P < W * K := by
    dsimp only [W]
    rw [Nat.add_mul, Nat.one_mul]
    have hdiv := Nat.div_add_mod P K
    have hmod := Nat.mod_lt P (by omega : 0 < K)
    rw [Nat.mul_comm (P / K) K]
    omega
  let bucket : Nat → Nat := fun j => ((r0 * j) % P) / W
  have hbucket : ∀ j, j ≤ K → bucket j < K := by
    intro j _
    dsimp only [bucket]
    have hlt : (r0 * j) % P < P := Nat.mod_lt _ hP_pos
    exact Nat.div_lt_of_lt_mul (Nat.lt_trans hlt hWK)
  obtain ⟨j1, j2, hj12, hj2K, hbeq⟩ := nat_pigeonhole K bucket hbucket
  let d := j2 - j1
  have hd1 : 1 ≤ d := by omega
  have hdK : d ≤ K := by omega
  refine ⟨d, hd1, hdK, ?_⟩
  -- Since `(r0 * j1) % P` and `(r0 * j2) % P` lie in the same bucket of width `W`,
  -- their difference `s` satisfies `0 ≤ s < W`, i.e., `s ≤ P / K`!
  let a1 := (r0 * j1) % P
  let a2 := (r0 * j2) % P
  have ha1_lt : a1 < P := Nat.mod_lt _ hP_pos
  have ha2_lt : a2 < P := Nat.mod_lt _ hP_pos
  have hsame : a1 / W = a2 / W := hbeq
  have hdiff_lt_W : (a2 ≥ a1 → a2 - a1 < W) ∧ (a1 ≥ a2 → a1 - a2 < W) := by
    have h1 := Nat.div_add_mod a1 W
    have h2 := Nat.div_add_mod a2 W
    have hm1 := Nat.mod_lt a1 hW_pos
    have hm2 := Nat.mod_lt a2 hW_pos
    rw [hsame] at h1
    constructor <;> intro _ <;> omega
  have hmul_sub : r0 * j2 = r0 * j1 + r0 * d := by
    rw [← Nat.mul_add]; congr 1; omega
  have hq1 := Nat.div_add_mod (r0 * j1) P
  have hq2 := Nat.div_add_mod (r0 * j2) P
  -- Helper: `|w^s - 1|² ≤ 512 / K²` for any `s ≤ P / K`!
  have hs_bound : ∀ s : Nat, s ≤ P / K → CQ.normSq (w ^ s - 1) ≤ Q.ofNat 512 / Q.ofNat (K * K) := by
    intro s hs
    have h1 : CQ.normSq (w ^ s - 1) ≤ Q.ofNat (s * s) * CQ.normSq (w - 1) := by
      have := normSq_pow_sub_le hw1 CQ.normSq_one s
      rwa [cq_pow_one_base s] at this
    have h2 := Q.mul_le_mul_of_nonneg_left hwup (Q.ofNat_nonneg (s * s))
    have hm2p : (0 : Q) < Q.ofNat (m * m) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
    have hK2p : (0 : Q) < Q.ofNat (K * K) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
    have h3 : Q.ofNat (s * s) * (Q.ofNat 32 / Q.ofNat (m * m)) ≤ Q.ofNat 512 / Q.ofNat (K * K) := by
      have hrw : Q.ofNat (s * s) * (Q.ofNat 32 / Q.ofNat (m * m)) = Q.ofNat (s * s * 32) / Q.ofNat (m * m) := by
        change Q.ofNat (s * s) * (Q.ofNat 32 * Q.inv _) = Q.ofNat (s * s * 32) * Q.inv _
        rw [← Q.mul_assoc, ← Q.ofNat_mul]
      rw [hrw, q_div_le_iff hm2p]
      have hm1 : (Q.ofNat 512 / Q.ofNat (K * K)) * Q.ofNat (m * m) =
                 Q.ofNat (512 * (m * m)) / Q.ofNat (K * K) := by
        change (Q.ofNat 512 * Q.inv _) * _ = Q.ofNat (512 * (m * m)) * Q.inv _
        rw [Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc, ← Q.ofNat_mul]
      rw [hm1, q_le_div_iff hK2p, ← Q.ofNat_mul]
      have hsK : s * K ≤ 4 * m := by
        calc s * K ≤ (P / K) * K := Nat.mul_le_mul_right K hs
          _ ≤ P := by rw [Nat.mul_comm]; exact Nat.mul_div_le P K
          _ = 4 * m := rfl
      have hnat : s * s * 32 * (K * K) ≤ 512 * (m * m) := by
        have hsq : (s * K) * (s * K) ≤ (4 * m) * (4 * m) := Nat.mul_le_mul hsK hsK
        have hL : s * s * 32 * (K * K) = 32 * ((s * K) * (s * K)) := by
          have : (s * K) * (s * K) = s * s * (K * K) := by
            rw [Nat.mul_assoc s K (s * K), Nat.mul_left_comm K s K, ← Nat.mul_assoc s s (K * K)]
          rw [this, Nat.mul_comm (s * s) 32, Nat.mul_assoc 32 (s * s) (K * K)]
        have hR : 512 * (m * m) = 32 * ((4 * m) * (4 * m)) := by
          have : (4 * m) * (4 * m) = 16 * (m * m) := by
            rw [Nat.mul_assoc 4 m (4 * m), Nat.mul_left_comm m 4 m, ← Nat.mul_assoc 4 4 (m * m)]
          rw [this, ← Nat.mul_assoc 32 16 (m * m)]
        rw [hL, hR]; exact Nat.mul_le_mul_left 32 hsq
      exact Q.ofNat_le_ofNat hnat
    exact Q.le_trans (Q.le_trans h1 h2) h3
  -- Helper: `|w^(q * P) - 1|² ≤ 512 / K²` for any `q ≤ K`!
  have hq_bound : ∀ q : Nat, q ≤ K → CQ.normSq (w ^ (q * P) - 1) ≤ Q.ofNat 512 / Q.ofNat (K * K) := by
    intro q hq
    have hwP_ns : CQ.normSq (w ^ P) = 1 := by rw [CQ.normSq_pow, hw1, q_pow_one_base]
    rw [Nat.mul_comm q P, CQ.pow_mul]
    have h1 : CQ.normSq ((w ^ P) ^ q - 1) ≤ Q.ofNat (q * q) * CQ.normSq (w ^ P - 1) := by
      have := normSq_pow_sub_le hwP_ns CQ.normSq_one q
      rwa [cq_pow_one_base q] at this
    have h2 := Q.mul_le_mul_of_nonneg_left hw4m (Q.ofNat_nonneg (q * q))
    have hE_pos : 0 < E := by
      have : 1 ≤ 8 * K * K := Nat.mul_pos (by omega) (by omega)
      omega
    have hE2p : (0 : Q) < Q.ofNat (E * E) := Q.ofNat_pos (Nat.mul_pos hE_pos hE_pos)
    have hK2p : (0 : Q) < Q.ofNat (K * K) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
    have h3 : Q.ofNat (q * q) * (Q.ofNat 32 / Q.ofNat (E * E)) ≤ Q.ofNat 512 / Q.ofNat (K * K) := by
      have hrw : Q.ofNat (q * q) * (Q.ofNat 32 / Q.ofNat (E * E)) = Q.ofNat (q * q * 32) / Q.ofNat (E * E) := by
        change Q.ofNat (q * q) * (Q.ofNat 32 * Q.inv _) = Q.ofNat (q * q * 32) * Q.inv _
        rw [← Q.mul_assoc, ← Q.ofNat_mul]
      rw [hrw, q_div_le_iff hE2p]
      have hm1 : (Q.ofNat 512 / Q.ofNat (K * K)) * Q.ofNat (E * E) =
                 Q.ofNat (512 * (E * E)) / Q.ofNat (K * K) := by
        change (Q.ofNat 512 * Q.inv _) * _ = Q.ofNat (512 * (E * E)) * Q.inv _
        rw [Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc, ← Q.ofNat_mul]
      rw [hm1, q_le_div_iff hK2p, ← Q.ofNat_mul]
      have hnat : q * q * 32 * (K * K) ≤ 512 * (E * E) := by
        have hqq : q * q ≤ K * K := Nat.mul_le_mul hq hq
        have hK8 : K * K ≤ 8 * K * K := Nat.mul_le_mul_right K (by omega : K ≤ 8 * K)
        have hKK : (K * K) * (K * K) ≤ (8 * K * K) * (8 * K * K) := Nat.mul_le_mul hK8 hK8
        have hEE : (8 * K * K) * (8 * K * K) ≤ E * E := Nat.mul_le_mul hE hE
        have hL : q * q * 32 * (K * K) ≤ 32 * ((K * K) * (K * K)) := by
          have : q * q * 32 * (K * K) = 32 * (q * q * (K * K)) := by
            rw [Nat.mul_comm (q * q) 32, Nat.mul_assoc 32 (q * q) (K * K)]
          rw [this]; exact Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right (K * K) hqq)
        have hR : 32 * ((K * K) * (K * K)) ≤ 512 * (E * E) :=
          Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 32 ≤ 512))
            (Nat.mul_le_mul_left 512 (Nat.le_trans hKK hEE))
        exact Nat.le_trans hL hR
      exact Q.ofNat_le_ofNat hnat
    exact Q.le_trans (Q.le_trans h1 h2) h3
  -- Now split `a1 ≤ a2` vs `a2 < a1`:
  -- In case `a1 ≤ a2`: `r0 * d = q * P + s` with `s = a2 - a1 ≤ P / K` and `q ≤ K`!
  -- In case `a2 < a1`: `r0 * d + s = q * P` with `s = a1 - a2 ≤ P / K` and `q ≤ K`!
  have hcomb : ∀ x y : CQ, CQ.normSq x = 1 →
      CQ.normSq (x - 1) ≤ Q.ofNat 512 / Q.ofNat (K * K) →
      CQ.normSq (y - 1) ≤ Q.ofNat 512 / Q.ofNat (K * K) →
      CQ.normSq (x * y - 1) ≤ Q.ofNat 2048 / Q.ofNat (K * K) := by
    intro x y hx1 hxb hyb
    have hid : x * y - 1 = x * (y - 1) + (x - 1) := by
      rw [CQ.mul_sub, CQ.mul_one]
      apply CQ.ext
      · change (x * y).re - 1 = ((x * y).re - x.re) + (x.re - 1)
        simp only [Q.sub_eq_add_neg, Q.add_assoc]; congr 1
        rw [← Q.add_assoc (-x.re), Q.neg_add_cancel, Q.zero_add]
      · change (x * y).im - 0 = ((x * y).im - x.im) + (x.im - 0)
        simp only [Q.sub_eq_add_neg, Q.add_assoc]; congr 1
        rw [← Q.add_assoc (-x.im), Q.neg_add_cancel, Q.zero_add]
    rw [hid]
    have htri := CQ.normSq_add_le (x * (y - 1)) (x - 1)
    rw [CQ.normSq_mul, hx1, Q.one_mul] at htri
    have hsum := Q.add_le_add (Q.mul_le_mul_of_nonneg_left hyb (Q.ofNat_nonneg 2))
                              (Q.mul_le_mul_of_nonneg_left hxb (Q.ofNat_nonneg 2))
    have hrw : Q.ofNat 2 * (Q.ofNat 512 / Q.ofNat (K * K)) +
               Q.ofNat 2 * (Q.ofNat 512 / Q.ofNat (K * K)) =
               Q.ofNat 2048 / Q.ofNat (K * K) := by
      have h1024 : Q.ofNat 2 * (Q.ofNat 512 / Q.ofNat (K * K)) = Q.ofNat 1024 / Q.ofNat (K * K) := by
        change Q.ofNat 2 * (Q.ofNat 512 * Q.inv _) = Q.ofNat 1024 * Q.inv _
        rw [← Q.mul_assoc, ← Q.ofNat_mul]
      rw [h1024, q_add_div, ← Q.ofNat_add]
    rw [hrw] at hsum
    exact Q.le_trans htri hsum
  have hpow_ns : ∀ n : Nat, CQ.normSq (w ^ n) = 1 := fun n => by rw [CQ.normSq_pow, hw1, q_pow_one_base]
  by_cases ha : a1 ≤ a2
  · let s := a2 - a1
    have hs_le : s ≤ P / K := by have := hdiff_lt_W.1 ha; omega
    let q := (r0 * j2) / P - (r0 * j1) / P
    have hq_ge : P * ((r0 * j1) / P) ≤ P * ((r0 * j2) / P) :=
      Nat.mul_le_mul_left P (Nat.div_le_div_right (Nat.mul_le_mul_left r0 (by omega)))
    have hrd_eq : r0 * d = q * P + s := by
      have : P * ((r0 * j2) / P) + a2 = P * ((r0 * j1) / P) + a1 + r0 * d := by
        dsimp only [a1, a2]; rw [hq1, hq2, hmul_sub]
      have hsub : P * ((r0 * j2) / P) - P * ((r0 * j1) / P) = P * q := (Nat.mul_sub P _ _).symm
      rw [Nat.mul_comm q P]
      omega
    have hq_le : q ≤ K := by
      have hlt : r0 * d < P * K := by
        have h1 : r0 * d < P * d := Nat.mul_lt_mul_of_pos_right hr0 (by omega)
        have h2 : P * d ≤ P * K := Nat.mul_le_mul_left P hdK
        exact Nat.lt_of_lt_of_le h1 h2
      have hqP : q * P < K * P := by rw [Nat.mul_comm K P]; omega
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hqP)
    rw [hrd_eq, CQ.pow_add]
    exact hcomb (w ^ (q * P)) (w ^ s) (hpow_ns _) (hq_bound q hq_le) (hs_bound s hs_le)
  · let s := a1 - a2
    have hs_le : s ≤ P / K := by have := hdiff_lt_W.2 (by omega); omega
    let q := (r0 * j2) / P - (r0 * j1) / P
    have hq_ge : P * ((r0 * j1) / P) ≤ P * ((r0 * j2) / P) :=
      Nat.mul_le_mul_left P (Nat.div_le_div_right (Nat.mul_le_mul_left r0 (by omega)))
    have hrd_eq : r0 * d + s = q * P := by
      have : P * ((r0 * j2) / P) + a2 = P * ((r0 * j1) / P) + a1 + r0 * d := by
        dsimp only [a1, a2]; rw [hq1, hq2, hmul_sub]
      have hsub : P * ((r0 * j2) / P) - P * ((r0 * j1) / P) = P * q := (Nat.mul_sub P _ _).symm
      rw [Nat.mul_comm q P]
      omega
    have hq_le : q ≤ K := by
      have hlt : r0 * d + s < P * (K + 1) := by
        have h1 : r0 * d ≤ (P - 1) * K := Nat.mul_le_mul (by omega) hdK
        have h2 : s < P := by omega
        rw [Nat.mul_add, Nat.mul_one]
        have h3 : (P - 1) * K ≤ P * K := Nat.mul_le_mul_right K (by omega)
        omega
      have hqP : q * P < (K + 1) * P := by rw [Nat.mul_comm (K + 1) P]; omega
      have hqlt : q < K + 1 := Nat.lt_of_mul_lt_mul_right hqP
      omega
    -- `w^(r0 * d) = w^(q * P) * conj (w ^ s)`!
    have hmul_eq : w ^ (r0 * d) = w ^ (q * P) * CQ.conj (w ^ s) := by
      rw [← hrd_eq, CQ.pow_add, CQ.mul_assoc, cq_mul_conj_self, hpow_ns s, show CQ.ofQ 1 = 1 from rfl, CQ.mul_one]
    rw [hmul_eq]
    have hconj_b : CQ.normSq (CQ.conj (w ^ s) - 1) ≤ Q.ofNat 512 / Q.ofNat (K * K) := by
      have h1 : CQ.conj (w ^ s) - 1 = CQ.conj (w ^ s - 1) := by
        apply CQ.ext
        · rfl
        · change -(w ^ s).im - 0 = -((w ^ s).im - 0)
          rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
      rw [h1, CQ.normSq_conj]
      exact hs_bound s hs_le
    exact hcomb (w ^ (q * P)) (CQ.conj (w ^ s)) (hpow_ns _) (hq_bound q hq_le) hconj_b

end IntegerRoth
end Unexplored
