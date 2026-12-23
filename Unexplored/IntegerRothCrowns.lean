/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 1 (M01 / F01 / B16): Crown Theorems 1 & 2 —
  • Crown 1 (`roth_1953_integer_effective_quantitative`): Unconditional quantitative
    Roth's theorem on `[0, N)` with explicit `rothN0 D ≤ 2^(2^(16384 * D))`
    (`r_3(N) = O(N / log log N)`), proved with ZERO Mathlib, ZERO reals, ZERO trig.
  • Crown 2 (`varnavides_integer_3ap_supersaturation`): Quantitative Varnavides (1959)
    3-AP supersaturation (`64 * D² * (rothN0 (2*D))³ * countNonTrivial3AP N A ≥ N²`).
-/

import Unexplored.IntegerRothTheorem

namespace Unexplored
namespace IntegerRoth

open Unexplored
attribute [local instance] Classical.propDecidable

/-! ## Section 4b: Trilinear 3-AP Identity, Large Fourier Coefficient & Progression Partition -/

/-- Exact indicator-scaled `CQ` value of a real scalar `c : Q` times `w^k`. -/
def qScaleCQ (c : Q) (z : CQ) : CQ := CQ.ofQ c * z

theorem normSq_qScaleCQ (c : Q) (z : CQ) :
    CQ.normSq (qScaleCQ c z) = (c * c) * CQ.normSq z := by
  unfold qScaleCQ; rw [CQ.normSq_mul, CQ.normSq_ofQ]

/-- Absolute value on `Q` via `Classical.propDecidable`. -/
noncomputable def qAbs (x : Q) : Q :=
  if (0 : Q) ≤ x then x else -x

theorem qAbs_nonneg (x : Q) : (0 : Q) ≤ qAbs x := by
  unfold qAbs
  by_cases h : (0 : Q) ≤ x
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    rcases Q.le_total 0 x with h1 | h2
    · exact absurd h1 h
    · have := Q.neg_le_neg h2; rwa [Q.neg_zero] at this

theorem qAbs_sq (x : Q) : qAbs x * qAbs x = x * x := by
  unfold qAbs
  by_cases h : (0 : Q) ≤ x
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, Q.neg_mul, Q.mul_neg, Q.neg_neg]

theorem le_qAbs (x : Q) : x ≤ qAbs x := by
  unfold qAbs
  by_cases h : (0 : Q) ≤ x
  · simp only [h, ↓reduceIte]; exact Q.le_refl x
  · simp only [h, ↓reduceIte]
    rcases Q.le_total 0 x with h1 | h2
    · exact absurd h1 h
    · exact Q.le_trans h2 (by have := Q.neg_le_neg h2; rwa [Q.neg_zero] at this)

theorem neg_le_qAbs (x : Q) : -x ≤ qAbs x := by
  unfold qAbs
  by_cases h : (0 : Q) ≤ x
  · simp only [h, ↓reduceIte]
    exact Q.le_trans (by have := Q.neg_le_neg h; rwa [Q.neg_zero] at this) h
  · simp only [h, ↓reduceIte]; exact Q.le_refl (-x)

theorem qAbs_add_self (x : Q) : qAbs x + x = if (0 : Q) ≤ x then Q.ofNat 2 * x else 0 := by
  unfold qAbs
  by_cases h : (0 : Q) ≤ x
  · simp only [h, ↓reduceIte, Q.ofNat_two, Q.right_distrib, Q.one_mul]
  · simp only [h, ↓reduceIte, Q.neg_add_cancel]

/-- Unit-weighted triangle bound in `CQ`: if `|u_i|² = 1` for all `i < n`,
    then `|∑_{i<n} F_i · u_i|² ≤ (∑_{i<n} |F_i|)²`. -/
theorem normSq_cqSum_unit_weights (n : Nat) (F : Nat → Q) (u : Nat → CQ)
    (hu : ∀ i, i < n → CQ.normSq (u i) = 1) :
    CQ.normSq (CQ.cqSum n (fun i => CQ.ofQ (F i) * u i)) ≤
    Q.qSum n (fun i => qAbs (F i)) * Q.qSum n (fun i => qAbs (F i)) := by
  -- Expand `normSq (∑ g_i) = ∑_i ∑_j (g_i * conj g_j).re`!
  let g : Nat → CQ := fun i => CQ.ofQ (F i) * u i
  have hexpand : CQ.normSq (CQ.cqSum n g) =
      Q.qSum n (fun i => Q.qSum n (fun j => (g i * CQ.conj (g j)).re)) := by
    have h1 : CQ.ofQ (CQ.normSq (CQ.cqSum n g)) = CQ.cqSum n g * CQ.conj (CQ.cqSum n g) :=
      (cq_mul_conj_self _).symm
    have hre := congrArg CQ.re h1
    change CQ.normSq (CQ.cqSum n g) = (CQ.cqSum n g * CQ.conj (CQ.cqSum n g)).re at hre
    rw [hre, cq_conj_cqSum, ← CQ.cqSum_mul_right]
    have h2 : CQ.cqSum n (fun i => g i * CQ.cqSum n (fun j => CQ.conj (g j))) =
              CQ.cqSum n (fun i => CQ.cqSum n (fun j => g i * CQ.conj (g j))) :=
      CQ.cqSum_congr (fun i _ => (CQ.cqSum_mul_left n (g i) _).symm)
    rw [h2, CQ.cqSum_re]
    exact Q.qSum_congr (fun i _ => CQ.cqSum_re n _)
  rw [hexpand]
  have hprod : Q.qSum n (fun i => qAbs (F i)) * Q.qSum n (fun j => qAbs (F j)) =
               Q.qSum n (fun i => Q.qSum n (fun j => qAbs (F i) * qAbs (F j))) := by
    rw [← Q.qSum_mul_right]
    exact Q.qSum_congr (fun i _ => (Q.qSum_mul_left n (qAbs (F i)) _).symm)
  rw [hprod]
  refine Q.qSum_le_qSum (fun i hi => Q.qSum_le_qSum (fun j hj => ?_))
  have hns_ij : CQ.normSq (g i * CQ.conj (g j)) = (qAbs (F i) * qAbs (F j)) * (qAbs (F i) * qAbs (F j)) := by
    dsimp only [g]
    rw [CQ.normSq_mul, CQ.normSq_conj, CQ.normSq_mul, CQ.normSq_mul,
        CQ.normSq_ofQ, CQ.normSq_ofQ, hu i hi, hu j hj, Q.mul_one, Q.mul_one,
        ← qAbs_sq (F i), ← qAbs_sq (F j), q_mul_mul_mul_comm]
  have hsq : (g i * CQ.conj (g j)).re * (g i * CQ.conj (g j)).re ≤
             (qAbs (F i) * qAbs (F j)) * (qAbs (F i) * qAbs (F j)) :=
    Q.le_trans (q_re_sq_le_normSq _) (by rw [hns_ij]; exact Q.le_refl _)
  exact q_le_of_sq_le_sq (Q.mul_nonneg (qAbs_nonneg (F i)) (qAbs_nonneg (F j))) hsq

/-- Splitting `cqSum` at `a + b`. -/
theorem cqSum_add_split (a b : Nat) (f : Nat → CQ) :
    CQ.cqSum (a + b) f = CQ.cqSum a f + CQ.cqSum b (fun j => f (a + j)) := by
  induction b with
  | zero => rw [Nat.add_zero, CQ.cqSum_zero, CQ.add_zero]
  | succ b ih => rw [← Nat.add_assoc, CQ.cqSum_succ, CQ.cqSum_succ, ih, CQ.add_assoc]

/-- Splitting `qSum` at `a + b`. -/
theorem qSum_add_split (a b : Nat) (f : Nat → Q) :
    Q.qSum (a + b) f = Q.qSum a f + Q.qSum b (fun j => f (a + j)) := by
  induction b with
  | zero => rw [Nat.add_zero, Q.qSum_zero, Q.add_zero]
  | succ b ih => rw [← Nat.add_assoc, Q.qSum_succ, Q.qSum_succ, ih, Q.add_assoc]

/-- Partitioning `[0, Q0 * d * M)` into `d` residue classes × `Q0` blocks × length `M` progressions. -/
theorem cqSum_prog_partition (Q0 d M : Nat) (f : Nat → CQ) :
    CQ.cqSum (Q0 * (d * M)) f =
    CQ.cqSum d (fun c => CQ.cqSum Q0 (fun t => CQ.cqSum M (fun j => f (c + (t * M + j) * d)))) := by
  -- First prove for `Q0 = 1`: `cqSum (d * M) g = cqSum d (fun c => cqSum M (fun j => g (c + j * d)))`!
  have hblock : ∀ (g : Nat → CQ),
      CQ.cqSum (M * d) g = CQ.cqSum d (fun c => CQ.cqSum M (fun j => g (c + j * d))) := by
    intro g
    induction M with
    | zero =>
      simp only [Nat.zero_mul, CQ.cqSum_zero]
      have hz : CQ.cqSum d (fun _ => (0 : CQ)) = CQ.ofQ (Q.qSum d (fun _ => 0)) := cq_cqSum_ofQ d _
      rw [hz, Q.qSum_const, Q.mul_zero]; rfl
    | succ M' ih =>
      rw [Nat.add_mul, Nat.one_mul, cqSum_add_split, ih]
      have hsucc : CQ.cqSum d (fun c => CQ.cqSum (M' + 1) (fun j => g (c + j * d))) =
                   CQ.cqSum d (fun c => CQ.cqSum M' (fun j => g (c + j * d))) +
                   CQ.cqSum d (fun c => g (c + M' * d)) := by
        rw [← CQ.cqSum_add]
        exact CQ.cqSum_congr (fun c _ => CQ.cqSum_succ M' _)
      rw [hsucc]
      congr 1
      exact CQ.cqSum_congr (fun c _ => by rw [Nat.add_comm])
  induction Q0 with
  | zero =>
    simp only [Nat.zero_mul, CQ.cqSum_zero]
    have hz : CQ.cqSum d (fun _ => (0 : CQ)) = CQ.ofQ (Q.qSum d (fun _ => 0)) := cq_cqSum_ofQ d _
    rw [hz, Q.qSum_const, Q.mul_zero]; rfl
  | succ Q0' ih =>
    rw [Nat.add_mul, Nat.one_mul, cqSum_add_split, ih]
    have hsucc : CQ.cqSum d (fun c => CQ.cqSum (Q0' + 1) (fun t => CQ.cqSum M (fun j => f (c + (t * M + j) * d)))) =
                 CQ.cqSum d (fun c => CQ.cqSum Q0' (fun t => CQ.cqSum M (fun j => f (c + (t * M + j) * d)))) +
                 CQ.cqSum d (fun c => CQ.cqSum M (fun j => f (c + (Q0' * M + j) * d))) := by
      rw [← CQ.cqSum_add]
      exact CQ.cqSum_congr (fun c _ => CQ.cqSum_succ Q0' _)
    rw [hsucc]
    congr 1
    rw [Nat.mul_comm d M, hblock (fun x => f (Q0' * (M * d) + x))]
    refine CQ.cqSum_congr (fun c _ => CQ.cqSum_congr (fun j _ => ?_))
    congr 1
    have h1 : Q0' * (M * d) + (c + j * d) = c + (Q0' * M + j) * d := by
      rw [Nat.add_mul, Nat.mul_assoc Q0' M d]; omega
    exact h1

/-- Exact same progression partition for `Q.qSum` (via `.re` of `cqSum_prog_partition`!). -/
theorem qSum_prog_partition (Q0 d M : Nat) (f : Nat → Q) :
    Q.qSum (Q0 * (d * M)) f =
    Q.qSum d (fun c => Q.qSum Q0 (fun t => Q.qSum M (fun j => f (c + (t * M + j) * d)))) := by
  have h := congrArg CQ.re (cqSum_prog_partition Q0 d M (fun x => CQ.ofQ (f x)))
  rw [CQ.cqSum_re, CQ.cqSum_re] at h
  have hr : Q.qSum d (fun c => (CQ.cqSum Q0 (fun t => CQ.cqSum M (fun j => CQ.ofQ (f (c + (t * M + j) * d))))).re) =
            Q.qSum d (fun c => Q.qSum Q0 (fun t => Q.qSum M (fun j => f (c + (t * M + j) * d)))) :=
    Q.qSum_congr (fun c _ => by
      rw [CQ.cqSum_re]
      exact Q.qSum_congr (fun t _ => CQ.cqSum_re M _))
  exact h.trans hr

/-- Large Fourier coefficient theorem for 3-AP-free `A ⊆ [0, 3L)`!
    With `P = 8L = 4 * (2L)`, `E = 64 * P^6`, and `w` from `exists_pythagorean_root_of_unity (2L) E`:
    if `L ≥ 16`, `a1 = |A ∩ [L, 2L)| ≥ 1`, and `2 * (3L) ≤ a * a1`, then
    `∃ r0 ∈ [1, P - 1], |f̂(r0)|² ≥ (1/64) * β² * a1²`! -/
theorem exists_large_fourier_coeff {L : Nat} {A : Nat → Bool}
    (hL : 16 ≤ L) (hfree : ThreeAPFree (3 * L) A)
    (w : CQ)
    (hw1 : CQ.normSq w = 1)
    (hw4m : CQ.normSq (w ^ (8 * L) - 1) ≤ Q.ofNat 32 / Q.ofNat ((64 * (8 * L) ^ 6) * (64 * (8 * L) ^ 6)))
    (hwlow : ∀ r, 1 ≤ r → r < 8 * L → (1 : Q) / Q.ofNat (64 * (2 * L) * (2 * L)) ≤ CQ.normSq (1 - w ^ r))
    (ha1_pos : 1 ≤ countIn (3 * L) (fun x => decide (L ≤ x ∧ x < 2 * L) && A x))
    (hba1 : 2 * (3 * L) ≤ countIn (3 * L) A * countIn (3 * L) (fun x => decide (L ≤ x ∧ x < 2 * L) && A x)) :
    let a := countIn (3 * L) A
    let beta : Q := Q.ofNat a / Q.ofNat (3 * L)
    let f : Nat → Q := fun x => (if A x then (1 : Q) else 0) - beta
    let A1 : Nat → Bool := fun x => decide (L ≤ x ∧ x < 2 * L) && A x
    let a1 := countIn (3 * L) A1
    ∃ r0 : Nat, 1 ≤ r0 ∧ r0 < 8 * L ∧
      (beta * beta) * (Q.ofNat a1 * Q.ofNat a1) / Q.ofNat 64 ≤
      CQ.normSq (CQ.cqSum (3 * L) (fun x => CQ.ofQ (f x) * w ^ (r0 * x))) := by
  intro a beta f A1 a1
  let m := 2 * L
  let P := 8 * L
  let E := 64 * P ^ 6
  have hm : 4 ≤ m := by omega
  have hP_eq : 4 * m = P := by dsimp only [m, P]; omega
  have hP_pos : 0 < P := by dsimp only [P]; omega
  have h3L_pos : (0 : Q) < Q.ofNat (3 * L) := Q.ofNat_pos (by omega)
  have hP_qpos : (0 : Q) < Q.ofNat P := Q.ofNat_pos hP_pos
  have ha_le : a ≤ 3 * L := countIn_le (3 * L) A
  have hbeta_nn : (0 : Q) ≤ beta := q_div_nonneg (Q.ofNat_nonneg a) h3L_pos
  have hbeta_le1 : beta ≤ 1 := by
    dsimp only [beta]; rw [q_div_le_iff h3L_pos, Q.one_mul]; exact Q.ofNat_le_ofNat ha_le
  -- `|f(x)| ≤ 1` so `f(x)^2 ≤ 1` for all `x`!
  have hf_sq_le1 : ∀ x : Nat, f x * f x ≤ 1 := by
    intro x; dsimp only [f]
    cases A x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : (0 : Q) - beta = -beta := by rw [Q.sub_eq_add_neg, Q.zero_add]
      rw [h0, Q.neg_mul, Q.mul_neg, Q.neg_neg]
      calc beta * beta ≤ 1 * 1 := q_sq_le_sq_of_nonneg hbeta_nn hbeta_le1
        _ = 1 := Q.one_mul 1
    · simp only [↓reduceIte]
      have hnn : (0 : Q) ≤ 1 - beta := Q.sub_nonneg.mpr hbeta_le1
      have hle1 : 1 - beta ≤ 1 := by
        rw [Q.sub_eq_add_neg]
        have := Q.add_le_add_left (Q.neg_le_neg hbeta_nn) (1 : Q)
        rwa [Q.neg_zero, Q.add_zero] at this
      calc (1 - beta) * (1 - beta) ≤ 1 * 1 := q_sq_le_sq_of_nonneg hnn hle1
        _ = 1 := Q.one_mul 1
  -- Exact zero sum `∑_{x < 3L} f(x) = 0`!
  have hf_sum0 : Q.qSum (3 * L) f = 0 := by
    dsimp only [f]
    have h1 : Q.qSum (3 * L) (fun x => (if A x then (1 : Q) else 0) - beta) =
              Q.qSum (3 * L) (fun x => (if A x then (1 : Q) else 0) + (-beta)) :=
      Q.qSum_congr (fun _ _ => Q.sub_eq_add_neg _ _)
    rw [h1, Q.qSum_add, qSum_indicator, Q.qSum_const, Q.mul_neg]
    have hcb : Q.ofNat (3 * L) * beta = Q.ofNat a := by
      dsimp only [beta]; rw [Q.mul_comm, Q.div_mul_cancel (Ne.symm h3L_pos.2)]
    rw [hcb, Q.add_neg_cancel]
  -- Exact Fourier transforms `fHat r`, `g1 r`, `g2 r`!
  let fHat : Nat → CQ := fun r => CQ.cqSum (3 * L) (fun x => CQ.ofQ (f x) * w ^ (r * x))
  let g1 : Nat → CQ := fun r => CQ.cqSum (3 * L) (fun y => if A1 y then w ^ (r * y) else 0)
  let g2 : Nat → CQ := fun r => CQ.cqSum (3 * L) (fun y => if A1 y then w ^ (r * (2 * y)) else 0)
  have hfHat0 : fHat 0 = 0 := by
    dsimp only [fHat]
    have h1 : CQ.cqSum (3 * L) (fun x => CQ.ofQ (f x) * w ^ (0 * x)) =
              CQ.cqSum (3 * L) (fun x => CQ.ofQ (f x)) :=
      CQ.cqSum_congr (fun x _ => by rw [Nat.zero_mul, CQ.pow_zero, CQ.mul_one])
    rw [h1, cq_cqSum_ofQ, hf_sum0]; rfl
  -- Define trilinear sum `S = ∑_{r<P} fHat r * g1 r * conj (g2 r)`!
  let S : CQ := CQ.cqSum P (fun r => (fHat r * g1 r) * CQ.conj (g2 r))
  -- Exact diagonal value `Λ = a1 - beta * a1^2`!
  let Lam : Q := Q.ofNat a1 - beta * (Q.ofNat a1 * Q.ofNat a1)
  -- Expand `S = ofQ (P * Lam) + R` where `R` is the sum over `x + z ≠ 2y`!
  let term : Nat → Nat → Nat → CQ := fun x y z =>
    if A1 y && A1 z then
      CQ.ofQ (f x) * CQ.cqSum P (fun r => w ^ (r * (x + z)) * CQ.conj (w ^ (r * (2 * y))))
    else 0
  have hS_expand : S = CQ.cqSum (3 * L) (fun x => CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z => term x y z))) := by
    -- Expand `fHat r * g1 r * conj (g2 r)` inside `∑_{r<P}`, swap `r` to the inside!
    have hinner : ∀ r : Nat, (fHat r * g1 r) * CQ.conj (g2 r) =
        CQ.cqSum (3 * L) (fun x => CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z =>
          if A1 y && A1 z then CQ.ofQ (f x) * (w ^ (r * (x + z)) * CQ.conj (w ^ (r * (2 * y)))) else 0))) := by
      intro r
      dsimp only [fHat, g1, g2]
      rw [cq_conj_cqSum, ← CQ.cqSum_mul_right, ← CQ.cqSum_mul_right]
      refine CQ.cqSum_congr (fun x _ => ?_)
      rw [← CQ.cqSum_mul_left]
      refine CQ.cqSum_congr (fun y _ => ?_)
      rw [← CQ.cqSum_mul_left, ← CQ.cqSum_mul_right]
      refine CQ.cqSum_congr (fun z _ => ?_)
      cases hAy : A1 y <;> cases hAz : A1 z <;> simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      · rw [CQ.mul_zero, CQ.zero_mul]
      · have hcz : CQ.conj (0 : CQ) = 0 := by apply CQ.ext; rfl; exact Q.neg_zero
        rw [hcz, CQ.mul_zero]
      · rw [CQ.mul_zero, CQ.zero_mul]
      · rw [Nat.mul_add, CQ.pow_add, CQ.mul_assoc (CQ.ofQ (f x)), CQ.mul_assoc (CQ.ofQ (f x))]
    dsimp only [S]
    rw [CQ.cqSum_congr (fun r _ => hinner r), CQ.cqSum_swap]
    refine CQ.cqSum_congr (fun x _ => ?_)
    rw [CQ.cqSum_swap]
    refine CQ.cqSum_congr (fun y _ => ?_)
    rw [CQ.cqSum_swap]
    refine CQ.cqSum_congr (fun z _ => ?_)
    dsimp only [term]
    cases hAyz : A1 y && A1 z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hz : CQ.cqSum P (fun _ => (0 : CQ)) = CQ.ofQ (Q.qSum P (fun _ => 0)) := cq_cqSum_ofQ P _
      rw [hz, Q.qSum_const, Q.mul_zero]; rfl
    · simp only [↓reduceIte, CQ.cqSum_mul_left]
  -- Split `term x y z = diag x y z + off x y z`!
  let diag : Nat → Nat → Nat → CQ := fun x y z => if x + z = 2 * y then term x y z else 0
  let off  : Nat → Nat → Nat → CQ := fun x y z => if x + z = 2 * y then 0 else term x y z
  have hS_split : S = CQ.cqSum (3 * L) (fun x => CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z => diag x y z))) +
                      CQ.cqSum (3 * L) (fun x => CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z => off x y z))) := by
    rw [hS_expand]
    have hpt : ∀ x y z, term x y z = diag x y z + off x y z := fun x y z => by
      dsimp only [diag, off]
      by_cases h : x + z = 2 * y
      · simp only [h, ↓reduceIte, CQ.add_zero]
      · simp only [h, ↓reduceIte, CQ.zero_add]
    simp only [hpt, CQ.cqSum_add]
  -- Evaluate the diagonal sum = `CQ.ofQ (Q.ofNat P * Lam)`!
  have hdiag_eval :
      CQ.cqSum (3 * L) (fun x => CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z => diag x y z))) =
      CQ.ofQ (Q.ofNat P * Lam) := by
    -- Swap `x` inside `y, z`!
    rw [CQ.cqSum_swap]
    have hsw : CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun x => CQ.cqSum (3 * L) (fun z => diag x y z))) =
               CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z => CQ.cqSum (3 * L) (fun x => diag x y z))) :=
      CQ.cqSum_congr (fun y _ => CQ.cqSum_swap (3 * L) (3 * L) _)
    rw [hsw]
    -- For each `y, z < 3L`, evaluate `∑_{x < 3L} diag x y z`!
    have hinner_x : ∀ y, y < 3 * L → ∀ z, z < 3 * L →
        CQ.cqSum (3 * L) (fun x => diag x y z) =
        CQ.ofQ (Q.ofNat P * (if A1 y && A1 z then (if y = z then (1 : Q) else 0) - beta else 0)) := by
      intro y hy z hz
      cases hAyz : A1 y && A1 z with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Q.mul_zero]
        have hz0 : ∀ x, x < 3 * L → diag x y z = 0 := fun x _ => by
          dsimp only [diag, term]; rw [hAyz]; simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
        rw [CQ.cqSum_congr hz0]
        have h0 : CQ.cqSum (3 * L) (fun _ => (0 : CQ)) = CQ.ofQ (Q.qSum (3 * L) (fun _ => 0)) := cq_cqSum_ofQ _ _
        rw [h0, Q.qSum_const, Q.mul_zero]
      | true =>
        simp only [↓reduceIte]
        have hAy : A1 y = true := by revert hAyz; cases A1 y <;> simp
        have hAz : A1 z = true := by revert hAyz; cases A1 z <;> simp
        -- Unpack `L ≤ y < 2L`, `A y = true`, `L ≤ z < 2L`, `A z = true`!
        have hy_rng : L ≤ y ∧ y < 2 * L ∧ A y = true := by
          dsimp only [A1] at hAy
          cases h1 : decide (L ≤ y ∧ y < 2 * L) <;> cases h2 : A y <;> simp [h1, h2] at hAy
          have h3 := of_decide_eq_true h1; exact ⟨h3.1, h3.2, rfl⟩
        have hz_rng : L ≤ z ∧ z < 2 * L ∧ A z = true := by
          dsimp only [A1] at hAz
          cases h1 : decide (L ≤ z ∧ z < 2 * L) <;> cases h2 : A z <;> simp [h1, h2] at hAz
          have h3 := of_decide_eq_true h1; exact ⟨h3.1, h3.2, rfl⟩
        let x0 := 2 * y - z
        have hx0_lt : x0 < 3 * L := by dsimp only [x0]; omega
        have hx0_eq : ∀ x, x + z = 2 * y ↔ x = x0 := fun x => by dsimp only [x0]; omega
        -- At `x = x0`, `term x0 y z = CQ.ofQ (f x0 * Q.ofNat P)`!
        have hdiag_pt : ∀ x, x < 3 * L →
            diag x y z = if x = x0 then CQ.ofQ (Q.ofNat P * f x0) else 0 := by
          intro x _
          dsimp only [diag, term]
          rw [hAyz]; simp only [↓reduceIte]
          by_cases hx : x = x0
          · subst hx
            have hxz : x0 + z = 2 * y := by dsimp only [x0]; omega
            simp only [hxz, ↓reduceIte]
            have hsumP : CQ.cqSum P (fun r => w ^ (r * (2 * y)) * CQ.conj (w ^ (r * (2 * y)))) = CQ.ofQ (Q.ofNat P) := by
              have h1 : ∀ r, r < P → w ^ (r * (2 * y)) * CQ.conj (w ^ (r * (2 * y))) = CQ.ofQ 1 := fun r _ => by
                rw [cq_mul_conj_self, CQ.normSq_pow, hw1, q_pow_one_base]
              rw [CQ.cqSum_congr h1, cq_cqSum_ofQ, Q.qSum_const, Q.mul_one]
            rw [hsumP, show CQ.ofQ (f x0) * CQ.ofQ (Q.ofNat P) = CQ.ofQ (f x0 * Q.ofNat P) from by
              apply CQ.ext
              · change f x0 * Q.ofNat P - 0 * 0 = f x0 * Q.ofNat P
                rw [Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
              · change f x0 * 0 + 0 * Q.ofNat P = 0; rw [Q.mul_zero, Q.zero_mul, Q.add_zero]]
            rw [Q.mul_comm]
          · have hxz : ¬ (x + z = 2 * y) := fun h => hx ((hx0_eq x).mp h)
            simp only [hx, hxz, ↓reduceIte]
        rw [CQ.cqSum_congr hdiag_pt]
        -- Single-point sum over `[0, 3L)` picks out `x0 < 3L`!
        have hpick : ∀ k, CQ.cqSum k (fun x => if x = x0 then CQ.ofQ (Q.ofNat P * f x0) else 0) =
                          if x0 < k then CQ.ofQ (Q.ofNat P * f x0) else 0 := by
          intro k
          induction k with
          | zero => simp only [CQ.cqSum_zero, Nat.not_lt_zero, ↓reduceIte]
          | succ k ih =>
            rw [CQ.cqSum_succ, ih]
            by_cases hlt : x0 < k
            · have hne : k ≠ x0 := by omega
              have hlt1 : x0 < k + 1 := by omega
              simp only [hlt, hne, hlt1, ↓reduceIte, CQ.add_zero]
            · by_cases heq : k = x0
              · rw [heq]
                have hlt1 : x0 < x0 + 1 := Nat.lt_succ_self x0
                have hnot : ¬ (x0 < x0) := Nat.lt_irrefl x0
                simp only [hnot, hlt1, ↓reduceIte, CQ.zero_add]
              · have hlt1 : ¬ (x0 < k + 1) := by omega
                simp only [hlt, heq, hlt1, ↓reduceIte, CQ.add_zero]
        rw [hpick (3 * L)]; simp only [hx0_lt, ↓reduceIte]
        -- Finally show `A x0 = decide (y = z)` by 3-AP-freeness!
        have hAx0 : (if A x0 then (1 : Q) else 0) = (if y = z then (1 : Q) else 0) := by
          by_cases hyz : y = z
          · subst hyz
            have hx0y : x0 = y := by dsimp only [x0]; omega
            rw [hx0y, hy_rng.2.2]; simp only [↓reduceIte]
          · simp only [hyz, ↓reduceIte]
            cases hAx : A x0 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]
            | true =>
              exfalso
              have hxeq := hfree x0 y z hx0_lt hy hz hAx hy_rng.2.2 hz_rng.2.2 (by dsimp only [x0]; omega)
              have : y = z := by dsimp only [x0] at hxeq; omega
              exact hyz this
        dsimp only [f]; rw [hAx0]
    rw [CQ.cqSum_congr (fun y hy => CQ.cqSum_congr (fun z hz => hinner_x y hy z hz))]
    -- Collapse the two `cqSum`s of `CQ.ofQ` into `Q.qSum`!
    have hcol : CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z =>
                  CQ.ofQ (Q.ofNat P * (if A1 y && A1 z then (if y = z then (1 : Q) else 0) - beta else 0)))) =
                CQ.ofQ (Q.ofNat P * Q.qSum (3 * L) (fun y => Q.qSum (3 * L) (fun z =>
                  if A1 y && A1 z then (if y = z then (1 : Q) else 0) - beta else 0))) := by
      have h1 : CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z =>
                  CQ.ofQ (Q.ofNat P * (if A1 y && A1 z then (if y = z then (1 : Q) else 0) - beta else 0)))) =
                CQ.cqSum (3 * L) (fun y => CQ.ofQ (Q.qSum (3 * L) (fun z =>
                  Q.ofNat P * (if A1 y && A1 z then (if y = z then (1 : Q) else 0) - beta else 0)))) :=
        CQ.cqSum_congr (fun y _ => cq_cqSum_ofQ (3 * L) _)
      rw [h1, cq_cqSum_ofQ, ← Q.qSum_mul_left]
      congr 1
      exact Q.qSum_congr (fun y _ => Q.qSum_mul_left (3 * L) (Q.ofNat P) _)
    rw [hcol]
    congr 2
    -- Show double sum equals `a1 - beta * a1^2 = Lam`!
    have hsplit_yz : ∀ y, y < 3 * L →
        Q.qSum (3 * L) (fun z => if A1 y && A1 z then (if y = z then (1 : Q) else 0) - beta else 0) =
        (if A1 y then (1 : Q) else 0) + -(beta * Q.ofNat a1 * (if A1 y then (1 : Q) else 0)) := by
      intro y hy
      cases hAy : A1 y with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Q.mul_zero, Q.neg_zero, Q.add_zero]
        rw [Q.qSum_const, Q.mul_zero]
      | true =>
        simp only [Bool.true_and, ↓reduceIte, Q.mul_one]
        have hpt : Q.qSum (3 * L) (fun z => if A1 z then (if y = z then (1 : Q) else 0) - beta else 0) =
                   Q.qSum (3 * L) (fun z => (if y = z then (1 : Q) else 0) + (-(beta * (if A1 z then (1 : Q) else 0)))) := by
          refine Q.qSum_congr (fun z _ => ?_)
          cases hAz : A1 z with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Q.mul_zero, Q.neg_zero, Q.add_zero]
            by_cases hyz : y = z
            · subst hyz; rw [hAy] at hAz; exact absurd hAz (by decide)
            · simp only [hyz, ↓reduceIte]
          | true =>
            simp only [↓reduceIte, Q.mul_one, Q.sub_eq_add_neg]
        rw [hpt, Q.qSum_add, Q.qSum_neg, Q.qSum_mul_left, qSum_indicator]
        congr 1
        -- `∑_{z < 3L} [y = z] = 1` since `y < 3L`!
        have hpick : ∀ k, Q.qSum k (fun z => if y = z then (1 : Q) else 0) = if y < k then 1 else 0 := by
          intro k
          induction k with
          | zero => simp only [Q.qSum_zero, Nat.not_lt_zero, ↓reduceIte]
          | succ k ih =>
            rw [Q.qSum_succ, ih]
            by_cases hlt : y < k
            · have hne : y ≠ k := by omega
              have hlt1 : y < k + 1 := by omega
              simp only [hlt, hne, hlt1, ↓reduceIte, Q.add_zero]
            · by_cases heq : y = k
              · subst heq
                have hlt1 : y < y + 1 := Nat.lt_succ_self y
                have hnot : ¬ (y < y) := Nat.lt_irrefl y
                simp only [hnot, hlt1, ↓reduceIte, Q.zero_add]
              · have hlt1 : ¬ (y < k + 1) := by omega
                simp only [hlt, heq, hlt1, ↓reduceIte, Q.add_zero]
        rw [hpick (3 * L)]; simp only [hy, ↓reduceIte]
    rw [Q.qSum_congr hsplit_yz, Q.qSum_add, qSum_indicator, Q.qSum_neg, Q.qSum_mul_left, qSum_indicator]
    dsimp only [Lam]
    rw [Q.sub_eq_add_neg, Q.mul_assoc]
  -- Bound the off-diagonal residual `R`!
  let R := CQ.cqSum (3 * L) (fun x => CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z => off x y z)))
  have hE48 : 48 * m ≤ E := by
    dsimp only [m, E, P]
    have h1 : 1 ≤ (8 * L) ^ 5 := Nat.pow_pos (by omega)
    have h2 : 48 * (2 * L) ≤ 64 * (8 * L) := by omega
    have h3 : (8 * L) ^ 6 = (8 * L) * (8 * L) ^ 5 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h3, ← Nat.mul_assoc 64 (8 * L)]
    exact Nat.le_trans h2 (Nat.le_mul_of_pos_right (64 * (8 * L)) h1)
  have hR_le1 : CQ.normSq R ≤ 1 := by
    -- Each `off x y z` has `normSq (off x y z) ≤ 128 * P^4 / E^2`!
    have hoff_pt : ∀ x, x < 3 * L → ∀ y, y < 3 * L → ∀ z, z < 3 * L →
        CQ.normSq (off x y z) ≤ Q.ofNat (128 * P * P * P * P) / Q.ofNat (E * E) := by
      intro x hx y hy z hz
      dsimp only [off, term]
      by_cases hxz : x + z = 2 * y
      · simp only [hxz, ↓reduceIte]
        have h0 : CQ.normSq (0 : CQ) = 0 := by unfold CQ.normSq; change (0 : Q) * 0 + 0 * 0 = 0; rw [Q.zero_mul, Q.add_zero]
        rw [h0]
        exact q_div_nonneg (Q.ofNat_nonneg _) (Q.ofNat_pos (Nat.mul_pos (by omega) (by omega)))
      · simp only [hxz, ↓reduceIte]
        cases A1 y && A1 z
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h0 : CQ.normSq (0 : CQ) = 0 := by unfold CQ.normSq; change (0 : Q) * 0 + 0 * 0 = 0; rw [Q.zero_mul, Q.add_zero]
          rw [h0]
          exact q_div_nonneg (Q.ofNat_nonneg _) (Q.ofNat_pos (Nat.mul_pos (by omega) (by omega)))
        · simp only [↓reduceIte]
          rw [CQ.normSq_mul, CQ.normSq_ofQ]
          have horth := approx_orthog_diff hm hE48 hw1 (by rwa [hP_eq]) (by rwa [hP_eq])
            (a := x + z) (b := 2 * y) hxz (by omega) (by omega)
          rw [hP_eq] at horth
          calc (f x * f x) * CQ.normSq (CQ.cqSum P (fun r => w ^ (r * (x + z)) * CQ.conj (w ^ (r * (2 * y)))))
              ≤ 1 * CQ.normSq (CQ.cqSum P (fun r => w ^ (r * (x + z)) * CQ.conj (w ^ (r * (2 * y))))) :=
                Q.mul_le_mul_of_nonneg_right (hf_sq_le1 x) (CQ.normSq_nonneg _)
            _ = CQ.normSq (CQ.cqSum P (fun r => w ^ (r * (x + z)) * CQ.conj (w ^ (r * (2 * y))))) := Q.one_mul _
            _ ≤ Q.ofNat (128 * P * P * P * P) / Q.ofNat (E * E) := horth
    -- Apply `normSq_cqSum_le` 3 times!
    have h1 := CQ.normSq_cqSum_le (3 * L) (fun x => CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z => off x y z)))
    have h2 : Q.qSum (3 * L) (fun x => CQ.normSq (CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z => off x y z)))) ≤
              Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (3 * L) *
                (Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (128 * P * P * P * P) / Q.ofNat (E * E)))))) := by
      -- Bound inner `y`-sum and `z`-sum cleanly
      have hz_sum : ∀ x, x < 3 * L → ∀ y, y < 3 * L →
          CQ.normSq (CQ.cqSum (3 * L) (fun z => off x y z)) ≤
          Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (128 * P * P * P * P) / Q.ofNat (E * E))) := by
        intro x hx y hy
        have hza := CQ.normSq_cqSum_le (3 * L) (fun z => off x y z)
        have hzb : Q.qSum (3 * L) (fun z => CQ.normSq (off x y z)) ≤
                   Q.ofNat (3 * L) * (Q.ofNat (128 * P * P * P * P) / Q.ofNat (E * E)) := by
          rw [← Q.qSum_const]; exact Q.qSum_le_qSum (fun z hz => hoff_pt x hx y hy z hz)
        exact Q.le_trans hza (Q.mul_le_mul_of_nonneg_left hzb (Q.ofNat_nonneg _))
      have hy_sum : ∀ x, x < 3 * L →
          CQ.normSq (CQ.cqSum (3 * L) (fun y => CQ.cqSum (3 * L) (fun z => off x y z))) ≤
          Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (128 * P * P * P * P) / Q.ofNat (E * E))))) := by
        intro x hx
        have hya := CQ.normSq_cqSum_le (3 * L) (fun y => CQ.cqSum (3 * L) (fun z => off x y z))
        have hyb : Q.qSum (3 * L) (fun y => CQ.normSq (CQ.cqSum (3 * L) (fun z => off x y z))) ≤
                   Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (128 * P * P * P * P) / Q.ofNat (E * E)))) := by
          rw [← Q.qSum_const]; exact Q.qSum_le_qSum (fun y hy => hz_sum x hx y hy)
        exact Q.le_trans hya (Q.mul_le_mul_of_nonneg_left hyb (Q.ofNat_nonneg _))
      rw [← Q.qSum_const]
      exact Q.qSum_le_qSum hy_sum
    have hR_bound : CQ.normSq R ≤ Q.ofNat ((3 * L) ^ 6 * (128 * P * P * P * P)) / Q.ofNat (E * E) := by
      have hcomb := Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left h2 (Q.ofNat_nonneg _))
      have hrw : Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (3 * L) *
                   (Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (128 * P * P * P * P) / Q.ofNat (E * E))))))) =
                 Q.ofNat ((3 * L) ^ 6 * (128 * P * P * P * P)) / Q.ofNat (E * E) := by
        change Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (3 * L) *
                 (Q.ofNat (3 * L) * (Q.ofNat (3 * L) * (Q.ofNat (128 * P * P * P * P) * Q.inv _)))))) = _ * Q.inv _
        simp only [← Q.mul_assoc, ← Q.ofNat_mul]
        congr 2
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      rwa [hrw] at hcomb
    have hE2p : (0 : Q) < Q.ofNat (E * E) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
    have hfrac_le1 : Q.ofNat ((3 * L) ^ 6 * (128 * P * P * P * P)) / Q.ofNat (E * E) ≤ 1 := by
      rw [q_div_le_iff hE2p, Q.one_mul]
      apply Q.ofNat_le_ofNat
      have h3LP : (3 * L) ^ 6 ≤ P ^ 6 := Nat.pow_le_pow_left (by dsimp only [P]; omega) 6
      have hP4 : P * P * P * P ≤ P ^ 6 := by
        have hP2 : 1 ≤ P * P := Nat.mul_pos hP_pos hP_pos
        have hpow6 : P ^ 6 = (P * P * P * P) * (P * P) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
        rw [hpow6]; exact Nat.le_mul_of_pos_right _ hP2
      have hL1 : (3 * L) ^ 6 * (128 * P * P * P * P) ≤ 128 * (P ^ 6 * P ^ 6) := by
        have h128 : 128 * P * P * P * P = 128 * (P * P * P * P) := by simp only [Nat.mul_assoc]
        rw [h128, Nat.mul_left_comm]
        exact Nat.mul_le_mul_left 128 (Nat.mul_le_mul h3LP hP4)
      have hE2 : E * E = 4096 * (P ^ 6 * P ^ 6) := by
        dsimp only [E]
        rw [Nat.mul_assoc 64 (P ^ 6), Nat.mul_left_comm (P ^ 6) 64 (P ^ 6), ← Nat.mul_assoc 64 64]
      rw [hE2]
      exact Nat.le_trans hL1 (Nat.mul_le_mul_right _ (by omega : 128 ≤ 4096))
    exact Q.le_trans hR_bound hfrac_le1
  -- Lower bound on `Lam` (`|Lam| ≥ (1/2) * beta * a1^2`)!
  have hba1_q : Q.ofNat 2 ≤ beta * Q.ofNat a1 := by
    dsimp only [beta]
    have hrw : (Q.ofNat a / Q.ofNat (3 * L)) * Q.ofNat a1 = Q.ofNat (a * a1) / Q.ofNat (3 * L) := by
      change (Q.ofNat a * Q.inv _) * _ = Q.ofNat (a * a1) * Q.inv _
      rw [Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc, ← Q.ofNat_mul]
    rw [hrw, q_le_div_iff h3L_pos, ← Q.ofNat_mul]
    exact Q.ofNat_le_ofNat hba1
  have h2pos : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
  have hnegLam : (beta * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 2 ≤ -Lam := by
    dsimp only [Lam]
    have hneg : -(Q.ofNat a1 - beta * (Q.ofNat a1 * Q.ofNat a1)) =
                beta * (Q.ofNat a1 * Q.ofNat a1) - Q.ofNat a1 := by
      rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm, ← Q.sub_eq_add_neg]
    rw [hneg, q_div_le_iff h2pos]
    -- `beta * a1^2 ≤ 2 * (beta * a1^2 - a1) ⇔ 2 * a1 ≤ beta * a1^2`!
    have h2a1 : Q.ofNat 2 * Q.ofNat a1 ≤ beta * (Q.ofNat a1 * Q.ofNat a1) := by
      have := Q.mul_le_mul_of_nonneg_right hba1_q (Q.ofNat_nonneg a1)
      rwa [Q.mul_assoc] at this
    rw [Q.sub_mul, Q.mul_comm (Q.ofNat a1) (Q.ofNat 2)]
    have h2b : (beta * (Q.ofNat a1 * Q.ofNat a1)) * Q.ofNat 2 =
               beta * (Q.ofNat a1 * Q.ofNat a1) + beta * (Q.ofNat a1 * Q.ofNat a1) := by
      rw [Q.ofNat_two, Q.left_distrib, Q.mul_one]
    rw [h2b, Q.sub_eq_add_neg, Q.add_assoc]
    have hsub := Q.add_le_add_left (Q.sub_nonneg.mpr h2a1) (beta * (Q.ofNat a1 * Q.ofNat a1))
    rwa [Q.add_zero, Q.sub_eq_add_neg] at hsub
  -- Lower bound on `normSq S ≥ (1/16) * P^2 * beta^2 * a1^4`!
  have hPLam_sq : (Q.ofNat P * Q.ofNat P) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 4 ≤
                  CQ.normSq (CQ.ofQ (Q.ofNat P * Lam)) := by
    rw [CQ.normSq_ofQ]
    have hnn : (0 : Q) ≤ (beta * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 2 :=
      q_div_nonneg (Q.mul_nonneg hbeta_nn (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _))) h2pos
    have hLsq := q_sq_le_sq_of_nonneg hnn hnegLam
    rw [Q.neg_mul, Q.mul_neg, Q.neg_neg,
        q_div_mul_div _ (Q.ofNat 2) _ (Q.ofNat 2) (Ne.symm h2pos.2) (Ne.symm h2pos.2),
        ← Q.ofNat_mul 2 2, q_mul_mul_mul_comm beta] at hLsq
    have hPsq := Q.mul_le_mul_of_nonneg_left hLsq (Q.mul_nonneg (Q.ofNat_nonneg P) (Q.ofNat_nonneg P))
    have hLrw : (Q.ofNat P * Q.ofNat P) * ((beta * beta * (Q.ofNat a1 * Q.ofNat a1 * (Q.ofNat a1 * Q.ofNat a1))) / Q.ofNat 4) =
                (Q.ofNat P * Q.ofNat P) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 4 := by
      change _ * (_ * Q.inv _) = _ * Q.inv _
      rw [← Q.mul_assoc, Q.mul_assoc (beta * beta)]
    have hRrw : (Q.ofNat P * Q.ofNat P) * (Lam * Lam) = (Q.ofNat P * Lam) * (Q.ofNat P * Lam) :=
      q_mul_mul_mul_comm (Q.ofNat P) (Q.ofNat P) Lam Lam
    rwa [hLrw, hRrw] at hPsq
  -- Notice `normSq (ofQ (P * Lam)) ≥ 256 ≥ 4 * normSq R`!
  have hS_lower : (Q.ofNat P * Q.ofNat P) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 16 ≤
                  CQ.normSq S := by
    have htri : CQ.normSq (CQ.ofQ (Q.ofNat P * Lam)) ≤ Q.ofNat 2 * CQ.normSq S + Q.ofNat 2 * CQ.normSq R := by
      have hid : CQ.ofQ (Q.ofNat P * Lam) = S + (-R) := by
        rw [hS_split, hdiag_eval]
        apply CQ.ext
        · change (CQ.ofQ (Q.ofNat P * Lam)).re = ((CQ.ofQ (Q.ofNat P * Lam)).re + R.re) + (-R.re)
          rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        · change (CQ.ofQ (Q.ofNat P * Lam)).im = ((CQ.ofQ (Q.ofNat P * Lam)).im + R.im) + (-R.im)
          rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      have h := CQ.normSq_add_le S (-R)
      rwa [← hid, normSq_neg_cq] at h
    -- Also `16 ≤ P * (beta * a1^2)`, so `2 * R ≤ 2 ≤ (1/8) * (P^2 * beta^2 * a1^4)`!
    have hbig : Q.ofNat 2 ≤ (Q.ofNat P * Q.ofNat P) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 8 := by
      have h8pos : (0 : Q) < Q.ofNat 8 := Q.ofNat_pos (a := 8) (by omega)
      rw [q_le_div_iff h8pos, ← Q.ofNat_mul]
      have hP16 : Q.ofNat 16 ≤ Q.ofNat P := Q.ofNat_le_ofNat (by dsimp only [P]; omega)
      have hPsq : Q.ofNat 16 ≤ Q.ofNat P * Q.ofNat P := by
        calc Q.ofNat 16 ≤ Q.ofNat P := hP16
          _ = Q.ofNat P * 1 := (Q.mul_one _).symm
          _ ≤ Q.ofNat P * Q.ofNat P := Q.mul_le_mul_of_nonneg_left (Q.ofNat_le_ofNat (a := 1) (by omega)) (Q.ofNat_nonneg P)
      have hba_ge1 : (1 : Q) ≤ (beta * Q.ofNat a1) * (beta * Q.ofNat a1) := by
        have h21 : (1 : Q) ≤ beta * Q.ofNat a1 := Q.le_trans (Q.ofNat_le_ofNat (a := 1) (b := 2) (by omega)) hba1_q
        calc (1 : Q) = 1 * 1 := (Q.one_mul 1).symm
          _ ≤ (beta * Q.ofNat a1) * (beta * Q.ofNat a1) := q_sq_le_sq_of_nonneg (Q.ofNat_nonneg 1) h21
      have ha1_sq : (1 : Q) ≤ Q.ofNat a1 * Q.ofNat a1 := by
        have h1 : (1 : Q) ≤ Q.ofNat a1 := Q.ofNat_le_ofNat ha1_pos
        calc (1 : Q) = 1 * 1 := (Q.one_mul 1).symm
          _ ≤ Q.ofNat a1 * Q.ofNat a1 := q_sq_le_sq_of_nonneg (Q.ofNat_nonneg 1) h1
      have hfac : (1 : Q) ≤ (beta * beta) * (Q.ofNat a1 * Q.ofNat a1) * (Q.ofNat a1 * Q.ofNat a1) := by
        rw [← q_mul_mul_mul_comm beta (Q.ofNat a1) beta (Q.ofNat a1)]
        calc (1 : Q) = 1 * 1 := (Q.one_mul 1).symm
          _ ≤ ((beta * Q.ofNat a1) * (beta * Q.ofNat a1)) * (Q.ofNat a1 * Q.ofNat a1) :=
              Q.mul_le_mul hba_ge1 ha1_sq (Q.ofNat_nonneg 1) (Q.mul_nonneg (Q.mul_nonneg hbeta_nn (Q.ofNat_nonneg a1)) (Q.mul_nonneg hbeta_nn (Q.ofNat_nonneg a1)))
      calc Q.ofNat (2 * 8) = Q.ofNat 16 * 1 := (Q.mul_one _).symm
        _ ≤ (Q.ofNat P * Q.ofNat P) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) * (Q.ofNat a1 * Q.ofNat a1)) :=
            Q.mul_le_mul hPsq hfac (Q.ofNat_nonneg 1) (Q.mul_nonneg (Q.ofNat_nonneg P) (Q.ofNat_nonneg P))
    let X := (Q.ofNat P * Q.ofNat P) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) * (Q.ofNat a1 * Q.ofNat a1))
    have h2R : Q.ofNat 2 * CQ.normSq R ≤ X / Q.ofNat 8 := by
      calc Q.ofNat 2 * CQ.normSq R ≤ Q.ofNat 2 * 1 := Q.mul_le_mul_of_nonneg_left hR_le1 (Q.ofNat_nonneg 2)
        _ = Q.ofNat 2 := Q.mul_one _
        _ ≤ X / Q.ofNat 8 := hbig
    have hcomb : X / Q.ofNat 4 ≤ Q.ofNat 2 * CQ.normSq S + X / Q.ofNat 8 :=
      Q.le_trans hPLam_sq (Q.le_trans htri (Q.add_le_add_left h2R _))
    have hsplit4 : X / Q.ofNat 4 = X / Q.ofNat 8 + X / Q.ofNat 8 := by
      rw [q_add_div]
      have h8pos : (0 : Q) < Q.ofNat 8 := Q.ofNat_pos (a := 8) (by omega)
      have h4pos : (0 : Q) < Q.ofNat 4 := Q.ofNat_pos (a := 4) (by omega)
      have hm : (X / Q.ofNat 4) * Q.ofNat 8 = X + X := by
        have h8eq : Q.ofNat 8 = Q.ofNat 4 * Q.ofNat 2 := (Q.ofNat_mul 4 2).symm
        rw [h8eq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h4pos.2), Q.ofNat_two, Q.left_distrib, Q.mul_one]
      have hd := congrArg (· / Q.ofNat 8) hm
      rwa [Q.mul_div_cancel (Ne.symm h8pos.2)] at hd
    rw [hsplit4] at hcomb
    have h8_le : X / Q.ofNat 8 ≤ Q.ofNat 2 * CQ.normSq S := by
      have hsub := Q.add_le_add_right hcomb (-(X / Q.ofNat 8))
      rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hsub
    have hdiv := Q.div_le_div_of_nonneg_right h8_le h2pos
    rw [Q.mul_comm (Q.ofNat 2), Q.mul_div_cancel (Ne.symm h2pos.2)] at hdiv
    have h16eq : (X / Q.ofNat 8) / Q.ofNat 2 = X / Q.ofNat 16 := by
      have h8pos : (0 : Q) < Q.ofNat 8 := Q.ofNat_pos (a := 8) (by omega)
      have h16pos : (0 : Q) < Q.ofNat 16 := Q.ofNat_pos (a := 16) (by omega)
      have hm : ((X / Q.ofNat 8) / Q.ofNat 2) * Q.ofNat 16 = X := by
        have h16eq' : Q.ofNat 16 = Q.ofNat 2 * Q.ofNat 8 := (Q.ofNat_mul 2 8).symm
        rw [h16eq', ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h2pos.2), Q.div_mul_cancel (Ne.symm h8pos.2)]
      have hd := congrArg (· / Q.ofNat 16) hm
      rwa [Q.mul_div_cancel (Ne.symm h16pos.2)] at hd
    rwa [h16eq] at hdiv
  -- Upper bound on `normSq S` via Cauchy-Schwarz + Approximate Parseval!
  have hCS := CQ.cauchy_schwarz_cq P (fun r => fHat r * g1 r) (fun r => CQ.conj (g2 r))
  have hE_pars : 64 * (4 * m) * (4 * m) * (4 * m) * (4 * m) ≤ E := by
    rw [hP_eq]; dsimp only [E]
    have hP2 : 1 ≤ P * P := Nat.mul_pos hP_pos hP_pos
    have hL : 64 * P * P * P * P = 64 * (P * P * P * P) := by simp only [Nat.mul_assoc]
    have hR : 64 * P ^ 6 = 64 * ((P * P * P * P) * (P * P)) := by
      congr 1; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hL, hR]; exact Nat.mul_le_mul_left 64 (Nat.le_mul_of_pos_right _ hP2)
  have hpars1 : Q.qSum P (fun r => CQ.normSq (g1 r)) ≤ Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1) := by
    have hp := approx_parseval_indicator (c := 1) (S := 3 * L) hm (by omega) (by omega) (by omega) hE_pars
      hw1 (by rwa [hP_eq]) (by rwa [hP_eq]) A1
    rw [hP_eq] at hp
    have hcon : Q.qSum P (fun r => CQ.normSq (g1 r)) =
                Q.qSum P (fun r => CQ.normSq (CQ.cqSum (3 * L) (fun x => if A1 x then w ^ (r * (1 * x)) else 0))) :=
      Q.qSum_congr (fun r _ => by dsimp only [g1]; congr 1; exact CQ.cqSum_congr (fun x _ => by rw [Nat.one_mul]))
    rw [hcon]
    have h1le : (1 : Q) ≤ Q.ofNat (P * a1) := Q.ofNat_le_ofNat (Nat.mul_pos hP_pos ha1_pos)
    have h2eq : Q.ofNat (P * a1) + Q.ofNat (P * a1) = Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1) := by
      rw [Q.ofNat_mul, Q.ofNat_two, Q.right_distrib, Q.one_mul]
    exact Q.le_trans hp (by rw [← h2eq]; exact Q.add_le_add_left h1le _)
  have hpars2 : Q.qSum P (fun r => CQ.normSq (CQ.conj (g2 r))) ≤ Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1) := by
    have hp := approx_parseval_indicator (c := 2) (S := 3 * L) hm (by omega) (by omega) (by omega) hE_pars
      hw1 (by rwa [hP_eq]) (by rwa [hP_eq]) A1
    rw [hP_eq] at hp
    have hcon : Q.qSum P (fun r => CQ.normSq (CQ.conj (g2 r))) =
                Q.qSum P (fun r => CQ.normSq (CQ.cqSum (3 * L) (fun x => if A1 x then w ^ (r * (2 * x)) else 0))) :=
      Q.qSum_congr (fun r _ => by rw [CQ.normSq_conj])
    rw [hcon]
    have h1le : (1 : Q) ≤ Q.ofNat (P * a1) := Q.ofNat_le_ofNat (Nat.mul_pos hP_pos ha1_pos)
    have h2eq : Q.ofNat (P * a1) + Q.ofNat (P * a1) = Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1) := by
      rw [Q.ofNat_mul, Q.ofNat_two, Q.right_distrib, Q.one_mul]
    exact Q.le_trans hp (by rw [← h2eq]; exact Q.add_le_add_left h1le _)
  -- Combine `hS_lower`, `hCS`, and `hpars2`:
  -- `∑_{r<P} |fHat r|^2 * |g1 r|^2 ≥ (1/32) * P * beta^2 * a1^3 ≥ (beta^2 * a1^2 / 64) * ∑_{r<P} |g1 r|^2`!
  have hPa1_pos : (0 : Q) < Q.ofNat P * Q.ofNat a1 := Q.mul_pos hP_qpos (Q.ofNat_pos ha1_pos)
  have h2Pa1_pos : (0 : Q) < Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1) := Q.mul_pos h2pos hPa1_pos
  have hfg1_ge : (Q.ofNat P * Q.ofNat a1) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 32 ≤
                 Q.qSum P (fun r => CQ.normSq (fHat r) * CQ.normSq (g1 r)) := by
    have h1 : Q.qSum P (fun r => CQ.normSq (fHat r * g1 r)) =
              Q.qSum P (fun r => CQ.normSq (fHat r) * CQ.normSq (g1 r)) :=
      Q.qSum_congr (fun r _ => CQ.normSq_mul _ _)
    rw [h1] at hCS
    have h2 : CQ.normSq S ≤ Q.qSum P (fun r => CQ.normSq (fHat r) * CQ.normSq (g1 r)) *
                            (Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1)) :=
      Q.le_trans hCS (Q.mul_le_mul_of_nonneg_left hpars2
        (Q.qSum_nonneg (fun r _ => Q.mul_nonneg (CQ.normSq_nonneg _) (CQ.normSq_nonneg _))))
    have h3 := Q.le_trans hS_lower h2
    have hdiv := Q.div_le_div_of_nonneg_right h3 h2Pa1_pos
    rw [Q.mul_div_cancel (Ne.symm h2Pa1_pos.2)] at hdiv
    -- Simplify LHS of `hdiv`!
    have hLHS : ((Q.ofNat P * Q.ofNat P) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 16) /
                (Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1)) =
                (Q.ofNat P * Q.ofNat a1) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 32 := by
      have h16pos : (0 : Q) < Q.ofNat 16 := Q.ofNat_pos (a := 16) (by omega)
      have h32pos : (0 : Q) < Q.ofNat 32 := Q.ofNat_pos (a := 32) (by omega)
      have h32eq : Q.ofNat 32 = Q.ofNat 16 * Q.ofNat 2 := (Q.ofNat_mul 16 2).symm
      have hmul : (((Q.ofNat P * Q.ofNat P) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 16) /
                   (Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1))) * (Q.ofNat 32 * (Q.ofNat P * Q.ofNat a1)) =
                  ((Q.ofNat P * Q.ofNat a1) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1))) * (Q.ofNat P * Q.ofNat a1) := by
        have hfac : Q.ofNat 32 * (Q.ofNat P * Q.ofNat a1) = (Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1)) * Q.ofNat 16 := by
          rw [h32eq, Q.mul_comm (Q.ofNat 16), Q.mul_assoc, Q.mul_comm (Q.ofNat 16), ← Q.mul_assoc]
        rw [hfac, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h2Pa1_pos.2), Q.div_mul_cancel (Ne.symm h16pos.2)]
        rw [Q.mul_comm (Q.ofNat P * Q.ofNat a1) ((beta * beta) * _), Q.mul_assoc ((beta * beta) * _),
            q_mul_mul_mul_comm (Q.ofNat P) (Q.ofNat a1) (Q.ofNat P) (Q.ofNat a1)]
        rw [Q.mul_comm ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1)) ((Q.ofNat P * Q.ofNat P) * (Q.ofNat a1 * Q.ofNat a1)),
            Q.mul_assoc (Q.ofNat P * Q.ofNat P), Q.mul_comm (Q.ofNat a1 * Q.ofNat a1) ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1))]
      have hden_pos : (0 : Q) < Q.ofNat 32 * (Q.ofNat P * Q.ofNat a1) := Q.mul_pos h32pos hPa1_pos
      have hd := congrArg (· / (Q.ofNat 32 * (Q.ofNat P * Q.ofNat a1))) hmul
      rw [Q.mul_div_cancel (Ne.symm hden_pos.2)] at hd
      rw [hd]
      -- Cancel `Q.ofNat P * Q.ofNat a1` from `(X * Y) / (32 * Y) = X / 32`!
      have hm2 : ((Q.ofNat P * Q.ofNat a1) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 32) *
                 (Q.ofNat 32 * (Q.ofNat P * Q.ofNat a1)) =
                 ((Q.ofNat P * Q.ofNat a1) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1))) * (Q.ofNat P * Q.ofNat a1) := by
        rw [← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h32pos.2)]
      have hd2 := congrArg (· / (Q.ofNat 32 * (Q.ofNat P * Q.ofNat a1))) hm2
      rw [Q.mul_div_cancel (Ne.symm hden_pos.2)] at hd2
      exact hd2.symm
    rwa [hLHS] at hdiv
  -- Note `r = 0` contributes `0` since `fHat 0 = 0`!
  -- And `∑_{r=1}^{P-1} |g1 r|^2 ≤ ∑_{r=0}^{P-1} |g1 r|^2 ≤ 2 * P * a1`!
  -- Also `∑_{r=1}^{P-1} |g1 r|^2 > 0` because `∑_{r=1}^{P-1} |fHat r|^2 * |g1 r|^2 ≥ (P * a1 * beta^2 * a1^2)/32 > 0`!
  have hshift_fg : Q.qSum P (fun r => CQ.normSq (fHat r) * CQ.normSq (g1 r)) =
                   Q.qSum (P - 1) (fun j => CQ.normSq (fHat (j + 1)) * CQ.normSq (g1 (j + 1))) := by
    have hP1 : P = 1 + (P - 1) := by omega
    conv => lhs; rw [hP1, qSum_add_split]
    have h0 : Q.qSum 1 (fun r => CQ.normSq (fHat r) * CQ.normSq (g1 r)) = 0 := by
      rw [Q.qSum_succ, Q.qSum_zero, Q.zero_add, hfHat0]
      have hz : CQ.normSq (0 : CQ) = 0 := by unfold CQ.normSq; change (0 : Q) * 0 + 0 * 0 = 0; rw [Q.zero_mul, Q.add_zero]
      rw [hz, Q.zero_mul]
    rw [h0, Q.zero_add]
    exact Q.qSum_congr (fun j _ => by rw [Nat.add_comm 1 j])
  have hshift_g1 : Q.qSum (P - 1) (fun j => CQ.normSq (g1 (j + 1))) ≤ Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1) := by
    have hP1 : P = 1 + (P - 1) := by omega
    have hle : Q.qSum (P - 1) (fun j => CQ.normSq (g1 (j + 1))) ≤ Q.qSum P (fun r => CQ.normSq (g1 r)) := by
      conv => rhs; rw [hP1, qSum_add_split]
      have h0 : (0 : Q) ≤ Q.qSum 1 (fun r => CQ.normSq (g1 r)) := Q.qSum_nonneg (fun _ _ => CQ.normSq_nonneg _)
      have hcon : Q.qSum (P - 1) (fun j => CQ.normSq (g1 (1 + j))) = Q.qSum (P - 1) (fun j => CQ.normSq (g1 (j + 1))) :=
        Q.qSum_congr (fun j _ => by rw [Nat.add_comm 1 j])
      rw [hcon]
      have := Q.add_le_add_right h0 (Q.qSum (P - 1) (fun j => CQ.normSq (g1 (j + 1))))
      rwa [Q.zero_add] at this
    exact Q.le_trans hle hpars1
  have hM_nn : (0 : Q) ≤ (beta * beta) * (Q.ofNat a1 * Q.ofNat a1) / Q.ofNat 64 :=
    q_div_nonneg (Q.mul_nonneg (Q.mul_nonneg hbeta_nn hbeta_nn) (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _)))
      (Q.ofNat_pos (a := 64) (by omega))
  have hweighted : ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) / Q.ofNat 64) *
                   Q.qSum (P - 1) (fun j => CQ.normSq (g1 (j + 1))) ≤
                   Q.qSum (P - 1) (fun j => CQ.normSq (fHat (j + 1)) * CQ.normSq (g1 (j + 1))) := by
    rw [← hshift_fg]
    have h1 := Q.mul_le_mul_of_nonneg_left hshift_g1 hM_nn
    have h2 : ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) / Q.ofNat 64) * (Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1)) =
              (Q.ofNat P * Q.ofNat a1) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1)) / Q.ofNat 32 := by
      have h64pos : (0 : Q) < Q.ofNat 64 := Q.ofNat_pos (a := 64) (by omega)
      have h32pos : (0 : Q) < Q.ofNat 32 := Q.ofNat_pos (a := 32) (by omega)
      have h64eq : Q.ofNat 64 = Q.ofNat 2 * Q.ofNat 32 := (Q.ofNat_mul 2 32).symm
      have hm : (((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) / Q.ofNat 64) * (Q.ofNat 2 * (Q.ofNat P * Q.ofNat a1))) * Q.ofNat 32 =
                (Q.ofNat P * Q.ofNat a1) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1)) := by
        rw [Q.mul_assoc, Q.mul_comm (Q.ofNat 2) (Q.ofNat P * Q.ofNat a1), Q.mul_assoc (Q.ofNat P * Q.ofNat a1),
            ← h64eq, Q.mul_comm (Q.ofNat P * Q.ofNat a1), ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h64pos.2), Q.mul_comm]
      have hd := congrArg (· / Q.ofNat 32) hm
      rwa [Q.mul_div_cancel (Ne.symm h32pos.2)] at hd
    rw [h2] at h1
    exact Q.le_trans h1 hfg1_ge
  have hg1_pos : (0 : Q) < Q.qSum (P - 1) (fun j => CQ.normSq (g1 (j + 1))) := by
    have hsum_pos : (0 : Q) < Q.qSum (P - 1) (fun j => CQ.normSq (fHat (j + 1)) * CQ.normSq (g1 (j + 1))) := by
      rw [← hshift_fg]
      have hba1_pos : (0 : Q) < beta * Q.ofNat a1 := Q.lt_of_lt_of_le h2pos hba1_q
      have hnum_pos : (0 : Q) < (Q.ofNat P * Q.ofNat a1) * ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1)) := by
        rw [← q_mul_mul_mul_comm beta (Q.ofNat a1) beta (Q.ofNat a1)]
        exact Q.mul_pos hPa1_pos (Q.mul_pos hba1_pos hba1_pos)
      exact Q.lt_of_lt_of_le (q_div_pos hnum_pos (Q.ofNat_pos (a := 32) (by omega))) hfg1_ge
    have hnn := Q.qSum_nonneg (n := P - 1) (f := fun j => CQ.normSq (g1 (j + 1))) (fun _ _ => CQ.normSq_nonneg _)
    refine ⟨hnn, fun hzero => ?_⟩
    -- If every `normSq (g1 (j+1)) = 0`, then weighted sum is `0`, contradicting `hsum_pos`!
    have hzero_all : ∀ j, j < P - 1 → CQ.normSq (g1 (j + 1)) = 0 := by
      intro j hj
      apply Classical.byContradiction
      intro hne
      have hgt : (0 : Q) < CQ.normSq (g1 (j + 1)) := ⟨CQ.normSq_nonneg _, fun h => hne h.symm⟩
      -- Show `0 < qSum (P - 1) ...`
      have hpos_sum : ∀ k, j < k → k ≤ P - 1 → (0 : Q) < Q.qSum k (fun i => CQ.normSq (g1 (i + 1))) := by
        intro k hjk hkP
        induction k with
        | zero => omega
        | succ k ih =>
          rw [Q.qSum_succ]
          by_cases hlt : j < k
          · have h1 := ih hlt (by omega)
            have h2 := Q.add_le_add_left (CQ.normSq_nonneg (g1 (k + 1))) (Q.qSum k (fun i => CQ.normSq (g1 (i + 1))))
            rw [Q.add_zero] at h2
            exact Q.lt_of_lt_of_le h1 h2
          · have heq : k = j := by omega
            subst heq
            have h1 := Q.qSum_nonneg (n := k) (f := fun i => CQ.normSq (g1 (i + 1))) (fun _ _ => CQ.normSq_nonneg _)
            have h2 := Q.add_le_add_right h1 (CQ.normSq (g1 (k + 1)))
            rw [Q.zero_add] at h2
            exact Q.lt_of_lt_of_le hgt h2
      exact (hpos_sum (P - 1) hj (Nat.le_refl _)).2 hzero
    have hfg0 : Q.qSum (P - 1) (fun j => CQ.normSq (fHat (j + 1)) * CQ.normSq (g1 (j + 1))) = 0 := by
      have hz : ∀ j, j < P - 1 → CQ.normSq (fHat (j + 1)) * CQ.normSq (g1 (j + 1)) = 0 := fun j hj => by
        rw [hzero_all j hj, Q.mul_zero]
      rw [Q.qSum_congr hz, Q.qSum_const, Q.mul_zero]
    exact hsum_pos.2 hfg0.symm
  obtain ⟨j0, hj0, hge⟩ := qSum_weighted_exists_ge
    (fun j => CQ.normSq (fHat (j + 1))) (fun j => CQ.normSq (g1 (j + 1)))
    ((beta * beta) * (Q.ofNat a1 * Q.ofNat a1) / Q.ofNat 64)
    (fun _ _ => CQ.normSq_nonneg _) hg1_pos hweighted
  exact ⟨j0 + 1, by omega, by omega, hge⟩

end IntegerRoth
end Unexplored
