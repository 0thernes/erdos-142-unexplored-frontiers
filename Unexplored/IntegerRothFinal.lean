/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 1 (M01 / F01 / B16): Final Assembly of Crown 1 & Crown 2 —
  • `roth_density_increment_step` (Progression partition + Roth density increment `α ↦ α + 1/(2048 D²)`)
  • Crown 1 (`roth_1953_integer_effective_quantitative`): Unconditional quantitative Roth's theorem
  • `rothN0_double_exp_upper`: Machine-checked `rothN0 D ≤ 2^(2^(16384 * D))` (`r_3(N) = O(N / log log N)`)
  • Crown 2 (`varnavides_integer_3ap_supersaturation`): Quantitative Varnavides (1959) 3-AP supersaturation
-/

import Unexplored.IntegerRothCrowns

namespace Unexplored
namespace IntegerRoth

open Unexplored
attribute [local instance] Classical.propDecidable

/-! ## Section 5: Density Increment Step, Double-Exponential Roth (Crown 1), and Varnavides (Crown 2) -/

/-- Explicit single-step length threshold for Roth's density increment at denominator scale `D`. -/
def stepBound (D m : Nat) : Nat :=
  3 * (65536 * D * D * (m + 1) + 1) ^ 2 + 4096 * D * D + 12

/-- Iterated single-step threshold (`k` consecutive increments of `1 / (2048 * D^2)`). -/
def iterStepBound (D : Nat) : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m => stepBound D (iterStepBound D k m)

/-- Explicit quantitative Roth threshold `rothN0 D`:
    every 3-AP-free subset `A ⊆ [0, N)` with `N ≥ rothN0 D` satisfies `D * |A| < N`. -/
def rothN0 : Nat → Nat
  | 0 => 3
  | 1 => 3
  | D + 2 => iterStepBound (D + 2) (2048 * (D + 2)) (rothN0 ((D + 2 + 1) / 2))
termination_by D => D

theorem rothN0_ge_three : ∀ D : Nat, 3 ≤ rothN0 D
  | 0 => by unfold rothN0; omega
  | 1 => by unfold rothN0; omega
  | D + 2 => by
    unfold rothN0
    have hstep : ∀ k m, 3 ≤ m → 3 ≤ iterStepBound (D + 2) k m := by
      intro k
      induction k with
      | zero => intro m hm; exact hm
      | succ k ih =>
        intro m hm
        unfold iterStepBound stepBound
        have := ih m hm
        omega
    exact hstep _ _ (rothN0_ge_three ((D + 2 + 1) / 2))
termination_by D => D

theorem countIn_false (n : Nat) : countIn n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [countIn_succ, ih]; rfl

theorem q_ofNat_le_inv {a b : Nat} (h : Q.ofNat a ≤ Q.ofNat b) : a ≤ b := by
  change (a : Int) * 1 ≤ (b : Int) * 1 at h; omega

theorem my_if_pos {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : p) :
    (if p then a else b) = a := by split <;> first | rfl | contradiction

theorem my_if_neg {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by split <;> first | rfl | contradiction

theorem le_nat_sqrt {a b : Nat} (h : a * a ≤ b) : a ≤ Nat.sqrt b := by
  have hlt : b < (Nat.sqrt b + 1) * (Nat.sqrt b + 1) := Nat.lt_succ_sqrt b
  by_cases hle : a ≤ Nat.sqrt b
  · exact hle
  · exfalso
    have hge : Nat.sqrt b + 1 ≤ a := by omega
    have hsq := Nat.mul_le_mul hge hge
    omega

/-- Helper: relating `countIn (3 * L) (fun x => decide (L ≤ x ∧ x < 2 * L) && A x)`
    to `countIn L (fun j => A (L + j))`. -/
theorem countIn_mid_block (L : Nat) (A : Nat → Bool) :
    countIn (3 * L) (fun x => decide (L ≤ x ∧ x < 2 * L) && A x) =
    countIn L (fun j => A (L + j)) := by
  let B : Nat → Bool := fun x => decide (L ≤ x ∧ x < 2 * L) && A x
  have h1 : 3 * L = L + (L + L) := by omega
  rw [h1, countIn_add L (L + L) B, countIn_add L L (fun j => B (L + j))]
  have hz1 : countIn L B = 0 := by
    have hc : countIn L B = countIn L (fun _ => false) :=
      countIn_congr (fun x hx => by
        dsimp only [B]
        have hnot : ¬ (L ≤ x ∧ x < 2 * L) := by omega
        rw [decide_eq_false hnot, Bool.false_and])
    rw [hc, countIn_false]
  have hz3 : countIn L (fun j => B (L + (L + j))) = 0 := by
    have hc : countIn L (fun j => B (L + (L + j))) = countIn L (fun _ => false) :=
      countIn_congr (fun j _ => by
        dsimp only [B]
        have hnot : ¬ (L ≤ L + (L + j) ∧ L + (L + j) < 2 * L) := by omega
        rw [decide_eq_false hnot, Bool.false_and])
    rw [hc, countIn_false]
  have hmid : countIn L (fun j => B (L + j)) = countIn L (fun j => A (L + j)) :=
    countIn_congr (fun j hj => by
      dsimp only [B]
      have hok : L ≤ L + j ∧ L + j < 2 * L := by omega
      rw [decide_eq_true hok, Bool.true_and])
  rw [hz1, hz3, hmid, Nat.zero_add, Nat.add_zero]

/-- Helper: exact `3`-block count decomposition on `[0, 3L)`. -/
theorem countIn_three_blocks (L : Nat) (A : Nat → Bool) :
    countIn (3 * L) A =
    countIn L A + countIn L (fun j => A (L + j)) + countIn L (fun j => A (2 * L + j)) := by
  have h1 : 3 * L = (L + L) + L := by omega
  rw [h1, countIn_add (L + L) L A, countIn_add L L A]
  congr 1
  exact countIn_congr (fun j _ => by congr 1; omega)

/-- Core Density Increment Lemma:
    If `D ≥ 2`, `N ≥ stepBound D M_tgt`, `A ⊆ [0, N)` is 3-AP-free, and
    `k * N ≤ (2048 * D^2) * |A|` with `k ≥ 2048 * D`, then there exists an arithmetic
    subprogression `P = {a + j*d : j < M}` inside `[0, N)` of length `M ≥ M_tgt` and `d ≥ 1`
    with strictly higher density `(k + 1) * M ≤ (2048 * D^2) * |A ∩ P|`. -/
theorem roth_density_increment_step {D M_tgt N k : Nat} {A : Nat → Bool}
    (hD : 2 ≤ D) (hN : stepBound D M_tgt ≤ N) (hfree : ThreeAPFree N A)
    (hk_ge : 2048 * D ≤ k) (hdens : k * N ≤ (2048 * D * D) * countIn N A) :
    ∃ M a d : Nat, M_tgt ≤ M ∧ 1 ≤ d ∧ (∀ j, j < M → a + j * d < N) ∧
      (k + 1) * M ≤ (2048 * D * D) * countIn M (fun j => A (a + j * d)) := by
  let L := N / 3
  have h3L_le : 3 * L ≤ N := by dsimp only [L]; omega
  have hN_le_3L : N ≤ 3 * L + 2 := by dsimp only [L]; omega
  have hbase_sq : (65536 * D * D * (M_tgt + 1) + 1) ^ 2 ≤ L := by
    unfold stepBound at hN; dsimp only [L]; omega
  have hL_ge16 : 16 ≤ L := by
    have h1 : 65536 ≤ 65536 * D * D * (M_tgt + 1) + 1 := by
      have hDD : 1 ≤ D * D := Nat.mul_pos (by omega) (by omega)
      have h1' : 65536 ≤ 65536 * (D * D) := Nat.le_mul_of_pos_right 65536 hDD
      have h2' : 65536 * (D * D) ≤ 65536 * D * D * (M_tgt + 1) := by
        rw [Nat.mul_assoc 65536 D D]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2 : 16 ≤ (65536 * D * D * (M_tgt + 1) + 1) ^ 2 := by
      have := Nat.pow_le_pow_left h1 2; omega
    exact Nat.le_trans h2 hbase_sq
  have hN_ge_4096 : 4096 * D * D ≤ N := by unfold stepBound at hN; omega
  have hN_pos : 0 < N := by
    have : 1 ≤ D * D := Nat.mul_pos (by omega) (by omega); omega
  have hL_ge_Mtgt : M_tgt ≤ L := by
    have h1 : M_tgt + 1 ≤ 65536 * D * D * (M_tgt + 1) + 1 := by
      have hDD : 1 ≤ D * D := Nat.mul_pos (by omega) (by omega)
      have : 1 ≤ 65536 * D * D := by
        rw [Nat.mul_assoc 65536 D D]; exact Nat.mul_pos (by omega) hDD
      have := Nat.le_mul_of_pos_left (M_tgt + 1) this
      omega
    have h2 : M_tgt + 1 ≤ (65536 * D * D * (M_tgt + 1) + 1) ^ 2 := by
      have : (M_tgt + 1) ≤ (M_tgt + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.le_trans this (Nat.pow_le_pow_left h1 2)
    omega
  -- Compare `countIn (3 * L) A` with `countIn N A`!
  let a := countIn (3 * L) A
  have ha_ge : countIn N A ≤ a + 2 := by
    have hsplit : N = 3 * L + (N - 3 * L) := by omega
    have hc := countIn_add (3 * L) (N - 3 * L) A
    rw [← hsplit] at hc
    have hrem := countIn_le (N - 3 * L) (fun j => A (3 * L + j))
    dsimp only [a]; omega
  -- Define exact rational densities `alpha = |A| / N` and `beta = a / (3L)`!
  let S2048 := 2048 * D * D
  have hS_pos : (0 : Q) < Q.ofNat S2048 :=
    Q.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hN_qpos : (0 : Q) < Q.ofNat N := Q.ofNat_pos hN_pos
  have h3L_qpos : (0 : Q) < Q.ofNat (3 * L) := Q.ofNat_pos (by omega)
  have hL_qpos : (0 : Q) < Q.ofNat L := Q.ofNat_pos (by omega)
  let alpha : Q := Q.ofNat (countIn N A) / Q.ofNat N
  let beta : Q := Q.ofNat a / Q.ofNat (3 * L)
  have halpha_ge_k : Q.ofNat k / Q.ofNat S2048 ≤ alpha := by
    dsimp only [alpha]
    rw [q_div_le_iff hS_pos]
    have hrw : (Q.ofNat (countIn N A) / Q.ofNat N) * Q.ofNat S2048 =
               Q.ofNat (S2048 * countIn N A) / Q.ofNat N := by
      change (Q.ofNat _ * Q.inv _) * _ = Q.ofNat _ * Q.inv _
      rw [Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc, Q.mul_comm (Q.ofNat (countIn N A)), ← Q.ofNat_mul]
    rw [hrw, q_le_div_iff hN_qpos, ← Q.ofNat_mul]
    exact Q.ofNat_le_ofNat hdens
  have halpha_ge_invD : (1 : Q) / Q.ofNat D ≤ alpha := by
    have hD_qpos : (0 : Q) < Q.ofNat D := Q.ofNat_pos (by omega)
    have h1D_le_k : (1 : Q) / Q.ofNat D ≤ Q.ofNat k / Q.ofNat S2048 := by
      rw [q_div_le_iff hD_qpos]
      have hrw : (Q.ofNat k / Q.ofNat S2048) * Q.ofNat D = Q.ofNat (k * D) / Q.ofNat S2048 := by
        change (Q.ofNat k * Q.inv _) * _ = Q.ofNat _ * Q.inv _
        rw [Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc, ← Q.ofNat_mul]
      rw [hrw, q_le_div_iff hS_pos, Q.one_mul]
      apply Q.ofNat_le_ofNat
      dsimp only [S2048]
      exact Nat.mul_le_mul_right D hk_ge
    exact Q.le_trans h1D_le_k halpha_ge_k
  -- Show `alpha - 1 / S2048 ≤ beta` (since `a / (3L) ≥ (|A| - 2) / N = alpha - 2 / N` and `2 / N ≤ 1 / (2048 D^2)`!)
  have hbeta_ge_alpha : alpha - (1 : Q) / Q.ofNat S2048 ≤ beta := by
    have h2N : (2 : Q) / Q.ofNat N ≤ (1 : Q) / Q.ofNat S2048 := by
      rw [q_div_le_iff hN_qpos]
      have hrw : (1 : Q) / Q.ofNat S2048 * Q.ofNat N = Q.ofNat N / Q.ofNat S2048 := by
        change (1 * Q.inv _) * _ = _ * Q.inv _; rw [Q.one_mul, Q.mul_comm]
      rw [hrw, q_le_div_iff hS_pos]
      change Q.ofNat 2 * Q.ofNat S2048 ≤ Q.ofNat N
      rw [← Q.ofNat_mul]
      apply Q.ofNat_le_ofNat
      dsimp only [S2048]
      have : 2 * (2048 * D * D) = 4096 * D * D := by
        rw [Nat.mul_assoc 2048 D D, ← Nat.mul_assoc 2 2048 (D * D), ← Nat.mul_assoc 4096 D D]
      omega
    have h1 : (Q.ofNat (countIn N A) - Q.ofNat 2) / Q.ofNat N ≤ beta := by
      dsimp only [beta]
      rw [q_div_le_iff hN_qpos]
      have h3LN : Q.ofNat (3 * L) ≤ Q.ofNat N := Q.ofNat_le_ofNat h3L_le
      have hge1 : Q.ofNat a ≤ (Q.ofNat a / Q.ofNat (3 * L)) * Q.ofNat N := by
        calc Q.ofNat a = (Q.ofNat a / Q.ofNat (3 * L)) * Q.ofNat (3 * L) := (Q.div_mul_cancel (Ne.symm h3L_qpos.2)).symm
          _ ≤ (Q.ofNat a / Q.ofNat (3 * L)) * Q.ofNat N :=
              Q.mul_le_mul_of_nonneg_left h3LN (q_div_nonneg (Q.ofNat_nonneg a) h3L_qpos)
      have ha2 : Q.ofNat (countIn N A) - Q.ofNat 2 ≤ Q.ofNat a := by
        rw [Q.sub_eq_add_neg]
        have hle := Q.ofNat_le_ofNat ha_ge
        rw [Q.ofNat_add] at hle
        have hsub := Q.add_le_add_right hle (-(Q.ofNat 2))
        rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hsub
      exact Q.le_trans ha2 hge1
    rw [← q_sub_div] at h1
    have h2 : alpha - (1 : Q) / Q.ofNat S2048 ≤ alpha - (2 : Q) / Q.ofNat N := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]; exact Q.add_le_add_left (Q.neg_le_neg h2N) alpha
    exact Q.le_trans h2 h1
  -- Show `beta ≥ 3 / (4 * D)`!
  have h4D_qpos : (0 : Q) < Q.ofNat (4 * D) := Q.ofNat_pos (by omega)
  have hbeta_ge_34D : Q.ofNat 3 / Q.ofNat (4 * D) ≤ beta := by
    have h1 : Q.ofNat 3 / Q.ofNat (4 * D) ≤ (1 : Q) / Q.ofNat D - (1 : Q) / Q.ofNat S2048 := by
      have hD_qpos : (0 : Q) < Q.ofNat D := Q.ofNat_pos (by omega)
      have h14 : (1 : Q) / Q.ofNat S2048 ≤ (1 : Q) / Q.ofNat (4 * D) :=
        q_div_le_div_of_le_left (Q.ofNat_nonneg 1) h4D_qpos (Q.ofNat_le_ofNat (by
          dsimp only [S2048]
          have : 4 ≤ 2048 * D := by omega
          exact Nat.le_trans (Nat.mul_le_mul_right D (by omega : 4 ≤ 2048 * D)) (Nat.le_refl _)))
      have hsub := Q.add_le_add_left (Q.neg_le_neg h14) ((1 : Q) / Q.ofNat D)
      rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at hsub
      have heq : (1 : Q) / Q.ofNat D - (1 : Q) / Q.ofNat (4 * D) = Q.ofNat 3 / Q.ofNat (4 * D) := by
        have hm : ((1 : Q) / Q.ofNat D - (1 : Q) / Q.ofNat (4 * D)) * Q.ofNat (4 * D) = Q.ofNat 3 := by
          rw [Q.sub_mul, Q.div_mul_cancel (Ne.symm h4D_qpos.2), Q.ofNat_mul, Q.mul_comm (Q.ofNat 4),
              ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm hD_qpos.2), Q.one_mul,
              show (1 : Q) = Q.ofNat 1 from rfl, q_ofNat_sub_ofNat (by omega)]
        have hd := congrArg (· / Q.ofNat (4 * D)) hm
        rwa [Q.mul_div_cancel (Ne.symm h4D_qpos.2)] at hd
      rwa [heq] at hsub
    have h2 : (1 : Q) / Q.ofNat D - (1 : Q) / Q.ofNat S2048 ≤ alpha - (1 : Q) / Q.ofNat S2048 := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]; exact Q.add_le_add_right halpha_ge_invD _
    exact Q.le_trans (Q.le_trans h1 h2) hbeta_ge_alpha
  have hbeta_nn : (0 : Q) ≤ beta := Q.le_trans (q_div_nonneg (Q.ofNat_nonneg 3) h4D_qpos) hbeta_ge_34D
  -- Helper to turn rational density bound `Q.ofNat (k + 1) / Q.ofNat S2048 ≤ countIn M B / M` into `Nat` inequality!
  have hdens_nat : ∀ {M : Nat} {B : Nat → Bool}, 0 < M →
      alpha + (1 : Q) / Q.ofNat S2048 ≤ Q.ofNat (countIn M B) / Q.ofNat M →
      (k + 1) * M ≤ S2048 * countIn M B := by
    intro M B hMp hq
    have hM_qpos : (0 : Q) < Q.ofNat M := Q.ofNat_pos hMp
    have hk1 : Q.ofNat (k + 1) / Q.ofNat S2048 ≤ alpha + (1 : Q) / Q.ofNat S2048 := by
      rw [Q.ofNat_add, ← q_add_div]
      exact Q.add_le_add_right halpha_ge_k _
    have hle := Q.le_trans hk1 hq
    rw [q_div_le_iff hS_pos] at hle
    have hrw : (Q.ofNat (countIn M B) / Q.ofNat M) * Q.ofNat S2048 =
               Q.ofNat (S2048 * countIn M B) / Q.ofNat M := by
      change (Q.ofNat _ * Q.inv _) * _ = Q.ofNat _ * Q.inv _
      rw [Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc, Q.mul_comm (Q.ofNat (countIn M B)), ← Q.ofNat_mul]
    rw [hrw, q_le_div_iff hM_qpos, ← Q.ofNat_mul] at hle
    exact q_ofNat_le_inv hle
  -- Split `[0, 3L)` into `a0, a1, a2`!
  let a0 := countIn L A
  let a1 := countIn L (fun j => A (L + j))
  let a2 := countIn L (fun j => A (2 * L + j))
  have ha_split : a = a0 + a1 + a2 := countIn_three_blocks L A
  -- Branch 1 vs Branch 2: is `6 * a1 < a` (middle block sparse) or `a ≤ 6 * a1` (middle block dense)?
  by_cases hmid_sparse : 6 * a1 < a
  · -- Branch 1: `a0 + a2 > (5/6) * a`, so `max(a0, a2) ≥ (5/12) * a = (5/4) * beta * L`!
    -- Show `beta + beta / 4 ≥ alpha + 1 / S2048`!
    have hboost_q : alpha + (1 : Q) / Q.ofNat S2048 ≤ Q.ofNat 5 * beta / Q.ofNat 4 := by
      -- Since `beta ≥ alpha - 1/S2048`, `5*beta/4 = beta + beta/4 ≥ alpha - 1/S2048 + 3/(16 D) ≥ alpha + 1/S2048`!
      have h4p : (0 : Q) < Q.ofNat 4 := Q.ofNat_pos (a := 4) (by omega)
      have h54 : Q.ofNat 5 * beta / Q.ofNat 4 = beta + beta / Q.ofNat 4 := by
        have hm : (beta + beta / Q.ofNat 4) * Q.ofNat 4 = Q.ofNat 5 * beta := by
          rw [Q.right_distrib, Q.div_mul_cancel (Ne.symm h4p.2), Q.mul_comm beta (Q.ofNat 4)]
          rw [show Q.ofNat 5 = Q.ofNat 4 + 1 from Q.ofNat_add 4 1, Q.right_distrib, Q.one_mul]
        have hd := congrArg (· / Q.ofNat 4) hm
        rw [Q.mul_div_cancel (Ne.symm h4p.2)] at hd
        exact hd.symm
      rw [h54]
      have h2S : Q.ofNat 2 / Q.ofNat S2048 ≤ beta / Q.ofNat 4 := by
        have h16p : (0 : Q) < Q.ofNat (16 * D) := Q.ofNat_pos (by omega)
        have hb4 : Q.ofNat 3 / Q.ofNat (16 * D) ≤ beta / Q.ofNat 4 := by
          have h := Q.div_le_div_of_nonneg_right hbeta_ge_34D h4p
          have hrw : (Q.ofNat 3 / Q.ofNat (4 * D)) / Q.ofNat 4 = Q.ofNat 3 / Q.ofNat (16 * D) := by
            have hm : ((Q.ofNat 3 / Q.ofNat (4 * D)) / Q.ofNat 4) * Q.ofNat (16 * D) = Q.ofNat 3 := by
              have h16eq : Q.ofNat (16 * D) = Q.ofNat 4 * Q.ofNat (4 * D) := by
                rw [← Q.ofNat_mul]; congr 1; omega
              rw [h16eq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h4p.2), Q.div_mul_cancel (Ne.symm h4D_qpos.2)]
            have hd := congrArg (· / Q.ofNat (16 * D)) hm
            rwa [Q.mul_div_cancel (Ne.symm h16p.2)] at hd
          rwa [hrw] at h
        have h23 : Q.ofNat 2 / Q.ofNat S2048 ≤ Q.ofNat 3 / Q.ofNat (16 * D) := by
          rw [q_div_le_iff hS_pos]
          have hm1 : (Q.ofNat 3 / Q.ofNat (16 * D)) * Q.ofNat S2048 = Q.ofNat (3 * S2048) / Q.ofNat (16 * D) := by
            change (Q.ofNat 3 * Q.inv _) * _ = Q.ofNat _ * Q.inv _
            rw [Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc, ← Q.ofNat_mul]
          rw [hm1, q_le_div_iff h16p, ← Q.ofNat_mul]
          apply Q.ofNat_le_ofNat
          dsimp only [S2048]
          have h1 : 2 * (16 * D) = 32 * D := by omega
          have h2 : 32 * D ≤ 2048 * D * D := by
            have : 32 ≤ 2048 * D := by omega
            exact Nat.le_trans (Nat.mul_le_mul_right D this) (Nat.le_refl _)
          omega
        exact Q.le_trans h23 hb4
      have hadd := Q.add_le_add hbeta_ge_alpha h2S
      have hLHS : (alpha - (1 : Q) / Q.ofNat S2048) + Q.ofNat 2 / Q.ofNat S2048 =
                  alpha + (1 : Q) / Q.ofNat S2048 := by
        rw [Q.sub_eq_add_neg, Q.add_assoc]; congr 1
        have h21 : Q.ofNat 2 / Q.ofNat S2048 = (1 : Q) / Q.ofNat S2048 + (1 : Q) / Q.ofNat S2048 := by
          rw [q_add_div, ← Q.ofNat_two]
        rw [h21, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
      rwa [hLHS] at hadd
    -- Either `12 * a0 ≥ 5 * a` or `12 * a2 ≥ 5 * a`!
    have hcase : 5 * a ≤ 12 * a0 ∨ 5 * a ≤ 12 * a2 := by omega
    rcases hcase with h0 | h2
    · refine ⟨L, 0, 1, hL_ge_Mtgt, by omega, fun j hj => by omega, ?_⟩
      have hcnt : countIn L (fun j => A (0 + j * 1)) = a0 :=
        countIn_congr (fun j _ => by simp)
      rw [hcnt]
      apply hdens_nat (by omega)
      refine Q.le_trans hboost_q ?_
      dsimp only [beta]
      have h4p : (0 : Q) < Q.ofNat 4 := Q.ofNat_pos (a := 4) (by omega)
      have h12p : (0 : Q) < Q.ofNat (12 * L) := Q.ofNat_pos (by omega)
      have hrw : Q.ofNat 5 * (Q.ofNat a / Q.ofNat (3 * L)) / Q.ofNat 4 = Q.ofNat (5 * a) / Q.ofNat (12 * L) := by
        have hm : (Q.ofNat 5 * (Q.ofNat a / Q.ofNat (3 * L)) / Q.ofNat 4) * Q.ofNat (12 * L) = Q.ofNat (5 * a) := by
          have h12eq : Q.ofNat (12 * L) = Q.ofNat 4 * Q.ofNat (3 * L) := by rw [← Q.ofNat_mul]; congr 1; omega
          rw [h12eq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h4p.2), Q.mul_assoc,
              Q.div_mul_cancel (Ne.symm h3L_qpos.2), ← Q.ofNat_mul]
        have hd := congrArg (· / Q.ofNat (12 * L)) hm
        rwa [Q.mul_div_cancel (Ne.symm h12p.2)] at hd
      rw [hrw, q_div_le_iff h12p]
      have hm1 : (Q.ofNat a0 / Q.ofNat L) * Q.ofNat (12 * L) = Q.ofNat (12 * a0) := by
        have h12eq : Q.ofNat (12 * L) = Q.ofNat L * Q.ofNat 12 := by rw [← Q.ofNat_mul]; congr 1; omega
        rw [h12eq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm hL_qpos.2), Q.mul_comm, ← Q.ofNat_mul]
      rw [hm1]; exact Q.ofNat_le_ofNat h0
    · refine ⟨L, 2 * L, 1, hL_ge_Mtgt, by omega, fun j hj => by omega, ?_⟩
      have hcnt : countIn L (fun j => A (2 * L + j * 1)) = a2 :=
        countIn_congr (fun j _ => by simp)
      rw [hcnt]
      apply hdens_nat (by omega)
      refine Q.le_trans hboost_q ?_
      dsimp only [beta]
      have h4p : (0 : Q) < Q.ofNat 4 := Q.ofNat_pos (a := 4) (by omega)
      have h12p : (0 : Q) < Q.ofNat (12 * L) := Q.ofNat_pos (by omega)
      have hrw : Q.ofNat 5 * (Q.ofNat a / Q.ofNat (3 * L)) / Q.ofNat 4 = Q.ofNat (5 * a) / Q.ofNat (12 * L) := by
        have hm : (Q.ofNat 5 * (Q.ofNat a / Q.ofNat (3 * L)) / Q.ofNat 4) * Q.ofNat (12 * L) = Q.ofNat (5 * a) := by
          have h12eq : Q.ofNat (12 * L) = Q.ofNat 4 * Q.ofNat (3 * L) := by rw [← Q.ofNat_mul]; congr 1; omega
          rw [h12eq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h4p.2), Q.mul_assoc,
              Q.div_mul_cancel (Ne.symm h3L_qpos.2), ← Q.ofNat_mul]
        have hd := congrArg (· / Q.ofNat (12 * L)) hm
        rwa [Q.mul_div_cancel (Ne.symm h12p.2)] at hd
      rw [hrw, q_div_le_iff h12p]
      have hm1 : (Q.ofNat a2 / Q.ofNat L) * Q.ofNat (12 * L) = Q.ofNat (12 * a2) := by
        have h12eq : Q.ofNat (12 * L) = Q.ofNat L * Q.ofNat 12 := by rw [← Q.ofNat_mul]; congr 1; omega
        rw [h12eq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm hL_qpos.2), Q.mul_comm, ← Q.ofNat_mul]
      rw [hm1]; exact Q.ofNat_le_ofNat h2
  · -- Branch 2: `a ≤ 6 * a1` (middle block dense) → Fourier + Dirichlet + Progression partition!
    have ha_le_6a1 : a ≤ 6 * a1 := by omega
    have ha_ge_9L : 9 * L ≤ 4 * D * a := by
      -- From `3 / (4 * D) ≤ a / (3 * L)` → `9 * L ≤ 4 * D * a`!
      have h1 := hbeta_ge_34D
      dsimp only [beta] at h1
      rw [q_div_le_iff h4D_qpos] at h1
      have hm1 : (Q.ofNat a / Q.ofNat (3 * L)) * Q.ofNat (4 * D) = Q.ofNat (4 * D * a) / Q.ofNat (3 * L) := by
        change (Q.ofNat a * Q.inv _) * _ = Q.ofNat _ * Q.inv _
        rw [Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc, Q.mul_comm (Q.ofNat a), ← Q.ofNat_mul]
      rw [hm1, q_le_div_iff h3L_qpos, ← Q.ofNat_mul, show 3 * (3 * L) = 9 * L by omega] at h1
      exact q_ofNat_le_inv h1
    -- Check `a1 ≥ 1` and `2 * (3 * L) ≤ a * a1`!
    have hL_ge_1000D2 : 1000 * D * D ≤ L := by
      have h1 : 65536 * D * D ≤ 65536 * D * D * (M_tgt + 1) + 1 := by
        have := Nat.le_mul_of_pos_right (65536 * D * D) (by omega : 0 < M_tgt + 1); omega
      have h2 : 65536 * D * D ≤ (65536 * D * D * (M_tgt + 1) + 1) ^ 2 := by
        have : (65536 * D * D) ≤ (65536 * D * D) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        exact Nat.le_trans this (Nat.pow_le_pow_left h1 2)
      have h3 : 1000 * D * D ≤ 65536 * D * D :=
        Nat.mul_le_mul_right D (Nat.mul_le_mul_right D (by omega))
      exact Nat.le_trans h3 (Nat.le_trans h2 hbase_sq)
    have ha_pos : 1 ≤ a := by
      by_cases hz : a = 0
      · rw [hz, Nat.mul_zero] at ha_ge_9L; omega
      · omega
    have ha1_pos : 1 ≤ a1 := by omega
    have hba1 : 2 * (3 * L) ≤ a * a1 := by
      -- `a ≥ 9L / (4D)` and `6*a1 ≥ a`, so `6 * (4D)^2 * a * a1 ≥ (4D * a)^2 ≥ 81 L^2`!
      -- Since `L ≥ 1000 D^2`, `81 * L^2 ≥ 81000 * D^2 * L ≥ 6 * 16 * D^2 * (6 * L) = 576 * D^2 * L`!
      have hsq : (9 * L) * (9 * L) ≤ (4 * D * a) * (4 * D * a) := Nat.mul_le_mul ha_ge_9L ha_ge_9L
      have h1 : (4 * D * a) * (4 * D * a) ≤ 6 * (16 * D * D) * (a * a1) := by
        have hL1 : (4 * D * a) * (4 * D * a) = (16 * D * D) * (a * a) := by
          have : 4 * D * (4 * D) = 16 * D * D := by
            rw [Nat.mul_assoc 4 D (4 * D), Nat.mul_left_comm D 4 D, ← Nat.mul_assoc 4 4, Nat.mul_assoc 16 D D]
          rw [Nat.mul_assoc (4 * D) a, Nat.mul_left_comm a (4 * D) a, ← Nat.mul_assoc (4 * D) (4 * D), this]
        rw [hL1, Nat.mul_comm 6 (16 * D * D), Nat.mul_assoc (16 * D * D) 6, ← Nat.mul_assoc 6 a a1, Nat.mul_comm 6 a, Nat.mul_assoc a 6 a1]
        exact Nat.mul_le_mul_left (16 * D * D) (Nat.mul_le_mul_left a ha_le_6a1)
      have h2 : 6 * (16 * D * D) * (2 * (3 * L)) ≤ (9 * L) * (9 * L) := by
        have hL2 : 6 * (16 * D * D) * (2 * (3 * L)) = 576 * (D * D) * L := by
          have h616 : 6 * (16 * D * D) = 96 * (D * D) := by rw [Nat.mul_assoc 16 D D, ← Nat.mul_assoc 6 16]
          rw [h616, show 2 * (3 * L) = 6 * L by omega, ← Nat.mul_assoc (96 * (D * D)) 6 L,
              Nat.mul_right_comm 96 (D * D) 6]
        have hR2 : (9 * L) * (9 * L) = 81 * L * L := by
          rw [Nat.mul_assoc 9 L (9 * L), Nat.mul_left_comm L 9 L, ← Nat.mul_assoc 9 9, Nat.mul_assoc 81 L L]
        rw [hL2, hR2]
        have hD1000 : 576 * (D * D) ≤ 81 * L := by
          have : 576 * (D * D) ≤ 81 * (1000 * D * D) := by
            rw [Nat.mul_assoc 1000 D D, ← Nat.mul_assoc 81 1000]; exact Nat.mul_le_mul_right (D * D) (by omega)
          exact Nat.le_trans this (Nat.mul_le_mul_left 81 hL_ge_1000D2)
        exact Nat.mul_le_mul_right L hD1000
      have h3 : 6 * (16 * D * D) * (2 * (3 * L)) ≤ 6 * (16 * D * D) * (a * a1) :=
        Nat.le_trans h2 (Nat.le_trans hsq h1)
      have hpos : 0 < 6 * (16 * D * D) := Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      exact Nat.le_of_mul_le_mul_left h3 hpos
    -- Obtain Pythagorean root `w` for `m = 2 * L`, `E = 64 * (8 * L)^6`!
    let P := 8 * L
    let E := 64 * P ^ 6
    have hP_pos : 0 < P := by dsimp only [P]; omega
    have hE48 : 48 * (2 * L) ≤ E := by
      dsimp only [E, P]
      have h1 : 1 ≤ (8 * L) ^ 5 := Nat.pow_pos (by omega)
      have h2 : 48 * (2 * L) ≤ 64 * (8 * L) := by omega
      have h3 : (8 * L) ^ 6 = (8 * L) * (8 * L) ^ 5 := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h3, ← Nat.mul_assoc 64 (8 * L)]
      exact Nat.le_trans h2 (Nat.le_mul_of_pos_right (64 * (8 * L)) h1)
    obtain ⟨w, hw1, hw4m, hwup, hwlow⟩ := exists_pythagorean_root_of_unity (2 * L) E (by omega) hE48
    have h4m_eq : 4 * (2 * L) = 8 * L := by omega
    rw [h4m_eq] at hw4m hwlow
    have hfree3L : ThreeAPFree (3 * L) A := fun x y z hx hy hz => hfree x y z (by omega) (by omega) (by omega)
    have hmid_eq := countIn_mid_block L A
    obtain ⟨r0, hr0_1, hr0_lt, hr0_large⟩ := exists_large_fourier_coeff hL_ge16 hfree3L w hw1 hw4m hwlow
      (by rwa [hmid_eq]) (by rwa [hmid_eq])
    -- Convert `hr0_large` to `(beta^4 * L^2) / 256 ≤ normSq (fHat r0)`!
    let f : Nat → Q := fun x => (if A x then (1 : Q) else 0) - beta
    have ha1_ge_betaL2 : beta * Q.ofNat L / Q.ofNat 2 ≤ Q.ofNat a1 := by
      have h2p : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
      rw [q_div_le_iff h2p]
      dsimp only [beta]
      have hL1 : (Q.ofNat a / Q.ofNat (3 * L)) * Q.ofNat L = Q.ofNat a / Q.ofNat 3 := by
        have h3p : (0 : Q) < Q.ofNat 3 := Q.ofNat_pos (a := 3) (by omega)
        have hm : ((Q.ofNat a / Q.ofNat (3 * L)) * Q.ofNat L) * Q.ofNat 3 = Q.ofNat a := by
          rw [Q.mul_assoc, Q.mul_comm (Q.ofNat L), ← Q.ofNat_mul, Q.div_mul_cancel (Ne.symm h3L_qpos.2)]
        have hd := congrArg (· / Q.ofNat 3) hm
        rwa [Q.mul_div_cancel (Ne.symm h3p.2)] at hd
      rw [hL1, q_div_le_iff (Q.ofNat_pos (a := 3) (by omega)), Q.mul_assoc, ← Q.ofNat_mul, Q.mul_comm (Q.ofNat a1), ← Q.ofNat_mul]
      exact Q.ofNat_le_ofNat ha_le_6a1
    have hlarge_b4 : ((beta * beta) * (beta * beta)) * (Q.ofNat L * Q.ofNat L) / Q.ofNat 256 ≤
                     CQ.normSq (CQ.cqSum (3 * L) (fun x => CQ.ofQ (f x) * w ^ (r0 * x))) := by
      rw [hmid_eq] at hr0_large
      have h2p : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
      have ha1_sq := q_sq_le_sq_of_nonneg (q_div_nonneg (Q.mul_nonneg hbeta_nn (Q.ofNat_nonneg L)) h2p) ha1_ge_betaL2
      rw [q_div_mul_div _ (Q.ofNat 2) _ (Q.ofNat 2) (Ne.symm h2p.2) (Ne.symm h2p.2),
          ← Q.ofNat_mul 2 2, q_mul_mul_mul_comm beta (Q.ofNat L) beta (Q.ofNat L)] at ha1_sq
      have hmul := Q.mul_le_mul_of_nonneg_left ha1_sq (Q.mul_nonneg hbeta_nn hbeta_nn)
      have hdiv := Q.div_le_div_of_nonneg_right hmul (Q.ofNat_pos (a := 64) (by omega))
      have hLHS : ((beta * beta) * ((beta * beta) * (Q.ofNat L * Q.ofNat L) / Q.ofNat (2 * 2))) / Q.ofNat 64 =
                  ((beta * beta) * (beta * beta)) * (Q.ofNat L * Q.ofNat L) / Q.ofNat 256 := by
        have h4p : (0 : Q) < Q.ofNat 4 := Q.ofNat_pos (a := 4) (by omega)
        have h64p : (0 : Q) < Q.ofNat 64 := Q.ofNat_pos (a := 64) (by omega)
        have h256p : (0 : Q) < Q.ofNat 256 := Q.ofNat_pos (a := 256) (by omega)
        have hm : (((beta * beta) * ((beta * beta) * (Q.ofNat L * Q.ofNat L) / Q.ofNat 4)) / Q.ofNat 64) * Q.ofNat 256 =
                  ((beta * beta) * (beta * beta)) * (Q.ofNat L * Q.ofNat L) := by
          have h256eq : Q.ofNat 256 = Q.ofNat 64 * Q.ofNat 4 := (Q.ofNat_mul 64 4).symm
          rw [h256eq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h64p.2), Q.mul_assoc,
              Q.div_mul_cancel (Ne.symm h4p.2), ← Q.mul_assoc]
        have hd := congrArg (· / Q.ofNat 256) hm
        rwa [Q.mul_div_cancel (Ne.symm h256p.2)] at hd
      rw [hLHS] at hdiv
      exact Q.le_trans hdiv hr0_large
    -- Now run Dirichlet Pigeonhole with `K = Nat.sqrt L`!
    let K := Nat.sqrt L
    have hK_ge : 65536 * D * D * (M_tgt + 1) + 1 ≤ K := by
      dsimp only [K]; exact le_nat_sqrt (by rw [← Nat.pow_two]; exact hbase_sq)
    have hK_sq_le : K * K ≤ L := Nat.sqrt_le L
    have hK_pos : 1 ≤ K := by omega
    have hE_dir : 8 * K * K ≤ E := by
      have h1 : 8 * K * K ≤ 8 * L := by rw [Nat.mul_assoc 8 K K]; exact Nat.mul_le_mul_left 8 hK_sq_le
      have h2 : P ≤ E := by
        dsimp only [E]
        have : 1 ≤ 64 * P ^ 5 := Nat.mul_pos (by omega) (Nat.pow_pos hP_pos)
        have h6 : 64 * P ^ 6 = P * (64 * P ^ 5) := by
          rw [Nat.pow_succ, Nat.mul_comm (P ^ 5) P, Nat.mul_left_comm]
        rw [h6]; exact Nat.le_mul_of_pos_right P this
      exact Nat.le_trans h1 h2
    obtain ⟨d, hd1, hdK, hdir⟩ := dirichlet_step_bound (m := 2 * L) (E := E) (K := K) (r0 := r0)
      (by omega) hK_pos (by omega) hE_dir hw1 (by rwa [h4m_eq]) hwup
    -- Set progression length `M = K / (65536 * D * D)` and block count `Q0 = (3 * L) / (d * M)`!
    let M := K / (65536 * D * D)
    have h65536_pos : 0 < 65536 * D * D := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hM_ge : M_tgt + 1 ≤ M := by
      dsimp only [M]
      exact (Nat.le_div_iff_mul_le h65536_pos).mpr (by rw [Nat.mul_comm]; omega)
    have hM_ge_Mtgt : M_tgt ≤ M := by omega
    have hM_pos : 1 ≤ M := by omega
    have hKM_bound : 65536 * D * D * M ≤ K := by
      dsimp only [M]; exact Nat.mul_div_le K (65536 * D * D)
    have hdM_le_L : d * M ≤ L := by
      have h1 : d * M ≤ K * M := Nat.mul_le_mul_right M hdK
      have h2 : M ≤ K := by
        have : 1 ≤ 65536 * D * D := by omega
        exact Nat.le_trans (Nat.le_mul_of_pos_left M this) hKM_bound
      exact Nat.le_trans (Nat.le_trans h1 (Nat.mul_le_mul_left K h2)) hK_sq_le
    let Q0 := (3 * L) / (d * M)
    have hdM_pos : 0 < d * M := Nat.mul_pos (by omega) (by omega)
    have hQ0_pos : 1 ≤ Q0 := by
      dsimp only [Q0]
      exact (Nat.le_div_iff_mul_le hdM_pos).mpr (by omega)
    let N' := Q0 * (d * M)
    have hN'_le : N' ≤ 3 * L := by
      dsimp only [N', Q0]; rw [Nat.mul_comm]; exact Nat.mul_div_le (3 * L) (d * M)
    have htail_lt : 3 * L - N' < d * M := by
      dsimp only [N', Q0]
      have hdiv := Nat.div_add_mod (3 * L) (d * M)
      have hmod := Nat.mod_lt (3 * L) hdM_pos
      rw [Nat.mul_comm ((3 * L) / (d * M))]
      omega
    -- Decompose `fHat r0 = Σ_main + Σ_err + Σ_tail`!
    let F : Nat → Nat → Q := fun c t => Q.qSum M (fun j => f (c + (t * M + j) * d))
    let err : Nat → Nat → CQ := fun c t =>
      CQ.cqSum M (fun j => CQ.ofQ (f (c + (t * M + j) * d)) * (w ^ (r0 * (j * d)) - 1))
    let Smain : CQ := CQ.cqSum d (fun c => CQ.cqSum Q0 (fun t => CQ.ofQ (F c t) * w ^ (r0 * (c + t * M * d))))
    let Serr  : CQ := CQ.cqSum d (fun c => CQ.cqSum Q0 (fun t => w ^ (r0 * (c + t * M * d)) * err c t))
    let Stail : CQ := CQ.cqSum (3 * L - N') (fun j => CQ.ofQ (f (N' + j)) * w ^ (r0 * (N' + j)))
    have hfHat_decomp :
        CQ.cqSum (3 * L) (fun x => CQ.ofQ (f x) * w ^ (r0 * x)) = Smain + (Serr + Stail) := by
      have hsplit : 3 * L = N' + (3 * L - N') := by omega
      conv => lhs; rw [hsplit, cqSum_add_split]
      -- Rewrite prefix sum via `cqSum_prog_partition`!
      have hpre : CQ.cqSum N' (fun x => CQ.ofQ (f x) * w ^ (r0 * x)) = Smain + Serr := by
        dsimp only [N']
        rw [cqSum_prog_partition Q0 d M]
        dsimp only [Smain, Serr]
        rw [← CQ.cqSum_add]
        refine CQ.cqSum_congr (fun c _ => ?_)
        rw [← CQ.cqSum_add]
        refine CQ.cqSum_congr (fun t _ => ?_)
        dsimp only [F, err]
        rw [← cq_cqSum_ofQ, ← CQ.cqSum_mul_right, ← CQ.cqSum_mul_left, ← CQ.cqSum_add]
        refine CQ.cqSum_congr (fun j _ => ?_)
        have hexp : r0 * (c + (t * M + j) * d) = r0 * (c + t * M * d) + r0 * (j * d) := by
          rw [Nat.add_mul, ← Nat.add_assoc, Nat.mul_add]
        rw [hexp, CQ.pow_add]
        -- `a * (b * c) = a * b + b * (a * (c - 1))`!
        let a' := CQ.ofQ (f (c + (t * M + j) * d))
        let b' := w ^ (r0 * (c + t * M * d))
        let c' := w ^ (r0 * (j * d))
        calc a' * (b' * c') = (a' * b') * c' := (CQ.mul_assoc a' b' c').symm
          _ = (a' * b') * ((c' - 1) + 1) := by rw [cq_sub_add_cancel]
          _ = (a' * b') * (c' - 1) + (a' * b') * 1 := CQ.left_distrib _ _ _
          _ = a' * b' + b' * (a' * (c' - 1)) := by
              rw [CQ.mul_one, CQ.add_comm, CQ.mul_comm a' b', CQ.mul_assoc b' a' (c' - 1)]
      rw [hpre, CQ.add_assoc]
    -- Helper `|f(x)| ≤ 1` (`f(x)^2 ≤ 1`) and `|w^k|^2 = 1`!
    have hpow_ns : ∀ n : Nat, CQ.normSq (w ^ n) = 1 := fun n => by rw [CQ.normSq_pow, hw1, q_pow_one_base]
    have hbeta_le1 : beta ≤ 1 := by
      dsimp only [beta]; rw [q_div_le_iff h3L_qpos, Q.one_mul]; exact Q.ofNat_le_ofNat (countIn_le (3 * L) A)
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
    -- Bound `normSq Serr`:
    -- For each `(c, t)`, `normSq (err c t) ≤ M^4 * 2048 / K^2`,
    -- and there are `d * Q0 ≤ 3L / M` progressions, so `normSq Serr ≤ (3L / M)^2 * M^4 * 2048 / K^2 = 18432 * L^2 * M^2 / K^2`!
    have hSerr_le : CQ.normSq Serr ≤ Q.ofNat (18432 * (L * L) * (M * M)) / Q.ofNat (K * K) := by
      have hK2p : (0 : Q) < Q.ofNat (K * K) := Q.ofNat_pos (Nat.mul_pos hK_pos hK_pos)
      have herr_pt : ∀ c t : Nat, CQ.normSq (err c t) ≤ Q.ofNat (2048 * (M * M) * (M * M)) / Q.ofNat (K * K) := by
        intro c t
        dsimp only [err]
        have hcs := CQ.normSq_cqSum_le M (fun j => CQ.ofQ (f (c + (t * M + j) * d)) * (w ^ (r0 * (j * d)) - 1))
        have hj_le : ∀ j, j < M →
            CQ.normSq (CQ.ofQ (f (c + (t * M + j) * d)) * (w ^ (r0 * (j * d)) - 1)) ≤
            Q.ofNat (M * M * 2048) / Q.ofNat (K * K) := by
          intro j hj
          rw [CQ.normSq_mul, CQ.normSq_ofQ]
          have hpow_j : w ^ (r0 * (j * d)) = (w ^ (r0 * d)) ^ j := by
            rw [← CQ.pow_mul]; congr 1; rw [Nat.mul_left_comm r0 j d, Nat.mul_comm j (r0 * d)]
          rw [hpow_j]
          have h1 : CQ.normSq ((w ^ (r0 * d)) ^ j - 1) ≤ Q.ofNat (j * j) * CQ.normSq (w ^ (r0 * d) - 1) := by
            have := normSq_pow_sub_le (hpow_ns (r0 * d)) CQ.normSq_one j
            rwa [cq_pow_one_base j] at this
          have h2 := Q.mul_le_mul_of_nonneg_left hdir (Q.ofNat_nonneg (j * j))
          have h3 : Q.ofNat (j * j) * (Q.ofNat 2048 / Q.ofNat (K * K)) ≤ Q.ofNat (M * M * 2048) / Q.ofNat (K * K) := by
            have hrw : Q.ofNat (j * j) * (Q.ofNat 2048 / Q.ofNat (K * K)) = Q.ofNat (j * j * 2048) / Q.ofNat (K * K) := by
              change Q.ofNat (j * j) * (Q.ofNat 2048 * Q.inv _) = Q.ofNat (j * j * 2048) * Q.inv _
              rw [← Q.mul_assoc, ← Q.ofNat_mul]
            rw [hrw]
            exact Q.div_le_div_of_nonneg_right (Q.ofNat_le_ofNat (Nat.mul_le_mul_right 2048 (Nat.mul_le_mul (by omega) (by omega)))) hK2p
          calc (f _ * f _) * CQ.normSq ((w ^ (r0 * d)) ^ j - 1)
              ≤ 1 * CQ.normSq ((w ^ (r0 * d)) ^ j - 1) := Q.mul_le_mul_of_nonneg_right (hf_sq_le1 _) (CQ.normSq_nonneg _)
            _ = CQ.normSq ((w ^ (r0 * d)) ^ j - 1) := Q.one_mul _
            _ ≤ Q.ofNat (M * M * 2048) / Q.ofNat (K * K) := Q.le_trans (Q.le_trans h1 h2) h3
        have hsum := Q.qSum_le_qSum hj_le
        rw [Q.qSum_const] at hsum
        have hcomb := Q.le_trans hcs (Q.mul_le_mul_of_nonneg_left hsum (Q.ofNat_nonneg M))
        have hrw : Q.ofNat M * (Q.ofNat M * (Q.ofNat (M * M * 2048) / Q.ofNat (K * K))) =
                   Q.ofNat (2048 * (M * M) * (M * M)) / Q.ofNat (K * K) := by
          change Q.ofNat M * (Q.ofNat M * (Q.ofNat (M * M * 2048) * Q.inv _)) = _ * Q.inv _
          rw [← Q.mul_assoc, ← Q.mul_assoc, ← Q.ofNat_mul, ← Q.ofNat_mul]
          congr 2
          rw [Nat.mul_comm (M * M) 2048, ← Nat.mul_assoc (M * M) 2048,
              Nat.mul_comm (M * M) 2048, Nat.mul_assoc 2048 (M * M) (M * M)]
        rwa [hrw] at hcomb
      -- Apply `normSq_cqSum_le` over `c < d` and `t < Q0`!
      dsimp only [Serr]
      have h1 := CQ.normSq_cqSum_le d (fun c => CQ.cqSum Q0 (fun t => w ^ (r0 * (c + t * M * d)) * err c t))
      have h2 : ∀ c, c < d →
          CQ.normSq (CQ.cqSum Q0 (fun t => w ^ (r0 * (c + t * M * d)) * err c t)) ≤
          Q.ofNat (Q0 * Q0) * (Q.ofNat (2048 * (M * M) * (M * M)) / Q.ofNat (K * K)) := by
        intro c _
        have hc1 := CQ.normSq_cqSum_le Q0 (fun t => w ^ (r0 * (c + t * M * d)) * err c t)
        have hc2 : Q.qSum Q0 (fun t => CQ.normSq (w ^ (r0 * (c + t * M * d)) * err c t)) ≤
                   Q.ofNat Q0 * (Q.ofNat (2048 * (M * M) * (M * M)) / Q.ofNat (K * K)) := by
          rw [← Q.qSum_const]
          refine Q.qSum_le_qSum (fun t _ => ?_)
          rw [CQ.normSq_mul, hpow_ns _, Q.one_mul]
          exact herr_pt c t
        have hc3 := Q.le_trans hc1 (Q.mul_le_mul_of_nonneg_left hc2 (Q.ofNat_nonneg Q0))
        rwa [← Q.mul_assoc, ← Q.ofNat_mul] at hc3
      have h3 := Q.qSum_le_qSum h2
      rw [Q.qSum_const] at h3
      have h4 := Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left h3 (Q.ofNat_nonneg d))
      -- `d * d * Q0 * Q0 * (2048 * M^2 * M^2) = 2048 * (Q0 * d * M)^2 * M^2 ≤ 2048 * (3L)^2 * M^2 = 18432 * L^2 * M^2`!
      have hLHS : Q.ofNat d * (Q.ofNat d * (Q.ofNat (Q0 * Q0) * (Q.ofNat (2048 * (M * M) * (M * M)) / Q.ofNat (K * K)))) =
                  Q.ofNat (2048 * (N' * N') * (M * M)) / Q.ofNat (K * K) := by
        change Q.ofNat d * (Q.ofNat d * (Q.ofNat (Q0 * Q0) * (Q.ofNat (2048 * (M * M) * (M * M)) * Q.inv _))) = _ * Q.inv _
        simp only [← Q.mul_assoc, ← Q.ofNat_mul]
        congr 2
        dsimp only [N']
        have hN2 : Q0 * (d * M) * (Q0 * (d * M)) = d * d * (Q0 * Q0) * (M * M) := by
          have hdM2 : (d * M) * (d * M) = (d * d) * (M * M) := by
            rw [Nat.mul_assoc d M (d * M), Nat.mul_left_comm M d M, ← Nat.mul_assoc d d (M * M)]
          rw [Nat.mul_assoc Q0 (d * M), Nat.mul_left_comm (d * M) Q0 (d * M), ← Nat.mul_assoc Q0 Q0,
              hdM2, ← Nat.mul_assoc (Q0 * Q0) (d * d) (M * M), Nat.mul_comm (Q0 * Q0) (d * d)]
        rw [hN2]
        have hstep_eq : d * (d * (Q0 * Q0 * (2048 * (M * M) * (M * M)))) =
                        2048 * (d * d * (Q0 * Q0) * (M * M)) * (M * M) := by
          rw [← Nat.mul_assoc d d (Q0 * Q0 * (2048 * (M * M) * (M * M))),
              ← Nat.mul_assoc (d * d) (Q0 * Q0) (2048 * (M * M) * (M * M)),
              Nat.mul_assoc 2048 (M * M) (M * M),
              Nat.mul_left_comm (d * d * (Q0 * Q0)) 2048,
              ← Nat.mul_assoc 2048 (d * d * (Q0 * Q0)) ((M * M) * (M * M)),
              ← Nat.mul_assoc (2048 * (d * d * (Q0 * Q0))) (M * M) (M * M),
              ← Nat.mul_assoc 2048 (d * d * (Q0 * Q0)) (M * M)]
        exact hstep_eq
      rw [hLHS] at h4
      have hN'3L : 2048 * (N' * N') * (M * M) ≤ 18432 * (L * L) * (M * M) := by
        have hsq : N' * N' ≤ (3 * L) * (3 * L) := Nat.mul_le_mul hN'_le hN'_le
        have h3L2 : (3 * L) * (3 * L) = 9 * (L * L) := by
          rw [Nat.mul_assoc 3 L (3 * L), Nat.mul_left_comm L 3 L, ← Nat.mul_assoc 3 3 (L * L)]
        have h18 : 2048 * (9 * (L * L)) = 18432 * (L * L) := by rw [← Nat.mul_assoc 2048 9]
        exact Nat.mul_le_mul_right (M * M) (by rw [← h18, ← h3L2]; exact Nat.mul_le_mul_left 2048 hsq)
      exact Q.le_trans h4 (Q.div_le_div_of_nonneg_right (Q.ofNat_le_ofNat hN'3L) hK2p)
    -- Bound `normSq Stail ≤ (d * M)^2 ≤ (K * M)^2`!
    have hStail_le : CQ.normSq Stail ≤ Q.ofNat ((K * M) * (K * M)) := by
      dsimp only [Stail]
      have h1 := CQ.normSq_cqSum_le (3 * L - N') (fun j => CQ.ofQ (f (N' + j)) * w ^ (r0 * (N' + j)))
      have h2 : Q.qSum (3 * L - N') (fun j => CQ.normSq (CQ.ofQ (f (N' + j)) * w ^ (r0 * (N' + j)))) ≤
                Q.ofNat (3 * L - N') := by
        have hpt : ∀ j, j < 3 * L - N' → CQ.normSq (CQ.ofQ (f (N' + j)) * w ^ (r0 * (N' + j))) ≤ 1 := by
          intro j _
          rw [CQ.normSq_mul, CQ.normSq_ofQ, hpow_ns _, Q.mul_one]
          exact hf_sq_le1 _
        have := Q.qSum_le_qSum hpt
        rwa [Q.qSum_const, Q.mul_one] at this
      have h3 := Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left h2 (Q.ofNat_nonneg _))
      rw [← Q.ofNat_mul] at h3
      have hle : (3 * L - N') * (3 * L - N') ≤ (K * M) * (K * M) := by
        have ht : 3 * L - N' ≤ K * M := Nat.le_trans (Nat.le_of_lt htail_lt) (Nat.mul_le_mul_right M hdK)
        exact Nat.mul_le_mul ht ht
      exact Q.le_trans h3 (Q.ofNat_le_ofNat hle)
    -- Show BOTH `4 * normSq Serr` AND `4 * normSq Stail` are `≤ (beta^4 * L^2) / 2048`!
    have hb4_ge_D4 : (1 : Q) / Q.ofNat (16 * (D * D) * (D * D)) ≤ (beta * beta) * (beta * beta) := by
      have h2D_qpos : (0 : Q) < Q.ofNat (2 * D) := Q.ofNat_pos (by omega)
      have hb12 : (1 : Q) / Q.ofNat (2 * D) ≤ beta := by
        have h12 : (1 : Q) / Q.ofNat (2 * D) ≤ Q.ofNat 3 / Q.ofNat (4 * D) := by
          rw [q_div_le_iff h2D_qpos]
          have hm : (Q.ofNat 3 / Q.ofNat (4 * D)) * Q.ofNat (2 * D) = Q.ofNat 3 / Q.ofNat 2 := by
            have h2p : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
            have h4eq : Q.ofNat (4 * D) = Q.ofNat (2 * D) * Q.ofNat 2 := by rw [← Q.ofNat_mul]; congr 1; omega
            have hm2 : ((Q.ofNat 3 / Q.ofNat (4 * D)) * Q.ofNat (2 * D)) * Q.ofNat 2 = Q.ofNat 3 := by
              rw [Q.mul_assoc, ← h4eq, Q.div_mul_cancel (Ne.symm h4D_qpos.2)]
            have hd := congrArg (· / Q.ofNat 2) hm2
            rwa [Q.mul_div_cancel (Ne.symm h2p.2)] at hd
          rw [hm, q_le_div_iff (Q.ofNat_pos (a := 2) (by omega)), Q.one_mul]
          exact Q.ofNat_le_ofNat (a := 2) (b := 3) (by omega)
        exact Q.le_trans h12 hbeta_ge_34D
      have hb2 := q_sq_le_sq_of_nonneg (q_div_nonneg (show (0 : Q) ≤ 1 from Q.ofNat_nonneg 1) h2D_qpos) hb12
      rw [q_div_mul_div 1 (Q.ofNat (2 * D)) 1 (Q.ofNat (2 * D)) (Ne.symm h2D_qpos.2) (Ne.symm h2D_qpos.2),
          Q.one_mul, ← Q.ofNat_mul] at hb2
      have h4D2p : (0 : Q) < Q.ofNat ((2 * D) * (2 * D)) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
      have hb4 := q_sq_le_sq_of_nonneg (q_div_nonneg (show (0 : Q) ≤ 1 from Q.ofNat_nonneg 1) h4D2p) hb2
      rw [q_div_mul_div 1 _ 1 _ (Ne.symm h4D2p.2) (Ne.symm h4D2p.2), Q.one_mul, ← Q.ofNat_mul] at hb4
      have h16eq : (2 * D) * (2 * D) * ((2 * D) * (2 * D)) = 16 * (D * D) * (D * D) := by
        have h4 : (2 * D) * (2 * D) = 4 * (D * D) := by
          rw [Nat.mul_assoc 2 D (2 * D), Nat.mul_left_comm D 2 D, ← Nat.mul_assoc 2 2 (D * D)]
        rw [h4, Nat.mul_assoc 4 (D * D), Nat.mul_left_comm (D * D) 4 (D * D), ← Nat.mul_assoc 4 4, Nat.mul_assoc 16 (D * D) (D * D)]
      rwa [h16eq] at hb4
    let Y := ((beta * beta) * (beta * beta)) * (Q.ofNat L * Q.ofNat L)
    have h4Serr : Q.ofNat 4 * CQ.normSq Serr ≤ Y / Q.ofNat 2048 := by
      -- `4 * 18432 * M^2 / K^2 = 73728 * M^2 / K^2`, and `65536 * D^2 * M ≤ K`, so `M^2 / K^2 ≤ 1 / (65536^2 * D^4)`!
      -- Check: `73728 * 2048 * 16 = 2,415,919,104 < 4,294,967,296 = 65536^2`!!
      have hK2p : (0 : Q) < Q.ofNat (K * K) := Q.ofNat_pos (Nat.mul_pos hK_pos hK_pos)
      have h1 := Q.mul_le_mul_of_nonneg_left hSerr_le (Q.ofNat_nonneg 4)
      have hrw : Q.ofNat 4 * (Q.ofNat (18432 * (L * L) * (M * M)) / Q.ofNat (K * K)) =
                 Q.ofNat (73728 * (M * M)) / Q.ofNat (K * K) * (Q.ofNat L * Q.ofNat L) := by
        change Q.ofNat 4 * (Q.ofNat _ * Q.inv _) = (Q.ofNat _ * Q.inv _) * _
        rw [← Q.mul_assoc, ← Q.ofNat_mul, Q.mul_assoc (Q.ofNat (73728 * (M * M))),
            Q.mul_comm (Q.inv _), ← Q.mul_assoc, ← Q.ofNat_mul, ← Q.ofNat_mul]
        congr 2
        rw [Nat.mul_assoc 18432 (L * L) (M * M), Nat.mul_comm (L * L) (M * M),
            ← Nat.mul_assoc 18432 (M * M) (L * L), ← Nat.mul_assoc 4 (18432 * (M * M)),
            ← Nat.mul_assoc 4 18432 (M * M)]
      rw [hrw] at h1
      have hcoef : Q.ofNat (73728 * (M * M)) / Q.ofNat (K * K) ≤
                   ((1 : Q) / Q.ofNat (16 * (D * D) * (D * D))) / Q.ofNat 2048 := by
        have hD4p : (0 : Q) < Q.ofNat (16 * (D * D) * (D * D)) :=
          Q.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))) (Nat.mul_pos (by omega) (by omega)))
        have h2048p : (0 : Q) < Q.ofNat 2048 := Q.ofNat_pos (a := 2048) (by omega)
        have hden_eq : ((1 : Q) / Q.ofNat (16 * (D * D) * (D * D))) / Q.ofNat 2048 =
                       (1 : Q) / Q.ofNat (32768 * (D * D) * (D * D)) := by
          have h32768p : (0 : Q) < Q.ofNat (32768 * (D * D) * (D * D)) :=
            Q.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))) (Nat.mul_pos (by omega) (by omega)))
          have hm : (((1 : Q) / Q.ofNat (16 * (D * D) * (D * D))) / Q.ofNat 2048) * Q.ofNat (32768 * (D * D) * (D * D)) = 1 := by
            have heq : Q.ofNat (32768 * (D * D) * (D * D)) = Q.ofNat 2048 * Q.ofNat (16 * (D * D) * (D * D)) := by
              rw [← Q.ofNat_mul]; congr 1
              rw [Nat.mul_assoc 16 (D * D) (D * D), ← Nat.mul_assoc 2048 16 ((D * D) * (D * D)),
                  ← Nat.mul_assoc 32768 (D * D) (D * D)]
            rw [heq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h2048p.2), Q.div_mul_cancel (Ne.symm hD4p.2)]
          have hd := congrArg (· / Q.ofNat (32768 * (D * D) * (D * D))) hm
          rwa [Q.mul_div_cancel (Ne.symm h32768p.2)] at hd
        rw [hden_eq, q_div_le_iff hK2p]
        have h32768p : (0 : Q) < Q.ofNat (32768 * (D * D) * (D * D)) :=
          Q.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))) (Nat.mul_pos (by omega) (by omega)))
        have hm1 : (1 : Q) / Q.ofNat (32768 * (D * D) * (D * D)) * Q.ofNat (K * K) =
                   Q.ofNat (K * K) / Q.ofNat (32768 * (D * D) * (D * D)) := by
          change (1 * Q.inv _) * _ = _ * Q.inv _; rw [Q.one_mul, Q.mul_comm]
        rw [hm1, q_le_div_iff h32768p, ← Q.ofNat_mul]
        apply Q.ofNat_le_ofNat
        have hsqK : (65536 * D * D * M) * (65536 * D * D * M) ≤ K * K := Nat.mul_le_mul hKM_bound hKM_bound
        have hR : (65536 * D * D * M) * (65536 * D * D * M) = (65536 * 65536) * ((D * D) * (D * D) * (M * M)) := by
          have h1' : 65536 * D * D * M = 65536 * ((D * D) * M) := by simp only [Nat.mul_assoc]
          have h2' : ((D * D) * M) * ((D * D) * M) = (D * D) * (D * D) * (M * M) := by
            rw [Nat.mul_assoc (D * D) M, Nat.mul_left_comm M (D * D) M, ← Nat.mul_assoc (D * D) (D * D)]
          rw [h1', Nat.mul_assoc 65536, Nat.mul_left_comm ((D * D) * M) 65536, ← Nat.mul_assoc 65536 65536, h2']
        have hL : 73728 * (M * M) * (32768 * (D * D) * (D * D)) = (73728 * 32768) * ((D * D) * (D * D) * (M * M)) := by
          rw [Nat.mul_assoc 32768 (D * D) (D * D), Nat.mul_assoc 73728 (M * M),
              Nat.mul_left_comm (M * M) 32768, ← Nat.mul_assoc 73728 32768,
              Nat.mul_comm (M * M) ((D * D) * (D * D))]
        exact Nat.le_trans (by rw [hL, hR]; exact Nat.mul_le_mul_right _ (by decide : 73728 * 32768 ≤ 65536 * 65536)) hsqK
      have h2 := Q.le_trans h1 (Q.mul_le_mul_of_nonneg_right hcoef (Q.mul_nonneg (Q.ofNat_nonneg L) (Q.ofNat_nonneg L)))
      have h3 : (((1 : Q) / Q.ofNat (16 * (D * D) * (D * D))) / Q.ofNat 2048) * (Q.ofNat L * Q.ofNat L) ≤ Y / Q.ofNat 2048 := by
        have h2048p : (0 : Q) < Q.ofNat 2048 := Q.ofNat_pos (a := 2048) (by omega)
        have hmul := Q.mul_le_mul_of_nonneg_right hb4_ge_D4 (Q.mul_nonneg (Q.ofNat_nonneg L) (Q.ofNat_nonneg L))
        have hdiv := Q.div_le_div_of_nonneg_right hmul h2048p
        have hrw' : (((1 : Q) / Q.ofNat (16 * (D * D) * (D * D))) / Q.ofNat 2048) * (Q.ofNat L * Q.ofNat L) =
                    ((1 : Q) / Q.ofNat (16 * (D * D) * (D * D)) * (Q.ofNat L * Q.ofNat L)) / Q.ofNat 2048 := by
          change (_ * Q.inv _) * _ = (_ * _) * Q.inv _
          rw [Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc]
        rwa [hrw']
      exact Q.le_trans h2 h3
    have h4Stail : Q.ofNat 4 * CQ.normSq Stail ≤ Y / Q.ofNat 2048 := by
      -- `4 * (K * M)^2 ≤ 4 * (L / (65536 * D^2))^2 = 4 * L^2 / (65536^2 * D^4) ≤ (L^2 / (16 * D^4)) / 2048 ≤ Y / 2048`!
      have h1 := Q.mul_le_mul_of_nonneg_left hStail_le (Q.ofNat_nonneg 4)
      rw [← Q.ofNat_mul] at h1
      have h2048p : (0 : Q) < Q.ofNat 2048 := Q.ofNat_pos (a := 2048) (by omega)
      have hD4p : (0 : Q) < Q.ofNat (16 * (D * D) * (D * D)) :=
        Q.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))) (Nat.mul_pos (by omega) (by omega)))
      have h32768p : (0 : Q) < Q.ofNat (32768 * (D * D) * (D * D)) :=
        Q.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))) (Nat.mul_pos (by omega) (by omega)))
      have h2 : Q.ofNat (4 * ((K * M) * (K * M))) ≤
                (Q.ofNat L * Q.ofNat L) / Q.ofNat (32768 * (D * D) * (D * D)) := by
        rw [q_le_div_iff h32768p, ← Q.ofNat_mul, ← Q.ofNat_mul]
        apply Q.ofNat_le_ofNat
        have hKM_L : 65536 * D * D * (K * M) ≤ L := by
          have h1' : 65536 * D * D * (K * M) = K * (65536 * D * D * M) := by
            rw [Nat.mul_left_comm (65536 * D * D) K M]
          rw [h1']; exact Nat.le_trans (Nat.mul_le_mul_left K hKM_bound) hK_sq_le
        have hsq := Nat.mul_le_mul hKM_L hKM_L
        have hR : (65536 * D * D * (K * M)) * (65536 * D * D * (K * M)) =
                  (65536 * 65536) * ((D * D) * (D * D) * ((K * M) * (K * M))) := by
          have h1' : 65536 * D * D * (K * M) = 65536 * ((D * D) * (K * M)) := by simp only [Nat.mul_assoc]
          have h2' : ((D * D) * (K * M)) * ((D * D) * (K * M)) = (D * D) * (D * D) * ((K * M) * (K * M)) := by
            rw [Nat.mul_assoc (D * D) (K * M), Nat.mul_left_comm (K * M) (D * D) (K * M), ← Nat.mul_assoc (D * D) (D * D)]
          rw [h1', Nat.mul_assoc 65536, Nat.mul_left_comm ((D * D) * (K * M)) 65536, ← Nat.mul_assoc 65536 65536, h2']
        have hL : 4 * ((K * M) * (K * M)) * (32768 * (D * D) * (D * D)) =
                  (4 * 32768) * ((D * D) * (D * D) * ((K * M) * (K * M))) := by
          rw [Nat.mul_assoc 32768 (D * D) (D * D), Nat.mul_assoc 4 ((K * M) * (K * M)),
              Nat.mul_left_comm ((K * M) * (K * M)) 32768, ← Nat.mul_assoc 4 32768,
              Nat.mul_comm ((K * M) * (K * M)) ((D * D) * (D * D))]
        exact Nat.le_trans (by rw [hL, hR]; exact Nat.mul_le_mul_right _ (by decide : 4 * 32768 ≤ 65536 * 65536)) hsq
      have h3 : (Q.ofNat L * Q.ofNat L) / Q.ofNat (32768 * (D * D) * (D * D)) ≤ Y / Q.ofNat 2048 := by
        have hmul := Q.mul_le_mul_of_nonneg_right hb4_ge_D4 (Q.mul_nonneg (Q.ofNat_nonneg L) (Q.ofNat_nonneg L))
        have hdiv := Q.div_le_div_of_nonneg_right hmul h2048p
        have hrw' : ((1 : Q) / Q.ofNat (16 * (D * D) * (D * D)) * (Q.ofNat L * Q.ofNat L)) / Q.ofNat 2048 =
                    (Q.ofNat L * Q.ofNat L) / Q.ofNat (32768 * (D * D) * (D * D)) := by
          have hm : (((1 : Q) / Q.ofNat (16 * (D * D) * (D * D)) * (Q.ofNat L * Q.ofNat L)) / Q.ofNat 2048) *
                    Q.ofNat (32768 * (D * D) * (D * D)) = Q.ofNat L * Q.ofNat L := by
            have heq : Q.ofNat (32768 * (D * D) * (D * D)) = Q.ofNat 2048 * Q.ofNat (16 * (D * D) * (D * D)) := by
              rw [← Q.ofNat_mul]; congr 1
              rw [Nat.mul_assoc 16 (D * D) (D * D), ← Nat.mul_assoc 2048 16 ((D * D) * (D * D)),
                  ← Nat.mul_assoc 32768 (D * D) (D * D)]
            rw [heq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h2048p.2),
                Q.mul_comm ((1 : Q) / _), Q.mul_assoc, Q.div_mul_cancel (Ne.symm hD4p.2), Q.mul_one]
          have hd := congrArg (· / Q.ofNat (32768 * (D * D) * (D * D))) hm
          rwa [Q.mul_div_cancel (Ne.symm h32768p.2)] at hd
        rwa [hrw'] at hdiv
      exact Q.le_trans (Q.le_trans h1 h2) h3
    -- Deduce `normSq Smain ≥ Y / 1024 = (beta^2 * L / 32)^2`!
    have hSmain_ge : Y / Q.ofNat 1024 ≤ CQ.normSq Smain := by
      have htri1 := CQ.normSq_add_le Smain (Serr + Stail)
      have htri2 := CQ.normSq_add_le Serr Stail
      have htri : CQ.normSq (Smain + (Serr + Stail)) ≤
                  Q.ofNat 2 * CQ.normSq Smain + (Q.ofNat 4 * CQ.normSq Serr + Q.ofNat 4 * CQ.normSq Stail) := by
        have h2t := Q.mul_le_mul_of_nonneg_left htri2 (Q.ofNat_nonneg 2)
        rw [Q.left_distrib, ← Q.mul_assoc, ← Q.mul_assoc, ← Q.ofNat_mul 2 2] at h2t
        exact Q.le_trans htri1 (Q.add_le_add_left h2t _)
      rw [← hfHat_decomp] at htri
      have herr_sum : Q.ofNat 4 * CQ.normSq Serr + Q.ofNat 4 * CQ.normSq Stail ≤ Y / Q.ofNat 1024 := by
        have h := Q.add_le_add h4Serr h4Stail
        have heq : Y / Q.ofNat 2048 + Y / Q.ofNat 2048 = Y / Q.ofNat 1024 := by
          rw [q_add_div]
          have h1024p : (0 : Q) < Q.ofNat 1024 := Q.ofNat_pos (a := 1024) (by omega)
          have h2048p : (0 : Q) < Q.ofNat 2048 := Q.ofNat_pos (a := 2048) (by omega)
          have hm : (Y / Q.ofNat 1024) * Q.ofNat 2048 = Y + Y := by
            have h2048eq : Q.ofNat 2048 = Q.ofNat 1024 * Q.ofNat 2 := (Q.ofNat_mul 1024 2).symm
            rw [h2048eq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h1024p.2), Q.ofNat_two, Q.left_distrib, Q.mul_one]
          have hd := congrArg (· / Q.ofNat 2048) hm
          rw [Q.mul_div_cancel (Ne.symm h2048p.2)] at hd
          exact hd.symm
        rwa [heq] at h
      have hcomb := Q.le_trans hlarge_b4 (Q.le_trans htri (Q.add_le_add_left herr_sum _))
      -- `Y / 256 = Y / 512 + Y / 1024 + Y / 1024` (or `Y / 256 ≥ 2 * (Y / 1024) + Y / 1024`)!
      have hsplit256 : Y / Q.ofNat 256 = Q.ofNat 3 * (Y / Q.ofNat 1024) + Y / Q.ofNat 1024 := by
        have h256p : (0 : Q) < Q.ofNat 256 := Q.ofNat_pos (a := 256) (by omega)
        have h1024p : (0 : Q) < Q.ofNat 1024 := Q.ofNat_pos (a := 1024) (by omega)
        have hm : (Q.ofNat 3 * (Y / Q.ofNat 1024) + Y / Q.ofNat 1024) * Q.ofNat 1024 = Q.ofNat 4 * Y := by
          rw [Q.right_distrib, Q.mul_assoc, Q.div_mul_cancel (Ne.symm h1024p.2),
              show Q.ofNat 4 = Q.ofNat 3 + 1 from Q.ofNat_add 3 1,
              Q.right_distrib, Q.one_mul]
        have hm2 : (Y / Q.ofNat 256) * Q.ofNat 1024 = Q.ofNat 4 * Y := by
          have h1024eq : Q.ofNat 1024 = Q.ofNat 256 * Q.ofNat 4 := (Q.ofNat_mul 256 4).symm
          rw [h1024eq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h256p.2), Q.mul_comm]
        have hd := congrArg (· / Q.ofNat 1024) (hm2.trans hm.symm)
        rwa [Q.mul_div_cancel (Ne.symm h1024p.2), Q.mul_div_cancel (Ne.symm h1024p.2)] at hd
      rw [hsplit256] at hcomb
      have hsub := Q.add_le_add_right hcomb (-(Y / Q.ofNat 1024))
      rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hsub
      have h2le3 : Q.ofNat 2 * (Y / Q.ofNat 1024) ≤ Q.ofNat 3 * (Y / Q.ofNat 1024) :=
        Q.mul_le_mul_of_nonneg_right (Q.ofNat_le_ofNat (a := 2) (b := 3) (by omega))
          (q_div_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hbeta_nn hbeta_nn) (Q.mul_nonneg hbeta_nn hbeta_nn))
            (Q.mul_nonneg (Q.ofNat_nonneg L) (Q.ofNat_nonneg L))) (Q.ofNat_pos (a := 1024) (by omega)))
      have h2le := Q.le_trans h2le3 hsub
      have h2p : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
      have hdiv := Q.div_le_div_of_nonneg_right h2le h2p
      rwa [Q.mul_comm (Q.ofNat 2), Q.mul_div_cancel (Ne.symm h2p.2),
           Q.mul_comm (Q.ofNat 2), Q.mul_div_cancel (Ne.symm h2p.2)] at hdiv
    -- Upper bound `normSq Smain ≤ (∑_{c<d} ∑_{t<Q0} |F c t|)^2`!
    -- Flatten `(c, t)` into a single index `i < d * Q0` (`c = i / Q0, t = i % Q0`)!
    have hSmain_abs : CQ.normSq Smain ≤
        Q.qSum d (fun c => Q.qSum Q0 (fun t => qAbs (F c t))) *
        Q.qSum d (fun c => Q.qSum Q0 (fun t => qAbs (F c t))) := by
      -- Prove `Smain = cqSum (d * Q0) (fun i => ofQ (F (i / Q0) (i % Q0)) * w ^ ...)`!
      have hflat_cq : ∀ (d0 Q0' : Nat) (hQ' : 0 < Q0') (g : Nat → Nat → CQ),
          CQ.cqSum d0 (fun c => CQ.cqSum Q0' (fun t => g c t)) =
          CQ.cqSum (d0 * Q0') (fun i => g (i / Q0') (i % Q0')) := by
        intro d0 Q0' hQ' g
        induction d0 with
        | zero => simp only [Nat.zero_mul, CQ.cqSum_zero]
        | succ d' ih =>
          rw [CQ.cqSum_succ, ih, Nat.add_mul, Nat.one_mul, cqSum_add_split]
          congr 1
          refine CQ.cqSum_congr (fun t ht => ?_)
          have hdiv : (d' * Q0' + t) / Q0' = d' := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ', Nat.div_eq_of_lt ht, Nat.zero_add]
          have hmod : (d' * Q0' + t) % Q0' = t := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
          rw [hdiv, hmod]
      have hflat_q : ∀ (g : Nat → Nat → Q),
          Q.qSum d (fun c => Q.qSum Q0 (fun t => g c t)) =
          Q.qSum (d * Q0) (fun i => g (i / Q0) (i % Q0)) := by
        intro g
        have h := congrArg CQ.re (hflat_cq d Q0 (by omega) (fun c t => CQ.ofQ (g c t)))
        rw [CQ.cqSum_re, CQ.cqSum_re] at h
        have hl : Q.qSum d (fun c => (CQ.cqSum Q0 (fun t => CQ.ofQ (g c t))).re) =
                  Q.qSum d (fun c => Q.qSum Q0 (fun t => g c t)) :=
          Q.qSum_congr (fun c _ => CQ.cqSum_re Q0 _)
        exact hl.symm.trans h
      dsimp only [Smain]
      rw [hflat_cq d Q0 (by omega), hflat_q]
      exact normSq_cqSum_unit_weights (d * Q0)
        (fun i => F (i / Q0) (i % Q0))
        (fun i => w ^ (r0 * (i / Q0 + (i % Q0) * M * d)))
        (fun i _ => hpow_ns _)
    -- Deduce `beta^2 * L / 32 ≤ ∑_{c, t} |F c t|`!
    have hsum_abs : (beta * beta) * Q.ofNat L / Q.ofNat 32 ≤
                    Q.qSum d (fun c => Q.qSum Q0 (fun t => qAbs (F c t))) := by
      have h32p : (0 : Q) < Q.ofNat 32 := Q.ofNat_pos (a := 32) (by omega)
      have hsq : ((beta * beta) * Q.ofNat L / Q.ofNat 32) * ((beta * beta) * Q.ofNat L / Q.ofNat 32) ≤
                 Q.qSum d (fun c => Q.qSum Q0 (fun t => qAbs (F c t))) *
                 Q.qSum d (fun c => Q.qSum Q0 (fun t => qAbs (F c t))) := by
        rw [q_div_mul_div _ (Q.ofNat 32) _ (Q.ofNat 32) (Ne.symm h32p.2) (Ne.symm h32p.2),
            ← Q.ofNat_mul 32 32, q_mul_mul_mul_comm (beta * beta) (Q.ofNat L) (beta * beta) (Q.ofNat L)]
        exact Q.le_trans hSmain_ge hSmain_abs
      exact q_le_of_sq_le_sq (Q.qSum_nonneg (fun _ _ => Q.qSum_nonneg (fun _ _ => qAbs_nonneg _))) hsq
    -- Now add `∑_{c, t} F c t = - ∑_{x=N'}^{3L-1} f x ≥ - (3L - N') ≥ - K * M ≥ - beta^2 * L / 64`!
    have hsum_F_ge : -((beta * beta) * Q.ofNat L / Q.ofNat 64) ≤
                     Q.qSum d (fun c => Q.qSum Q0 (fun t => F c t)) := by
      have hf_sum0 : Q.qSum (3 * L) f = 0 := by
        dsimp only [f]
        have h1 : Q.qSum (3 * L) (fun x => (if A x then (1 : Q) else 0) - beta) =
                  Q.qSum (3 * L) (fun x => (if A x then (1 : Q) else 0) + (-beta)) :=
          Q.qSum_congr (fun _ _ => Q.sub_eq_add_neg _ _)
        rw [h1, Q.qSum_add, qSum_indicator, Q.qSum_const, Q.mul_neg]
        have hcb : Q.ofNat (3 * L) * beta = Q.ofNat a := by
          dsimp only [beta]; rw [Q.mul_comm, Q.div_mul_cancel (Ne.symm h3L_qpos.2)]
        rw [hcb, Q.add_neg_cancel]
      have hsplit : 3 * L = N' + (3 * L - N') := by omega
      have hpart : Q.qSum d (fun c => Q.qSum Q0 (fun t => F c t)) =
                   -(Q.qSum (3 * L - N') (fun j => f (N' + j))) := by
        have h1 : Q.qSum (3 * L) f = Q.qSum N' f + Q.qSum (3 * L - N') (fun j => f (N' + j)) := by
          conv => lhs; rw [hsplit, qSum_add_split]
        rw [hf_sum0] at h1
        have h2 : Q.qSum N' f = -(Q.qSum (3 * L - N') (fun j => f (N' + j))) := by
          have := congrArg (· + -(Q.qSum (3 * L - N') (fun j => f (N' + j)))) h1.symm
          rw [Q.zero_add, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
          exact this
        dsimp only [F]
        rw [← qSum_prog_partition Q0 d M f]
        exact h2
      rw [hpart]
      apply Q.neg_le_neg
      have htail_le_KM : Q.qSum (3 * L - N') (fun j => f (N' + j)) ≤ Q.ofNat (K * M) := by
        have h1 : Q.qSum (3 * L - N') (fun j => f (N' + j)) ≤ Q.ofNat (3 * L - N') := by
          have hpt : ∀ j, j < 3 * L - N' → f (N' + j) ≤ 1 := fun j _ =>
            q_le_of_sq_le_sq (Q.ofNat_nonneg 1) (by rw [Q.one_mul]; exact hf_sq_le1 _)
          have := Q.qSum_le_qSum hpt
          rwa [Q.qSum_const, Q.mul_one] at this
        exact Q.le_trans h1 (Q.ofNat_le_ofNat (Nat.le_trans (Nat.le_of_lt htail_lt) (Nat.mul_le_mul_right M hdK)))
      have hKM_le_b2 : Q.ofNat (K * M) ≤ (beta * beta) * Q.ofNat L / Q.ofNat 64 := by
        -- `beta^2 ≥ 1 / (4 D^2)`, so `beta^2 * L / 64 ≥ L / (256 * D^2) ≥ K * M` (since `65536 * D^2 * K * M ≤ L`!)
        have h2D_qpos : (0 : Q) < Q.ofNat (2 * D) := Q.ofNat_pos (by omega)
        have hb12 : (1 : Q) / Q.ofNat (2 * D) ≤ beta := by
          have h12 : (1 : Q) / Q.ofNat (2 * D) ≤ Q.ofNat 3 / Q.ofNat (4 * D) := by
            rw [q_div_le_iff h2D_qpos]
            have hm : (Q.ofNat 3 / Q.ofNat (4 * D)) * Q.ofNat (2 * D) = Q.ofNat 3 / Q.ofNat 2 := by
              have h2p : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
              have h4eq : Q.ofNat (4 * D) = Q.ofNat (2 * D) * Q.ofNat 2 := by rw [← Q.ofNat_mul]; congr 1; omega
              have hm2 : ((Q.ofNat 3 / Q.ofNat (4 * D)) * Q.ofNat (2 * D)) * Q.ofNat 2 = Q.ofNat 3 := by
                rw [Q.mul_assoc, ← h4eq, Q.div_mul_cancel (Ne.symm h4D_qpos.2)]
              have hd := congrArg (· / Q.ofNat 2) hm2
              rwa [Q.mul_div_cancel (Ne.symm h2p.2)] at hd
            rw [hm, q_le_div_iff (Q.ofNat_pos (a := 2) (by omega)), Q.one_mul]
            exact Q.ofNat_le_ofNat (a := 2) (b := 3) (by omega)
          exact Q.le_trans h12 hbeta_ge_34D
        have hb2 := q_sq_le_sq_of_nonneg (q_div_nonneg (show (0 : Q) ≤ 1 from Q.ofNat_nonneg 1) h2D_qpos) hb12
        rw [q_div_mul_div 1 (Q.ofNat (2 * D)) 1 (Q.ofNat (2 * D)) (Ne.symm h2D_qpos.2) (Ne.symm h2D_qpos.2),
            Q.one_mul, ← Q.ofNat_mul] at hb2
        have h64p : (0 : Q) < Q.ofNat 64 := Q.ofNat_pos (a := 64) (by omega)
        have h256p : (0 : Q) < Q.ofNat (256 * (D * D)) :=
          Q.ofNat_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
        have h1 : Q.ofNat (K * M) ≤ Q.ofNat L / Q.ofNat (256 * (D * D)) := by
          rw [q_le_div_iff h256p, ← Q.ofNat_mul]
          apply Q.ofNat_le_ofNat
          have hKM_L : 65536 * D * D * (K * M) ≤ L := by
            have h1' : 65536 * D * D * (K * M) = K * (65536 * D * D * M) := by
              rw [Nat.mul_left_comm (65536 * D * D) K M]
            rw [h1']; exact Nat.le_trans (Nat.mul_le_mul_left K hKM_bound) hK_sq_le
          have h256_le : K * M * (256 * (D * D)) ≤ 65536 * D * D * (K * M) := by
            rw [Nat.mul_comm (K * M), Nat.mul_assoc 65536 D D]
            exact Nat.mul_le_mul_right (K * M) (Nat.mul_le_mul_right (D * D) (by omega))
          exact Nat.le_trans h256_le hKM_L
        have h2 : Q.ofNat L / Q.ofNat (256 * (D * D)) ≤ (beta * beta) * Q.ofNat L / Q.ofNat 64 := by
          have hmul := Q.mul_le_mul_of_nonneg_right hb2 (Q.ofNat_nonneg L)
          have hdiv := Q.div_le_div_of_nonneg_right hmul h64p
          have h4D2p : (0 : Q) < Q.ofNat ((2 * D) * (2 * D)) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
          have hrw' : ((1 : Q) / Q.ofNat ((2 * D) * (2 * D)) * Q.ofNat L) / Q.ofNat 64 =
                      Q.ofNat L / Q.ofNat (256 * (D * D)) := by
            have hm : (((1 : Q) / Q.ofNat ((2 * D) * (2 * D)) * Q.ofNat L) / Q.ofNat 64) * Q.ofNat (256 * (D * D)) =
                      Q.ofNat L := by
              have heq : Q.ofNat (256 * (D * D)) = Q.ofNat 64 * Q.ofNat ((2 * D) * (2 * D)) := by
                rw [← Q.ofNat_mul]; congr 1
                have h4 : (2 * D) * (2 * D) = 4 * (D * D) := by
                  rw [Nat.mul_assoc 2 D (2 * D), Nat.mul_left_comm D 2 D, ← Nat.mul_assoc 2 2 (D * D)]
                rw [h4, ← Nat.mul_assoc 64 4]
              rw [heq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h64p.2), Q.mul_comm ((1 : Q) / _),
                  Q.mul_assoc, Q.div_mul_cancel (Ne.symm h4D2p.2), Q.mul_one]
            have hd := congrArg (· / Q.ofNat (256 * (D * D))) hm
            rwa [Q.mul_div_cancel (Ne.symm h256p.2)] at hd
          rwa [hrw'] at hdiv
        exact Q.le_trans h1 h2
      exact Q.le_trans htail_le_KM hKM_le_b2
    -- Add `hsum_abs` and `hsum_F_ge` → `∑_{c, t} (|F c t| + F c t) ≥ beta^2 * L / 64`!
    have hsum_pos_F : (beta * beta) * Q.ofNat L / Q.ofNat 64 ≤
                      Q.qSum d (fun c => Q.qSum Q0 (fun t => qAbs (F c t) + F c t)) := by
      have hadd := Q.add_le_add hsum_abs hsum_F_ge
      have hR : Q.qSum d (fun c => Q.qSum Q0 (fun t => qAbs (F c t))) +
                Q.qSum d (fun c => Q.qSum Q0 (fun t => F c t)) =
                Q.qSum d (fun c => Q.qSum Q0 (fun t => qAbs (F c t) + F c t)) := by
        rw [← Q.qSum_add]; exact Q.qSum_congr (fun c _ => (Q.qSum_add Q0 _ _).symm)
      have hL : (beta * beta) * Q.ofNat L / Q.ofNat 32 + -((beta * beta) * Q.ofNat L / Q.ofNat 64) =
                (beta * beta) * Q.ofNat L / Q.ofNat 64 := by
        have h64p : (0 : Q) < Q.ofNat 64 := Q.ofNat_pos (a := 64) (by omega)
        have h32p : (0 : Q) < Q.ofNat 32 := Q.ofNat_pos (a := 32) (by omega)
        have hsplit : (beta * beta) * Q.ofNat L / Q.ofNat 32 =
                      (beta * beta) * Q.ofNat L / Q.ofNat 64 + (beta * beta) * Q.ofNat L / Q.ofNat 64 := by
          rw [q_add_div]
          have hm : ((beta * beta) * Q.ofNat L / Q.ofNat 32) * Q.ofNat 64 =
                    (beta * beta) * Q.ofNat L + (beta * beta) * Q.ofNat L := by
            have h64eq : Q.ofNat 64 = Q.ofNat 32 * Q.ofNat 2 := (Q.ofNat_mul 32 2).symm
            rw [h64eq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h32p.2), Q.ofNat_two, Q.left_distrib, Q.mul_one]
          have hd := congrArg (· / Q.ofNat 64) hm
          rwa [Q.mul_div_cancel (Ne.symm h64p.2)] at hd
        rw [hsplit, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rwa [hL, hR] at hadd
    -- Average over `(c, t)` (`d * Q0 ≤ 3 * L / M` pairs) to pick `(c0, t0)` with `|F c0 t0| + F c0 t0 ≥ beta^2 * M / 192`!
    have havg_bound : Q.ofNat d * (Q.ofNat Q0 * ((beta * beta) * Q.ofNat M / Q.ofNat 192)) ≤
                      (beta * beta) * Q.ofNat L / Q.ofNat 64 := by
      have h64p : (0 : Q) < Q.ofNat 64 := Q.ofNat_pos (a := 64) (by omega)
      have h192p : (0 : Q) < Q.ofNat 192 := Q.ofNat_pos (a := 192) (by omega)
      have h1 : Q.ofNat d * (Q.ofNat Q0 * ((beta * beta) * Q.ofNat M / Q.ofNat 192)) =
                ((beta * beta) * Q.ofNat N') / Q.ofNat 192 := by
        change Q.ofNat d * (Q.ofNat Q0 * (((beta * beta) * Q.ofNat M) * Q.inv _)) = ((beta * beta) * Q.ofNat N') * Q.inv _
        rw [← Q.mul_assoc (Q.ofNat Q0), ← Q.mul_assoc (Q.ofNat d)]
        congr 1
        rw [← Q.mul_assoc (Q.ofNat d) (Q.ofNat Q0), ← Q.mul_assoc (Q.ofNat d * Q.ofNat Q0),
            Q.mul_comm (Q.ofNat d * Q.ofNat Q0) (beta * beta), Q.mul_assoc (beta * beta),
            ← Q.ofNat_mul, ← Q.ofNat_mul]
        congr 2
        dsimp only [N']
        rw [Nat.mul_comm d Q0, Nat.mul_assoc Q0 d M]
      rw [h1]
      have h2 : ((beta * beta) * Q.ofNat N') / Q.ofNat 192 ≤ ((beta * beta) * Q.ofNat (3 * L)) / Q.ofNat 192 :=
        Q.div_le_div_of_nonneg_right
          (Q.mul_le_mul_of_nonneg_left (Q.ofNat_le_ofNat hN'_le) (Q.mul_nonneg hbeta_nn hbeta_nn)) h192p
      have h3 : ((beta * beta) * Q.ofNat (3 * L)) / Q.ofNat 192 = (beta * beta) * Q.ofNat L / Q.ofNat 64 := by
        have hm : (((beta * beta) * Q.ofNat (3 * L)) / Q.ofNat 192) * Q.ofNat 64 * Q.ofNat 3 =
                  ((beta * beta) * Q.ofNat L) * Q.ofNat 3 := by
          have h192eq : Q.ofNat 192 = Q.ofNat 64 * Q.ofNat 3 := (Q.ofNat_mul 64 3).symm
          rw [Q.mul_assoc, ← h192eq, Q.div_mul_cancel (Ne.symm h192p.2), Q.ofNat_mul 3 L, Q.mul_comm (Q.ofNat 3), ← Q.mul_assoc]
        have h3p : (0 : Q) < Q.ofNat 3 := Q.ofNat_pos (a := 3) (by omega)
        have h192' : (((beta * beta) * Q.ofNat (3 * L)) / Q.ofNat 192) * Q.ofNat 64 = (beta * beta) * Q.ofNat L := by
          have hd := congrArg (· / Q.ofNat 3) hm
          rwa [Q.mul_div_cancel (Ne.symm h3p.2), Q.mul_div_cancel (Ne.symm h3p.2)] at hd
        have hd := congrArg (· / Q.ofNat 64) h192'
        rwa [Q.mul_div_cancel (Ne.symm h64p.2)] at hd
      rwa [h3] at h2
    obtain ⟨c0, hc0, hc0_ge⟩ := qSum_exists_ge_avg (by omega : 0 < d)
      (fun c => Q.qSum Q0 (fun t => qAbs (F c t) + F c t))
      (Q.ofNat Q0 * ((beta * beta) * Q.ofNat M / Q.ofNat 192))
      (Q.le_trans havg_bound hsum_pos_F)
    obtain ⟨t0, ht0, ht0_ge⟩ := qSum_exists_ge_avg (by omega : 0 < Q0)
      (fun t => qAbs (F c0 t) + F c0 t)
      ((beta * beta) * Q.ofNat M / Q.ofNat 192)
      hc0_ge
    -- Since `qAbs (F c0 t0) + F c0 t0 ≥ beta^2 * M / 192 > 0`, deduce `F c0 t0 ≥ beta^2 * M / 384`!
    have hFc0_ge : (beta * beta) * Q.ofNat M / Q.ofNat 384 ≤ F c0 t0 := by
      have hbeta_pos : (0 : Q) < beta := Q.lt_of_lt_of_le (q_div_pos (Q.ofNat_pos (a := 3) (by omega)) h4D_qpos) hbeta_ge_34D
      have hrhs_pos : (0 : Q) < (beta * beta) * Q.ofNat M / Q.ofNat 192 :=
        q_div_pos (Q.mul_pos (Q.mul_pos hbeta_pos hbeta_pos) (Q.ofNat_pos (by omega))) (Q.ofNat_pos (a := 192) (by omega))
      have hpos_sum : (0 : Q) < qAbs (F c0 t0) + F c0 t0 := Q.lt_of_lt_of_le hrhs_pos ht0_ge
      rw [qAbs_add_self] at ht0_ge hpos_sum
      by_cases hnn : (0 : Q) ≤ F c0 t0
      · simp only [hnn, ↓reduceIte] at ht0_ge
        have h2p : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (a := 2) (by omega)
        have hdiv := Q.div_le_div_of_nonneg_right ht0_ge h2p
        rw [Q.mul_comm (Q.ofNat 2), Q.mul_div_cancel (Ne.symm h2p.2)] at hdiv
        have h384eq : ((beta * beta) * Q.ofNat M / Q.ofNat 192) / Q.ofNat 2 =
                      (beta * beta) * Q.ofNat M / Q.ofNat 384 := by
          have h192p : (0 : Q) < Q.ofNat 192 := Q.ofNat_pos (a := 192) (by omega)
          have h384p : (0 : Q) < Q.ofNat 384 := Q.ofNat_pos (a := 384) (by omega)
          have hm : (((beta * beta) * Q.ofNat M / Q.ofNat 192) / Q.ofNat 2) * Q.ofNat 384 =
                    (beta * beta) * Q.ofNat M := by
            have heq : Q.ofNat 384 = Q.ofNat 2 * Q.ofNat 192 := (Q.ofNat_mul 2 192).symm
            rw [heq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h2p.2), Q.div_mul_cancel (Ne.symm h192p.2)]
          have hd := congrArg (· / Q.ofNat 384) hm
          rwa [Q.mul_div_cancel (Ne.symm h384p.2)] at hd
        rwa [h384eq] at hdiv
      · simp only [hnn, ↓reduceIte] at hpos_sum
        exact absurd hpos_sum (fun h => h.2 rfl)
    -- Witness progression `a' = c0 + t0 * M * d`, step `d`, length `M`!
    let a' := c0 + t0 * M * d
    have hprog_bound : ∀ j, j < M → a' + j * d < N := by
      intro j hj
      have h1 : a' + j * d = c0 + (t0 * M + j) * d := by dsimp only [a']; rw [Nat.add_mul]; omega
      rw [h1]
      have h2 : t0 * M + j + 1 ≤ Q0 * M := by
        have : t0 + 1 ≤ Q0 := by omega
        have := Nat.mul_le_mul_right M this
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have h3 : (t0 * M + j) * d + d ≤ Q0 * M * d := by
        have := Nat.mul_le_mul_right d h2
        rwa [Nat.add_mul, Nat.one_mul] at this
      have h4 : Q0 * M * d = N' := by dsimp only [N']; rw [Nat.mul_comm d M, Nat.mul_assoc]
      omega
    refine ⟨M, a', d, hM_ge_Mtgt, hd1, hprog_bound, ?_⟩
    apply hdens_nat (by omega)
    -- Show `Q.ofNat (countIn M (fun j => A (a' + j * d))) / Q.ofNat M = beta + F c0 t0 / Q.ofNat M`!
    have hM_qpos : (0 : Q) < Q.ofNat M := Q.ofNat_pos (by omega)
    have hF_eval : F c0 t0 = Q.ofNat (countIn M (fun j => A (a' + j * d))) - Q.ofNat M * beta := by
      dsimp only [F, f]
      have h1 : Q.qSum M (fun j => (if A (c0 + (t0 * M + j) * d) then (1 : Q) else 0) - beta) =
                Q.qSum M (fun j => (if A (a' + j * d) then (1 : Q) else 0) + (-beta)) :=
        Q.qSum_congr (fun j _ => by
          have : c0 + (t0 * M + j) * d = a' + j * d := by dsimp only [a']; rw [Nat.add_mul]; omega
          rw [this, Q.sub_eq_add_neg])
      rw [h1, Q.qSum_add, qSum_indicator, Q.qSum_const, Q.mul_neg, ← Q.sub_eq_add_neg]
    have hdens_eq : Q.ofNat (countIn M (fun j => A (a' + j * d))) / Q.ofNat M =
                    beta + F c0 t0 / Q.ofNat M := by
      have hm : (beta + F c0 t0 / Q.ofNat M) * Q.ofNat M = Q.ofNat (countIn M (fun j => A (a' + j * d))) := by
        rw [Q.right_distrib, Q.div_mul_cancel (Ne.symm hM_qpos.2), hF_eval, Q.mul_comm beta,
            Q.sub_eq_add_neg, Q.add_comm (Q.ofNat (countIn M _)), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have hd := congrArg (· / Q.ofNat M) hm
      rw [Q.mul_div_cancel (Ne.symm hM_qpos.2)] at hd
      exact hd.symm
    rw [hdens_eq]
    -- Finally: `F c0 t0 / M ≥ beta^2 / 384 ≥ 3 / (2048 * D^2) ≥ 2 / S2048`,
    -- and `beta ≥ alpha - 1 / S2048`, so `beta + F c0 t0 / M ≥ alpha + 1 / S2048`!!
    have hFM_ge : (beta * beta) / Q.ofNat 384 ≤ F c0 t0 / Q.ofNat M := by
      have hdiv := Q.div_le_div_of_nonneg_right hFc0_ge hM_qpos
      have h384p : (0 : Q) < Q.ofNat 384 := Q.ofNat_pos (a := 384) (by omega)
      have hrw : ((beta * beta) * Q.ofNat M / Q.ofNat 384) / Q.ofNat M = (beta * beta) / Q.ofNat 384 := by
        have hm : (((beta * beta) * Q.ofNat M / Q.ofNat 384) / Q.ofNat M) * Q.ofNat 384 * Q.ofNat M =
                  (beta * beta) * Q.ofNat M := by
          rw [Q.mul_assoc, Q.mul_comm (Q.ofNat 384), ← Q.mul_assoc,
              Q.div_mul_cancel (Ne.symm hM_qpos.2), Q.div_mul_cancel (Ne.symm h384p.2)]
        have hd1' := congrArg (· / Q.ofNat M) hm
        rw [Q.mul_div_cancel (Ne.symm hM_qpos.2), Q.mul_div_cancel (Ne.symm hM_qpos.2)] at hd1'
        have hd2' := congrArg (· / Q.ofNat 384) hd1'
        rwa [Q.mul_div_cancel (Ne.symm h384p.2)] at hd2'
      rwa [hrw] at hdiv
    have hb2_ge : Q.ofNat 2 / Q.ofNat S2048 ≤ (beta * beta) / Q.ofNat 384 := by
      have h384p : (0 : Q) < Q.ofNat 384 := Q.ofNat_pos (a := 384) (by omega)
      have h1 := q_sq_le_sq_of_nonneg (q_div_nonneg (Q.ofNat_nonneg 3) h4D_qpos) hbeta_ge_34D
      rw [q_div_mul_div (Q.ofNat 3) (Q.ofNat (4 * D)) (Q.ofNat 3) (Q.ofNat (4 * D))
            (Ne.symm h4D_qpos.2) (Ne.symm h4D_qpos.2), ← Q.ofNat_mul, ← Q.ofNat_mul] at h1
      have h2 := Q.div_le_div_of_nonneg_right h1 h384p
      have h16D2p : (0 : Q) < Q.ofNat ((4 * D) * (4 * D)) := Q.ofNat_pos (Nat.mul_pos (by omega) (by omega))
      have h3 : Q.ofNat 2 / Q.ofNat S2048 ≤ (Q.ofNat (3 * 3) / Q.ofNat ((4 * D) * (4 * D))) / Q.ofNat 384 := by
        have h6144p : (0 : Q) < Q.ofNat (6144 * D * D) :=
          Q.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        have hrw' : (Q.ofNat (3 * 3) / Q.ofNat ((4 * D) * (4 * D))) / Q.ofNat 384 =
                    Q.ofNat 9 / Q.ofNat (6144 * D * D) := by
          have hm : ((Q.ofNat 9 / Q.ofNat ((4 * D) * (4 * D))) / Q.ofNat 384) * Q.ofNat (6144 * D * D) = Q.ofNat 9 := by
            have heq : Q.ofNat (6144 * D * D) = Q.ofNat 384 * Q.ofNat ((4 * D) * (4 * D)) := by
              rw [← Q.ofNat_mul]; congr 1
              have h4 : (4 * D) * (4 * D) = 16 * (D * D) := by
                rw [Nat.mul_assoc 4 D (4 * D), Nat.mul_left_comm D 4 D, ← Nat.mul_assoc 4 4 (D * D)]
              rw [h4, ← Nat.mul_assoc 384 16, Nat.mul_assoc 6144 D D]
            rw [heq, ← Q.mul_assoc, Q.div_mul_cancel (Ne.symm h384p.2), Q.div_mul_cancel (Ne.symm h16D2p.2)]
          have hd := congrArg (· / Q.ofNat (6144 * D * D)) hm
          rwa [Q.mul_div_cancel (Ne.symm h6144p.2)] at hd
        rw [hrw', q_div_le_iff hS_pos]
        have hm1 : (Q.ofNat 9 / Q.ofNat (6144 * D * D)) * Q.ofNat S2048 = Q.ofNat (9 * S2048) / Q.ofNat (6144 * D * D) := by
          change (Q.ofNat 9 * Q.inv _) * _ = Q.ofNat _ * Q.inv _
          rw [Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc, ← Q.ofNat_mul]
        rw [hm1, q_le_div_iff h6144p, ← Q.ofNat_mul]
        apply Q.ofNat_le_ofNat
        dsimp only [S2048]
        have hL : 2 * (6144 * D * D) = 12288 * (D * D) := by
          rw [Nat.mul_assoc 6144 D D, ← Nat.mul_assoc 2 6144]
        have hR : 9 * (2048 * D * D) = 18432 * (D * D) := by
          rw [Nat.mul_assoc 2048 D D, ← Nat.mul_assoc 9 2048]
        rw [hL, hR]; exact Nat.mul_le_mul_right (D * D) (by omega)
      exact Q.le_trans h3 h2
    have hadd := Q.add_le_add hbeta_ge_alpha (Q.le_trans hb2_ge hFM_ge)
    have hLHS : (alpha - (1 : Q) / Q.ofNat S2048) + Q.ofNat 2 / Q.ofNat S2048 =
                alpha + (1 : Q) / Q.ofNat S2048 := by
      rw [Q.sub_eq_add_neg, Q.add_assoc]; congr 1
      have h21 : Q.ofNat 2 / Q.ofNat S2048 = (1 : Q) / Q.ofNat S2048 + (1 : Q) / Q.ofNat S2048 := by
        rw [q_add_div, ← Q.ofNat_two]
      rw [h21, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
    rwa [hLHS] at hadd

/-- Iterated density increment across `rem` steps: boosts density from `k / (2048 D^2)` to `(k + rem) / (2048 D^2)`. -/
theorem roth_density_increment_iter (D : Nat) (hD : 2 ≤ D) :
    ∀ (rem M_tgt N k : Nat) (A : Nat → Bool),
      iterStepBound D rem M_tgt ≤ N →
      ThreeAPFree N A →
      2048 * D ≤ k →
      k * N ≤ (2048 * D * D) * countIn N A →
      ∃ M : Nat, ∃ B : Nat → Bool, M_tgt ≤ M ∧ ThreeAPFree M B ∧
        (k + rem) * M ≤ (2048 * D * D) * countIn M B := by
  intro rem
  induction rem with
  | zero =>
    intro M_tgt N k A hN hfree _ hdens
    exact ⟨N, A, hN, hfree, by simpa using hdens⟩
  | succ rem ih =>
    intro M_tgt N k A hN hfree hk hdens
    unfold iterStepBound at hN
    obtain ⟨M, a, d, hM_ge, hd1, hbound, hdens'⟩ :=
      roth_density_increment_step hD hN hfree hk hdens
    have hfree' : ThreeAPFree M (fun j => A (a + j * d)) :=
      threeAPFree_subprog hfree (by omega) hbound
    obtain ⟨M2, B2, hM2, hfree2, hdens2⟩ :=
      ih M_tgt M (k + 1) (fun j => A (a + j * d)) hM_ge hfree' (by omega) hdens'
    refine ⟨M2, B2, hM2, hfree2, ?_⟩
    rwa [show k + (rem + 1) = k + 1 + rem by omega]

/-- **CROWN THEOREM 1 — Zero-Mathlib Unconditional Quantitative Integer Roth's Theorem (1953):**
    For EVERY `D ≥ 1`, EVERY `N ≥ rothN0 D`, and EVERY 3-AP-free subset `A ⊆ [0, N)`,
    `D * |A| < N` (`r_3(N) = O(N / log log N)` via `rothN0_double_exp_upper` below).
    Proved from bare Lean 4 core with ZERO Mathlib, ZERO real numbers, ZERO trigonometry. -/
theorem roth_1953_integer_effective_quantitative :
    ∀ (D : Nat), 1 ≤ D →
      ∀ (N : Nat) (A : Nat → Bool), rothN0 D ≤ N → ThreeAPFree N A →
        D * countIn N A < N := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD1 N A hN hfree
    by_cases hD_eq1 : D = 1
    · subst hD_eq1
      unfold rothN0 at hN
      rw [Nat.one_mul]
      cases Nat.lt_or_ge (countIn N A) N with
      | inl hlt => exact hlt
      | inr hge => exact absurd hfree (not_threeAPFree_of_full hN hge)
    · have hD2 : 2 ≤ D := by omega
      let D' := (D + 1) / 2
      have hD'_lt : D' < D := by dsimp only [D']; omega
      have hD'_ge1 : 1 ≤ D' := by dsimp only [D']; omega
      have hN_unfold : iterStepBound D (2048 * D) (rothN0 D') ≤ N := by
        cases D with
        | zero => omega
        | succ d1 =>
          cases d1 with
          | zero => omega
          | succ d2 => unfold rothN0 at hN; exact hN
      cases Nat.lt_or_ge (D * countIn N A) N with
      | inl hlt => exact hlt
      | inr hge =>
        exfalso
        have hdens0 : (2048 * D) * N ≤ (2048 * D * D) * countIn N A := by
          rw [Nat.mul_assoc (2048 * D) D (countIn N A)]
          exact Nat.mul_le_mul_left (2048 * D) hge
        obtain ⟨M, B, hM_ge, hfreeB, hdensB⟩ :=
          roth_density_increment_iter D hD2 (2048 * D) (rothN0 D') N (2048 * D) A
            hN_unfold hfree (Nat.le_refl _) hdens0
        -- Now `(4096 * D) * M ≤ (2048 * D * D) * |B| ⇒ 2 * M ≤ D * |B| ⇒ M ≤ D' * |B|`!
        have h2M : 2 * M ≤ D * countIn M B := by
          have h1 : (2048 * D) * (2 * M) ≤ (2048 * D) * (D * countIn M B) := by
            have hL : (2048 * D) * (2 * M) = (2048 * D + 2048 * D) * M := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2048 * D) 2, Nat.two_mul]
            rw [hL, ← Nat.mul_assoc (2048 * D) D]
            exact hdensB
          exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos (by omega) (by omega))
        have hD'B : M ≤ D' * countIn M B := by
          have h2D' : D ≤ 2 * D' := by dsimp only [D']; omega
          have h1 : 2 * M ≤ 2 * (D' * countIn M B) := by
            rw [← Nat.mul_assoc]
            exact Nat.le_trans h2M (Nat.mul_le_mul_right (countIn M B) h2D')
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        have hcontra := ih D' hD'_lt hD'_ge1 M B hM_ge hfreeB
        omega

/-- **Quantitative Rate Certification (`r_3(N) = O(N / log log N)`):**
    For EVERY `D ≥ 1`, `rothN0 D ≤ 2 ^ (2 ^ (16384 * D))` — machine-checking that
    Crown 1 achieves the genuine double-exponential Roth (1953) rate (NOT tower-type!). -/
theorem rothN0_double_exp_upper :
    ∀ D : Nat, 1 ≤ D → rothN0 D ≤ 2 ^ (2 ^ (16384 * D)) := by
  -- Helper 1: `n ≤ 2^n` for all `n : Nat`.
  have hle_pow2 : ∀ n : Nat, n ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by omega)
      omega
  -- Helper 2: Single step bound `stepBound D m ≤ 2^(2^(s + 2))` whenever `D ≥ 2`, `m ≤ 2^(2^s)`, `38 + 4*D ≤ 2^s`!
  have hstep_exp : ∀ (D m s : Nat), 2 ≤ D → 1 ≤ m → m ≤ 2 ^ (2 ^ s) → 38 + 4 * D ≤ 2 ^ s →
      stepBound D m ≤ 2 ^ (2 ^ (s + 2)) := by
    intro D m s hD hm1 hm_le hs
    unfold stepBound
    -- `65536 * D^2 * (m + 1) + 1 ≤ 2^18 * D^2 * m`!
    have hinner : 65536 * D * D * (m + 1) + 1 ≤ 2 ^ 18 * (D * D) * m := by
      have hm2 : m + 1 ≤ 2 * m := by omega
      have h1 : 65536 * D * D * (m + 1) ≤ 65536 * (D * D) * (2 * m) := by
        rw [Nat.mul_assoc 65536 D D]; exact Nat.mul_le_mul_left _ hm2
      have h2 : 65536 * (D * D) * (2 * m) = 2 ^ 17 * (D * D) * m := by
        rw [← Nat.mul_assoc (65536 * (D * D)) 2 m, Nat.mul_right_comm 65536 (D * D) 2]
      have h3 : 1 ≤ 2 ^ 17 * (D * D) * m :=
        Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))) (by omega)
      have h4 : 2 ^ 17 * (D * D) * m + 2 ^ 17 * (D * D) * m = 2 ^ 18 * (D * D) * m := by
        rw [← Nat.two_mul, ← Nat.mul_assoc 2 (2 ^ 17 * (D * D)) m, ← Nat.mul_assoc 2 (2 ^ 17) (D * D)]
      omega
    have hsq : (65536 * D * D * (m + 1) + 1) ^ 2 ≤ (2 ^ 18 * (D * D) * m) ^ 2 :=
      Nat.pow_le_pow_left hinner 2
    have htail : 4096 * D * D + 12 ≤ (2 ^ 18 * (D * D) * m) ^ 2 := by
      have h1 : 4096 * D * D + 12 ≤ 2 ^ 18 * (D * D) * m := by
        have hDD : 4 ≤ D * D := Nat.mul_le_mul hD hD
        have h4096 : 4096 * (D * D) + 12 ≤ 2 ^ 18 * (D * D) := by omega
        have hmul : 2 ^ 18 * (D * D) ≤ 2 ^ 18 * (D * D) * m := Nat.le_mul_of_pos_right _ (by omega)
        rw [Nat.mul_assoc 4096 D D]; omega
      have h2 : 2 ^ 18 * (D * D) * m ≤ (2 ^ 18 * (D * D) * m) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))) (by omega))
      exact Nat.le_trans h1 h2
    have htot : 3 * (65536 * D * D * (m + 1) + 1) ^ 2 + 4096 * D * D + 12 ≤
                4 * (2 ^ 18 * (D * D) * m) ^ 2 := by omega
    have hpow_step : 4 * (2 ^ 18 * (D * D) * m) ^ 2 ≤ 2 ^ (38 + 4 * D + 2 * 2 ^ s) := by
      have hD2 : D ≤ 2 ^ D := hle_pow2 D
      have hD4 : (D * D) ^ 2 ≤ 2 ^ (4 * D) := by
        have h1 : D * D ≤ 2 ^ D * 2 ^ D := Nat.mul_le_mul hD2 hD2
        rw [← Nat.pow_add] at h1
        have h2 := Nat.pow_le_pow_left h1 2
        rw [← Nat.pow_mul, show (D + D) * 2 = 4 * D by omega] at h2
        exact h2
      have hm2 : m ^ 2 ≤ 2 ^ (2 * 2 ^ s) := by
        have h1 := Nat.pow_le_pow_left hm_le 2
        rwa [← Nat.pow_mul, Nat.mul_comm (2 ^ s) 2] at h1
      have hfac : 4 * (2 ^ 18 * (D * D) * m) ^ 2 = 2 ^ 38 * (D * D) ^ 2 * m ^ 2 := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc 4, ← Nat.mul_assoc 4]
      rw [hfac, Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 38) hD4) hm2
    have hexp_le : 38 + 4 * D + 2 * 2 ^ s ≤ 2 ^ (s + 2) := by
      have h4 : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [Nat.pow_add, Nat.mul_comm]
      omega
    exact Nat.le_trans htot (Nat.le_trans hpow_step (Nat.pow_le_pow_right (by omega) hexp_le))
  -- Helper 3: Iterated step bound `iterStepBound D k m ≤ 2^(2^(s + 2*k))`!
  have hiter_exp : ∀ (D k m s : Nat), 2 ≤ D → 1 ≤ m → m ≤ 2 ^ (2 ^ s) → 38 + 4 * D ≤ 2 ^ s →
      iterStepBound D k m ≤ 2 ^ (2 ^ (s + 2 * k)) := by
    intro D k
    induction k with
    | zero => intro m s _ _ hm _; exact hm
    | succ k ih =>
      intro m s hD hm1 hm hs
      unfold iterStepBound
      have hprev_ge1 : 1 ≤ iterStepBound D k m := by
        clear ih hm hs
        induction k with
        | zero => exact hm1
        | succ k' ih' => unfold iterStepBound stepBound; omega
      have hprev := ih m s hD hm1 hm hs
      have hs_ge : 38 + 4 * D ≤ 2 ^ (s + 2 * k) :=
        Nat.le_trans hs (Nat.pow_le_pow_right (by omega) (by omega))
      have hres := hstep_exp D (iterStepBound D k m) (s + 2 * k) hD hprev_ge1 hprev hs_ge
      rwa [show s + 2 * k + 2 = s + 2 * (k + 1) by omega] at hres
  -- Strong induction on `D ≥ 1`!
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD1
    by_cases hD_eq1 : D = 1
    · have hN1 : rothN0 D = 3 := by rw [hD_eq1]; unfold rothN0; rfl
      rw [hN1]
      have h1 : 2 ≤ 2 ^ (16384 * D) :=
        Nat.le_trans (by omega : 2 ≤ 16384 * D) (hle_pow2 (16384 * D))
      have h2 : 3 ≤ 2 ^ 2 := by decide
      exact Nat.le_trans h2 (Nat.pow_le_pow_right Nat.zero_lt_two h1)
    · have hD2 : 2 ≤ D := by omega
      let D' := (D + 1) / 2
      have hD'_lt : D' < D := by dsimp only [D']; omega
      have hD'_ge1 : 1 ≤ D' := by dsimp only [D']; omega
      have hIH := ih D' hD'_lt hD'_ge1
      have hN_eq : rothN0 D = iterStepBound D (2048 * D) (rothN0 D') := by
        cases D with
        | zero => omega
        | succ d1 =>
          cases d1 with
          | zero => omega
          | succ d2 => conv => lhs; unfold rothN0
      rw [hN_eq]
      have hs : 38 + 4 * D ≤ 2 ^ (16384 * D') := by
        have h1 : 38 + 4 * D ≤ 16384 * D' := by dsimp only [D']; omega
        exact Nat.le_trans h1 (hle_pow2 (16384 * D'))
      have hbound := hiter_exp D (2048 * D) (rothN0 D') (16384 * D') hD2
        (Nat.le_trans (by omega : 1 ≤ 3) (rothN0_ge_three D')) hIH hs
      have hexp : 16384 * D' + 2 * (2048 * D) ≤ 16384 * D := by dsimp only [D']; omega
      exact Nat.le_trans hbound (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hexp))

/-! ## Section 6: Crown Theorem 2 — Quantitative Integer Varnavides Supersaturation (1959) -/

/-- Exact count of non-trivial 3-APs `(a, a + s, a + 2*s)` with `1 ≤ s` and `a + 2*s < N` inside `A`. -/
def countNonTrivial3AP (N : Nat) (A : Nat → Bool) : Nat :=
  let rec sumA : Nat → Nat
    | 0 => 0
    | a + 1 =>
      sumA a +
        let rec sumS : Nat → Nat
          | 0 => 0
          | s + 1 =>
            sumS s + if 1 ≤ s + 1 ∧ a + 2 * (s + 1) < N ∧ A a ∧ A (a + (s + 1)) ∧ A (a + 2 * (s + 1)) then 1 else 0
        sumS N
  sumA N

/-- Clean double-sum helper over `Nat` matching `countNonTrivial3AP`. -/
def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

theorem natSum_le_natSum {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    natSum n f ≤ natSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold natSum
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem natSum_const (n c : Nat) : natSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => unfold natSum; rw [ih, Nat.add_mul, Nat.one_mul]

theorem natSum_zero (f : Nat → Nat) : natSum 0 f = 0 := rfl
theorem natSum_succ (n : Nat) (f : Nat → Nat) : natSum (n + 1) f = natSum n f + f n := rfl

theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natSum_succ, natSum_succ, natSum_succ, ih]; omega

theorem natSum_mul_left (n c : Nat) (f : Nat → Nat) :
    natSum n (fun i => c * f i) = c * natSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natSum_succ, natSum_succ, ih, Nat.mul_add]

theorem natSum_swap (m n : Nat) (f : Nat → Nat → Nat) :
    natSum m (fun i => natSum n (fun j => f i j)) =
    natSum n (fun j => natSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [natSum_zero]
    induction n with
    | zero => rfl
    | succ n ih => rw [natSum_succ, ← ih, natSum_zero]
  | succ m ih =>
    rw [natSum_succ, ih, ← natSum_add]
    clear ih; induction n with
    | zero => rfl
    | succ n ih2 => rw [natSum_succ, natSum_succ, ih2, natSum_succ]

/-- Explicit double-sum form of non-trivial 3-AP count on `[0, N)`:
    `#{ (a, s) ∈ [0, N) × [1, N) : a + 2*s < N ∧ A a ∧ A (a + s) ∧ A (a + 2*s) }`. -/
def count3AP (N : Nat) (A : Nat → Bool) : Nat :=
  natSum N (fun a => natSum N (fun s =>
    if 1 ≤ s ∧ a + 2 * s < N ∧ A a = true ∧ A (a + s) = true ∧ A (a + 2 * s) = true then 1 else 0))

/-- **CROWN THEOREM 2 — Quantitative Integer Varnavides Supersaturation (1959):**
    For EVERY `D ≥ 1`, EVERY `N ≥ 8 * D * rothN0 (2 * D)`, and EVERY subset `A ⊆ [0, N)`
    with density `≥ 1 / D` (`N ≤ D * |A|`), the number of non-trivial 3-APs inside `A` satisfies
    `N^2 ≤ 64 * D^2 * (rothN0 (2 * D))^3 * count3AP N A`! -/
theorem varnavides_integer_3ap_supersaturation (D N : Nat) (A : Nat → Bool)
    (hD : 1 ≤ D) (hN : 8 * D * rothN0 (2 * D) ≤ N) (hdens : N ≤ D * countIn N A) :
    N * N ≤ 64 * (D * D) * (rothN0 (2 * D) ^ 3) * count3AP N A := by
  let M := rothN0 (2 * D)
  have hM3 : 3 ≤ M := rothN0_ge_three (2 * D)
  let Q := N / (8 * D * M)
  have h8DM_pos : 0 < 8 * D * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hQ_pos : 1 ≤ Q := (Nat.le_div_iff_mul_le h8DM_pos).mpr (by rw [Nat.one_mul]; exact hN)
  -- Helper: `2 * (8 * D * M) * Q ≥ N` because `Q ≥ 1 ⇒ 2 * Q ≥ Q + 1 > N / (8DM)`!
  have h2Q : N ≤ 16 * D * M * Q := by
    have hdiv := Nat.div_add_mod N (8 * D * M)
    have hmod := Nat.mod_lt N h8DM_pos
    have h1 : N < (8 * D * M) * (Q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      dsimp only [Q]; omega
    have h2 : Q + 1 ≤ 2 * Q := by omega
    have h3 : (8 * D * M) * (2 * Q) = 16 * D * M * Q := by
      rw [← Nat.mul_assoc (8 * D * M) 2 Q, Nat.mul_comm (8 * D * M) 2,
          ← Nat.mul_assoc 2 (8 * D) M, ← Nat.mul_assoc 2 8 D]
    have := Nat.le_trans (Nat.le_of_lt h1) (Nat.mul_le_mul_left (8 * D * M) h2)
    rwa [h3] at this
  -- For each step `d ∈ [1, Q]`, count how many starting positions `x < N - (M - 1) * d` are "rich"
  -- (`M ≤ 2 * D * countIn M (fun j => A (x + j * d))`)!
  let isRich : Nat → Nat → Bool := fun d x =>
    decide (x + (M - 1) * d < N ∧ M ≤ 2 * D * countIn M (fun j => A (x + j * d)))
  -- Step 1: For EVERY `d ∈ [1, Q]`, `N ≤ 4 * D * natSum N (fun x => if isRich d x then 1 else 0)`!
  have hrich_lower : ∀ d : Nat, 1 ≤ d → d ≤ Q →
      N ≤ 4 * D * natSum N (fun x => if isRich d x then 1 else 0) := by
    intro d hd1 hdQ
    let span := (M - 1) * d
    have h2span : 4 * D * (2 * span) ≤ N := by
      have h1 : 2 * span ≤ 2 * M * Q := by
        dsimp only [span]
        have : (M - 1) * d ≤ M * Q := Nat.mul_le_mul (by omega) hdQ
        rw [Nat.mul_assoc 2 M Q]; exact Nat.mul_le_mul_left 2 this
      have h2 : 4 * D * (2 * M * Q) = 8 * D * M * Q := by
        rw [Nat.mul_assoc 2 M Q, Nat.mul_left_comm (4 * D) 2 (M * Q),
            ← Nat.mul_assoc 2 (4 * D) (M * Q), ← Nat.mul_assoc 2 4 D,
            ← Nat.mul_assoc (2 * 4 * D) M Q]
      have h3 : 8 * D * M * Q ≤ N := Nat.mul_div_le N (8 * D * M)
      exact Nat.le_trans (Nat.mul_le_mul_left (4 * D) h1) (by rw [h2]; exact h3)
    -- Double-count `S = ∑_{x < N - span} |A ∩ P(x, d)|`!
    -- Lower bound: every `a ∈ A ∩ [span, N - span)` appears for ALL `j < M` (at `x = a - j * d < N - span`)!
    have hS_lower : M * (countIn N A - 2 * span) ≤
        natSum N (fun x => if x + span < N then countIn M (fun j => A (x + j * d)) else 0) := by
      -- Express `countIn M` as `natSum M (fun j => if A (x + j * d) then 1 else 0)` and swap!
      have hcnt_eq : ∀ f : Nat → Bool, ∀ n : Nat, countIn n f = natSum n (fun j => if f j then 1 else 0) := by
        intro f n; induction n with
        | zero => rfl
        | succ n ih => rw [countIn_succ]; unfold natSum; rw [ih]
      have h1 : natSum N (fun x => if x + span < N then countIn M (fun j => A (x + j * d)) else 0) =
                natSum M (fun j => natSum N (fun x => if x + span < N ∧ A (x + j * d) = true then 1 else 0)) := by
        rw [← natSum_swap]
        clear h2span
        have heq : ∀ x, (if x + span < N then countIn M (fun j => A (x + j * d)) else 0) =
                        natSum M (fun j => if x + span < N ∧ A (x + j * d) = true then 1 else 0) := by
          intro x
          by_cases hx : x + span < N
          · simp only [hx, true_and, ↓reduceIte, hcnt_eq]
          · simp only [hx, false_and, ↓reduceIte]
            rw [natSum_const, Nat.mul_zero]
        have hcon : ∀ (n : Nat) (f g : Nat → Nat), (∀ i, i < n → f i = g i) → natSum n f = natSum n g := by
          intro n f g h; induction n with
          | zero => rfl
          | succ n ih => unfold natSum; rw [ih (fun i hi => h i (by omega)), h n (by omega)]
        exact hcon N _ _ (fun x _ => heq x)
      rw [h1]
      -- For EACH `j < M`, `natSum N (fun x => if x + span < N ∧ A (x + j * d) then 1 else 0) ≥ countIn N A - 2 * span`!
      have hj_lower : ∀ j, j < M →
          countIn N A - 2 * span ≤ natSum N (fun x => if x + span < N ∧ A (x + j * d) = true then 1 else 0) := by
        intro j hj
        have hjd_le : j * d ≤ span := Nat.mul_le_mul_right d (by omega)
        -- Split `countIn N A` into `[0, span)` + `[span, N - span)` + `[N - span, N)`!
        by_cases h2s : 2 * span ≤ N
        · have hmid_le : countIn N A - 2 * span ≤ countIn (N - 2 * span) (fun t => A (span + t)) := by
            have hsp1 : N = span + ((N - 2 * span) + span) := by omega
            have hc := countIn_add span ((N - 2 * span) + span) A
            rw [← hsp1, countIn_add (N - 2 * span) span (fun t => A (span + t))] at hc
            have hle1 := countIn_le span A
            have hle3 := countIn_le span (fun t => A (span + (N - 2 * span + t)))
            omega
          -- Shift `t ∈ [0, N - 2*span)` to `x = (span - j * d) + t < N - span`!
          have hshift_eq : countIn (N - 2 * span) (fun t => A (span + t)) ≤
              natSum N (fun x => if x + span < N ∧ A (x + j * d) = true then 1 else 0) := by
            let off := span - j * d
            have hoff_add : off + (N - 2 * span) ≤ N := by dsimp only [off]; omega
            have hsub1 : natSum (N - 2 * span) (fun t => if (off + t) + span < N ∧ A ((off + t) + j * d) = true then 1 else 0) ≤
                         natSum N (fun x => if x + span < N ∧ A (x + j * d) = true then 1 else 0) := by
              -- Split `natSum N` into `[0, off)` + `[off, off + (N - 2*span))` + tail!
              have hsplit_nat : ∀ a b (f : Nat → Nat), natSum (a + b) f = natSum a f + natSum b (fun t => f (a + t)) := by
                intro a b f; induction b with
                | zero => rw [Nat.add_zero, natSum_zero, Nat.add_zero]
                | succ b ih => rw [← Nat.add_assoc, natSum_succ, natSum_succ, ih, Nat.add_assoc]
              have hN_sp : N = (off + (N - 2 * span)) + (N - (off + (N - 2 * span))) := by omega
              have h1' := hsplit_nat (off + (N - 2 * span)) (N - (off + (N - 2 * span)))
                (fun x => if x + span < N ∧ A (x + j * d) = true then 1 else 0)
              have h2' := hsplit_nat off (N - 2 * span)
                (fun x => if x + span < N ∧ A (x + j * d) = true then 1 else 0)
              rw [← hN_sp, h2'] at h1'
              omega
            have heq_t : countIn (N - 2 * span) (fun t => A (span + t)) =
                         natSum (N - 2 * span) (fun t => if (off + t) + span < N ∧ A ((off + t) + j * d) = true then 1 else 0) := by
              rw [hcnt_eq]
              have hcon : ∀ (n : Nat) (f g : Nat → Nat), (∀ i, i < n → f i = g i) → natSum n f = natSum n g := by
                intro n f g h; induction n with
                | zero => rfl
                | succ n ih => unfold natSum; rw [ih (fun i hi => h i (by omega)), h n (by omega)]
              refine hcon (N - 2 * span) _ _ (fun t ht => ?_)
              have hlt : (off + t) + span < N := by dsimp only [off]; omega
              have hidx : (off + t) + j * d = span + t := by dsimp only [off]; omega
              simp only [hlt, hidx, true_and]
            rw [heq_t]; exact hsub1
          exact Nat.le_trans hmid_le hshift_eq
        · have hleN := countIn_le N A; omega
      have hsum_j := natSum_le_natSum hj_lower
      rwa [natSum_const] at hsum_j
    -- Upper bound: `2 * D * S ≤ 2 * D * M * R_d + M * N`!
    have hS_upper :
        2 * D * natSum N (fun x => if x + span < N then countIn M (fun j => A (x + j * d)) else 0) ≤
        2 * D * M * natSum N (fun x => if isRich d x then 1 else 0) + M * N := by
      rw [← natSum_mul_left, ← natSum_mul_left]
      have hMN : M * N = natSum N (fun _ => M) := by rw [natSum_const, Nat.mul_comm]
      rw [hMN, ← natSum_add]
      refine natSum_le_natSum (fun x _ => ?_)
      by_cases hrich : isRich d x = true
      · simp only [hrich, ↓reduceIte, Nat.mul_one]
        by_cases hx : x + span < N
        · simp only [hx, ↓reduceIte]
          have hle := countIn_le M (fun j => A (x + j * d))
          have := Nat.mul_le_mul_left (2 * D) hle
          omega
        · simp only [hx, ↓reduceIte, Nat.mul_zero]; omega
      · rw [my_if_neg hrich, Nat.mul_zero, Nat.zero_add]
        by_cases hx : x + span < N
        · rw [my_if_pos hx]
          have hnot : ¬ (x + span < N ∧ M ≤ 2 * D * countIn M (fun j => A (x + j * d))) := by
            intro h; exact hrich (decide_eq_true h)
          omega
        · rw [my_if_neg hx, Nat.mul_zero]; omega
    -- Combine `hS_lower`, `hS_upper`, `hdens`, and `h2span`!
    -- `4 * D * (countIn N A - 2 * span) ≥ 4 * N - N = 3 * N`,
    -- while `4 * D * S ≤ 4 * D * M * R_d + 2 * M * N`, so `3 * M * N ≤ 4 * D * M * R_d + 2 * M * N ⇒ M * N ≤ 4 * D * M * R_d ⇒ N ≤ 4 * D * R_d`!
    have h3N : 3 * N ≤ 4 * D * (countIn N A - 2 * span) := by
      have h4A : 4 * N ≤ 4 * D * countIn N A := by
        rw [Nat.mul_assoc 4 D]; exact Nat.mul_le_mul_left 4 hdens
      rw [Nat.mul_sub]
      omega
    have h3MN : 3 * (M * N) ≤ 4 * D * M * natSum N (fun x => if isRich d x then 1 else 0) + 2 * (M * N) := by
      have h1 : 3 * (M * N) ≤ 4 * D * (M * (countIn N A - 2 * span)) := by
        rw [Nat.mul_left_comm (4 * D) M, Nat.mul_left_comm 3 M N]
        exact Nat.mul_le_mul_left M h3N
      have h2 : 4 * D * (M * (countIn N A - 2 * span)) ≤
                4 * D * natSum N (fun x => if x + span < N then countIn M (fun j => A (x + j * d)) else 0) :=
        Nat.mul_le_mul_left (4 * D) hS_lower
      have h3 : 4 * D * natSum N (fun x => if x + span < N then countIn M (fun j => A (x + j * d)) else 0) ≤
                2 * (2 * D * M * natSum N (fun x => if isRich d x then 1 else 0) + M * N) := by
        rw [show 4 * D = 2 * (2 * D) by omega, Nat.mul_assoc 2 (2 * D)]
        exact Nat.mul_le_mul_left 2 hS_upper
      have h4 : 2 * (2 * D * M * natSum N (fun x => if isRich d x then 1 else 0) + M * N) =
                4 * D * M * natSum N (fun x => if isRich d x then 1 else 0) + 2 * (M * N) := by
        rw [Nat.mul_add, ← Nat.mul_assoc 2 (2 * D * M), ← Nat.mul_assoc 2 (2 * D), ← Nat.mul_assoc 2 2 D]
      exact Nat.le_trans h1 (Nat.le_trans h2 (by rw [← h4]; exact h3))
    have hMN_le : M * N ≤ M * (4 * D * natSum N (fun x => if isRich d x then 1 else 0)) := by
      rw [Nat.mul_left_comm M (4 * D), ← Nat.mul_assoc (4 * D) M]
      omega
    exact Nat.le_of_mul_le_mul_left hMN_le (by omega)
  -- Step 2: Every rich pair `(d, x)` (`1 ≤ d ≤ Q`) contains a non-trivial 3-AP inside `P(x, d)` by Crown 1!
  -- And every non-trivial 3-AP `(a, a + s, a + 2*s)` in `A` is counted by AT MOST `M * M` rich pairs `(d, x)`
  -- (choosing `r ∈ [1, M-1]` determines `d = s / r`, and `j ∈ [0, M-1]` determines `x = a - j * d`)!
  have hrich_to_3ap :
      natSum Q (fun d' => natSum N (fun x => if isRich (d' + 1) x then 1 else 0)) ≤
      (M * M) * count3AP N A := by
    -- Indicator `hits d x a s`: `(a, a+s, a+2s)` is a non-trivial 3-AP of `A` lying inside `P(x, d)`!
    let hits : Nat → Nat → Nat → Nat → Nat := fun d x a s =>
      if 1 ≤ s ∧ a + 2 * s < N ∧ A a = true ∧ A (a + s) = true ∧ A (a + 2 * s) = true ∧
         (∃ j r : Nat, 1 ≤ r ∧ j + 2 * r < M ∧ a = x + j * d ∧ s = r * d)
      then 1 else 0
    -- (2a) Every rich `(d' + 1, x)` has `∑_{a<N} ∑_{s<N} hits (d'+1) x a s ≥ 1`!
    have hge1 : ∀ d', d' < Q → ∀ x, x < N →
        (if isRich (d' + 1) x then 1 else 0) ≤
        natSum N (fun a => natSum N (fun s => hits (d' + 1) x a s)) := by
      intro d' _ x _
      by_cases hr : isRich (d' + 1) x = true
      · simp only [hr, ↓reduceIte]
        have hcond := of_decide_eq_true hr
        -- By Crown 1 applied to `B j = A (x + j * (d' + 1))` on `[0, M)` with `2 * D`:
        have hnotfree : ¬ ThreeAPFree M (fun j => A (x + j * (d' + 1))) := by
          intro hfreeB
          have hlt := roth_1953_integer_effective_quantitative (2 * D) (by omega) M
            (fun j => A (x + j * (d' + 1))) (Nat.le_refl M) hfreeB
          omega
        -- Unpack a non-trivial 3-AP `(j0, j1, j2)` in `B` (`j0 < j1 < j2 < M`, `j0 + j2 = 2 * j1`)!
        have hex : ∃ j r : Nat, 1 ≤ r ∧ j + 2 * r < M ∧
            A (x + j * (d' + 1)) = true ∧ A (x + (j + r) * (d' + 1)) = true ∧
            A (x + (j + 2 * r) * (d' + 1)) = true := by
          apply Classical.byContradiction
          intro hnone
          apply hnotfree
          intro u v w hu hv hw hAu hAv hAw huvw
          by_cases huv : u = v
          · exact huv
          · exfalso
            by_cases hlt : u < v
            · exact hnone ⟨u, v - u, by omega, by omega, hAu,
                by rwa [show u + (v - u) = v by omega],
                by rwa [show u + 2 * (v - u) = w by omega]⟩
            · exact hnone ⟨w, v - w, by omega, by omega, hAw,
                by rwa [show w + (v - w) = v by omega],
                by rwa [show w + 2 * (v - w) = u by omega]⟩
        obtain ⟨j0, r0, hr0, hjr, hA0, hA1, hA2⟩ := hex
        let a0 := x + j0 * (d' + 1)
        let s0 := r0 * (d' + 1)
        have ha0_lt : a0 < N := by
          have : j0 * (d' + 1) ≤ (M - 1) * (d' + 1) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [a0]; omega
        have hs0_lt : s0 < N := by
          have : (j0 + 2 * r0) * (d' + 1) ≤ (M - 1) * (d' + 1) := Nat.mul_le_mul_right _ (by omega)
          have : a0 + 2 * s0 = x + (j0 + 2 * r0) * (d' + 1) := by
            dsimp only [a0, s0]; rw [Nat.add_mul, Nat.mul_assoc 2 r0]; omega
          omega
        have hhit1 : hits (d' + 1) x a0 s0 = 1 := by
          dsimp only [hits]
          have h1 : 1 ≤ s0 := Nat.mul_pos (by omega) (by omega)
          have h2 : a0 + 2 * s0 < N := by
            have : (j0 + 2 * r0) * (d' + 1) ≤ (M - 1) * (d' + 1) := Nat.mul_le_mul_right _ (by omega)
            have : a0 + 2 * s0 = x + (j0 + 2 * r0) * (d' + 1) := by
              dsimp only [a0, s0]; rw [Nat.add_mul, Nat.mul_assoc 2 r0]; omega
            omega
          have h3 : A (a0 + s0) = true := by
            rwa [show a0 + s0 = x + (j0 + r0) * (d' + 1) by dsimp only [a0, s0]; rw [Nat.add_mul]; omega]
          have h4 : A (a0 + 2 * s0) = true := by
            rwa [show a0 + 2 * s0 = x + (j0 + 2 * r0) * (d' + 1) by dsimp only [a0, s0]; rw [Nat.add_mul, Nat.mul_assoc 2 r0]; omega]
          have hcond_all : 1 ≤ s0 ∧ a0 + 2 * s0 < N ∧ A a0 = true ∧ A (a0 + s0) = true ∧ A (a0 + 2 * s0) = true ∧
              (∃ j r, 1 ≤ r ∧ j + 2 * r < M ∧ a0 = x + j * (d' + 1) ∧ s0 = r * (d' + 1)) :=
            ⟨h1, h2, hA0, h3, h4, j0, r0, hr0, hjr, rfl, rfl⟩
          exact my_if_pos hcond_all
        -- `natSum` is at least any single term!
        have hsingle : ∀ (n i : Nat) (f : Nat → Nat), i < n → f i ≤ natSum n f := by
          intro n i f hi; induction n with
          | zero => omega
          | succ n ih =>
            rw [natSum_succ]
            by_cases hlt : i < n
            · have := ih hlt; omega
            · have heq : i = n := by omega
              subst heq; omega
        have hinner := hsingle N s0 (fun s => hits (d' + 1) x a0 s) hs0_lt
        have houter := hsingle N a0 (fun a => natSum N (fun s => hits (d' + 1) x a s)) ha0_lt
        omega
      · rw [my_if_neg hr]; exact Nat.zero_le _
    -- (2b) For EVERY `(a, s)`, `∑_{d'<Q} ∑_{x<N} hits (d'+1) x a s ≤ M * M * [valid 3-AP (a, s)]`!
    have hle_M2 : ∀ a, a < N → ∀ s, s < N →
        natSum Q (fun d' => natSum N (fun x => hits (d' + 1) x a s)) ≤
        (M * M) * (if 1 ≤ s ∧ a + 2 * s < N ∧ A a = true ∧ A (a + s) = true ∧ A (a + 2 * s) = true then 1 else 0) := by
      intro a _ s _
      by_cases hvalid : 1 ≤ s ∧ a + 2 * s < N ∧ A a = true ∧ A (a + s) = true ∧ A (a + 2 * s) = true
      · rw [my_if_pos hvalid, Nat.mul_one]
        -- Bound by `∑_{j < M} ∑_{r < M} [1 ≤ r ∧ r ∣ s ∧ ...]`!
        have hpt_le : ∀ d', d' < Q → ∀ x, x < N →
            hits (d' + 1) x a s ≤
            natSum M (fun j => natSum M (fun r =>
              if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0)) := by
          intro d' _ x _
          dsimp only [hits]
          by_cases hc : 1 ≤ s ∧ a + 2 * s < N ∧ A a = true ∧ A (a + s) = true ∧ A (a + 2 * s) = true ∧
                        (∃ j r, 1 ≤ r ∧ j + 2 * r < M ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1))
          · rw [my_if_pos hc]
            obtain ⟨j0, r0, hr0, hjr, ha_eq, hs_eq⟩ := hc.2.2.2.2.2
            have hsingle : ∀ (n i : Nat) (f : Nat → Nat), i < n → f i ≤ natSum n f := by
              intro n i f hi; induction n with
              | zero => omega
              | succ n ih =>
                rw [natSum_succ]
                by_cases hlt : i < n
                · have := ih hlt; omega
                · have heq : i = n := by omega
                  subst heq; omega
            have h1 := hsingle M r0 (fun r => if 1 ≤ r ∧ a = x + j0 * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0) (by omega)
            have h2 := hsingle M j0 (fun j => natSum M (fun r => if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0)) (by omega)
            have hval : (if 1 ≤ r0 ∧ a = x + j0 * (d' + 1) ∧ s = r0 * (d' + 1) then 1 else 0) = 1 :=
              my_if_pos ⟨hr0, ha_eq, hs_eq⟩
            omega
          · rw [my_if_neg hc]; exact Nat.zero_le _
        have hsum1 := natSum_le_natSum (fun d' hd' => natSum_le_natSum (fun x hx => hpt_le d' hd' x hx))
        -- Swap `(d', x)` inside `(j, r)`: for each fixed `(j, r)`, AT MOST ONE `(d', x)` satisfies `s = r*(d'+1) ∧ a = x + j*(d'+1)`!
        have hswap_all :
            natSum Q (fun d' => natSum N (fun x => natSum M (fun j => natSum M (fun r =>
              if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0)))) =
            natSum M (fun j => natSum M (fun r => natSum Q (fun d' => natSum N (fun x =>
              if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0)))) := by
          have hcon : ∀ (n : Nat) (f g : Nat → Nat), (∀ i, i < n → f i = g i) → natSum n f = natSum n g := by
            intro n f g h; induction n with
            | zero => rfl
            | succ n ih => unfold natSum; rw [ih (fun i hi => h i (by omega)), h n (by omega)]
          calc _ = natSum Q (fun d' => natSum M (fun j => natSum N (fun x => natSum M (fun r =>
                     if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0)))) :=
                   hcon Q _ _ (fun d' _ => natSum_swap N M _)
            _ = natSum M (fun j => natSum Q (fun d' => natSum N (fun x => natSum M (fun r =>
                     if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0)))) :=
                   natSum_swap Q M _
            _ = natSum M (fun j => natSum Q (fun d' => natSum M (fun r => natSum N (fun x =>
                     if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0)))) :=
                   hcon M _ _ (fun j _ => hcon Q _ _ (fun d' _ => natSum_swap N M _))
            _ = natSum M (fun j => natSum M (fun r => natSum Q (fun d' => natSum N (fun x =>
                     if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0)))) :=
                   hcon M _ _ (fun j _ => natSum_swap Q M _)
        rw [hswap_all] at hsum1
        -- Helper: any indicator sum where at most one index satisfies `P` is `≤ 1`!
        have huniq_le1 : ∀ (n : Nat) (P : Nat → Prop) [DecidablePred P],
            (∀ u v, u < n → v < n → P u → P v → u = v) →
            natSum n (fun i => if P i then 1 else 0) ≤ 1 := by
          intro n P _ huniq
          induction n with
          | zero => exact Nat.zero_le 1
          | succ n ih =>
            unfold natSum
            by_cases hPn : P n
            · simp only [hPn, ↓reduceIte]
              have hz : natSum n (fun i => if P i then 1 else 0) = 0 := by
                have hle0 : natSum n (fun i => if P i then 1 else 0) ≤ natSum n (fun _ => 0) :=
                  natSum_le_natSum (fun i hi => by
                    by_cases hPi : P i
                    · have := huniq i n (by omega) (by omega) hPi hPn; omega
                    · simp [hPi])
                rw [natSum_const, Nat.mul_zero] at hle0; omega
              omega
            · simp only [hPn, ↓reduceIte, Nat.add_zero]
              exact ih (fun u v hu hv => huniq u v (by omega) (by omega))
        have hjr_le1 : ∀ j, j < M → ∀ r, r < M →
            natSum Q (fun d' => natSum N (fun x =>
              if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0)) ≤ 1 := by
          intro j _ r _
          have hx_le : ∀ d', d' < Q →
              natSum N (fun x => if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0) ≤
              (if 1 ≤ r ∧ s = r * (d' + 1) then 1 else 0) := by
            intro d' _
            by_cases hsr : 1 ≤ r ∧ s = r * (d' + 1)
            · rw [my_if_pos hsr]
              exact huniq_le1 N (fun x => 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1))
                (fun u v _ _ hu hv => by omega)
            · rw [my_if_neg hsr]
              have hle0 : natSum N (fun x => if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0) ≤
                          natSum N (fun _ => 0) :=
                natSum_le_natSum (fun x _ => by
                  have hnot : ¬ (1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1)) := fun h => hsr ⟨h.1, h.2.2⟩
                  rw [my_if_neg hnot]; exact Nat.le_refl 0)
              rw [natSum_const, Nat.mul_zero] at hle0; exact hle0
          have h1 := natSum_le_natSum hx_le
          have h2 := huniq_le1 Q (fun d' => 1 ≤ r ∧ s = r * (d' + 1))
            (fun u v _ _ hu hv => by
              have heq : r * (u + 1) = r * (v + 1) := hu.2.symm.trans hv.2
              have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) heq
              omega)
          exact Nat.le_trans h1 h2
        have hM2_bound :
            natSum M (fun j => natSum M (fun r => natSum Q (fun d' => natSum N (fun x =>
              if 1 ≤ r ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1) then 1 else 0)))) ≤ M * M := by
          have h1 := natSum_le_natSum (fun j hj => natSum_le_natSum (fun r hr => hjr_le1 j hj r hr))
          have h2 : natSum M (fun _ => natSum M (fun _ => 1)) = M * M := by
            simp only [natSum_const, Nat.mul_one]
          rwa [h2] at h1
        exact Nat.le_trans hsum1 hM2_bound
      · rw [my_if_neg hvalid, Nat.mul_zero]
        have hle0 : natSum Q (fun d' => natSum N (fun x => hits (d' + 1) x a s)) ≤
                    natSum Q (fun _ => natSum N (fun _ => 0)) :=
          natSum_le_natSum (fun d' _ => natSum_le_natSum (fun x _ => by
            dsimp only [hits]
            have hnot : ¬ (1 ≤ s ∧ a + 2 * s < N ∧ A a = true ∧ A (a + s) = true ∧ A (a + 2 * s) = true ∧
                          (∃ j r, 1 ≤ r ∧ j + 2 * r < M ∧ a = x + j * (d' + 1) ∧ s = r * (d' + 1))) :=
              fun h => hvalid ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
            rw [my_if_neg hnot]; exact Nat.le_refl 0))
        simp only [natSum_const, Nat.mul_zero] at hle0
        exact hle0
    -- Combine (2a) and (2b) by swapping `(d', x)` and `(a, s)`!
    have hstep1 := natSum_le_natSum (fun d' hd' => natSum_le_natSum (fun x hx => hge1 d' hd' x hx))
    have hswap :
        natSum Q (fun d' => natSum N (fun x => natSum N (fun a => natSum N (fun s => hits (d' + 1) x a s)))) =
        natSum N (fun a => natSum N (fun s => natSum Q (fun d' => natSum N (fun x => hits (d' + 1) x a s)))) := by
      have hcon : ∀ (n : Nat) (f g : Nat → Nat), (∀ i, i < n → f i = g i) → natSum n f = natSum n g := by
        intro n f g h; induction n with
        | zero => rfl
        | succ n ih => unfold natSum; rw [ih (fun i hi => h i (by omega)), h n (by omega)]
      calc _ = natSum Q (fun d' => natSum N (fun a => natSum N (fun x => natSum N (fun s => hits (d' + 1) x a s)))) :=
               hcon Q _ _ (fun d' _ => natSum_swap N N _)
        _ = natSum N (fun a => natSum Q (fun d' => natSum N (fun x => natSum N (fun s => hits (d' + 1) x a s)))) :=
               natSum_swap Q N _
        _ = natSum N (fun a => natSum Q (fun d' => natSum N (fun s => natSum N (fun x => hits (d' + 1) x a s)))) :=
               hcon N _ _ (fun a _ => hcon Q _ _ (fun d' _ => natSum_swap N N _))
        _ = natSum N (fun a => natSum N (fun s => natSum Q (fun d' => natSum N (fun x => hits (d' + 1) x a s)))) :=
               hcon N _ _ (fun a _ => natSum_swap Q N _)
    rw [hswap] at hstep1
    have hstep2 := natSum_le_natSum (fun a ha => natSum_le_natSum (fun s hs => hle_M2 a ha s hs))
    have hfactor :
        natSum N (fun a => natSum N (fun s => (M * M) *
          (if 1 ≤ s ∧ a + 2 * s < N ∧ A a = true ∧ A (a + s) = true ∧ A (a + 2 * s) = true then 1 else 0))) =
        (M * M) * count3AP N A := by
      dsimp only [count3AP]
      rw [← natSum_mul_left]
      have hcon : ∀ (n : Nat) (f g : Nat → Nat), (∀ i, i < n → f i = g i) → natSum n f = natSum n g := by
        intro n f g h; induction n with
        | zero => rfl
        | succ n ih => unfold natSum; rw [ih (fun i hi => h i (by omega)), h n (by omega)]
      exact hcon N _ _ (fun a _ => natSum_mul_left N (M * M) _)
    rw [hfactor] at hstep2
    exact Nat.le_trans hstep1 hstep2
  -- Step 3: Put everything together!
  -- `Q * N ≤ 4 * D * ∑_{d'<Q} R_{d'+1} ≤ 4 * D * M^2 * count3AP N A`
  -- Multiply by `16 * D * M` and use `N ≤ 16 * D * M * Q` → `N^2 ≤ 64 * D^2 * M^3 * count3AP N A`!!
  have hQN : Q * N ≤ 4 * D * natSum Q (fun d' => natSum N (fun x => if isRich (d' + 1) x then 1 else 0)) := by
    rw [← natSum_mul_left]
    have h1 := natSum_le_natSum (n := Q) (fun d' hd' => hrich_lower (d' + 1) (by omega) (by omega))
    rwa [natSum_const] at h1
  have hcomb1 : Q * N ≤ 4 * D * ((M * M) * count3AP N A) :=
    Nat.le_trans hQN (Nat.mul_le_mul_left (4 * D) hrich_to_3ap)
  have hcomb2 : (16 * D * M) * (Q * N) ≤ (16 * D * M) * (4 * D * ((M * M) * count3AP N A)) :=
    Nat.mul_le_mul_left (16 * D * M) hcomb1
  have hL : N * N ≤ (16 * D * M) * (Q * N) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right N h2Q
  have hR : (16 * D * M) * (4 * D * ((M * M) * count3AP N A)) = 64 * (D * D) * (M ^ 3) * count3AP N A := by
    have hM3eq : M ^ 3 = M * (M * M) := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm (M * M) M]
    have h2 : (16 * D * M) * (4 * D) = 64 * (D * D) * M := by
      calc (16 * D * M) * (4 * D) = (16 * D) * (M * (4 * D)) := Nat.mul_assoc _ _ _
        _ = (16 * D) * ((4 * D) * M) := by rw [Nat.mul_comm M (4 * D)]
        _ = ((16 * D) * (4 * D)) * M := (Nat.mul_assoc _ _ _).symm
        _ = (64 * (D * D)) * M := by
            congr 1
            rw [Nat.mul_assoc 16 D (4 * D), Nat.mul_left_comm D 4 D, ← Nat.mul_assoc 16 4 (D * D)]
    rw [hM3eq]
    calc (16 * D * M) * (4 * D * (M * M * count3AP N A))
        = (16 * D * M) * ((4 * D) * (M * M)) * count3AP N A := by simp only [Nat.mul_assoc]
      _ = ((16 * D * M) * (4 * D)) * (M * M) * count3AP N A := by rw [← Nat.mul_assoc (16 * D * M)]
      _ = (64 * (D * D) * M) * (M * M) * count3AP N A := by rw [h2]
      _ = 64 * (D * D) * (M * (M * M)) * count3AP N A := by rw [Nat.mul_assoc (64 * (D * D)) M (M * M)]
  exact Nat.le_trans hL (by rw [← hR]; exact hcomb2)

end IntegerRoth
end Unexplored
