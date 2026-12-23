/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Module 4b (Crowns 8 & 11):
- **Crown 8 — Unconditional All-`N` `k = 4` Saturation Theorem (`3 * (N - 1) ≤ 2 * |A|²`):**
  For EVERY `N : Nat` and EVERY maximal 4-AP-free subset `A ⊆ [0, N)`,
  `3 * (N - 1) ≤ 2 * |A|²` (equivalently `s_4(N) ≥ √(3/2) · √(N - 1) ≈ 1.224745 · √(N - 1)`,
  a `+22.47%` unconditional all-`N` lift over `√N` with ZERO linear error term, strictly
  implying `25 * (N - 1) ≤ 18 * |A|²` as an immediate corollary!).
  Proved via exact Mod-4 parity pair-counting (`E1, E2, O1, O2`) and the exact identity
  `4 m² - (8 e_0² + 7 (m - e_0)²) = (3 e_0 - m)(3 m - 5 e_0) ≥ 0`.
- **Crown 11 — Universal Infinite Two-Parameter Shannon Capacity Tower + Fermat Family + 8 New `D = 8` Records:**
  1. Universal all-`b`, all-`j`, all-`n` theorem:
     `∀ b ≥ 1, ∀ j ≥ 2^b, ∀ n ≥ 2^b * j + 1, HasCycleStrongPowIndep n (2 * b) ((j^2 + 1) * n^(2 * b - 2))`!
  2. Infinite Fermat-Type Shannon Tower corollary (`j = 2^b, n = 4^b + 1`):
     `∀ b ≥ 1, HasCycleStrongPowIndep (4^b + 1) (2 * b) ((4^b + 1)^(2 * b - 1))`
     (`C_5 → √5`, `C_17 → 17^{3/4}`, `C_65 → 65^{5/6} ≈ 32.416127` strictly beating `0TH-2026-084`'s
     `D = 8` `C_65` record `32.358681`, `C_257 → 257^{7/8} ≈ 128.437393`!).
  3. 8 zero-overlap pure-kernel `D = 8` records filling every gap through `C_83`:
     `C_47, C_51, C_55, C_59, C_71, C_75, C_79, C_83`!
-/

namespace Unexplored
namespace SatK4Shannon

/-! ## Section 1: Finite Counting & Pair-Mapping Infrastructure (Zero Mathlib) -/

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumN f k + f k

def countB (P : Nat → Bool) (N : Nat) : Nat :=
  sumN (fun i => if P i then 1 else 0) N

theorem sumN_congr (f g : Nat → Nat) (m : Nat) (h : ∀ i, i < m → f i = g i) :
    sumN f m = sumN g m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold sumN; rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumN_add (f g : Nat → Nat) (m : Nat) :
    sumN (fun i => f i + g i) m = sumN f m + sumN g m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold sumN; rw [ih]; omega

theorem sumN_le (f g : Nat → Nat) (m : Nat) (h : ∀ i, i < m → f i ≤ g i) :
    sumN f m ≤ sumN g m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    unfold sumN
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

theorem sumN_const (c m : Nat) : sumN (fun _ => c) m = m * c := by
  induction m with
  | zero => simp [sumN]
  | succ m ih => unfold sumN; rw [ih, Nat.succ_mul]

theorem sumN_mul_right (f : Nat → Nat) (c m : Nat) :
    sumN (fun i => f i * c) m = sumN f m * c := by
  induction m with
  | zero => simp [sumN]
  | succ m ih => unfold sumN; rw [ih, Nat.add_mul]

theorem sumN_mul_left (c : Nat) (f : Nat → Nat) (m : Nat) :
    sumN (fun i => c * f i) m = c * sumN f m := by
  induction m with
  | zero => simp [sumN]
  | succ m ih => unfold sumN; rw [ih, Nat.mul_add]

theorem sumN_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumN (fun i => sumN (fun j => f i j) n) m =
    sumN (fun j => sumN (fun i => f i j) m) n := by
  induction m with
  | zero =>
    change 0 = sumN (fun _ => 0) n
    rw [sumN_const, Nat.mul_zero]
  | succ m ih =>
    simp only [sumN]; rw [ih, ← sumN_add]

theorem sumN_eq_single_le_one (N y : Nat) :
    sumN (fun x => if y == x then 1 else 0) N ≤ 1 := by
  have hgen : ∀ k, sumN (fun x => if y == x then 1 else 0) k = if y < k then 1 else 0 := by
    intro k; induction k with
    | zero => simp [sumN]
    | succ k ih =>
      unfold sumN; rw [ih]
      by_cases hlt : y < k
      · have hne : (y == k) = false := beq_false_of_ne (by omega)
        simp [hlt, hne, show y < k + 1 by omega]
      · by_cases heq : y = k
        · subst heq; simp [hlt]
        · have hne : (y == k) = false := beq_false_of_ne heq
          simp [hlt, hne, show ¬ (y < k + 1) by omega]
  rw [hgen N]; split <;> omega

/-- Universal Pair-Surjection Counting Lemma:
    If every `x < N` with `P x = true` is hit by `φ u v` for some `u, v < N` with `Q u v = true`,
    then `countB P N ≤ ∑_{u < N} ∑_{v < N} [Q u v]`. -/
theorem countB_le_pair_sum (N : Nat) (P : Nat → Bool) (Q : Nat → Nat → Bool) (φ : Nat → Nat → Nat)
    (hcov : ∀ x, x < N → P x = true → ∃ u, u < N ∧ ∃ v, v < N ∧ Q u v = true ∧ φ u v = x) :
    countB P N ≤ sumN (fun u => sumN (fun v => if Q u v then 1 else 0) N) N := by
  have hge1 : ∀ x, x < N → (if P x then 1 else 0) ≤
      sumN (fun u => sumN (fun v => if Q u v && (φ u v == x) then 1 else 0) N) N := by
    intro x hx
    cases hPx : P x with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      obtain ⟨u0, hu0, v0, hv0, hQ0, hφ0⟩ := hcov x hx hPx
      have hinner : 1 ≤ sumN (fun v => if Q u0 v && (φ u0 v == x) then 1 else 0) N := by
        have hle := sumN_le (fun v => if v == v0 then 1 else 0)
          (fun v => if Q u0 v && (φ u0 v == x) then 1 else 0) N (fun v _ => by
            by_cases hvv : v = v0
            · subst hvv; simp [hQ0, hφ0]
            · simp [beq_false_of_ne hvv])
        have heq1 : sumN (fun v => if v == v0 then 1 else 0) N = 1 := by
          have hgen : ∀ k, sumN (fun v => if v == v0 then 1 else 0) k = if v0 < k then 1 else 0 := by
            intro k; induction k with
            | zero => simp [sumN]
            | succ k ih =>
              unfold sumN; rw [ih]
              by_cases hlt : v0 < k
              · simp [hlt, beq_false_of_ne (by omega : k ≠ v0), show v0 < k + 1 by omega]
              · by_cases heq : k = v0
                · subst heq; simp [hlt]
                · simp [hlt, beq_false_of_ne heq, show ¬ (v0 < k + 1) by omega]
          rw [hgen N]; simp [hv0]
        omega
      have hle2 := sumN_le (fun u => if u == u0 then 1 else 0)
        (fun u => sumN (fun v => if Q u v && (φ u v == x) then 1 else 0) N) N (fun u _ => by
          by_cases huu : u = u0
          · subst huu; simp only [beq_self_eq_true, ↓reduceIte]; exact hinner
          · simp [beq_false_of_ne huu])
      have heq1 : sumN (fun u => if u == u0 then 1 else 0) N = 1 := by
        have hgen : ∀ k, sumN (fun u => if u == u0 then 1 else 0) k = if u0 < k then 1 else 0 := by
          intro k; induction k with
          | zero => simp [sumN]
          | succ k ih =>
            unfold sumN; rw [ih]
            by_cases hlt : u0 < k
            · simp [hlt, beq_false_of_ne (by omega : k ≠ u0), show u0 < k + 1 by omega]
            · by_cases heq : k = u0
              · subst heq; simp [hlt]
              · simp [hlt, beq_false_of_ne heq, show ¬ (u0 < k + 1) by omega]
        rw [hgen N]; simp [hu0]
      omega
  have hsum := sumN_le _ _ N hge1
  rw [sumN_swap] at hsum
  have hswap2 : sumN (fun u => sumN (fun x => sumN (fun v => if Q u v && (φ u v == x) then 1 else 0) N) N) N =
                sumN (fun u => sumN (fun v => sumN (fun x => if Q u v && (φ u v == x) then 1 else 0) N) N) N :=
    sumN_congr _ _ N (fun u _ => sumN_swap N N (fun x v => if Q u v && (φ u v == x) then 1 else 0))
  rw [hswap2] at hsum
  have hbound : sumN (fun u => sumN (fun v => sumN (fun x => if Q u v && (φ u v == x) then 1 else 0) N) N) N ≤
                sumN (fun u => sumN (fun v => if Q u v then 1 else 0) N) N := by
    refine sumN_le _ _ N (fun u _ => sumN_le _ _ N (fun v _ => ?_))
    cases hQ : Q u v with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hz : sumN (fun _ => 0) N = 0 := by rw [sumN_const, Nat.mul_zero]
      omega
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      exact sumN_eq_single_le_one N (φ u v)
  exact Nat.le_trans hsum hbound

/-- Product of two indicator counts: `∑_{u < N} ∑_{v < N} [P u ∧ Q v] = countB P N * countB Q N`. -/
theorem pair_sum_prod (N : Nat) (P Q : Nat → Bool) :
    sumN (fun u => sumN (fun v => if P u && Q v then 1 else 0) N) N = countB P N * countB Q N := by
  have h1 : ∀ u, u < N → sumN (fun v => if P u && Q v then 1 else 0) N = (if P u then 1 else 0) * countB Q N := by
    intro u _; cases P u
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      rw [sumN_const, Nat.mul_zero]
    · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]; rfl
  rw [sumN_congr _ _ N h1, sumN_mul_right]; rfl

/-- Ordered strict-pair count identity: `2 * ∑_{u < N} ∑_{v < N} [u < v ∧ P u ∧ P v] + countB P N = (countB P N)^2`. -/
theorem two_mul_strict_pairs (N : Nat) (P : Nat → Bool) :
    2 * sumN (fun u => sumN (fun v => if decide (u < v) && P u && P v then 1 else 0) N) N + countB P N =
    countB P N * countB P N := by
  rw [← pair_sum_prod N P P]
  have hsplit : sumN (fun u => sumN (fun v => if P u && P v then 1 else 0) N) N =
                sumN (fun u => sumN (fun v => if decide (u < v) && P u && P v then 1 else 0) N) N +
                sumN (fun u => sumN (fun v => if decide (v < u) && P u && P v then 1 else 0) N) N +
                sumN (fun u => sumN (fun v => if (u == v) && P u && P v then 1 else 0) N) N := by
    rw [← sumN_add, ← sumN_add]
    refine sumN_congr _ _ N (fun u _ => ?_)
    rw [← sumN_add, ← sumN_add]
    refine sumN_congr _ _ N (fun v _ => ?_)
    cases P u <;> cases P v
    all_goals try simp
    by_cases h1 : u < v
    · have h2 : ¬ (v < u) := by omega
      have hne : u ≠ v := by omega
      simp [h1, h2, hne]
    · by_cases h2 : v < u
      · have hne : u ≠ v := by omega
        simp [h1, h2, hne]
      · have heq : u = v := by omega
        subst heq; simp
  have hsym : sumN (fun u => sumN (fun v => if decide (v < u) && P u && P v then 1 else 0) N) N =
              sumN (fun u => sumN (fun v => if decide (u < v) && P u && P v then 1 else 0) N) N := by
    rw [sumN_swap]
    refine sumN_congr _ _ N (fun u _ => sumN_congr _ _ N (fun v _ => ?_))
    cases P u <;> cases P v <;> simp
  have hdiag : sumN (fun u => sumN (fun v => if (u == v) && P u && P v then 1 else 0) N) N = countB P N := by
    unfold countB
    refine sumN_congr _ _ N (fun u hu => ?_)
    cases hPu : P u with
    | false =>
      simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [sumN_const, Nat.mul_zero]
    | true =>
      simp only [Bool.and_true, ↓reduceIte]
      have hgen : ∀ k, sumN (fun v => if (u == v) && P v then 1 else 0) k = if u < k then 1 else 0 := by
        intro k; induction k with
        | zero => simp [sumN]
        | succ k ih =>
          unfold sumN; rw [ih]
          by_cases hlt : u < k
          · simp [hlt, beq_false_of_ne (by omega : u ≠ k), show u < k + 1 by omega]
          · by_cases heq : u = k
            · subst heq; simp [hlt, hPu]
            · simp [hlt, beq_false_of_ne heq, show ¬ (u < k + 1) by omega]
      rw [hgen N]; simp [hu]
  rw [hsplit, hsym, hdiag]; omega

/-! ## Section 2: Crown Theorem 8 — Unconditional All-`N` `k = 4` Saturation `3 * (N - 1) ≤ 2 * |A|²` -/

/-- `A ⊆ [0, N)` is 4-AP-free. -/
def Is4APFree (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → a + 3 * d < N →
    ¬ (A a = true ∧ A (a + d) = true ∧ A (a + 2 * d) = true ∧ A (a + 3 * d) = true)

/-- `A ⊆ [0, N)` is maximal 4-AP-free: it is 4-AP-free, and every non-member `x < N`
    completes a 4-AP `{a, a+d, a+2d, a+3d}` (`d ≥ 1`) with 3 elements of `A`. -/
def IsMaximal4APFree (N : Nat) (A : Nat → Bool) : Prop :=
  Is4APFree N A ∧
  ∀ x : Nat, x < N → A x = false →
    ∃ a d : Nat, 1 ≤ d ∧ a + 3 * d < N ∧
      (x = a ∨ x = a + d ∨ x = a + 2 * d ∨ x = a + 3 * d) ∧
      (a = x ∨ A a = true) ∧ (a + d = x ∨ A (a + d) = true) ∧
      (a + 2 * d = x ∨ A (a + 2 * d) = true) ∧ (a + 3 * d = x ∨ A (a + 3 * d) = true)

/-- Core Mod-4 Parity Coupling Lemma (symmetric for BOTH parities `r ∈ {0, 1}`!):
    Let `N_r = |{x < N | x % 2 = r}|`, `a_k = |{x < N | A x ∧ x % 4 = k}|`,
    `e_r = a_r + a_{r+2}`, `e_{1-r} = a_{1-r} + a_{3-r}`, `p_r = a_r * a_{r+2}`, `q_r = a_{1-r} * a_{3-r}`.
    Then BOTH exact inequalities hold with ZERO linear error term:
    1. `N_r + p_r ≤ e_r² + e_r * e_{1-r}`
    2. `N_r + p_r ≤ e_r² + 2 * q_r`! -/
private theorem parity_class_bounds (N : Nat) (A : Nat → Bool) (hMax : IsMaximal4APFree N A)
    (r : Nat) (hr : r < 2) :
    let Nr := countB (fun x => x % 2 == r) N
    let ar0 := countB (fun x => A x && (x % 4 == r)) N
    let ar2 := countB (fun x => A x && (x % 4 == r + 2)) N
    let aq0 := countB (fun x => A x && (x % 4 == 1 - r)) N
    let aq2 := countB (fun x => A x && (x % 4 == 3 - r)) N
    let er := ar0 + ar2
    let eq := aq0 + aq2
    Nr + ar0 * ar2 ≤ er * er + er * eq ∧
    Nr + ar0 * ar2 ≤ er * er + 2 * (aq0 * aq2) := by
  intro Nr ar0 ar2 aq0 aq2 er eq
  have hAr_eq : countB (fun x => A x && (x % 2 == r)) N = er := by
    dsimp only [er, ar0, ar2, countB]; rw [← sumN_add]
    refine sumN_congr _ _ N (fun x _ => ?_)
    by_cases hAx : A x = true
    · simp only [hAx, Bool.true_and]
      by_cases h2 : x % 2 = r
      · by_cases h4 : x % 4 = r
        · simp [h2, h4]
        · have h4' : x % 4 = r + 2 := by omega
          simp [h2, h4']
      · have h4 : x % 4 ≠ r := by omega
        have h4' : x % 4 ≠ r + 2 := by omega
        simp [h2, h4, h4']
    · have hAxF : A x = false := by cases h : A x <;> simp_all
      simp [hAxF]
  have hAq_eq : countB (fun x => A x && (x % 2 == 1 - r)) N = eq := by
    dsimp only [eq, aq0, aq2, countB]; rw [← sumN_add]
    refine sumN_congr _ _ N (fun x _ => ?_)
    by_cases hAx : A x = true
    · simp only [hAx, Bool.true_and]
      by_cases h2 : x % 2 = 1 - r
      · by_cases h4 : x % 4 = 1 - r
        · simp [h2, h4]; omega
        · have h4' : x % 4 = 3 - r := by omega
          simp [h2, h4']; omega
      · have h4 : x % 4 ≠ 1 - r := by omega
        have h4' : x % 4 ≠ 3 - r := by omega
        simp [h2, h4, h4']
    · have hAxF : A x = false := by cases h : A x <;> simp_all
      simp [hAxF]
  -- Define 3 covering subsets of non-members of parity `r`:
  -- `OutEven x`: `x ∉ A ∧ x % 2 = r` and `x` is outer (Pos 0 or Pos 3) in a `d`-even 4-AP!
  -- `InEven x`:  `x ∉ A ∧ x % 2 = r` and `x` is inner (Pos 1 or Pos 2) in a `d`-even 4-AP!
  -- `OddD x`:    `x ∉ A ∧ x % 2 = r` and `x` is covered by a `d`-odd 4-AP!
  let OutEven : Nat → Bool := fun x =>
    !A x && (x % 2 == r) &&
    decide (∃ u < N, ∃ v < N, u < v ∧ A u = true ∧ A v = true ∧ u % 2 = r ∧ v % 2 = r ∧
      ((2 * v - u < N ∧ A (2 * v - u) = true ∧ x + v = 2 * u) ∨
       (v ≤ 2 * u ∧ A (2 * u - v) = true ∧ x + u = 2 * v)))
  let InEven : Nat → Bool := fun x =>
    !A x && (x % 2 == r) &&
    decide (∃ u < N, ∃ v < N, u < v ∧ A u = true ∧ A v = true ∧
      ((u % 4 = r ∧ v % 4 = r) ∨ (u % 4 = r + 2 ∧ v % 4 = r + 2)) ∧ u + v = 2 * x)
  let OddD : Nat → Bool := fun x =>
    !A x && (x % 2 == r) &&
    decide (∃ a < N, ∃ d < N, 1 ≤ d ∧ d % 2 = 1 ∧ a + 3 * d < N ∧
      (x = a ∨ x = a + d ∨ x = a + 2 * d ∨ x = a + 3 * d) ∧
      (a = x ∨ A a = true) ∧ (a + d = x ∨ A (a + d) = true) ∧
      (a + 2 * d = x ∨ A (a + 2 * d) = true) ∧ (a + 3 * d = x ∨ A (a + 3 * d) = true))
  -- Step 1: Every `x < N` with `x % 2 = r` is in `A_r ∪ OutEven ∪ InEven ∪ OddD`!
  have hcover_all : Nr ≤ er + countB OutEven N + countB InEven N + countB OddD N := by
    rw [← hAr_eq]
    dsimp only [Nr, countB]
    rw [← sumN_add, ← sumN_add, ← sumN_add]
    refine sumN_le _ _ N (fun x hx => ?_)
    by_cases hxr : x % 2 = r
    · have hxrB : (x % 2 == r) = true := beq_iff_eq.mpr hxr
      by_cases hAx : A x = true
      · simp [hxrB, hAx]; omega
      · have hAxF : A x = false := by cases h : A x <;> simp_all
        simp only [hxrB, ↓reduceIte]
        obtain ⟨a, d, hd1, hltN, hpos, h0, h1, h2, h3⟩ := hMax.2 x hx hAxF
        by_cases hdodd : d % 2 = 1
        · have hOdd : OddD x = true := by
            dsimp only [OddD]; simp only [hAxF, Bool.not_false, hxrB, Bool.true_and, decide_eq_true_eq]
            exact ⟨a, by omega, d, by omega, hd1, hdodd, hltN, hpos, h0, h1, h2, h3⟩
          simp [hOdd]
        · have hdeven : d % 2 = 0 := by omega
          rcases hpos with rfl | rfl | rfl | rfl
          · -- Pos 0 (`x = a`): `u = a+d, v = a+2d, 2v - u = a+3d`!
            have hA1 : A (x + d) = true := h1.resolve_left (by omega)
            have hA2 : A (x + 2 * d) = true := h2.resolve_left (by omega)
            have hA3 : A (x + 3 * d) = true := h3.resolve_left (by omega)
            have hOut : OutEven x = true := by
              dsimp only [OutEven]; simp only [hAxF, Bool.not_false, hxrB, Bool.true_and, decide_eq_true_eq]
              refine ⟨x + d, by omega, x + 2 * d, by omega, by omega, hA1, hA2, by omega, by omega, Or.inl ?_⟩
              exact ⟨by omega, by rwa [show 2 * (x + 2 * d) - (x + d) = x + 3 * d by omega], by omega⟩
            simp [hOut]; omega
          · -- Pos 1 (`x = a + d`): `u = a, v = a + 2d` (`v - u = 2d ≡ 0 (mod 4)`)!
            have hA0 : A a = true := h0.resolve_left (by omega)
            have hA2 : A (a + 2 * d) = true := h2.resolve_left (by omega)
            have hIn : InEven (a + d) = true := by
              dsimp only [InEven]; simp only [hAxF, Bool.not_false, hxrB, Bool.true_and, decide_eq_true_eq]
              exact ⟨a, by omega, a + 2 * d, by omega, by omega, hA0, hA2, by omega, by omega⟩
            simp [hIn]; omega
          · -- Pos 2 (`x = a + 2d`): `u = a + d, v = a + 3d` (`v - u = 2d ≡ 0 (mod 4)`)!
            have hA1 : A (a + d) = true := h1.resolve_left (by omega)
            have hA3 : A (a + 3 * d) = true := h3.resolve_left (by omega)
            have hIn : InEven (a + 2 * d) = true := by
              dsimp only [InEven]; simp only [hAxF, Bool.not_false, hxrB, Bool.true_and, decide_eq_true_eq]
              exact ⟨a + d, by omega, a + 3 * d, by omega, by omega, hA1, hA3, by omega, by omega⟩
            simp [hIn]; omega
          · -- Pos 3 (`x = a + 3d`): `u = a+d, v = a+2d, 2u - v = a`!
            have hA0 : A a = true := h0.resolve_left (by omega)
            have hA1 : A (a + d) = true := h1.resolve_left (by omega)
            have hA2 : A (a + 2 * d) = true := h2.resolve_left (by omega)
            have hOut : OutEven (a + 3 * d) = true := by
              dsimp only [OutEven]; simp only [hAxF, Bool.not_false, hxrB, Bool.true_and, decide_eq_true_eq]
              refine ⟨a + d, by omega, a + 2 * d, by omega, by omega, hA1, hA2, by omega, by omega, Or.inr ?_⟩
              exact ⟨by omega, by rwa [show 2 * (a + d) - (a + 2 * d) = a by omega], by omega⟩
            simp [hOut]; omega
    · simp [beq_false_of_ne hxr]
  -- Step 2: `2 * countB OutEven N + er ≤ er * er` (single-valued `φ_out` on `u < v` in `A_r`!)
  have hOut_bd : 2 * countB OutEven N + er ≤ er * er := by
    let P_r : Nat → Bool := fun u => A u && (u % 2 == r)
    let φ_out : Nat → Nat → Nat := fun u v =>
      if (2 * v - u < N && A (2 * v - u)) then 2 * u - v else 2 * v - u
    have hle := countB_le_pair_sum N OutEven (fun u v => decide (u < v) && P_r u && P_r v) φ_out (fun x hx hOx => by
      dsimp only [OutEven] at hOx
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hOx
      rcases hOx with ⟨⟨hAx, _⟩, u, hu, v, hv, huv, hAu, hAv, hur, hvr, hcase⟩
      refine ⟨u, hu, v, hv, ?_, ?_⟩
      · dsimp only [P_r]; simp [huv, hAu, hAv, hur, hvr]
      · dsimp only [φ_out]
        rcases hcase with ⟨h2lt, hA2v, hxeq⟩ | ⟨h2u, hA2u, hxeq⟩
        · simp only [h2lt, hA2v, decide_eq_true_eq, Bool.and_true, ↓reduceIte]; omega
        · have h2eq : 2 * v - u = x := by omega
          rw [h2eq, hAx]; simp)
    have h2 := two_mul_strict_pairs N P_r
    rw [hAr_eq] at h2
    omega
  -- Step 3: `2 * countB InEven N + er ≤ ar0 * ar0 + ar2 * ar2`!
  have hIn_bd : 2 * countB InEven N + er ≤ ar0 * ar0 + ar2 * ar2 := by
    let P0 : Nat → Bool := fun u => A u && (u % 4 == r)
    let P2 : Nat → Bool := fun u => A u && (u % 4 == r + 2)
    let In0 : Nat → Bool := fun x =>
      !A x && (x % 2 == r) && decide (∃ u < N, ∃ v < N, u < v ∧ A u = true ∧ A v = true ∧ u % 4 = r ∧ v % 4 = r ∧ u + v = 2 * x)
    let In2 : Nat → Bool := fun x =>
      !A x && (x % 2 == r) && decide (∃ u < N, ∃ v < N, u < v ∧ A u = true ∧ A v = true ∧ u % 4 = r + 2 ∧ v % 4 = r + 2 ∧ u + v = 2 * x)
    have hsub : countB InEven N ≤ countB In0 N + countB In2 N := by
      dsimp only [countB]; rw [← sumN_add]
      refine sumN_le _ _ N (fun x _ => ?_)
      cases hI : InEven x with
      | false => simp
      | true =>
        dsimp only [InEven] at hI
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hI
        rcases hI with ⟨⟨hAx, hxr⟩, u, hu, v, hv, huv, hAu, hAv, hmod | hmod, hsum⟩
        · have h0 : In0 x = true := by
            dsimp only [In0]; simp [hAx, hxr]; exact ⟨u, hu, v, hv, huv, hAu, hAv, hmod.1, hmod.2, hsum⟩
          simp [h0]
        · have h2 : In2 x = true := by
            dsimp only [In2]; simp [hAx, hxr]; exact ⟨u, hu, v, hv, huv, hAu, hAv, hmod.1, hmod.2, hsum⟩
          simp [h2]
    have hle0 := countB_le_pair_sum N In0 (fun u v => decide (u < v) && P0 u && P0 v) (fun u v => (u + v) / 2)
      (fun x _ hIx => by
        dsimp only [In0] at hIx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hIx
        rcases hIx.2 with ⟨u, hu, v, hv, huv, hAu, hAv, hu4, hv4, hsum⟩
        exact ⟨u, hu, v, hv, by dsimp only [P0]; simp [huv, hAu, hAv, hu4, hv4], by omega⟩)
    have hle2 := countB_le_pair_sum N In2 (fun u v => decide (u < v) && P2 u && P2 v) (fun u v => (u + v) / 2)
      (fun x _ hIx => by
        dsimp only [In2] at hIx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hIx
        rcases hIx.2 with ⟨u, hu, v, hv, huv, hAu, hAv, hu4, hv4, hsum⟩
        exact ⟨u, hu, v, hv, by dsimp only [P2]; simp [huv, hAu, hAv, hu4, hv4], by omega⟩)
    have h20 := two_mul_strict_pairs N P0
    have h22 := two_mul_strict_pairs N P2
    change 2 * _ + ar0 = ar0 * ar0 at h20
    change 2 * _ + ar2 = ar2 * ar2 at h22
    omega
  -- Combine Steps 1, 2, 3: `Nr + ar0 * ar2 ≤ er * er + countB OddD N`!
  have hbase : Nr + ar0 * ar2 ≤ er * er + countB OddD N := by
    have hid : er * er = ar0 * ar0 + 2 * (ar0 * ar2) + ar2 * ar2 := by dsimp only [er]; grind
    omega
  -- Step 4a: `countB OddD N ≤ er * eq` (`x = 2*z - w` for `(w, z) ∈ A_r × A_{1-r}`)!
  have hOdd1 : countB OddD N ≤ er * eq := by
    let P_r : Nat → Bool := fun w => A w && (w % 2 == r)
    let P_q : Nat → Bool := fun z => A z && (z % 2 == 1 - r)
    have hle := countB_le_pair_sum N OddD (fun w z => P_r w && P_q z) (fun w z => 2 * z - w) (fun x _ hOx => by
      dsimp only [OddD] at hOx
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hOx
      rcases hOx with ⟨⟨_, hxr⟩, a, _, d, _, hd1, hdodd, hltN, hpos, h0, h1, h2, h3⟩
      rcases hpos with rfl | rfl | rfl | rfl
      · exact ⟨x + 2 * d, by omega, x + d, by omega,
               by dsimp only [P_r, P_q]; simp [h2.resolve_left (by omega), h1.resolve_left (by omega)]; omega, by omega⟩
      · exact ⟨a + 3 * d, by omega, a + 2 * d, by omega,
               by dsimp only [P_r, P_q]; simp [h3.resolve_left (by omega), h2.resolve_left (by omega)]; omega, by omega⟩
      · exact ⟨a, by omega, a + d, by omega,
               by dsimp only [P_r, P_q]; simp [h0.resolve_left (by omega), h1.resolve_left (by omega)]; omega, by omega⟩
      · exact ⟨a + d, by omega, a + 2 * d, by omega,
               by dsimp only [P_r, P_q]; simp [h1.resolve_left (by omega), h2.resolve_left (by omega)]; omega, by omega⟩)
    rw [pair_sum_prod, hAr_eq, hAq_eq] at hle
    exact hle
  -- Step 4b: `countB OddD N ≤ 2 * (aq0 * aq2)` (via ordered `(u, v) ∈ A_{1-r} × A_{3-r}`!)
  have hOdd2 : countB OddD N ≤ 2 * (aq0 * aq2) := by
    let Q0 : Nat → Bool := fun u => A u && (u % 4 == 1 - r)
    let Q2 : Nat → Bool := fun v => A v && (v % 4 == 3 - r)
    let φ1 : Nat → Nat → Nat := fun u v =>
      let lo := min u v; let hi := max u v; let d := (hi - lo) / 2
      if A ((lo + hi) / 2) then lo - d else (lo + hi) / 2
    let φ2 : Nat → Nat → Nat := fun u v =>
      let lo := min u v; let hi := max u v; let d := (hi - lo) / 2
      hi + d
    let Odd1 : Nat → Bool := fun x =>
      OddD x && decide (∃ u < N, ∃ v < N, Q0 u = true ∧ Q2 v = true ∧ φ1 u v = x)
    let Odd2 : Nat → Bool := fun x =>
      OddD x && decide (∃ u < N, ∃ v < N, Q0 u = true ∧ Q2 v = true ∧ φ2 u v = x)
    have hsplit : countB OddD N ≤ countB Odd1 N + countB Odd2 N := by
      dsimp only [countB]; rw [← sumN_add]
      refine sumN_le _ _ N (fun x _ => ?_)
      cases hOx : OddD x with
      | false => simp
      | true =>
        have hOx' := hOx
        dsimp only [OddD] at hOx'
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hOx'
        rcases hOx' with ⟨⟨hAx, hxr⟩, a, _, d, _, hd1, hdodd, hltN, hpos, h0, h1, h2, h3⟩
        -- Extract the two elements `lo < hi` of parity `1 - r` (`hi - lo = 2*d`, `{lo%4, hi%4} = {1-r, 3-r}`)!
        have hex_pair : ∃ u < N, ∃ v < N, Q0 u = true ∧ Q2 v = true ∧ (φ1 u v = x ∨ φ2 u v = x) := by
          -- Helper: given `lo < hi < N` with `A lo, A hi`, `hi - lo = 2*d`, `lo % 2 = 1 - r`, pick `(u, v)` in `Q0 × Q2`!
          have hpick : ∀ lo hi : Nat, lo < N → hi < N → hi = lo + 2 * d →
              A lo = true → A hi = true → lo % 2 = 1 - r →
              ((x = (lo + hi) / 2) ∨ (A ((lo + hi) / 2) = true ∧ (x + d = lo ∨ x = hi + d))) →
              ∃ u < N, ∃ v < N, Q0 u = true ∧ Q2 v = true ∧ (φ1 u v = x ∨ φ2 u v = x) := by
            intro lo hi hlo hhi hdiff hAlo hAhi hpar hxcase
            have hcase4 : (lo % 4 = 1 - r ∧ hi % 4 = 3 - r) ∨ (lo % 4 = 3 - r ∧ hi % 4 = 1 - r) := by omega
            have hfinish : ∀ u v : Nat, u < N → v < N → Q0 u = true → Q2 v = true →
                min u v = lo → max u v = hi →
                ∃ u' < N, ∃ v' < N, Q0 u' = true ∧ Q2 v' = true ∧ (φ1 u' v' = x ∨ φ2 u' v' = x) := by
              intro u v hu hv hQu hQv hmin hmax
              refine ⟨u, hu, v, hv, hQu, hQv, ?_⟩
              dsimp only [φ1, φ2]; rw [hmin, hmax]
              have hd_eq : (hi - lo) / 2 = d := by omega
              rw [hd_eq]
              rcases hxcase with rfl | ⟨hAmid, hxlo | hxhi⟩
              · left; simp [hAx]
              · left; simp [hAmid]; omega
              · right; omega
            rcases hcase4 with ⟨h4l, h4h⟩ | ⟨h4l, h4h⟩
            · exact hfinish lo hi hlo hhi (by dsimp only [Q0]; simp [hAlo, h4l]) (by dsimp only [Q2]; simp [hAhi, h4h])
                (Nat.min_eq_left (by omega)) (Nat.max_eq_right (by omega))
            · exact hfinish hi lo hhi hlo (by dsimp only [Q0]; simp [hAhi, h4h]) (by dsimp only [Q2]; simp [hAlo, h4l])
                (Nat.min_eq_right (by omega)) (Nat.max_eq_left (by omega))
          rcases hpos with rfl | rfl | rfl | rfl
          · exact hpick (x + d) (x + 3 * d) (by omega) (by omega) (by omega)
              (h1.resolve_left (by omega)) (h3.resolve_left (by omega)) (by omega)
              (Or.inr ⟨by have hA2 := h2.resolve_left (by omega); rwa [show (x + d + (x + 3 * d)) / 2 = x + 2 * d by omega], Or.inl (by omega)⟩)
          · exact hpick a (a + 2 * d) (by omega) (by omega) (by omega)
              (h0.resolve_left (by omega)) (h2.resolve_left (by omega)) (by omega)
              (Or.inl (by omega))
          · exact hpick (a + d) (a + 3 * d) (by omega) (by omega) (by omega)
              (h1.resolve_left (by omega)) (h3.resolve_left (by omega)) (by omega)
              (Or.inl (by omega))
          · exact hpick a (a + 2 * d) (by omega) (by omega) (by omega)
              (h0.resolve_left (by omega)) (h2.resolve_left (by omega)) (by omega)
              (Or.inr ⟨by have hA1 := h1.resolve_left (by omega); rwa [show (a + (a + 2 * d)) / 2 = a + d by omega], Or.inr (by omega)⟩)
        rcases hex_pair with ⟨u, hu, v, hv, hQu, hQv, h1' | h2'⟩
        · have hO1 : Odd1 x = true := by dsimp only [Odd1]; simp [hOx]; exact ⟨u, hu, v, hv, hQu, hQv, h1'⟩
          simp [hO1]
        · have hO2 : Odd2 x = true := by dsimp only [Odd2]; simp [hOx]; exact ⟨u, hu, v, hv, hQu, hQv, h2'⟩
          simp [hO2]
    have hle1 := countB_le_pair_sum N Odd1 (fun u v => Q0 u && Q2 v) φ1 (fun x _ h => by
      dsimp only [Odd1] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h.2 with ⟨u, hu, v, hv, hQu, hQv, hφ⟩
      exact ⟨u, hu, v, hv, by simp [hQu, hQv], hφ⟩)
    have hle2 := countB_le_pair_sum N Odd2 (fun u v => Q0 u && Q2 v) φ2 (fun x _ h => by
      dsimp only [Odd2] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h.2 with ⟨u, hu, v, hv, hQu, hQv, hφ⟩
      exact ⟨u, hu, v, hv, by simp [hQu, hQv], hφ⟩)
    rw [pair_sum_prod] at hle1 hle2
    change countB Odd1 N ≤ aq0 * aq2 at hle1
    change countB Odd2 N ≤ aq0 * aq2 at hle2
    omega
  exact ⟨by omega, by omega⟩

private theorem nat_four_mul_le_add_sq (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have h : 0 ≤ ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) := by
    by_cases hab : (a : Int) ≤ (b : Int)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have hid : (((a + b) * (a + b) : Nat) : Int) =
             ((4 * (a * b) : Nat) : Int) + ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) := by
    simp only [Int.natCast_mul, Int.natCast_add]; grind
  exact Int.ofNat_le.mp (by omega)

private theorem nat_k4_quad_bound (s t : Nat) (h1 : t ≤ 2 * s) (h2 : 2 * s ≤ 3 * t) :
    8 * (s * s) + 7 * (t * t) ≤ 4 * ((s + t) * (s + t)) := by
  have hfac : 0 ≤ (2 * (s : Int) - (t : Int)) * (3 * (t : Int) - 2 * (s : Int)) :=
    Int.mul_nonneg (by omega) (by omega)
  have hid : ((4 * ((s + t) * (s + t)) : Nat) : Int) =
             ((8 * (s * s) + 7 * (t * t) : Nat) : Int) + (2 * (s : Int) - (t : Int)) * (3 * (t : Int) - 2 * (s : Int)) := by
    simp only [Int.natCast_add, Int.natCast_mul]; grind
  exact Int.ofNat_le.mp (by omega)

/-- **CROWN THEOREM 8 — UNCONDITIONAL ALL-`N` `k = 4` SATURATION BOUND (`3 * (N - 1) ≤ 2 * |A|²`):**
    For EVERY `N : Nat` and EVERY maximal 4-AP-free subset `A ⊆ [0, N)`:
    1. `3 * (N - 1) ≤ 2 * (countB A N)²` (`s_4(N) ≥ √(3/2) · √(N - 1) ≈ 1.224745 · √(N - 1)`,
       ZERO linear error term!),
    2. Corollary: `25 * (N - 1) ≤ 18 * (countB A N)²`! -/
theorem saturation_k4_all_N (N : Nat) (A : Nat → Bool) (hMax : IsMaximal4APFree N A) :
    3 * (N - 1) ≤ 2 * (countB A N * countB A N) ∧
    25 * (N - 1) ≤ 18 * (countB A N * countB A N) := by
  have ⟨hE1, hE2⟩ := parity_class_bounds N A hMax 0 (by decide)
  have ⟨hO1, hO2⟩ := parity_class_bounds N A hMax 1 (by decide)
  -- Notation: `a0, a1, a2, a3`, `e0 = a0 + a2`, `e1 = a1 + a3`, `m = countB A N = e0 + e1`!
  let a0 := countB (fun x => A x && (x % 4 == 0)) N
  let a1 := countB (fun x => A x && (x % 4 == 1)) N
  let a2 := countB (fun x => A x && (x % 4 == 2)) N
  let a3 := countB (fun x => A x && (x % 4 == 3)) N
  let e0 := a0 + a2
  let e1 := a1 + a3
  let m := countB A N
  let Ne := countB (fun x => x % 2 == 0) N
  let No := countB (fun x => x % 2 == 1) N
  have hm_eq : m = e0 + e1 := by
    dsimp only [m, e0, e1, a0, a1, a2, a3, countB]
    rw [← sumN_add, ← sumN_add, ← sumN_add]
    refine sumN_congr _ _ N (fun x _ => ?_)
    by_cases hAx : A x = true
    · simp only [hAx, Bool.true_and, ↓reduceIte]
      have h4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases h4 with h | h | h | h <;> simp [h]
    · have hAxF : A x = false := by cases h : A x <;> simp_all
      simp [hAxF]
  have hNeNo : Ne + No = N ∧ N - 1 ≤ 2 * Ne ∧ N - 1 ≤ 2 * No := by
    have hsum : Ne + No = N := by
      dsimp only [Ne, No, countB]; rw [← sumN_add]
      have h1 : sumN (fun x => (if (x % 2 == 0) = true then 1 else 0) + (if (x % 2 == 1) = true then 1 else 0)) N =
                sumN (fun _ => 1) N :=
        sumN_congr _ _ N (fun x _ => by by_cases h : x % 2 = 0 <;> simp [h])
      rw [h1, sumN_const, Nat.mul_one]
    have hdiff : ∀ k, countB (fun x => x % 2 == 0) k = (k + 1) / 2 ∧
                      countB (fun x => x % 2 == 1) k = k / 2 := by
      intro k; induction k with
      | zero => simp [countB, sumN]
      | succ k ih =>
        dsimp only [countB] at ih ⊢; unfold sumN
        by_cases h : k % 2 = 0
        · have h0 : (k % 2 == 0) = true := beq_iff_eq.mpr h
          have h1 : (k % 2 == 1) = false := beq_false_of_ne (by omega)
          simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; omega
        · have h0 : (k % 2 == 0) = false := beq_false_of_ne h
          have h1 : (k % 2 == 1) = true := beq_iff_eq.mpr (by omega)
          simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; omega
    have ⟨hd1, hd2⟩ := hdiff N
    exact ⟨hsum, by dsimp only [Ne]; omega, by dsimp only [No]; omega⟩
  -- Core 2-case symmetric algebra lemma!
  have halg : ∀ (x0 x2 y1 y3 X Y : Nat),
      X + x0 * x2 ≤ (x0 + x2) * (x0 + x2) + (x0 + x2) * (y1 + y3) →
      X + x0 * x2 ≤ (x0 + x2) * (x0 + x2) + 2 * (y1 * y3) →
      Y + y1 * y3 ≤ (y1 + y3) * (y1 + y3) + 2 * (x0 * x2) →
      x0 + x2 ≤ y1 + y3 →
      N - 1 ≤ 2 * X → N - 1 ≤ 2 * Y →
      3 * (N - 1) ≤ 2 * ((x0 + x2 + (y1 + y3)) * (x0 + x2 + (y1 + y3))) := by
    intro x0 x2 y1 y3 X Y h1 h2 h3 hle hNX hNY
    let s := x0 + x2
    let t := y1 + y3
    let M := s + t
    by_cases h3s : 3 * s ≤ M
    · -- Case 1 (`3 s ≤ M`): `3 (N - 1) ≤ 6 X ≤ 6 s M ≤ 2 M²`!
      have hXle : X ≤ s * M := by
        have hdist : s * s + s * t = s * M := (Nat.mul_add s s t).symm
        dsimp only [M, s, t] at hdist ⊢; omega
      have h6 : 6 * X ≤ 2 * (M * M) := by
        have hmul1 : 6 * X ≤ 6 * (s * M) := Nat.mul_le_mul_left 6 hXle
        have hmul2 : (3 * s) * M ≤ M * M := Nat.mul_le_mul_right M h3s
        have hassoc : 6 * (s * M) = 2 * ((3 * s) * M) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
        omega
      change 3 * (N - 1) ≤ 2 * (M * M)
      omega
    · -- Case 2 (`M < 3 s` and `2 s ≤ M`): `2 * h2 + h3` + AM-GM `4 y1 y3 ≤ t²` + `(2 s - t)(3 t - 2 s) ≥ 0`!
      have hamgm : 4 * (y1 * y3) ≤ t * t := nat_four_mul_le_add_sq y1 y3
      have hcomb : 2 * X + Y ≤ 2 * (s * s) + t * t + 3 * (y1 * y3) := by
        dsimp only [s, t] at *; omega
      have h6 : 6 * (N - 1) ≤ 8 * (s * s) + 7 * (t * t) := by
        have h4X : 4 * (2 * X + Y) ≤ 4 * (2 * (s * s) + t * t + 3 * (y1 * y3)) :=
          Nat.mul_le_mul_left 4 hcomb
        omega
      have hpoly : 8 * (s * s) + 7 * (t * t) ≤ 4 * (M * M) :=
        nat_k4_quad_bound s t (by dsimp only [M] at *; omega) (by dsimp only [M, s, t] at *; omega)
      change 3 * (N - 1) ≤ 2 * (M * M)
      omega
  have hmain : 3 * (N - 1) ≤ 2 * (m * m) := by
    rw [hm_eq]
    cases Nat.le_total e0 e1 with
    | inl hle =>
      exact halg a0 a2 a1 a3 Ne No hE1 hE2 hO2 hle hNeNo.2.1 hNeNo.2.2
    | inr hle =>
      have hO1' : No + a1 * a3 ≤ (a1 + a3) * (a1 + a3) + (a1 + a3) * (a0 + a2) := by
        have : (1 : Nat) - 1 = 0 := rfl; have : (3 : Nat) - 1 = 2 := rfl
        simpa [a0, a1, a2, a3, No] using hO1
      have hO2' : No + a1 * a3 ≤ (a1 + a3) * (a1 + a3) + 2 * (a0 * a2) := by
        simpa [a0, a1, a2, a3, No] using hO2
      have hE2' : Ne + a0 * a2 ≤ (a0 + a2) * (a0 + a2) + 2 * (a1 * a3) := by
        simpa [a0, a1, a2, a3, Ne] using hE2
      have hres := halg a1 a3 a0 a2 No Ne hO1' hO2' hE2' hle hNeNo.2.2 hNeNo.2.1
      have hcomm : e0 + e1 = e1 + e0 := Nat.add_comm e0 e1
      rw [hcomm]; exact hres
  have hmain' : 3 * (N - 1) ≤ 2 * (countB A N * countB A N) := hmain
  exact ⟨hmain', by omega⟩

/-! ## Section 3: Crown Theorem 11 — Universal Infinite Two-Parameter Shannon Capacity Tower & 8 New `D = 8` Records -/

/-- Modular proximity on `ℤ/nℤ`: `a` and `b` are within circular distance `≤ k`. -/
def Close (n k a b : Nat) : Prop :=
  (a ≤ b + k ∧ b ≤ a + k) ∨ a + n ≤ b + k ∨ b + n ≤ a + k

def CycleNear (n : Nat) (a b : Fin n) : Prop :=
  a = b ∨ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val

/-- Existence of an independent set of size `N` in the strong power `C_n^{⊠ p}`. -/
def HasCycleStrongPowIndep (n p N : Nat) : Prop :=
  ∃ f : Fin N → (Fin p → Fin n),
    ∀ i j : Fin N, i ≠ j → ¬ (∀ t : Fin p, CycleNear n (f i t) (f j t))

theorem cycleNear_implies_close {n : Nat} (a b : Fin n) (h : CycleNear n a b) :
    Close n 1 a.val b.val := by
  have ha := a.isLt; have hb := b.isLt
  rcases h with h | h | h
  · subst h; exact Or.inl ⟨by omega, by omega⟩
  · unfold Close; by_cases hwrap : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · rw [show a.val + 1 = n by omega, Nat.mod_self] at h; omega
  · unfold Close; by_cases hwrap : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · rw [show b.val + 1 = n by omega, Nat.mod_self] at h; omega

theorem close_symm {n k a b : Nat} (h : Close n k a b) : Close n k b a := by
  unfold Close at *; omega

/-- Signed integer lift of `Close n 1 a b` (`a, b < n`): `∃ δ ∈ {-1, 0, 1}, (a : Int) - b ≡ δ (mod n)`. -/
private theorem close1_exists_signed_delta {n a b : Nat} (ha : a < n) (hb : b < n)
    (h : Close n 1 a b) :
    ∃ δ : Int, (-1 ≤ δ ∧ δ ≤ 1) ∧ ∃ q : Int, (a : Int) - (b : Int) = δ + q * (n : Int) := by
  unfold Close at h
  rcases h with ⟨h1, h2⟩ | h3 | h4
  · exact ⟨(a : Int) - (b : Int), ⟨by omega, by omega⟩, 0, by omega⟩
  · -- `a + n ≤ b + 1` → since `a < n, b < n`, `a = 0 ∧ b = n - 1`, so `a - b = 1 - n`!
    exact ⟨1, ⟨by omega, by omega⟩, -1, by omega⟩
  · -- `b + n ≤ a + 1` → `b = 0 ∧ a = n - 1`, so `a - b = -1 + n`!
    exact ⟨-1, ⟨by omega, by omega⟩, 1, by omega⟩

/-- General binary-weighted block sum `∑_{i=0}^{k-1} 2^i * u_i` for `u : Fin k → Nat`. -/
def binSum : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, u => u ⟨0, by omega⟩ + 2 * binSum k (fun i => u ⟨i.val + 1, by omega⟩)

/-- Signed binary sum `∑_{i=0}^{k-1} 2^i * δ_i` for `δ : Fin k → Int`. -/
def binSumInt : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, δ => δ ⟨0, by omega⟩ + 2 * binSumInt k (fun i => δ ⟨i.val + 1, by omega⟩)

/-- **Balanced Binary Representation Bound & Uniqueness (`∀ k`):**
    If `∀ i, -1 ≤ δ i ≤ 1`, then:
    1. `-(2^k - 1) ≤ binSumInt k δ ≤ 2^k - 1`, and
    2. `binSumInt k δ = 0 → ∀ i, δ i = 0`! -/
private theorem binSumInt_bound_and_unique :
    ∀ (k : Nat) (δ : Fin k → Int), (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) →
      (-((2 ^ k : Nat) : Int) + 1 ≤ binSumInt k δ ∧ binSumInt k δ ≤ ((2 ^ k : Nat) : Int) - 1) ∧
      (binSumInt k δ = 0 → ∀ i, δ i = 0)
  | 0, _, _ => ⟨by simp [binSumInt], fun _ i => Fin.elim0 i⟩
  | k + 1, δ, hδ => by
    have ⟨⟨hlo, hhi⟩, huniq⟩ := binSumInt_bound_and_unique k (fun i => δ ⟨i.val + 1, by omega⟩) (fun i => hδ _)
    have h0 := hδ ⟨0, by omega⟩
    have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
    refine ⟨⟨by unfold binSumInt; rw [hpow]; omega, by unfold binSumInt; rw [hpow]; omega⟩, ?_⟩
    intro hz i
    unfold binSumInt at hz
    have h0z : δ ⟨0, by omega⟩ = 0 := by omega
    have hrest : binSumInt k (fun j => δ ⟨j.val + 1, by omega⟩) = 0 := by omega
    cases hi : i.val with
    | zero => exact (Fin.ext hi : i = ⟨0, by omega⟩) ▸ h0z
    | succ j =>
      have hj : j < k := by have := i.isLt; omega
      have hrec := huniq hrest ⟨j, hj⟩
      exact (Fin.ext hi : i = ⟨j + 1, by omega⟩) ▸ hrec

/-- Exact integer-congruence lift for `binSum`:
    if `∀ i, (u i : Int) - v i = δ i + q_i * n`, then `∃ Q, (binSum k u : Int) - binSum k v = binSumInt k δ + Q * n`! -/
private theorem binSum_sub_mod (n : Nat) :
    ∀ (k : Nat) (u v : Fin k → Nat) (δ : Fin k → Int),
      (∀ i, ∃ q : Int, (u i : Int) - (v i : Int) = δ i + q * (n : Int)) →
      ∃ Q : Int, (binSum k u : Int) - (binSum k v : Int) = binSumInt k δ + Q * (n : Int)
  | 0, _, _, _, _ => ⟨0, by simp [binSum, binSumInt]⟩
  | k + 1, u, v, δ, h => by
    obtain ⟨q0, hq0⟩ := h ⟨0, by omega⟩
    obtain ⟨Q1, hQ1⟩ := binSum_sub_mod n k (fun i => u ⟨i.val + 1, by omega⟩)
      (fun i => v ⟨i.val + 1, by omega⟩) (fun i => δ ⟨i.val + 1, by omega⟩) (fun i => h _)
    refine ⟨q0 + 2 * Q1, ?_⟩
    unfold binSum binSumInt
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    grind

/-- **General All-`b` Syndrome Proximity & Fiber Uniqueness Theorem:**
    For ANY `b ≥ 1`, `n ≥ 2^b + 1`, `u, v : Fin (b - 1) → Nat` (`< n`), `z, t < n`:
    If `∀ i, Close n 1 (u i) (v i)` AND `Close n 1 ((2 * binSum (b-1) u + z) % n) ((2 * binSum (b-1) v + t) % n)`:
    1. `Close n (2^b - 1) z t`!
    2. If `z = t`, then `∀ i, u i = v i`! -/
private theorem syndrome_close_and_unique_all_b (b n : Nat) (hb : 1 ≤ b) (hn : 2 ^ b + 1 ≤ n)
    (u v : Fin (b - 1) → Nat) (hu : ∀ i, u i < n) (hv : ∀ i, v i < n)
    (z t : Nat) (hz : z < n) (ht : t < n)
    (h1 : ∀ i, Close n 1 (u i) (v i))
    (h2 : Close n 1 ((2 * binSum (b - 1) u + z) % n) ((2 * binSum (b - 1) v + t) % n)) :
    Close n (2 ^ b - 1) z t ∧ (z = t → ∀ i, u i = v i) := by
  have hn_pos : 0 < n := by have : 0 < 2 ^ b := Nat.pow_pos (by decide); omega
  -- Pick `δ_i ∈ {-1, 0, 1}` for `i < b - 1` and `δ_last ∈ {-1, 0, 1}` for the parity-check coordinate!
  have hδ_ex : ∀ i : Fin (b - 1), ∃ δ : Int, (-1 ≤ δ ∧ δ ≤ 1) ∧ ∃ q : Int, (u i : Int) - (v i : Int) = δ + q * (n : Int) :=
    fun i => close1_exists_signed_delta (hu i) (hv i) (h1 i)
  let δ : Fin (b - 1) → Int := fun i => Classical.choose (hδ_ex i)
  have hδ_bd : ∀ i, -1 ≤ δ i ∧ δ i ≤ 1 := fun i => (Classical.choose_spec (hδ_ex i)).1
  have hδ_mod : ∀ i, ∃ q : Int, (u i : Int) - (v i : Int) = δ i + q * (n : Int) :=
    fun i => (Classical.choose_spec (hδ_ex i)).2
  obtain ⟨Q, hQ⟩ := binSum_sub_mod n (b - 1) u v δ hδ_mod
  obtain ⟨δL, ⟨hδL_lo, hδL_hi⟩, qL, hqL⟩ :=
    close1_exists_signed_delta (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) h2
  -- Express `((2*S_u + z) % n : Int) = 2*S_u + z - k1 * n` and similarly for `v, t`!
  let k1 : Int := (((2 * binSum (b - 1) u + z) / n : Nat) : Int)
  let k2 : Int := (((2 * binSum (b - 1) v + t) / n : Nat) : Int)
  have hk1 : (((2 * binSum (b - 1) u + z) % n : Nat) : Int) =
             2 * (binSum (b - 1) u : Int) + (z : Int) - k1 * (n : Int) := by
    have hdm := Nat.div_add_mod (2 * binSum (b - 1) u + z) n
    rw [Nat.mul_comm] at hdm
    dsimp only [k1]; omega
  have hk2 : (((2 * binSum (b - 1) v + t) % n : Nat) : Int) =
             2 * (binSum (b - 1) v : Int) + (t : Int) - k2 * (n : Int) := by
    have hdm := Nat.div_add_mod (2 * binSum (b - 1) v + t) n
    rw [Nat.mul_comm] at hdm
    dsimp only [k2]; omega
  -- Combine: `(z : Int) - t = Δ + Q_tot * n` where `Δ = δL - 2 * binSumInt (b-1) δ`!
  let Δ : Int := δL - 2 * binSumInt (b - 1) δ
  let Qtot : Int := qL + k1 - k2 - 2 * Q
  have hzt : (z : Int) - (t : Int) = Δ + Qtot * (n : Int) := by
    dsimp only [Δ, Qtot]; rw [hk1, hk2] at hqL; grind
  have ⟨⟨hBlo, hBhi⟩, hBuniq⟩ := binSumInt_bound_and_unique (b - 1) δ hδ_bd
  have h2pow : ((2 ^ b : Nat) : Int) = 2 * ((2 ^ (b - 1) : Nat) : Int) := by
    have : b = (b - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [Int.natCast_mul]; rfl
  have hΔ_lo : -((2 ^ b : Nat) : Int) + 1 ≤ Δ := by dsimp only [Δ]; rw [h2pow]; omega
  have hΔ_hi : Δ ≤ ((2 ^ b : Nat) : Int) - 1 := by dsimp only [Δ]; rw [h2pow]; omega
  have h2b_ge2 : 2 ≤ 2 ^ b := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb; omega
  -- Since `|z - t| < n` and `|Δ| < n`, `Qtot ∈ {-1, 0, 1}`!
  have hQtot_cases : Qtot = -1 ∨ Qtot = 0 ∨ Qtot = 1 := by
    have hbd : ∀ (q d : Int), (z : Int) - (t : Int) = d + q * (n : Int) →
        -((2 ^ b : Nat) : Int) + 1 ≤ d → d ≤ ((2 ^ b : Nat) : Int) - 1 →
        q = -1 ∨ q = 0 ∨ q = 1 := by
      intro q d hzd hdlo hdhi
      have hlt2 : q < 2 := by
        apply Classical.byContradiction; intro hge
        have h2q : 2 * (n : Int) ≤ q * (n : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hgt2 : -2 < q := by
        apply Classical.byContradiction; intro hle
        have h2q : q * (n : Int) ≤ (-2) * (n : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      omega
    exact hbd Qtot Δ hzt hΔ_lo hΔ_hi
  constructor
  · unfold Close
    rcases hQtot_cases with hq | hq | hq
    · rw [hq] at hzt; right; left; omega
    · rw [hq] at hzt; left; omega
    · rw [hq] at hzt; right; right; omega
  · intro hzeq i
    subst hzeq
    -- Now `0 = Δ + Qtot * n` with `|Δ| ≤ 2^b - 1 < n`, so `Qtot = 0` and `Δ = 0`!
    have hQ0 : Qtot = 0 := by
      have haux : ∀ q d : Int, (0 : Int) = d + q * (n : Int) →
          -((n : Int)) < d → d < (n : Int) → (q = -1 ∨ q = 0 ∨ q = 1) → q = 0 := by
        intro q d h0 hlo hhi hq
        rcases hq with rfl | rfl | rfl <;> omega
      have hzt0 : (0 : Int) = Δ + Qtot * (n : Int) := by omega
      exact haux Qtot Δ hzt0 (by omega) (by omega) hQtot_cases
    rw [hQ0, Int.zero_mul, Int.add_zero] at hzt
    have hΔ0 : Δ = 0 := by omega
    have hδL0 : δL = 0 := by dsimp only [Δ] at hΔ0; omega
    have hB0 : binSumInt (b - 1) δ = 0 := by dsimp only [Δ] at hΔ0; omega
    have hδi0 : δ i = 0 := hBuniq hB0 i
    obtain ⟨qi, hqi⟩ := hδ_mod i
    rw [hδi0, Int.zero_add] at hqi
    have hqi0 : qi = 0 := by
      have hlt1 : qi < 1 := by
        apply Classical.byContradiction; intro hge
        have : 1 * (n : Int) ≤ qi * (n : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have := hu i; have := hv i; omega
      have hgt1 : -1 < qi := by
        apply Classical.byContradiction; intro hle
        have : qi * (n : Int) ≤ (-1) * (n : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have := hu i; have := hv i; omega
      omega
    rw [hqi0, Int.zero_mul] at hqi; omega

/-- General `W`-width predicate `WideW n W M s`. -/
def WideW (n W M s : Nat) : Prop :=
  W * M ≤ n * s ∧ n * s ≤ (n - W) * M

theorem rounded_apart_W {n W M r s : Nat} (hW : 1 ≤ W) (hn : 2 * W + 1 ≤ n) (hM : 0 < M)
    (hr : r < M) (hs_lt : s < M) (hs : WideW n W M s) :
    ¬ Close n (W - 1) (n * r / M) (n * ((r + s) % M) / M) := by
  unfold WideW at hs; unfold Close
  have ha_lo : (n * r / M) * M ≤ n * r := Nat.div_mul_le_self (n * r) M
  have ha_hi : n * r < (n * r / M + 1) * M := by
    have hmod := Nat.mod_lt (n * r) hM; have hdm := Nat.div_add_mod (n * r) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * r / M) M]; omega
  have hb_lo : (n * ((r + s) % M) / M) * M ≤ n * ((r + s) % M) := Nat.div_mul_le_self _ M
  have hb_hi : n * ((r + s) % M) < (n * ((r + s) % M) / M + 1) * M := by
    have hmod := Nat.mod_lt (n * ((r + s) % M)) hM; have hdm := Nat.div_add_mod (n * ((r + s) % M)) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * ((r + s) % M) / M) M]; omega
  generalize n * r / M = a at ha_lo ha_hi ⊢
  generalize n * ((r + s) % M) / M = b at hb_lo hb_hi ⊢
  by_cases hwrap : r + s < M
  · rw [Nat.mod_eq_of_lt hwrap, Nat.mul_add] at hb_lo hb_hi
    have h_ab : a + W ≤ b := by
      cases Nat.lt_or_ge b (a + W) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1) * M ≤ (a + W) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + W) * M = a * M + W * M := Nat.add_mul a W M; omega
    have h_ba : b + W ≤ a + n := by
      cases Nat.lt_or_ge (a + n) (b + W) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + n - (W - 1)) * M ≤ b * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + n - (W - 1)) * M = (a + 1) * M + (n - W) * M := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
    omega
  · have hmod : (r + s) % M = r + s - M := by
      calc (r + s) % M = ((r + s - M) + M) % M := congrArg (· % M) (by omega)
        _ = (r + s - M) % M := Nat.add_mod_right _ M
        _ = r + s - M := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (r + s - M) + n * M = n * r + n * s := by
      rw [← Nat.mul_add, show (r + s - M) + M = r + s by omega, Nat.mul_add]
    have h_ba : b + W ≤ a := by
      cases Nat.lt_or_ge a (b + W) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + 1) * M + (n - W) * M = (a + n - (W - 1)) * M := by
          rw [← Nat.add_mul]; congr 1; omega
        have h2 : (a + n - (W - 1)) * M ≤ (b + n) * M := Nat.mul_le_mul_right M (by omega)
        have h3 : (b + n) * M = b * M + n * M := Nat.add_mul b n M; omega
    have h_ab : a + W ≤ b + n := by
      cases Nat.lt_or_ge (b + n) (a + W) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1 + n) * M ≤ (a + W) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (b + 1 + n) * M = (b + 1) * M + n * M := Nat.add_mul (b + 1) n M
        have h3 : (a + W) * M = a * M + W * M := Nat.add_mul a W M; omega
    omega

theorem wideW_neg_symm {n W M c d : Nat} (hW : 1 ≤ W) (hn : 2 * W + 1 ≤ n) (hM : 0 < M)
    (hd : d < M) (hw : WideW n W M ((c * d) % M)) : WideW n W M ((c * (M - d)) % M) := by
  let s := (c * d) % M
  have hs_pos : 0 < s := by
    unfold WideW at hw; by_cases h0 : s = 0
    · dsimp only [s] at h0; rw [h0, Nat.mul_zero] at hw
      have : 0 < W * M := Nat.mul_pos hW hM; omega
    · omega
  have hs_lt : s < M := Nat.mod_lt _ hM
  have hmod_neg : (c * (M - d)) % M = M - s := by
    have hsum : c * (M - d) + c * d = c * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hq := Nat.div_add_mod (c * d) M
    have hdiv_lt : c * d / M < c := by
      cases Nat.lt_or_ge (c * d / M) c with
      | inl h => exact h
      | inr h =>
        exfalso
        have h1 : c * M ≤ (c * d / M) * M := Nat.mul_le_mul_right M h
        have h2 : M * (c * d / M) = (c * d / M) * M := Nat.mul_comm M _
        have h3 : c * d ≤ c * M := Nat.mul_le_mul_left c (by omega); omega
    have hrew : c * (M - d) = (M - s) + (c - c * d / M - 1) * M := by
      have ha : (c - c * d / M - 1) * M + M = (c - c * d / M) * M := by
        rw [show (c - c * d / M - 1) * M + M = ((c - c * d / M - 1) + 1) * M by rw [Nat.add_mul, Nat.one_mul],
            show (c - c * d / M - 1) + 1 = c - c * d / M by omega]
      have h1 : (c - c * d / M - 1) * M + M + M * (c * d / M) = c * M := by
        rw [ha, Nat.mul_comm M (c * d / M), ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      dsimp only [s] at hq ⊢; omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_neg]; unfold WideW at hw ⊢
  change W * M ≤ n * s ∧ n * s ≤ (n - W) * M at hw
  have hns : n * (M - s) + n * s = n * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hWsum : W * M + (n - W) * M = n * M := by rw [← Nat.add_mul, show W + (n - W) = n by omega]
  omega

/-- Base-`n` digit extraction uniqueness: two numbers `< M * n^L` with equal quotient `/ n^L`
    and equal digits `(x / n^i) % n` for all `i < L` are equal! -/
private theorem eq_of_base_n_digits (n : Nat) (_hn : 0 < n) :
    ∀ (L x y : Nat), x / n ^ L = y / n ^ L → (∀ i < L, (x / n ^ i) % n = (y / n ^ i) % n) → x = y := by
  intro L
  induction L with
  | zero => intro x y hq _; simpa using hq
  | succ L ih =>
    intro x y hq hdig
    have hx_div : (x / n) / n ^ L = (y / n) / n ^ L := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ', hq]
    have hdiv_eq : x / n = y / n := ih (x / n) (y / n) hx_div (fun i hi => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact hdig (i + 1) (by omega))
    have hmod_eq : x % n = y % n := by
      have := hdig 0 (by omega); simpa using this
    have hx := Nat.div_add_mod x n
    have hy := Nat.div_add_mod y n
    rw [hdiv_eq, hmod_eq] at hx; omega

/-- **CROWN THEOREM 11a — UNIVERSAL INFINITE TWO-PARAMETER SHANNON CAPACITY TOWER:**
    For EVERY `b ≥ 1`, EVERY `j ≥ 2^b`, and EVERY `n ≥ 2^b * j + 1`:
    `HasCycleStrongPowIndep n (2 * b) ((j^2 + 1) * n^(2 * b - 2))`!! -/
theorem shannon_capacity_two_param_infinite_tower (b j n : Nat)
    (hb : 1 ≤ b) (hj : 2 ^ b ≤ j) (hn : 2 ^ b * j + 1 ≤ n) :
    HasCycleStrongPowIndep n (2 * b) ((j * j + 1) * n ^ (2 * b - 2)) := by
  let W := 2 ^ b
  let M := j * j + 1
  have hW_ge2 : 2 ≤ W := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb; dsimp only [W]; omega
  have hW_pos : 0 < W := by omega
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hn_2W : 2 * W + 1 ≤ n := by
    have hmul : 2 * W ≤ W * j := by rw [Nat.mul_comm 2 W]; exact Nat.mul_le_mul_left W (by omega)
    dsimp only [W] at hmul ⊢; omega
  have hn_pos : 0 < n := by omega
  -- Step 1: Universal algebraic covering for `M = j^2 + 1`, `c = (1, j)`!
  have hcov : ∀ d : Fin M, d.val ≠ 0 →
      WideW n W M d.val ∨ WideW n W M ((j * d.val) % M) := by
    intro d hd0
    have hdlt : d.val < M := d.isLt
    by_cases hmid : WideW n W M d.val
    · exact Or.inl hmid
    · right
      -- Helper for small `e` with `1 ≤ e` and `n * e < W * M`: proves `WideW n W M ((j * e) % M)`!
      have hsmall : ∀ e : Nat, 1 ≤ e → n * e < W * M → WideW n W M ((j * e) % M) := by
        intro e he1 hne_lt
        have he_lt_j : e < j := by
          cases Nat.lt_or_ge e j with
          | inl h => exact h
          | inr hge =>
            exfalso
            have h1 : (W * j + 1) * j ≤ n * e :=
              Nat.le_trans (Nat.mul_le_mul_right j hn) (Nat.mul_le_mul_left n hge)
            have h2 : W * M ≤ (W * j + 1) * j := by
              dsimp only [M]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
              omega
            omega
        have hje_lt : j * e < M := by
          have h1 : j * e ≤ j * (j - 1) := Nat.mul_le_mul_left j (by omega)
          have h2 : j * (j - 1) + j = j * j := by rw [← Nat.mul_succ, show (j - 1).succ = j by omega]
          dsimp only [M]; omega
        rw [Nat.mod_eq_of_lt hje_lt]
        unfold WideW
        constructor
        · -- `W * M ≤ n * (j * e)`:
          have h1 : W * M ≤ (W * j + 1) * j := by
            dsimp only [M]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
          have h2 : (W * j + 1) * j ≤ n * j := Nat.mul_le_mul_right j hn
          have h3 : n * j ≤ n * (j * e) := Nat.mul_le_mul_left n (by
            calc j = j * 1 := (Nat.mul_one j).symm
              _ ≤ j * e := Nat.mul_le_mul_left j he1)
          exact Nat.le_trans h1 (Nat.le_trans h2 h3)
        · -- `n * (j * e) ≤ (n - W) * M` ↔ `W * M ≤ n * (M - j * e)`:
          have hrem : j + 1 ≤ M - j * e := by
            have h1 : j * e ≤ j * (j - 1) := Nat.mul_le_mul_left j (by omega)
            have h2 : j * (j - 1) + j = j * j := by rw [← Nat.mul_succ, show (j - 1).succ = j by omega]
            dsimp only [M]; omega
          have hlo : W * M ≤ n * (M - j * e) := by
            have h1 : W * M ≤ (W * j + 1) * (j + 1) := by
              dsimp only [M]; rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
              omega
            have h2 : (W * j + 1) * (j + 1) ≤ n * (M - j * e) :=
              Nat.le_trans (Nat.mul_le_mul_right (j + 1) hn) (Nat.mul_le_mul_left n hrem)
            exact Nat.le_trans h1 h2
          have hns : n * (M - j * e) + n * (j * e) = n * M := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have hWsum : W * M + (n - W) * M = n * M := by
            rw [← Nat.add_mul, show W + (n - W) = n by omega]
          omega
      unfold WideW at hmid
      by_cases hlo : n * d.val < W * M
      · exact hsmall d.val (by omega) hlo
      · have hhi : (n - W) * M < n * d.val := by omega
        let e := M - d.val
        have hne_lt : n * e < W * M := by
          have h1 : n * e + n * d.val = n * M := by rw [← Nat.mul_add, show e + d.val = M by dsimp only [e]; omega]
          have h2 : W * M + (n - W) * M = n * M := by rw [← Nat.add_mul, show W + (n - W) = n by omega]
          omega
        have hwe := hsmall e (by dsimp only [e]; omega) hne_lt
        have hsym := wideW_neg_symm hW_pos hn_2W hM_pos (show e < M by dsimp only [e]; omega) hwe
        have heq : M - e = d.val := by dsimp only [e]; omega
        rwa [heq] at hsym
  -- Step 2: Explicit `2 * b`-dimensional encoding using 2 blocks of `b` coordinates!
  let L := 2 * b - 2
  let bm1 := b - 1
  have hL_eq : L = bm1 + bm1 := by dsimp only [L, bm1]; omega
  let tag0 : Nat → Nat := fun s => n * (s % M) / M
  let tag1 : Nat → Nat := fun s => n * ((j * s) % M) / M
  have htag0_lt : ∀ s, tag0 s < n := fun s =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM_pos) hn_pos)
  have htag1_lt : ∀ s, tag1 s < n := fun s =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM_pos) hn_pos)
  let seed : Fin (M * n ^ L) → Nat := fun m => m.val / n ^ L
  let dig0 : Fin (M * n ^ L) → Fin bm1 → Nat := fun m i => (m.val / n ^ i.val) % n
  let dig1 : Fin (M * n ^ L) → Fin bm1 → Nat := fun m i => (m.val / n ^ (bm1 + i.val)) % n
  let enc : Fin (M * n ^ L) → (Fin (2 * b) → Fin n) := fun m t =>
    if ht0 : t.val < bm1 then ⟨dig0 m ⟨t.val, ht0⟩, Nat.mod_lt _ hn_pos⟩
    else if ht1 : t.val = bm1 then ⟨(2 * binSum bm1 (dig0 m) + tag0 (seed m)) % n, Nat.mod_lt _ hn_pos⟩
    else if ht2 : t.val < b + bm1 then ⟨dig1 m ⟨t.val - b, by omega⟩, Nat.mod_lt _ hn_pos⟩
    else ⟨(2 * binSum bm1 (dig1 m) + tag1 (seed m)) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, fun m1 m2 hne hall => ?_⟩
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ L)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ L)))
  -- Extract Block 0 and Block 1 proximity hypotheses from `hall`!
  have hb0_dig : ∀ i : Fin bm1, Close n 1 (dig0 m1 i) (dig0 m2 i) := fun i => by
    have hc := cycleNear_implies_close _ _ (hall ⟨i.val, by omega⟩)
    dsimp only [enc] at hc; simp only [i.isLt, ↓reduceDIte] at hc; exact hc
  have hb0_chk : Close n 1 ((2 * binSum bm1 (dig0 m1) + tag0 (seed m1)) % n)
                           ((2 * binSum bm1 (dig0 m2) + tag0 (seed m2)) % n) := by
    have hc := cycleNear_implies_close _ _ (hall ⟨bm1, by omega⟩)
    dsimp only [enc] at hc; simp only [Nat.lt_irrefl, ↓reduceDIte] at hc; exact hc
  have hb1_dig : ∀ i : Fin bm1, Close n 1 (dig1 m1 i) (dig1 m2 i) := fun i => by
    have hc := cycleNear_implies_close _ _ (hall ⟨b + i.val, by omega⟩)
    dsimp only [enc] at hc
    have h1 : ¬ (b + i.val < bm1) := by dsimp only [bm1]; omega
    have h2 : ¬ (b + i.val = bm1) := by dsimp only [bm1]; omega
    have h3 : b + i.val < b + bm1 := by omega
    simp only [h1, h2, h3, ↓reduceDIte] at hc
    have hsub : (⟨b + i.val - b, by omega⟩ : Fin bm1) = i := Fin.ext (by dsimp only; omega)
    rwa [hsub] at hc
  have hb1_chk : Close n 1 ((2 * binSum bm1 (dig1 m1) + tag1 (seed m1)) % n)
                           ((2 * binSum bm1 (dig1 m2) + tag1 (seed m2)) % n) := by
    have hc := cycleNear_implies_close _ _ (hall ⟨b + bm1, by dsimp only [bm1]; omega⟩)
    dsimp only [enc] at hc
    have h1 : ¬ (b + bm1 < bm1) := by dsimp only [bm1]; omega
    have h2 : ¬ (b + bm1 = bm1) := by dsimp only [bm1]; omega
    have h3 : ¬ (b + bm1 < b + bm1) := Nat.lt_irrefl _
    simp only [h1, h2, h3, ↓reduceDIte] at hc; exact hc
  have hsyn0 := syndrome_close_and_unique_all_b b n hb (by dsimp only [W] at hn_2W; omega)
    (dig0 m1) (dig0 m2) (fun _ => Nat.mod_lt _ hn_pos) (fun _ => Nat.mod_lt _ hn_pos)
    (tag0 (seed m1)) (tag0 (seed m2)) (htag0_lt _) (htag0_lt _) hb0_dig hb0_chk
  have hsyn1 := syndrome_close_and_unique_all_b b n hb (by dsimp only [W] at hn_2W; omega)
    (dig1 m1) (dig1 m2) (fun _ => Nat.mod_lt _ hn_pos) (fun _ => Nat.mod_lt _ hn_pos)
    (tag1 (seed m1)) (tag1 (seed m2)) (htag1_lt _) (htag1_lt _) hb1_dig hb1_chk
  by_cases hseq : seed m1 = seed m2
  · have hd0 := hsyn0.2 (by rw [hseq])
    have hd1 := hsyn1.2 (by rw [hseq])
    apply hne; apply Fin.ext
    refine eq_of_base_n_digits n hn_pos L m1.val m2.val hseq (fun i hi => ?_)
    by_cases hlt : i < bm1
    · exact hd0 ⟨i, hlt⟩
    · have := hd1 ⟨i - bm1, by omega⟩
      dsimp only [dig1] at this
      rwa [show bm1 + (i - bm1) = i by omega] at this
  · have hsep : ∀ s1 s2 : Nat, s1 < s2 → s2 < M →
        ¬ Close n (W - 1) (tag0 s1) (tag0 s2) ∨ ¬ Close n (W - 1) (tag1 s1) (tag1 s2) := by
      intro s1 s2 hs12 hs2M
      rcases hcov ⟨s2 - s1, by omega⟩ (by dsimp only; omega) with hw0 | hw1
      · left; dsimp only [tag0]
        have hadd : s2 % M = (s1 % M + (s2 - s1)) % M := by
          rw [Nat.mod_eq_of_lt hs2M, Nat.mod_eq_of_lt (by omega : s1 < M),
              show s1 + (s2 - s1) = s2 by omega, Nat.mod_eq_of_lt hs2M]
        rw [hadd]
        exact rounded_apart_W hW_pos hn_2W hM_pos (Nat.mod_lt _ hM_pos) (by omega) hw0
      · right; dsimp only [tag1]
        have hadd : (j * s2) % M = ((j * s1) % M + (j * (s2 - s1)) % M) % M := by
          calc (j * s2) % M = (j * (s1 + (s2 - s1))) % M := by congr 2; omega
            _ = ((j * s1) % M + (j * (s2 - s1)) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
        rw [hadd]
        exact rounded_apart_W hW_pos hn_2W hM_pos (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) hw1
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · rcases hsep (seed m1) (seed m2) hlt hseed2 with h0 | h1
      · exact h0 hsyn0.1
      · exact h1 hsyn1.1
    · exact hseq heq
    · rcases hsep (seed m2) (seed m1) hgt hseed1 with h0 | h1
      · exact h0 (close_symm hsyn0.1)
      · exact h1 (close_symm hsyn1.1)

/-- **CROWN THEOREM 11b — INFINITE FERMAT-TYPE SHANNON CAPACITY TOWER (`∀ b ≥ 1`):**
    Specializing `j = 2^b`, `n = 4^b + 1`:
    `∀ b ≥ 1, HasCycleStrongPowIndep (4^b + 1) (2 * b) ((4^b + 1)^(2 * b - 1))`!
    Gives `C_5 → √5`, `C_17 → 17^{3/4}`, `C_65 → 65^{5/6} > 32.416127` (strictly beating
    `0TH-2026-084`'s `D = 8` `C_65` record `32.358681`!), `C_257 → 257^{7/8} > 128.437393`! -/
theorem shannon_capacity_fermat_tower_all_b (b : Nat) (hb : 1 ≤ b) :
    HasCycleStrongPowIndep (4 ^ b + 1) (2 * b) ((4 ^ b + 1) ^ (2 * b - 1)) := by
  have h4b : 4 ^ b = 2 ^ b * 2 ^ b := by
    rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow]
  have hbase := shannon_capacity_two_param_infinite_tower b (2 ^ b) (4 ^ b + 1) hb (Nat.le_refl _) (by omega)
  have hpow : (2 ^ b * 2 ^ b + 1) * (4 ^ b + 1) ^ (2 * b - 2) = (4 ^ b + 1) ^ (2 * b - 1) := by
    rw [← h4b, Nat.mul_comm, ← Nat.pow_succ, show (2 * b - 2).succ = 2 * b - 1 by omega]
  rwa [hpow] at hbase

/-- Concrete Fermat-Tower World-Record Corollaries (`C_65` beating `0TH-2026-084`, and `C_257`)! -/
theorem shannon_fermat_c65_and_c257_records :
    (HasCycleStrongPowIndep 65 6 (65 ^ 5) ∧ 32416127400968 ^ 6 ≤ 65 ^ 5 * (10 ^ 12) ^ 6) ∧
    (HasCycleStrongPowIndep 257 8 (257 ^ 7) ∧ 128437393344614 ^ 8 ≤ 257 ^ 7 * (10 ^ 12) ^ 8) :=
  ⟨⟨shannon_capacity_fermat_tower_all_b 3 (by decide), by decide +kernel⟩,
   ⟨shannon_capacity_fermat_tower_all_b 4 (by decide), by decide +kernel⟩⟩

/-! ### 8 New Zero-Overlap Pure-Kernel `D = 8` Records Filling Every Gap Through `C_83` -/

theorem cyclic_quotient_packing_d8 {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 4 → Nat)
    (hcov : ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 4, WideW n 4 M ((c k * d.val) % M)) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  have hn_pos : 0 < n := by omega
  let tag : Nat → Fin 4 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := fun i k =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
  let seed : Fin (M * n ^ 4) → Nat := fun m => m.val / n ^ 4
  let digit : Fin (M * n ^ 4) → Fin 4 → Nat := fun m k => (m.val / n ^ k.val) % n
  let enc : Fin (M * n ^ 4) → (Fin 8 → Fin n) := fun m j =>
    let k : Fin 4 := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then ⟨digit m k, Nat.mod_lt _ hn_pos⟩
    else ⟨(2 * digit m k + tag (seed m) k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, fun m1 m2 hne hall => ?_⟩
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ 4)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ 4)))
  have hblock : ∀ k : Fin 4,
      Close n 3 (tag (seed m1) k) (tag (seed m2) k) ∧
      (tag (seed m1) k = tag (seed m2) k → digit m1 k = digit m2 k) := by
    intro k; have hk := k.isLt
    have hc0 := cycleNear_implies_close _ _ (hall ⟨2 * k.val, by omega⟩)
    have hc1 := cycleNear_implies_close _ _ (hall ⟨2 * k.val + 1, by omega⟩)
    dsimp only [enc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    simp only [hev, ↓reduceIte, hod] at hc0 hc1; rw [hd0] at hc0; rw [hd1] at hc1
    have hsyn := syndrome_close_and_unique_all_b 2 n (by decide) (by omega)
      (fun _ => digit m1 k) (fun _ => digit m2 k) (fun _ => Nat.mod_lt _ hn_pos) (fun _ => Nat.mod_lt _ hn_pos)
      (tag (seed m1) k) (tag (seed m2) k) (htag_lt _ k) (htag_lt _ k)
      (fun _ => hc0) (by simpa [binSum] using hc1)
    exact ⟨hsyn.1, fun hteq => hsyn.2 hteq ⟨0, by decide⟩⟩
  by_cases hseq : seed m1 = seed m2
  · apply hne; apply Fin.ext
    refine eq_of_base_n_digits n hn_pos 4 m1.val m2.val hseq (fun i hi => ?_)
    exact (hblock ⟨i, hi⟩).2 (by rw [hseq])
  · have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 4, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      obtain ⟨k, hk⟩ := hcov ⟨j - i, by omega⟩ (by dsimp only; omega)
      refine ⟨k, ?_⟩
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * (j - i)) % M) % M := by
        calc (c k * j) % M = (c k * (i + (j - i))) % M := by congr 2; omega
          _ = ((c k * i) % M + (c k * (j - i)) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
      dsimp only [tag]; rw [hadd]
      exact rounded_apart_W (by decide) hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · obtain ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2
      exact hnot (hblock k).1
    · exact hseq heq
    · obtain ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1
      exact hnot (close_symm (hblock k).1)

def checkWideSym (n M c1 c2 c3 : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
      let ok (c : Nat) : Bool :=
        let s := (c * (d + 1)) % M
        4 * M ≤ n * s && n * s ≤ (n - 4) * M
      (ok c1 || ok c2 || ok c3) && checkWideSym n M c1 c2 c3 d

theorem checkWideSym_sound (n M c1 c2 c3 : Nat) :
    ∀ lim : Nat, checkWideSym n M c1 c2 c3 lim = true →
    ∀ d : Nat, 1 ≤ d → d ≤ lim →
      ∃ k : Fin 4, WideW n 4 M (([1, c1, c2, c3][k.val]! * d) % M) := by
  intro lim; induction lim with
  | zero => intro _ d hd1 hd0; omega
  | succ lim ih =>
    intro hcheck d hd1 hdle
    simp only [checkWideSym, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨hcur, hrest⟩
    by_cases hdeq : d = lim + 1
    · subst hdeq; rcases hcur with (h1 | h2) | h3
      · exact ⟨⟨1, by decide⟩, h1⟩
      · exact ⟨⟨2, by decide⟩, h2⟩
      · exact ⟨⟨3, by decide⟩, h3⟩
    · exact ih hrest d hd1 (by omega)

theorem packing_d8_of_sym {n M c1 c2 c3 lim : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hlim : 4 * M ≤ n * (lim + 1))
    (hchk : checkWideSym n M c1 c2 c3 lim = true) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  apply cyclic_quotient_packing_d8 hn hM (fun k => [1, c1, c2, c3][k.val]!)
  intro d hne; have hdlt := d.isLt
  by_cases hmid : 4 * M ≤ n * d.val ∧ n * d.val ≤ (n - 4) * M
  · refine ⟨⟨0, by decide⟩, ?_⟩
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
               Nat.one_mul, Nat.mod_eq_of_lt hdlt]; exact hmid
  · by_cases hlo : n * d.val < 4 * M
    · have hdle : d.val ≤ lim := by
        cases Nat.lt_or_ge lim d.val with
        | inr h => exact h
        | inl hgt => exfalso; have : n * (lim + 1) ≤ n * d.val := Nat.mul_le_mul_left n hgt; omega
      exact checkWideSym_sound n M c1 c2 c3 lim hchk d.val (by omega) hdle
    · let e := M - d.val
      have hne_lt : n * e < 4 * M := by
        have h1 : n * e + n * d.val = n * M := by rw [← Nat.mul_add, show e + d.val = M by dsimp only [e]; omega]
        have h2 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
        omega
      have hele : e ≤ lim := by
        cases Nat.lt_or_ge lim e with
        | inr h => exact h
        | inl hgt => exfalso; have : n * (lim + 1) ≤ n * e := Nat.mul_le_mul_left n hgt; omega
      obtain ⟨k, hk⟩ := checkWideSym_sound n M c1 c2 c3 lim hchk e (by dsimp only [e]; omega) hele
      refine ⟨k, ?_⟩
      have he_eq : M - e = d.val := by dsimp only [e]; omega
      have hsym := wideW_neg_symm (by decide) hn hM (show e < M by dsimp only [e]; omega) hk
      rwa [he_eq] at hsym

/-- **CROWN THEOREM 11c — 8 Zero-Overlap `D = 8` Odd-Cycle Shannon Records (`C_47..C_83`):** -/
theorem c47_shannon_d8_record :
    HasCycleStrongPowIndep 47 8 80729442464 ∧ 23087610877827 ^ 8 ≤ 80729442464 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 47) (M := 16544) (c1 := 11) (c2 := 128) (c3 := 1413) (lim := 1407)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c51_shannon_d8_record :
    HasCycleStrongPowIndep 51 8 157311218853 ∧ 25095448517506 ^ 8 ≤ 157311218853 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 51) (M := 23253) (c1 := 12) (c2 := 152) (c3 := 1827) (lim := 1823)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c55_shannon_d8_record :
    HasCycleStrongPowIndep 55 8 291145435625 ∧ 27102774284188 ^ 8 ≤ 291145435625 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 55) (M := 31817) (c1 := 13) (c2 := 178) (c3 := 2317) (lim := 2313)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c59_shannon_d8_record :
    HasCycleStrongPowIndep 59 8 515460419579 ∧ 29108807586956 ^ 8 ≤ 515460419579 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 59) (M := 42539) (c1 := 14) (c2 := 206) (c3 := 2885) (lim := 2883)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c71_shannon_d8_record :
    HasCycleStrongPowIndep 71 8 2308041338506 ∧ 35107948117170 ^ 8 ≤ 2308041338506 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 71) (M := 90826) (c1 := 17) (c2 := 301) (c3 := 5117) (lim := 5116)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c75_shannon_d8_record :
    HasCycleStrongPowIndep 75 8 3588046875000 ∧ 37098578019097 ^ 8 ≤ 3588046875000 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 75) (M := 113400) (c1 := 18) (c2 := 336) (c3 := 6048) (lim := 6047)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c79_shannon_d8_record :
    HasCycleStrongPowIndep 79 8 5466371217783 ∧ 39103208184813 ^ 8 ≤ 5466371217783 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 79) (M := 140343) (c1 := 19) (c2 := 374) (c3 := 7106) (lim := 7105)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c83_shannon_d8_record :
    HasCycleStrongPowIndep 83 8 8153814131010 ∧ 41107408702360 ^ 8 ≤ 8153814131010 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 83) (M := 171810) (c1 := 20) (c2 := 414) (c3 := 8289) (lim := 8279)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

end SatK4Shannon
end Unexplored
