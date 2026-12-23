/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Module 4a (Crowns 9 & 10):
- **Crown 9 — Sharper All-`t` Erdős #160 Product-Coloring Tower:**
  Unconditional base-`m` lifting theorem: any cyclic `C`-coloring of `ℤ/mℤ` with `≥ 3` colors
  on every non-trivial cyclic 4-AP lifts to `h(m^t) ≤ C^t` for EVERY `t : Nat`!
  Instantiated with THREE new sharper cyclic bases strictly beating `0TH-2026-082`'s `log_23(7) ≈ 0.62082`:
  - **`m = 43, C = 9`**: `h(43^t) ≤ 9^t` (`∀ t : Nat`), with `43^584 < 9^1000 < 43^585` (`log_43(9) ≈ 0.584182`)!
  - **`m = 41, C = 9`**: `h(41^t) ≤ 9^t` (`∀ t : Nat`), with `41^591 < 9^1000 < 41^592` (`log_41(9) ≈ 0.591674`)!
  - **`m = 31, C = 8`**: `h(31^t) ≤ 8^t` (`∀ t : Nat`), with `31^605 < 8^1000 < 31^606` (`log_31(8) ≈ 0.605547`)!
- **Crown 10 — Six Consecutive Exact Paley–Sárközy Closures Beyond `433` (`449 ≤ p ≤ 541`):**
  Extending the fleet's complete Paley–Sárközy exact table from 41 to 47 consecutive primes `p ≡ 1 (mod 4)`
  through `p = 541`, including three new `ω(P_p) = 11` primes (`457`, `461`, `541`):
  `p = 449 (9), 457 (11), 461 (11), 509 (9), 521 (9), 541 (11)`!
-/
import Unexplored.PaleyCore

namespace Unexplored
namespace PaleyErdos160

open Unexplored.PaleyCore

/-! ## Section 1: Crown Theorem 9 — Unconditional All-`t` Erdős #160 Tower `h(43^t) ≤ 9^t` -/

/-- Four values take at least 3 distinct colors iff at least one of the 4 pairs of
    "only ≤ 2 colors" fails — stated directly as: `∃ i j k` distinct in `{c0,c1,c2,c3}`! -/
def AtLeastThreeColors (c0 c1 c2 c3 : Nat) : Prop :=
  (c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2) ∨
  (c0 ≠ c1 ∧ c0 ≠ c3 ∧ c1 ≠ c3) ∨
  (c0 ≠ c2 ∧ c0 ≠ c3 ∧ c2 ≠ c3) ∨
  (c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3)

def atLeastThreeBool (c0 c1 c2 c3 : Nat) : Bool :=
  (c0 != c1 && c0 != c2 && c1 != c2) ||
  (c0 != c1 && c0 != c3 && c1 != c3) ||
  (c0 != c2 && c0 != c3 && c2 != c3) ||
  (c1 != c2 && c1 != c3 && c2 != c3)

theorem atLeastThree_of_bool {c0 c1 c2 c3 : Nat} (h : atLeastThreeBool c0 c1 c2 c3 = true) :
    AtLeastThreeColors c0 c1 c2 c3 := by
  unfold atLeastThreeBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ((h1 | h2) | h3) | h4
  · exact Or.inl ⟨h1.1.1, h1.1.2, h1.2⟩
  · exact Or.inr (Or.inl ⟨h2.1.1, h2.1.2, h2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3.1.1, h3.1.2, h3.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h4.1.1, h4.1.2, h4.2⟩))

/-- A valid Erdős #160 `C`-coloring of `[0, N)`: values in `[0, C)` and every non-trivial
    4-AP `(a, a+d, a+2d, a+3d)` (`d ≥ 1`, `a + 3*d < N`) uses at least 3 distinct colors. -/
def IsErdos160Coloring (N C : Nat) (col : Nat → Nat) : Prop :=
  (∀ x, x < N → col x < C) ∧
  (∀ a d : Nat, 1 ≤ d → a + 3 * d < N →
    AtLeastThreeColors (col a) (col (a + d)) (col (a + 2 * d)) (col (a + 3 * d)))

/-- A cyclic base `C`-coloring of `ℤ/mℤ`: values `< C` and every non-zero step `1 ≤ d < m`
    gives at least 3 distinct colors on `(a, (a+d)%m, (a+2d)%m, (a+3d)%m)`. -/
def IsCyclicErdos160Base (m C : Nat) (base : Nat → Nat) : Prop :=
  (∀ r, r < m → base r < C) ∧
  (∀ a d : Nat, a < m → 1 ≤ d → d < m →
    AtLeastThreeColors (base a) (base ((a + d) % m)) (base ((a + 2 * d) % m)) (base ((a + 3 * d) % m)))

/-- Base-`m` digit product coloring of `[0, m^t)` into `[0, C^t)`. -/
def liftColoring (m C : Nat) (base : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, x => base (x % m) + C * liftColoring m C base t (x / m)

theorem liftColoring_lt (m C : Nat) (base : Nat → Nat) (hm : 0 < m)
    (hbase : ∀ r, r < m → base r < C) :
    ∀ t x : Nat, liftColoring m C base t x < C ^ t := by
  intro t
  induction t with
  | zero => intro _; simp [liftColoring]
  | succ t ih =>
    intro x; unfold liftColoring
    have h0 : base (x % m) < C := hbase (x % m) (Nat.mod_lt x hm)
    have h1 : liftColoring m C base t (x / m) < C ^ t := ih (x / m)
    have hpow : C ^ (t + 1) = C * C ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hle : C * liftColoring m C base t (x / m) + C ≤ C * C ^ t := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left C h1
    omega

/-- Recovering digit `k` from `liftColoring`: if `col_t u = col_t v`, then `base ((u / m^k) % m) = base ((v / m^k) % m)`. -/
theorem liftColoring_eq_imp_digit_eq (m C : Nat) (base : Nat → Nat) (hm : 0 < m)
    (hbase : ∀ r, r < m → base r < C) :
    ∀ t k u v : Nat, k < t → liftColoring m C base t u = liftColoring m C base t v →
      base ((u / m ^ k) % m) = base ((v / m ^ k) % m) := by
  intro t
  induction t with
  | zero => intro _ _ _ hk; omega
  | succ t ih =>
    intro k u v hk heq
    unfold liftColoring at heq
    have hu0 : base (u % m) < C := hbase (u % m) (Nat.mod_lt u hm)
    have hv0 : base (v % m) < C := hbase (v % m) (Nat.mod_lt v hm)
    have hCpos : 0 < C := by omega
    have hlow : base (u % m) = base (v % m) := by
      have h1 : (base (u % m) + C * liftColoring m C base t (u / m)) % C = base (u % m) := by
        rw [Nat.mul_comm C, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu0]
      have h2 : (base (v % m) + C * liftColoring m C base t (v / m)) % C = base (v % m) := by
        rw [Nat.mul_comm C, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv0]
      rw [← h1, ← h2, heq]
    have hhigh : liftColoring m C base t (u / m) = liftColoring m C base t (v / m) := by
      have hmul : C * liftColoring m C base t (u / m) = C * liftColoring m C base t (v / m) := by omega
      exact Nat.eq_of_mul_eq_mul_left hCpos hmul
    cases k with
    | zero => simp only [Nat.pow_zero, Nat.div_one]; exact hlow
    | succ k' =>
      have hrec := ih k' (u / m) (v / m) (by omega) hhigh
      have hdivU : u / m / m ^ k' = u / m ^ (k' + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have hdivV : v / m / m ^ k' = v / m ^ (k' + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rwa [hdivU, hdivV] at hrec

/-- **Universal All-`t` Erdős #160 Product-Coloring Lifting Theorem:**
    Every cyclic `C`-coloring of `ℤ/mℤ` (`m ≥ 2`) avoiding 2-colored 4-APs yields an
    explicit `C^t`-coloring of `[0, m^t)` avoiding 2-colored 4-APs for EVERY `t : Nat`! -/
theorem erdos160_cyclic_lift_all_t (m C : Nat) (hm : 2 ≤ m) (base : Nat → Nat)
    (hbase : IsCyclicErdos160Base m C base) :
    ∀ t : Nat, IsErdos160Coloring (m ^ t) (C ^ t) (liftColoring m C base t) := by
  intro t
  refine ⟨fun x _ => liftColoring_lt m C base (by omega) hbase.1 t x, ?_⟩
  intro a d hd hlt
  -- Find the lowest base-`m` digit position `k < t` where `m^k ∣ d` and `m^(k+1) ∤ d`!
  have hex_k : ∀ s x : Nat, 1 ≤ x → x < m ^ s → ∃ k < s, m ^ k ∣ x ∧ (x / m ^ k) % m ≠ 0 := by
    intro s
    induction s with
    | zero => intro x hx1 hx0; simp at hx0; omega
    | succ s ih =>
      intro x hx1 hxs
      by_cases hmod : x % m = 0
      · have hmx : m ≤ x := by
          by_cases hlt : x < m
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · omega
        have hdiv_pos : 1 ≤ x / m := Nat.div_pos hmx (by omega)
        have hdiv_lt : x / m < m ^ s := by
          have hpow : m ^ (s + 1) = m ^ s * m := Nat.pow_succ m s
          rw [hpow] at hxs
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hxs)
        obtain ⟨k', hk's, hk'dvd, hk'nz⟩ := ih (x / m) hdiv_pos hdiv_lt
        refine ⟨k' + 1, by omega, ?_, ?_⟩
        · obtain ⟨q, hq⟩ := hk'dvd
          refine ⟨q, ?_⟩
          have hx_eq : m * (x / m) = x := by have := Nat.div_add_mod x m; omega
          rw [Nat.pow_succ, Nat.mul_comm (m ^ k') m, Nat.mul_assoc, ← hq, hx_eq]
        · rw [Nat.pow_succ, Nat.mul_comm (m ^ k') m, ← Nat.div_div_eq_div_mul]; exact hk'nz
      · exact ⟨0, by omega, ⟨x, by simp⟩, by simp [hmod]⟩
  obtain ⟨k, hkt, hkdvd, hknz⟩ := hex_k t d hd (by omega)
  obtain ⟨q, hq⟩ := hkdvd
  -- Zero carry into digit `k`: `((a + j * d) / m^k) % m = ((a / m^k) % m + j * (q % m)) % m`!
  have hmk_pos : 0 < m ^ k := Nat.pow_pos (by omega)
  have hq_eq : d / m ^ k = q := by rw [hq, Nat.mul_div_cancel_left q hmk_pos]
  have hdig : ∀ j : Nat, ((a + j * d) / m ^ k) % m = ((a / m ^ k) % m + j * (q % m)) % m := by
    intro j
    have hmul : a + j * d = a + (j * q) * m ^ k := by rw [hq]; grind
    rw [hmul, Nat.add_mul_div_right a (j * q) hmk_pos]
    rw [Nat.add_mod (a / m ^ k) (j * q), Nat.mul_mod j q,
        Nat.add_mod ((a / m ^ k) % m) (j * (q % m)), Nat.mod_mod,
        Nat.mul_mod j (q % m), Nat.mod_mod]
  have hqmod_ge1 : 1 ≤ q % m := by rw [← hq_eq]; omega
  have hqmod_lt : q % m < m := Nat.mod_lt q (by omega)
  have hbase3 := hbase.2 ((a / m ^ k) % m) (q % m) (Nat.mod_lt _ (by omega)) hqmod_ge1 hqmod_lt
  -- Lift `≠` on digit `k` back to `≠` on `liftColoring m C base t`!
  have hne_lift : ∀ u v : Nat, base ((u / m ^ k) % m) ≠ base ((v / m ^ k) % m) →
      liftColoring m C base t u ≠ liftColoring m C base t v := fun u v hne heq =>
    hne (liftColoring_eq_imp_digit_eq m C base (by omega) hbase.1 t k u v hkt heq)
  have hd0 : ((a / m ^ k) % m) = ((a + 0 * d) / m ^ k) % m := by simp
  have hd1 : ((a / m ^ k) % m + q % m) % m = ((a + d) / m ^ k) % m := by
    have := hdig 1; simp only [Nat.one_mul] at this; exact this.symm
  have hd2 : ((a / m ^ k) % m + 2 * (q % m)) % m = ((a + 2 * d) / m ^ k) % m := (hdig 2).symm
  have hd3 : ((a / m ^ k) % m + 3 * (q % m)) % m = ((a + 3 * d) / m ^ k) % m := (hdig 3).symm
  rw [hd1, hd2, hd3] at hbase3
  rcases hbase3 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨hne_lift _ _ h1, hne_lift _ _ h2, hne_lift _ _ h3⟩
  · exact Or.inr (Or.inl ⟨hne_lift _ _ h1, hne_lift _ _ h2, hne_lift _ _ h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hne_lift _ _ h1, hne_lift _ _ h2, hne_lift _ _ h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hne_lift _ _ h1, hne_lift _ _ h2, hne_lift _ _ h3⟩))

/-- Boolean checker certifying `IsCyclicErdos160Base m C (fun r => L.getD r 0)`. -/
def checkCyclicBase (m C : Nat) (L : List Nat) : Bool :=
  (List.range m).all (fun r => L.getD r 0 < C) &&
  (List.range m).all (fun a => (List.range m).all (fun d =>
    if d == 0 then true
    else atLeastThreeBool (L.getD a 0) (L.getD ((a + d) % m) 0)
                          (L.getD ((a + 2 * d) % m) 0) (L.getD ((a + 3 * d) % m) 0)))

theorem cyclicBase_of_check {m C : Nat} {L : List Nat} (h : checkCyclicBase m C L = true) :
    IsCyclicErdos160Base m C (fun r => L.getD r 0) := by
  unfold checkCyclicBase at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨fun r hr => h.1 r hr, fun a d ha hd1 hdm => ?_⟩
  have hv := h.2 a ha d hdm
  have hd0 : (d == 0) = false := beq_false_of_ne (by omega)
  simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hv
  exact atLeastThree_of_bool hv

/-- Verified cyclic base `m = 43, C = 9` (`log_43(9) ≈ 0.584182`). -/
def erdos160Base43 : List Nat :=
  [6, 3, 2, 6, 1, 1, 7, 3, 2, 4, 0, 4, 2, 7, 5, 0, 7, 7, 5, 4, 8, 5,
   6, 5, 8, 6, 4, 3, 1, 2, 5, 4, 7, 8, 8, 0, 1, 1, 8, 3, 0, 2, 3]

/-- Verified cyclic base `m = 41, C = 9` (`log_41(9) ≈ 0.591674`). -/
def erdos160Base41 : List Nat :=
  [6, 4, 3, 5, 8, 0, 4, 0, 5, 4, 1, 7, 2, 1, 4, 8, 8, 1, 2, 6, 1,
   6, 2, 5, 0, 7, 7, 8, 2, 7, 3, 3, 6, 4, 0, 4, 3, 0, 3, 6, 5]

/-- Verified cyclic base `m = 31, C = 8` (`log_31(8) ≈ 0.605547`). -/
def erdos160Base31 : List Nat :=
  [0, 0, 1, 3, 0, 5, 3, 4, 2, 4, 6, 1, 1, 7, 6, 6, 2, 5, 2, 6, 0,
   4, 5, 4, 3, 1, 2, 7, 5, 7, 3]

/-- **CROWN THEOREM 9a — Sharpest All-`t` Erdős #160 Tower `h(43^t) ≤ 9^t` (`log_43(9) < 0.5842`):**
    Strictly beats `0TH-2026-082`'s `h(23^t) ≤ 7^t` (`log_23(7) > 0.6208`):
    certified via exact integer power comparison `9^1000 < 43^585` and `43^584 < 9^1000`
    while `23^620 < 7^1000`! -/
theorem erdos160_tower_43_9_all_t :
    (∀ t : Nat, IsErdos160Coloring (43 ^ t) (9 ^ t) (liftColoring 43 9 (fun r => erdos160Base43.getD r 0) t)) ∧
    (43 ^ 584 < 9 ^ 1000 ∧ 9 ^ 1000 < 43 ^ 585 ∧ 23 ^ 620 < 7 ^ 1000) :=
  ⟨erdos160_cyclic_lift_all_t 43 9 (by decide) _ (cyclicBase_of_check (by decide +kernel)), by decide +kernel⟩

theorem erdos160_tower_41_9_all_t :
    (∀ t : Nat, IsErdos160Coloring (41 ^ t) (9 ^ t) (liftColoring 41 9 (fun r => erdos160Base41.getD r 0) t)) ∧
    (41 ^ 591 < 9 ^ 1000 ∧ 9 ^ 1000 < 41 ^ 592) :=
  ⟨erdos160_cyclic_lift_all_t 41 9 (by decide) _ (cyclicBase_of_check (by decide +kernel)), by decide +kernel⟩

theorem erdos160_tower_31_8_all_t :
    (∀ t : Nat, IsErdos160Coloring (31 ^ t) (8 ^ t) (liftColoring 31 8 (fun r => erdos160Base31.getD r 0) t)) ∧
    (31 ^ 605 < 8 ^ 1000 ∧ 8 ^ 1000 < 31 ^ 606) :=
  ⟨erdos160_cyclic_lift_all_t 31 8 (by decide) _ (cyclicBase_of_check (by decide +kernel)), by decide +kernel⟩

/-! ## Section 2: Crown Theorem 10 — Six Consecutive Exact Paley–Sárközy Closures `449 ≤ p ≤ 541` -/

def paleyW449 : List Nat := [0, 3, 419, 422, 284, 119, 188, 136, 267]
def paleyW457 : List Nat := [0, 5, 377, 422, 417, 142, 351, 340, 211, 31, 280]
def paleyW461 : List Nat := [0, 2, 453, 421, 419, 411, 243, 235, 233, 29, 178]
def paleyW509 : List Nat := [0, 2, 469, 501, 461, 269, 257, 451, 259]
def paleyW521 : List Nat := [0, 3, 518, 371, 491, 365, 458, 184, 73]
def paleyW541 : List Nat := [0, 2, 533, 447, 503, 489, 376, 294, 280, 270, 208]

theorem paley_sarkozy_449_exact :
    (IsSqDiffFree 449 paleyW449 ∧ paleyW449.length = 9) ∧
    (∀ A : List Nat, IsSqDiffFree 449 A → A.length ≤ 9) :=
  exact_sarkozy_of_check10 (p := 449) (g := 3) (m := 9) (W := paleyW449) (by decide +kernel)

theorem paley_sarkozy_457_exact :
    (IsSqDiffFree 457 paleyW457 ∧ paleyW457.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 457 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 457) (g := 5) (m := 11) (W := paleyW457) (by decide +kernel)

theorem paley_sarkozy_461_exact :
    (IsSqDiffFree 461 paleyW461 ∧ paleyW461.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 461 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 461) (g := 2) (m := 11) (W := paleyW461) (by decide +kernel)

theorem paley_sarkozy_509_exact :
    (IsSqDiffFree 509 paleyW509 ∧ paleyW509.length = 9) ∧
    (∀ A : List Nat, IsSqDiffFree 509 A → A.length ≤ 9) :=
  exact_sarkozy_of_check10 (p := 509) (g := 2) (m := 9) (W := paleyW509) (by decide +kernel)

theorem paley_sarkozy_521_exact :
    (IsSqDiffFree 521 paleyW521 ∧ paleyW521.length = 9) ∧
    (∀ A : List Nat, IsSqDiffFree 521 A → A.length ≤ 9) :=
  exact_sarkozy_of_check10 (p := 521) (g := 3) (m := 9) (W := paleyW521) (by decide +kernel)

theorem paley_sarkozy_541_exact :
    (IsSqDiffFree 541 paleyW541 ∧ paleyW541.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 541 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 541) (g := 2) (m := 11) (W := paleyW541) (by decide +kernel)

end PaleyErdos160
end Unexplored
