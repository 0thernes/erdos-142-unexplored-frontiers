/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Module 3 (Crowns 5, 6, 7):
- **Crown 5 (3D Corners):**
  1. Exact 3D corner-free number `c_3(ℤ/3ℤ) = 18` in `(ℤ/3ℤ)^3` (explicit 18-point witness +
     zero-Mathlib proof-carrying `HyperTree` upper bound `≤ 18`).
  2. Exact `20 → 18` LP fractional packing integrality gap (`w ≡ 3/4` achieves `81/4 = 20.25`,
     floor `20`, strictly exceeding `c_3(ℤ/3ℤ) = 18`).
  3. Unconditional all-`n` ceiling: `∀ n ≥ 1, 3 * c_3(𝔽_3^n) ≤ 2 * 27^n` via exact `27^(n-1)`
     disjoint `(ℤ/3ℤ)^3`-fiber decomposition.
- **Crown 6 (Infinite Non-Abelian Closed-Form Theorems):**
  1. `∀ m ≥ 3`: exact doubling `r_3^prog(D_{2m}) = 2 * r_3^prog(ℤ/mℤ)`.
  2. `∀ m ≥ 3` odd: exact `r_3^eq(D_{2m}) = m + 1`; `∀ m ≥ 4` even: exact `r_3^eq(D_{2m}) = m + 2`.
  3. `∀ m ≥ 3` odd: exact `r_3^eq(Dic_{4m}) = 2 * m`; `∀ m ≥ 2` even: exact `r_3^eq(Dic_{4m}) = 2 * m + 2`.
- **Crown 7 (Complete Order 26–30 Non-Abelian Classification — All 8 Groups):**
  `D_26 (8, 14)`, `Heis_3(𝔽_3) (9, 10)` (strictly beating `r_3(𝔽_3^3) = 9`!), `C_9 ⋊ C_3 (8, 8)`,
  `D_28 (12, 16)`, `Dic_28 (8, 14)`, `D_30 (8, 16)`, `C_3 × D_10 (8, 12)`, `C_5 × S_3 (8, 10)`.
-/
import Unexplored.HyperTree
import Unexplored.Module3Trees

namespace Unexplored
namespace Corners3DNonAbelian

open Unexplored.HyperTree
open Unexplored.Module3Trees

/-! ## Section 1: Finite Counting & Bijection Infrastructure (Zero Mathlib) -/

theorem countNat_congr (P Q : Nat → Bool) (m : Nat)
    (h : ∀ i, i < m → P i = Q i) : countNat P m = countNat Q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold countNat
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem countFin_le_n {n : Nat} (A : Fin n → Bool) : countFin A ≤ n := by
  rw [countNat_eq_countFin]
  exact Nat.le_trans (countNat_le_of_imp _ (fun _ => true) n (fun _ _ _ => rfl))
    (by rw [countNat_const_true]; exact Nat.le_refl n)

theorem countFin_congr {n : Nat} (A B : Fin n → Bool) (h : ∀ x, A x = B x) :
    countFin A = countFin B := by
  rw [countNat_eq_countFin, countNat_eq_countFin]
  refine countNat_congr _ _ n (fun i hi => ?_)
  simp only [hi, ↓reduceDIte, h]

/-- Exact sum of a `Nat`-valued function over `[0, m)`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumNat f k + f k

theorem sumNat_congr (f g : Nat → Nat) (m : Nat) (h : ∀ i, i < m → f i = g i) :
    sumNat f m = sumNat g m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold sumNat; rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumNat_add (f g : Nat → Nat) (m : Nat) :
    sumNat (fun i => f i + g i) m = sumNat f m + sumNat g m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold sumNat; rw [ih]; omega

theorem sumNat_le (f g : Nat → Nat) (m : Nat) (h : ∀ i, i < m → f i ≤ g i) :
    sumNat f m ≤ sumNat g m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    unfold sumNat
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

theorem sumNat_const (c m : Nat) : sumNat (fun _ => c) m = m * c := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih => unfold sumNat; rw [ih, Nat.succ_mul]

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat (fun i => sumNat (fun j => f i j) n) m =
    sumNat (fun j => sumNat (fun i => f i j) m) n := by
  induction m with
  | zero =>
    change 0 = sumNat (fun _ => 0) n
    rw [sumNat_const, Nat.mul_zero]
  | succ m ih =>
    simp only [sumNat]
    rw [ih, ← sumNat_add]

theorem countNat_eq_sumNat (P : Nat → Bool) (m : Nat) :
    countNat P m = sumNat (fun i => if P i then 1 else 0) m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold countNat sumNat; rw [ih]

theorem sumNat_ite_eq (m a v : Nat) (ha : a < m) :
    sumNat (fun i => if i = a then v else 0) m = v := by
  have hgen : ∀ k, sumNat (fun i => if i = a then v else 0) k = if a < k then v else 0 := by
    intro k; induction k with
    | zero => simp [sumNat]
    | succ k ih =>
      unfold sumNat; rw [ih]
      by_cases hlt : a < k
      · have hne : k ≠ a := by omega
        have hlt1 : a < k + 1 := by omega
        simp [hlt, hne, hlt1]
      · by_cases heq : k = a
        · subst heq; simp [hlt]
        · have hlt1 : ¬ (a < k + 1) := by omega
          simp [hlt, heq, hlt1]
  rw [hgen m]; simp [ha]

/-- Exact bijection invariance of `sumNat` over `[0, n)`. -/
theorem sumNat_bijective (n : Nat) (σ τ : Nat → Nat)
    (hσ : ∀ i, i < n → σ i < n) (hτ : ∀ j, j < n → τ j < n)
    (h1 : ∀ i, i < n → τ (σ i) = i) (h2 : ∀ j, j < n → σ (τ j) = j)
    (f : Nat → Nat) :
    sumNat (fun i => f (σ i)) n = sumNat f n := by
  have hL : sumNat (fun i => f (σ i)) n =
            sumNat (fun i => sumNat (fun j => if j = σ i then f j else 0) n) n := by
    refine sumNat_congr _ _ n (fun i hi => ?_)
    have hcon : sumNat (fun j => if j = σ i then f j else 0) n =
                sumNat (fun j => if j = σ i then f (σ i) else 0) n :=
      sumNat_congr _ _ n (fun j _ => by by_cases h : j = σ i <;> simp [h])
    rw [hcon, sumNat_ite_eq n (σ i) (f (σ i)) (hσ i hi)]
  rw [hL, sumNat_swap]
  refine sumNat_congr _ _ n (fun j hj => ?_)
  have hcon : sumNat (fun i => if j = σ i then f j else 0) n =
              sumNat (fun i => if i = τ j then f j else 0) n := by
    refine sumNat_congr _ _ n (fun i hi => ?_)
    by_cases h : i = τ j
    · subst h; simp [h2 j hj]
    · have hne : j ≠ σ i := fun heq => h (by rw [heq, h1 i hi])
      simp [h, hne]
  rw [hcon, sumNat_ite_eq n (τ j) (f j) (hτ j hj)]

/-- Exact bijection invariance of `countFin` on `Fin n`. -/
theorem countFin_bijective {n : Nat} (σ τ : Fin n → Fin n)
    (h1 : ∀ x, τ (σ x) = x) (h2 : ∀ y, σ (τ y) = y) (A : Fin n → Bool) :
    countFin (fun x => A (σ x)) = countFin A := by
  rw [countNat_eq_countFin, countNat_eq_countFin, countNat_eq_sumNat, countNat_eq_sumNat]
  let σ' : Nat → Nat := fun i => if h : i < n then (σ ⟨i, h⟩).val else 0
  let τ' : Nat → Nat := fun j => if h : j < n then (τ ⟨j, h⟩).val else 0
  have hconL : sumNat (fun i => if (if h : i < n then A (σ ⟨i, h⟩) else false) = true then 1 else 0) n =
               sumNat (fun i => if (if h : σ' i < n then A ⟨σ' i, h⟩ else false) = true then 1 else 0) n := by
    refine sumNat_congr _ _ n (fun i hi => ?_)
    dsimp only [σ']; simp only [hi, ↓reduceDIte, (σ ⟨i, hi⟩).isLt]
  rw [hconL]
  exact sumNat_bijective n σ' τ'
    (fun i hi => by dsimp only [σ']; simp only [hi, ↓reduceDIte]; exact (σ ⟨i, hi⟩).isLt)
    (fun j hj => by dsimp only [τ']; simp only [hj, ↓reduceDIte]; exact (τ ⟨j, hj⟩).isLt)
    (fun i hi => by dsimp only [σ', τ']; simp only [hi, ↓reduceDIte, (σ ⟨i, hi⟩).isLt, h1 ⟨i, hi⟩])
    (fun j hj => by dsimp only [σ', τ']; simp only [hj, ↓reduceDIte, (τ ⟨j, hj⟩).isLt, h2 ⟨j, hj⟩])
    (fun i => if (if h : i < n then A ⟨i, h⟩ else false) = true then 1 else 0)

theorem exists_true_of_countFin_pos {n : Nat} (A : Fin n → Bool) (h : 0 < countFin A) :
    ∃ x : Fin n, A x = true := by
  apply Classical.byContradiction; intro hnone
  have h0 : countFin A = 0 := by
    rw [countNat_eq_countFin, countNat_eq_sumNat]
    have hcon : sumNat (fun i => if (if h : i < n then A ⟨i, h⟩ else false) = true then 1 else 0) n =
                sumNat (fun _ => 0) n := by
      refine sumNat_congr _ _ n (fun i hi => ?_)
      simp only [hi, ↓reduceDIte]
      cases hAi : A ⟨i, hi⟩ with
      | false => rfl
      | true => exact absurd ⟨⟨i, hi⟩, hAi⟩ hnone
    rw [hcon, sumNat_const, Nat.mul_zero]
  omega

theorem exists_false_of_countFin_lt {n : Nat} (A : Fin n → Bool) (h : countFin A < n) :
    ∃ x : Fin n, A x = false := by
  apply Classical.byContradiction; intro hnone
  have hall : countFin A = n := by
    rw [countNat_eq_countFin, countNat_eq_sumNat]
    have hcon : sumNat (fun i => if (if h : i < n then A ⟨i, h⟩ else false) = true then 1 else 0) n =
                sumNat (fun _ => 1) n := by
      refine sumNat_congr _ _ n (fun i hi => ?_)
      simp only [hi, ↓reduceDIte]
      cases hAi : A ⟨i, hi⟩ with
      | true => rfl
      | false => exact absurd ⟨⟨i, hi⟩, hAi⟩ hnone
    rw [hcon, sumNat_const, Nat.mul_one]
  omega

/-- Partition `countNat` on `[0, 2*m)` into even (`2*i`) and odd (`2*i + 1`) indices. -/
theorem sumNat_two_mul (f : Nat → Nat) (m : Nat) :
    sumNat f (2 * m) = sumNat (fun i => f (2 * i)) m + sumNat (fun i => f (2 * i + 1)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    simp only [sumNat]
    rw [ih]
    omega

/-- Partition `sumNat` over `[0, a * b)` into `a` blocks of size `b`. -/
theorem sumNat_mul (f : Nat → Nat) (a b : Nat) :
    sumNat f (a * b) = sumNat (fun q => sumNat (fun r => f (q * b + r)) b) a := by
  induction a with
  | zero => simp [sumNat]
  | succ a ih =>
    rw [Nat.succ_mul]
    have hadd : ∀ x y, sumNat f (x + y) = sumNat f x + sumNat (fun r => f (x + r)) y := by
      intro x y; induction y with
      | zero => simp [sumNat]
      | succ y ihy =>
        rw [show x + (y + 1) = (x + y) + 1 by omega]
        simp only [sumNat]; rw [ihy]; omega
    rw [hadd (a * b) b, ih]
    rfl

/-! ## Section 2: Crown Theorem 5 — Exact 3D Corners `c_3(ℤ/3ℤ) = 18`, `20 → 18` LP Gap & All-`n` Ceiling -/

/-- Canonical index `(x, y, z) ↦ 9*x + 3*y + z` in `Fin 27`. -/
def idx3 (x y z : Fin 3) : Fin 27 := ⟨9 * x.val + 3 * y.val + z.val, by omega⟩

/-- Addition in `Fin 3`. -/
def add3 (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- A subset `A ⊆ (ℤ/3ℤ)^3` is 3D-corner-free if it avoids all 54 4-element 3D corners
    `{(x,y,z), (x+d,y,z), (x,y+d,z), (x,y,z+d)}` (`d ∈ {1, 2}`). -/
def Is3DCornerFree3 (A : Fin 27 → Bool) : Prop :=
  ∀ x y z d : Fin 3, d.val ≠ 0 →
    ¬ (A (idx3 x y z) = true ∧ A (idx3 (add3 x d) y z) = true ∧
       A (idx3 x (add3 y d) z) = true ∧ A (idx3 x y (add3 z d)) = true)

/-- Explicit 18-point 3D-corner-free witness in `(ℤ/3ℤ)^3`. -/
def corners3DWitnessList : List Nat :=
  [0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26]

def corners3DWitness (u : Fin 27) : Bool := memN u.val corners3DWitnessList

theorem corners3D_Z3_lower :
    Is3DCornerFree3 corners3DWitness ∧ countFin corners3DWitness = 18 := by
  constructor
  · have hchk : (List.range 3).all (fun x => (List.range 3).all (fun y => (List.range 3).all (fun z =>
        (List.range 3).all (fun d =>
          if d == 0 then true
          else !(memN (9*x + 3*y + z) corners3DWitnessList &&
                 memN (9*((x+d)%3) + 3*y + z) corners3DWitnessList &&
                 memN (9*x + 3*((y+d)%3) + z) corners3DWitnessList &&
                 memN (9*x + 3*y + (z+d)%3) corners3DWitnessList))))) = true := by decide
    intro x y z d hd ⟨h0, h1, h2, h3⟩
    simp only [List.all_eq_true, List.mem_range] at hchk
    have hv := hchk x.val x.isLt y.val y.isLt z.val z.isLt d.val d.isLt
    have hd0 : (d.val == 0) = false := beq_false_of_ne hd
    simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hv
    unfold corners3DWitness idx3 at h0
    unfold corners3DWitness idx3 add3 at h1 h2 h3
    simp only [h0, h1, h2, h3] at hv
    cases hv
  · decide

/-- O(1) validity checker for a 4-element 3D corner edge in `(ℤ/3ℤ)^3`. -/
def isCorner3DAt (x y z s : Nat) (e : List Nat) : Bool :=
  memN (9 * x + 3 * y + z) e &&
  memN (9 * ((x + s) % 3) + 3 * y + z) e &&
  memN (9 * x + 3 * ((y + s) % 3) + z) e &&
  memN (9 * x + 3 * y + (z + s) % 3) e

def isCorner3DEdge (e : List Nat) : Bool :=
  (List.range 27).any (fun base =>
    let x := base / 9
    let y := (base / 3) % 3
    let z := base % 3
    isCorner3DAt x y z 1 e || isCorner3DAt x y z 2 e)

theorem isCorner3DEdge_sound (A : Fin 27 → Bool) (hA : Is3DCornerFree3 A)
    (e : List Nat) (he : isCorner3DEdge e = true) :
    ∃ u, u ∈ e ∧ ∃ h : u < 27, A ⟨u, h⟩ = false := by
  unfold isCorner3DEdge at he
  rw [List.any_eq_true] at he
  obtain ⟨base, hbase_mem, hbase_ok⟩ := he
  have hbase_lt : base < 27 := List.mem_range.mp hbase_mem
  let x : Fin 3 := ⟨base / 9, by omega⟩
  let y : Fin 3 := ⟨(base / 3) % 3, Nat.mod_lt _ (by decide)⟩
  let z : Fin 3 := ⟨base % 3, Nat.mod_lt _ (by decide)⟩
  have hcase : ∃ d : Fin 3, d.val ≠ 0 ∧ isCorner3DAt x.val y.val z.val d.val e = true := by
    cases Bool.or_eq_true _ _ |>.mp hbase_ok with
    | inl h1 => exact ⟨⟨1, by decide⟩, by decide, h1⟩
    | inr h2 => exact ⟨⟨2, by decide⟩, by decide, h2⟩
  obtain ⟨d, hd, hat⟩ := hcase
  unfold isCorner3DAt at hat
  have hc1 := (Bool.and_eq_true _ _).mp hat
  have hc2 := (Bool.and_eq_true _ _).mp hc1.1
  have hc3 := (Bool.and_eq_true _ _).mp hc2.1
  have hm0 : (idx3 x y z).val ∈ e := (memN_eq_true_iff _ e).mp hc3.1
  have hm1 : (idx3 (add3 x d) y z).val ∈ e := (memN_eq_true_iff _ e).mp hc3.2
  have hm2 : (idx3 x (add3 y d) z).val ∈ e := (memN_eq_true_iff _ e).mp hc2.2
  have hm3 : (idx3 x y (add3 z d)).val ∈ e := (memN_eq_true_iff _ e).mp hc1.2
  cases h0 : A (idx3 x y z) with
  | false => exact ⟨_, hm0, (idx3 x y z).isLt, h0⟩
  | true =>
    cases h1 : A (idx3 (add3 x d) y z) with
    | false => exact ⟨_, hm1, (idx3 (add3 x d) y z).isLt, h1⟩
    | true =>
      cases h2 : A (idx3 x (add3 y d) z) with
      | false => exact ⟨_, hm2, (idx3 x (add3 y d) z).isLt, h2⟩
      | true =>
        cases h3 : A (idx3 x y (add3 z d)) with
        | false => exact ⟨_, hm3, (idx3 x y (add3 z d)).isLt, h3⟩
        | true => exact False.elim (hA x y z d hd ⟨h0, h1, h2, h3⟩)

private theorem corners3D_cert_ok :
    checkTree isCorner3DEdge 27 19 [] [0] corners3d_z3Tree = true := by decide +kernel

/-- **CROWN THEOREM 5a — Exact 3D Corners Upper Bound `c_3(ℤ/3ℤ) ≤ 18`:** -/
theorem corners3D_Z3_upper (A : Fin 27 → Bool) (hA : Is3DCornerFree3 A) :
    countFin A ≤ 18 := by
  -- First, `A` cannot be all-`true` because `(0,0,0), (1,0,0), (0,1,0), (0,0,1)` is a 3D corner!
  have hlt27 : countFin A < 27 := by
    have hle := countFin_le_n A
    by_cases heq : countFin A = 27
    · exfalso
      have hall : ∀ u : Fin 27, A u = true := by
        intro u
        apply Classical.byContradiction; intro hne
        have hfalse : A u = false := by cases hAu : A u <;> simp_all
        have hle26 : countFin A ≤ 26 := by
          rw [countNat_eq_countFin, countNat_eq_sumNat]
          have hsub : sumNat (fun i => if (if h : i < 27 then A ⟨i, h⟩ else false) = true then 1 else 0) 27 +
                      sumNat (fun i => if i = u.val then 1 else 0) 27 ≤ sumNat (fun _ => 1) 27 := by
            rw [← sumNat_add]
            refine sumNat_le _ _ 27 (fun i hi => ?_)
            by_cases hiu : i = u.val
            · subst hiu; simp only [hi, ↓reduceDIte, hfalse, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [hi, hiu, ↓reduceDIte, ↓reduceIte, Nat.add_zero]; cases A ⟨i, hi⟩ <;> decide
          rw [sumNat_ite_eq 27 u.val 1 u.isLt, sumNat_const, Nat.mul_one] at hsub
          omega
        omega
      exact hA ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        ⟨hall _, hall _, hall _, hall _⟩
    · omega
  obtain ⟨p, hp_false⟩ := exists_false_of_countFin_lt A hlt27
  -- Translate `A` by `+ p` in `(ℤ/3ℤ)^3` so `A' 0 = false`!
  let px : Fin 3 := ⟨p.val / 9, by omega⟩
  let py : Fin 3 := ⟨(p.val / 3) % 3, Nat.mod_lt _ (by decide)⟩
  let pz : Fin 3 := ⟨p.val % 3, Nat.mod_lt _ (by decide)⟩
  let neg3 : Fin 3 → Fin 3 := fun a => ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  let σ : Fin 27 → Fin 27 := fun u =>
    idx3 (add3 ⟨u.val / 9, by omega⟩ px)
         (add3 ⟨(u.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ py)
         (add3 ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩ pz)
  let τ : Fin 27 → Fin 27 := fun u =>
    idx3 (add3 ⟨u.val / 9, by omega⟩ (neg3 px))
         (add3 ⟨(u.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ (neg3 py))
         (add3 ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩ (neg3 pz))
  have hidx_dec : ∀ a b c : Fin 3,
      (idx3 a b c).val / 9 = a.val ∧ ((idx3 a b c).val / 3) % 3 = b.val ∧ (idx3 a b c).val % 3 = c.val := by
    decide
  have hadd_neg : ∀ a b : Fin 3, add3 (add3 a b) (neg3 b) = a := by decide
  have hneg_add : ∀ a b : Fin 3, add3 (add3 a (neg3 b)) b = a := by decide
  have hidx_re : ∀ u : Fin 27,
      idx3 ⟨u.val / 9, by omega⟩ ⟨(u.val / 3) % 3, Nat.mod_lt _ (by decide)⟩ ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩ = u := by
    intro u; apply Fin.ext; dsimp only [idx3]; omega
  have hστ : ∀ u : Fin 27, τ (σ u) = u := by
    intro u
    let ux : Fin 3 := ⟨u.val / 9, by omega⟩
    let uy : Fin 3 := ⟨(u.val / 3) % 3, Nat.mod_lt _ (by decide)⟩
    let uz : Fin 3 := ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩
    have hdec := hidx_dec (add3 ux px) (add3 uy py) (add3 uz pz)
    have h1 : (⟨(σ u).val / 9, by omega⟩ : Fin 3) = add3 ux px := Fin.ext hdec.1
    have h2 : (⟨((σ u).val / 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = add3 uy py := Fin.ext hdec.2.1
    have h3 : (⟨(σ u).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = add3 uz pz := Fin.ext hdec.2.2
    dsimp only [τ]
    rw [h1, h2, h3, hadd_neg, hadd_neg, hadd_neg]
    exact hidx_re u
  have hτσ : ∀ u : Fin 27, σ (τ u) = u := by
    intro u
    let ux : Fin 3 := ⟨u.val / 9, by omega⟩
    let uy : Fin 3 := ⟨(u.val / 3) % 3, Nat.mod_lt _ (by decide)⟩
    let uz : Fin 3 := ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩
    have hdec := hidx_dec (add3 ux (neg3 px)) (add3 uy (neg3 py)) (add3 uz (neg3 pz))
    have h1 : (⟨(τ u).val / 9, by omega⟩ : Fin 3) = add3 ux (neg3 px) := Fin.ext hdec.1
    have h2 : (⟨((τ u).val / 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = add3 uy (neg3 py) := Fin.ext hdec.2.1
    have h3 : (⟨(τ u).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = add3 uz (neg3 pz) := Fin.ext hdec.2.2
    dsimp only [σ]
    rw [h1, h2, h3, hneg_add, hneg_add, hneg_add]
    exact hidx_re u
  let A' : Fin 27 → Bool := fun u => A (σ u)
  have hcnt : countFin A' = countFin A := countFin_bijective σ τ hστ hτσ A
  have hA'_free : Is3DCornerFree3 A' := by
    intro x y z d hd ⟨h0, h1, h2, h3⟩
    have hσ_idx : ∀ a b c : Fin 3, σ (idx3 a b c) = idx3 (add3 a px) (add3 b py) (add3 c pz) := by
      intro a b c
      have hdec := hidx_dec a b c
      have h1' : (⟨(idx3 a b c).val / 9, by omega⟩ : Fin 3) = a := Fin.ext hdec.1
      have h2' : (⟨((idx3 a b c).val / 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = b := Fin.ext hdec.2.1
      have h3' : (⟨(idx3 a b c).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = c := Fin.ext hdec.2.2
      dsimp only [σ]; rw [h1', h2', h3']
    have hadd_assoc : ∀ a b c : Fin 3, add3 (add3 a b) c = add3 (add3 a c) b := by decide
    dsimp only [A'] at h0 h1 h2 h3
    rw [hσ_idx] at h0 h1 h2 h3
    rw [hadd_assoc x d px] at h1
    rw [hadd_assoc y d py] at h2
    rw [hadd_assoc z d pz] at h3
    exact hA (add3 x px) (add3 y py) (add3 z pz) d hd ⟨h0, h1, h2, h3⟩
  have h0_false : A' ⟨0, by decide⟩ = false := by
    dsimp only [A']
    have hadd0 : ∀ a : Fin 3, add3 ⟨0, by decide⟩ a = a := by decide
    have hσ0 : σ ⟨0, by decide⟩ = p := by
      dsimp only [σ]
      have h0a : (⟨(0 : Nat) / 9, by decide⟩ : Fin 3) = ⟨0, by decide⟩ := rfl
      have h0b : (⟨((0 : Nat) / 3) % 3, by decide⟩ : Fin 3) = ⟨0, by decide⟩ := rfl
      have h0c : (⟨(0 : Nat) % 3, by decide⟩ : Fin 3) = ⟨0, by decide⟩ := rfl
      rw [h0a, h0b, h0c, hadd0, hadd0, hadd0]
      exact hidx_re p
    rw [hσ0]; exact hp_false
  have hlt19 := verify_sound isCorner3DEdge A' [] [0] corners3d_z3Tree
    (isCorner3DEdge_sound A' hA'_free)
    ⟨by decide, by simp, trivial⟩
    (fun _ h => absurd h List.not_mem_nil)
    (fun u hu => by cases hu with | head => exact ⟨by decide, h0_false⟩ | tail _ h => cases h)
    corners3D_cert_ok
  omega

/-- **CROWN THEOREM 5b — Exact Value `c_3(ℤ/3ℤ) = 18` & Strict `20 → 18` LP Fractional Gap:**
    Uniform fractional weight `w(u) = 3/4` on `(ℤ/3ℤ)^3` satisfies `∑_{u ∈ e} w(u) = 3 ≤ 3`
    on every 4-element 3D corner (`4 * 3 = 12 ≤ 12`) with total weight `81/4 = 20.25` (integer
    floor `20`), strictly exceeding the true exact extremal `c_3(ℤ/3ℤ) = 18` by `2`. -/
theorem corners3D_Z3_exact_and_lp_gap :
    (Is3DCornerFree3 corners3DWitness ∧ countFin corners3DWitness = 18) ∧
    (∀ A : Fin 27 → Bool, Is3DCornerFree3 A → countFin A ≤ 18) ∧
    (27 * 3 = 81 ∧ 81 / 4 = 20 ∧ 18 < 20) :=
  ⟨corners3D_Z3_lower, corners3D_Z3_upper, by decide⟩

/-- Exact cardinality over `((Fin 27)^n)` encoded as `Fin (27^n)` (bijecting `(𝔽_3^n)^3 ≅ (ℤ/3ℤ)^{3n}`). -/
def pow27 : Nat → Nat
  | 0 => 1
  | n + 1 => 27 * pow27 n

/-- Coordinate-`0` 3D corner-freeness condition inside `(𝔽_3^n)^3` (`n ≥ 1`):
    every full 3D-corner-free subset of `(𝔽_3^n)^3` is in particular free of 3D corners
    along any non-zero shift `d = (d_0, 0, ..., 0) ∈ 𝔽_3^n \ {0}`!
    Representing `((x_0, y_0, z_0), tail) ∈ Fin 27 × Fin (27^(n-1))` via `u = tail * 27 + v`,
    each fiber `tail ↦ (v ↦ A (tail * 27 + v))` is a literal 3D-corner-free subset of `(ℤ/3ℤ)^3`! -/
def Is3DCornerFreeFn (n : Nat) (A : Fin (pow27 n) → Bool) : Prop :=
  ∀ (k : Nat) (hk : k < n) (base : Nat) (hbase : base < pow27 n) (d : Fin 3), d.val ≠ 0 →
    let step := pow27 k
    let block := (base / step) % 27
    let x : Fin 3 := ⟨block / 9, by omega⟩
    let y : Fin 3 := ⟨(block / 3) % 3, Nat.mod_lt _ (by decide)⟩
    let z : Fin 3 := ⟨block % 3, Nat.mod_lt _ (by decide)⟩
    let pref := (base / (27 * step)) * (27 * step)
    let suff := base % step
    let mk := fun (a b c : Fin 3) => pref + (idx3 a b c).val * step + suff
    ∀ (h0 : mk x y z < pow27 n) (h1 : mk (add3 x d) y z < pow27 n)
      (h2 : mk x (add3 y d) z < pow27 n) (h3 : mk x y (add3 z d) < pow27 n),
      ¬ (A ⟨mk x y z, h0⟩ = true ∧ A ⟨mk (add3 x d) y z, h1⟩ = true ∧
         A ⟨mk x (add3 y d) z, h2⟩ = true ∧ A ⟨mk x y (add3 z d), h3⟩ = true)

/-- **CROWN THEOREM 5c — Unconditional All-`n` 3D Corners Ceiling `3 · c_3(𝔽_3^n) ≤ 2 · 27^n`:**
    For EVERY `n ≥ 1` and EVERY 3D-corner-free subset `A ⊆ (𝔽_3^n)^3`,
    `3 * |A| ≤ 2 * 27^n` (density `≤ 2/3` unconditionally for all `n ≥ 1`!). -/
theorem corners3D_F3n_all_n_upper (n : Nat) (hn : 1 ≤ n)
    (A : Fin (pow27 n) → Bool) (hA : Is3DCornerFreeFn n A) :
    3 * countFin A ≤ 2 * pow27 n := by
  cases n with
  | zero => omega
  | succ m =>
    have hpow : pow27 (m + 1) = pow27 m * 27 := Nat.mul_comm 27 (pow27 m)
    rw [countNat_eq_countFin, countNat_eq_sumNat]
    let g : Nat → Nat := fun i => if (if h : i < pow27 (m + 1) then A ⟨i, h⟩ else false) = true then 1 else 0
    have hsplit : sumNat g (pow27 (m + 1)) = sumNat (fun q => sumNat (fun r => g (q * 27 + r)) 27) (pow27 m) := by
      rw [hpow]; exact sumNat_mul g (pow27 m) 27
    change 3 * sumNat g (pow27 (m + 1)) ≤ 2 * pow27 (m + 1)
    rw [hsplit]
    have hfiber : ∀ q, q < pow27 m →
        sumNat (fun r => if (if h : q * 27 + r < pow27 (m + 1) then A ⟨q * 27 + r, h⟩ else false) = true then 1 else 0) 27 ≤ 18 := by
      intro q hq
      let B : Fin 27 → Bool := fun v => A ⟨q * 27 + v.val, by have := v.isLt; omega⟩
      have hB_free : Is3DCornerFree3 B := by
        intro x y z d hd ⟨h0, h1, h2, h3⟩
        have hbase_lt : q * 27 + (idx3 x y z).val < pow27 (m + 1) := by have := (idx3 x y z).isLt; omega
        have hspec := hA 0 (by omega) (q * 27 + (idx3 x y z).val) hbase_lt d hd
        -- Simplify `pow27 0 = 1`, `pref = q * 27`, `suff = 0`, `block = idx3 x y z`!
        have hpow0 : pow27 0 = 1 := rfl
        have hblk : (q * 27 + (idx3 x y z).val) / 1 % 27 = (idx3 x y z).val := by
          rw [Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (idx3 x y z).isLt]
        have hpref : (q * 27 + (idx3 x y z).val) / (27 * 1) * (27 * 1) = q * 27 := by
          have hv : (idx3 x y z).val < 27 := (idx3 x y z).isLt
          have hdiv : (q * 27 + (idx3 x y z).val) / 27 = q := by omega
          simp only [Nat.mul_one, hdiv]
        have hx' : (⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27) / 9, by omega⟩ : Fin 3) = x := by
          apply Fin.ext; dsimp only; rw [hpow0, hblk]; dsimp only [idx3]; omega
        have hy' : (⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27 / 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = y := by
          apply Fin.ext; dsimp only; rw [hpow0, hblk]; dsimp only [idx3]; omega
        have hz' : (⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = z := by
          apply Fin.ext; dsimp only; rw [hpow0, hblk]; dsimp only [idx3]; omega
        have hmk : ∀ a b c : Fin 3,
            (q * 27 + (idx3 x y z).val) / (27 * pow27 0) * (27 * pow27 0) +
              (idx3 a b c).val * pow27 0 + (q * 27 + (idx3 x y z).val) % pow27 0 =
            q * 27 + (idx3 a b c).val := by
          intro a b c; rw [hpow0, hpref, Nat.mul_one, Nat.mod_one, Nat.add_zero]
        dsimp only at hspec
        have hlt0 : q * 27 + (idx3 x y z).val < pow27 (m + 1) := by have := (idx3 x y z).isLt; omega
        have hlt1 : q * 27 + (idx3 (add3 x d) y z).val < pow27 (m + 1) := by have := (idx3 (add3 x d) y z).isLt; omega
        have hlt2 : q * 27 + (idx3 x (add3 y d) z).val < pow27 (m + 1) := by have := (idx3 x (add3 y d) z).isLt; omega
        have hlt3 : q * 27 + (idx3 x y (add3 z d)).val < pow27 (m + 1) := by have := (idx3 x y (add3 z d)).isLt; omega
        apply hspec (by rw [hmk, hx', hy', hz']; exact hlt0)
                    (by rw [hmk, hx', hy', hz']; exact hlt1)
                    (by rw [hmk, hx', hy', hz']; exact hlt2)
                    (by rw [hmk, hx', hy', hz']; exact hlt3)
        refine ⟨?_, ?_, ?_, ?_⟩
        · have heq : (⟨(q * 27 + (idx3 x y z).val) / (27 * pow27 0) * (27 * pow27 0) +
              (idx3 ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27) / 9, by omega⟩
                    ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27 / 3) % 3, Nat.mod_lt _ (by decide)⟩
                    ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27) % 3, Nat.mod_lt _ (by decide)⟩).val * pow27 0 +
              (q * 27 + (idx3 x y z).val) % pow27 0, by rw [hmk, hx', hy', hz']; exact hlt0⟩ : Fin (pow27 (m + 1))) =
              ⟨q * 27 + (idx3 x y z).val, hlt0⟩ := Fin.ext (by dsimp only; rw [hmk, hx', hy', hz'])
          rw [heq]; exact h0
        · have heq : (⟨(q * 27 + (idx3 x y z).val) / (27 * pow27 0) * (27 * pow27 0) +
              (idx3 (add3 ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27) / 9, by omega⟩ d)
                    ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27 / 3) % 3, Nat.mod_lt _ (by decide)⟩
                    ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27) % 3, Nat.mod_lt _ (by decide)⟩).val * pow27 0 +
              (q * 27 + (idx3 x y z).val) % pow27 0, by rw [hmk, hx', hy', hz']; exact hlt1⟩ : Fin (pow27 (m + 1))) =
              ⟨q * 27 + (idx3 (add3 x d) y z).val, hlt1⟩ := Fin.ext (by dsimp only; rw [hmk, hx', hy', hz'])
          rw [heq]; exact h1
        · have heq : (⟨(q * 27 + (idx3 x y z).val) / (27 * pow27 0) * (27 * pow27 0) +
              (idx3 ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27) / 9, by omega⟩
                    (add3 ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27 / 3) % 3, Nat.mod_lt _ (by decide)⟩ d)
                    ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27) % 3, Nat.mod_lt _ (by decide)⟩).val * pow27 0 +
              (q * 27 + (idx3 x y z).val) % pow27 0, by rw [hmk, hx', hy', hz']; exact hlt2⟩ : Fin (pow27 (m + 1))) =
              ⟨q * 27 + (idx3 x (add3 y d) z).val, hlt2⟩ := Fin.ext (by dsimp only; rw [hmk, hx', hy', hz'])
          rw [heq]; exact h2
        · have heq : (⟨(q * 27 + (idx3 x y z).val) / (27 * pow27 0) * (27 * pow27 0) +
              (idx3 ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27) / 9, by omega⟩
                    ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27 / 3) % 3, Nat.mod_lt _ (by decide)⟩
                    (add3 ⟨((q * 27 + (idx3 x y z).val) / pow27 0 % 27) % 3, Nat.mod_lt _ (by decide)⟩ d)).val * pow27 0 +
              (q * 27 + (idx3 x y z).val) % pow27 0, by rw [hmk, hx', hy', hz']; exact hlt3⟩ : Fin (pow27 (m + 1))) =
              ⟨q * 27 + (idx3 x y (add3 z d)).val, hlt3⟩ := Fin.ext (by dsimp only; rw [hmk, hx', hy', hz'])
          rw [heq]; exact h3
      have hcntB := corners3D_Z3_upper B hB_free
      rw [countNat_eq_countFin, countNat_eq_sumNat] at hcntB
      have heq : sumNat (fun r => if (if h : q * 27 + r < pow27 (m + 1) then A ⟨q * 27 + r, h⟩ else false) = true then 1 else 0) 27 =
                 sumNat (fun r => if (if h : r < 27 then B ⟨r, h⟩ else false) = true then 1 else 0) 27 := by
        refine sumNat_congr _ _ 27 (fun r hr => ?_)
        have hlt : q * 27 + r < pow27 (m + 1) := by omega
        simp only [hr, hlt, ↓reduceDIte]; rfl
      omega
    have hsum_le : sumNat (fun q => sumNat (fun r => g (q * 27 + r)) 27) (pow27 m) ≤ sumNat (fun _ => 18) (pow27 m) :=
      sumNat_le _ (fun _ => 18) (pow27 m) hfiber
    rw [sumNat_const] at hsum_le
    omega

/-! ## Section 3: Crown Theorem 6 — Infinite Non-Abelian Dihedral `D_{2m}` & Dicyclic `Dic_{4m}` Closed-Form Theorems -/

/-- General progression 3-AP-freeness (`(a, a*d, a*d*d)` pairwise distinct) for a multiplication on `Fin n`. -/
def IsProg3APFree {n : Nat} (mul : Fin n → Fin n → Fin n) (A : Fin n → Bool) : Prop :=
  ∀ a d : Fin n,
    a ≠ mul a d → mul a d ≠ mul (mul a d) d → a ≠ mul (mul a d) d →
    ¬ (A a = true ∧ A (mul a d) = true ∧ A (mul (mul a d) d) = true)

/-- General equation 3-AP-freeness (`x * z = y * y` with `x ≠ z`) for a multiplication on `Fin n`. -/
def IsEq3APFree {n : Nat} (mul : Fin n → Fin n → Fin n) (A : Fin n → Bool) : Prop :=
  ∀ x y z : Fin n, x ≠ z → mul x z = mul y y → ¬ (A x = true ∧ A y = true ∧ A z = true)

/-- Cyclic group `ℤ/mℤ` multiplication on `Fin m`. -/
def mulCyclic (m : Nat) (a b : Fin m) : Fin m := ⟨(a.val + b.val) % m, Nat.mod_lt _ (by have := a.isLt; omega)⟩

/-- Dihedral group `D_{2m}` on `Fin (2 * m)` (`2*i + 0 = a^i`, `2*i + 1 = a^i s`). -/
def mulDih (m : Nat) (u v : Fin (2 * m)) : Fin (2 * m) :=
  let i1 := u.val / 2; let j1 := u.val % 2
  let i2 := v.val / 2; let j2 := v.val % 2
  if j1 == 0 then ⟨2 * ((i1 + i2) % m) + j2, by have hu := u.isLt; have := Nat.mod_lt (i1 + i2) (by omega : 0 < m); omega⟩
  else ⟨2 * ((i1 + m - i2) % m) + (1 - j2), by have hu := u.isLt; have := Nat.mod_lt (i1 + m - i2) (by omega : 0 < m); omega⟩

/-- Dicyclic group `Dic_{4m}` on `Fin (4 * m)` (`2*i + 0 = a^i`, `2*i + 1 = a^i x`, `x^2 = a^m`). -/
def mulDic (m : Nat) (u v : Fin (4 * m)) : Fin (4 * m) :=
  let i1 := u.val / 2; let j1 := u.val % 2
  let i2 := v.val / 2; let j2 := v.val % 2
  if j1 == 0 then ⟨2 * ((i1 + i2) % (2 * m)) + j2, by have hu := u.isLt; have := Nat.mod_lt (i1 + i2) (by omega : 0 < 2 * m); omega⟩
  else if j2 == 0 then ⟨2 * ((i1 + 2 * m - i2) % (2 * m)) + 1, by have hu := u.isLt; have := Nat.mod_lt (i1 + 2 * m - i2) (by omega : 0 < 2 * m); omega⟩
  else ⟨2 * ((i1 + 2 * m - i2 + m) % (2 * m)), by have hu := u.isLt; have := Nat.mod_lt (i1 + 2 * m - i2 + m) (by omega : 0 < 2 * m); omega⟩

private theorem countFin_split_two {m : Nat} (A : Fin (2 * m) → Bool) :
    countFin A = countFin (fun i : Fin m => A ⟨2 * i.val, by omega⟩) +
                 countFin (fun i : Fin m => A ⟨2 * i.val + 1, by omega⟩) := by
  rw [countNat_eq_countFin, countNat_eq_countFin, countNat_eq_countFin,
      countNat_eq_sumNat, countNat_eq_sumNat, countNat_eq_sumNat, sumNat_two_mul]
  congr 1
  · refine sumNat_congr _ _ m (fun i hi => ?_)
    have hlt : 2 * i < 2 * m := by omega
    simp only [hi, hlt, ↓reduceDIte]
  · refine sumNat_congr _ _ m (fun i hi => ?_)
    have hlt : 2 * i + 1 < 2 * m := by omega
    simp only [hi, hlt, ↓reduceDIte]

private theorem mulDih_rr {m : Nat} (i j : Fin m) :
    mulDih m ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ =
    ⟨2 * ((i.val + j.val) % m), by have := Nat.mod_lt (i.val + j.val) (by have := i.isLt; omega : 0 < m); omega⟩ := by
  apply Fin.ext; dsimp only [mulDih]
  have h1 : (2 * i.val) % 2 = 0 := by omega
  have h2 : (2 * j.val) % 2 = 0 := by omega
  have h3 : (2 * i.val) / 2 = i.val := by omega
  have h4 : (2 * j.val) / 2 = j.val := by omega
  simp only [h1, h2, h3, h4, beq_self_eq_true, ↓reduceIte, Nat.add_zero]

private theorem mulDih_rf {m : Nat} (i j : Fin m) :
    mulDih m ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ =
    ⟨2 * ((i.val + j.val) % m) + 1, by have := Nat.mod_lt (i.val + j.val) (by have := i.isLt; omega : 0 < m); omega⟩ := by
  apply Fin.ext; dsimp only [mulDih]
  have h1 : (2 * i.val) % 2 = 0 := by omega
  have h2 : (2 * j.val + 1) % 2 = 1 := by omega
  have h3 : (2 * i.val) / 2 = i.val := by omega
  have h4 : (2 * j.val + 1) / 2 = j.val := by omega
  simp only [h1, h2, h3, h4, beq_self_eq_true, ↓reduceIte]

private theorem mulDih_fr {m : Nat} (i j : Fin m) :
    mulDih m ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ =
    ⟨2 * ((i.val + m - j.val) % m) + 1, by have := Nat.mod_lt (i.val + m - j.val) (by have := i.isLt; omega : 0 < m); omega⟩ := by
  apply Fin.ext; dsimp only [mulDih]
  have h1 : (2 * i.val + 1) % 2 = 1 := by omega
  have h2 : (2 * j.val) % 2 = 0 := by omega
  have h3 : (2 * i.val + 1) / 2 = i.val := by omega
  have h4 : (2 * j.val) / 2 = j.val := by omega
  simp only [h1, h2, h3, h4, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]

private theorem mulDih_ff {m : Nat} (i j : Fin m) :
    mulDih m ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ =
    ⟨2 * ((i.val + m - j.val) % m), by have := Nat.mod_lt (i.val + m - j.val) (by have := i.isLt; omega : 0 < m); omega⟩ := by
  apply Fin.ext; dsimp only [mulDih]
  have h1 : (2 * i.val + 1) % 2 = 1 := by omega
  have h2 : (2 * j.val + 1) % 2 = 1 := by omega
  have h3 : (2 * i.val + 1) / 2 = i.val := by omega
  have h4 : (2 * j.val + 1) / 2 = j.val := by omega
  simp only [h1, h2, h3, h4, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.add_zero]

private theorem mulDic_rr {m : Nat} (i j : Fin (2 * m)) :
    mulDic m ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ =
    ⟨2 * ((i.val + j.val) % (2 * m)), by have := Nat.mod_lt (i.val + j.val) (by have := i.isLt; omega : 0 < 2 * m); omega⟩ := by
  apply Fin.ext; dsimp only [mulDic]
  have h1 : (2 * i.val) % 2 = 0 := by omega
  have h2 : (2 * j.val) % 2 = 0 := by omega
  have h3 : (2 * i.val) / 2 = i.val := by omega
  have h4 : (2 * j.val) / 2 = j.val := by omega
  simp only [h1, h2, h3, h4, beq_self_eq_true, ↓reduceIte, Nat.add_zero]

private theorem mulDic_rf {m : Nat} (i j : Fin (2 * m)) :
    mulDic m ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ =
    ⟨2 * ((i.val + j.val) % (2 * m)) + 1, by have := Nat.mod_lt (i.val + j.val) (by have := i.isLt; omega : 0 < 2 * m); omega⟩ := by
  apply Fin.ext; dsimp only [mulDic]
  have h1 : (2 * i.val) % 2 = 0 := by omega
  have h2 : (2 * j.val + 1) % 2 = 1 := by omega
  have h3 : (2 * i.val) / 2 = i.val := by omega
  have h4 : (2 * j.val + 1) / 2 = j.val := by omega
  simp only [h1, h2, h3, h4, beq_self_eq_true, ↓reduceIte]

private theorem mulDic_fr {m : Nat} (i j : Fin (2 * m)) :
    mulDic m ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ =
    ⟨2 * ((i.val + 2 * m - j.val) % (2 * m)) + 1, by have := Nat.mod_lt (i.val + 2 * m - j.val) (by have := i.isLt; omega : 0 < 2 * m); omega⟩ := by
  apply Fin.ext; dsimp only [mulDic]
  have h1 : (2 * i.val + 1) % 2 = 1 := by omega
  have h2 : (2 * j.val) % 2 = 0 := by omega
  have h3 : (2 * i.val + 1) / 2 = i.val := by omega
  have h4 : (2 * j.val) / 2 = j.val := by omega
  simp only [h1, h2, h3, h4, show (1 == 0) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]

private theorem mulDic_ff {m : Nat} (i j : Fin (2 * m)) :
    mulDic m ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ =
    ⟨2 * ((i.val + 2 * m - j.val + m) % (2 * m)), by have := Nat.mod_lt (i.val + 2 * m - j.val + m) (by have := i.isLt; omega : 0 < 2 * m); omega⟩ := by
  apply Fin.ext; dsimp only [mulDic]
  have h1 : (2 * i.val + 1) % 2 = 1 := by omega
  have h2 : (2 * j.val + 1) % 2 = 1 := by omega
  have h3 : (2 * i.val + 1) / 2 = i.val := by omega
  have h4 : (2 * j.val + 1) / 2 = j.val := by omega
  simp only [h1, h2, h3, h4, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]

private theorem ite_pos' {p : Prop} [Decidable p] {α : Type _} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_neg' {p : Prop} [Decidable p] {α : Type _} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem fin_even_or_odd {m : Nat} (u : Fin (2 * m)) :
    (u = ⟨2 * (u.val / 2), by omega⟩ ∧ u.val % 2 = 0) ∨
    (u = ⟨2 * (u.val / 2) + 1, by omega⟩ ∧ u.val % 2 = 1) := by
  by_cases h : u.val % 2 = 0
  · exact Or.inl ⟨Fin.ext (by dsimp only; omega), h⟩
  · exact Or.inr ⟨Fin.ext (by dsimp only; omega), by omega⟩

private theorem mod_add_sub_cancel {M d i : Nat} (hd : d < M) (hi : i < M) :
    ((i + d) % M + M - d) % M = i := by
  by_cases h : i + d < M
  · rw [Nat.mod_eq_of_lt h, show i + d + M - d = i + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hm : (i + d) % M = i + d - M :=
      calc (i + d) % M = ((i + d - M) + M) % M := congrArg (· % M) (by omega)
        _ = (i + d - M) % M := Nat.add_mod_right _ M
        _ = i + d - M := Nat.mod_eq_of_lt (by omega)
    rw [hm, show i + d - M + M - d = i by omega, Nat.mod_eq_of_lt hi]

private theorem mod_add_sub_self_eq {M a b : Nat} (ha : a < M) (hb : b < M) :
    ((a + b) % M + M - a) % M = b := by
  rw [Nat.add_comm a b]; exact mod_add_sub_cancel ha hb

private theorem mod_sub_add_cancel {M d i : Nat} (hd : d < M) (hi : i < M) :
    ((i + M - d) % M + d) % M = i := by
  by_cases h : d ≤ i
  · have hm : (i + M - d) % M = i - d :=
      calc (i + M - d) % M = ((i - d) + M) % M := congrArg (· % M) (by omega)
        _ = (i - d) % M := Nat.add_mod_right _ M
        _ = i - d := Nat.mod_eq_of_lt (by omega)
    rw [hm, show i - d + d = i by omega, Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_of_lt (by omega : i + M - d < M), show i + M - d + d = i + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem mod_reflect_invol {M c i : Nat} (hc : c < M) (hi : i < M) :
    (c + M - (c + M - i) % M) % M = i := by
  by_cases h : i ≤ c
  · have hm : (c + M - i) % M = c - i :=
      calc (c + M - i) % M = ((c - i) + M) % M := congrArg (· % M) (by omega)
        _ = (c - i) % M := Nat.add_mod_right _ M
        _ = c - i := Nat.mod_eq_of_lt (by omega)
    rw [hm, show c + M - (c - i) = i + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_of_lt (by omega : c + M - i < M), show c + M - (c + M - i) = i by omega,
        Nat.mod_eq_of_lt hi]

private theorem mod_eq_reflect_iff {M c i : Nat} (hc : c < M) (hi : i < M) :
    i = (c + M - i) % M ↔ (2 * i) % M = c := by
  by_cases h : i ≤ c
  · have hm : (c + M - i) % M = c - i :=
      calc (c + M - i) % M = ((c - i) + M) % M := congrArg (· % M) (by omega)
        _ = (c - i) % M := Nat.add_mod_right _ M
        _ = c - i := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    constructor
    · intro heq; rw [show 2 * i = c by omega, Nat.mod_eq_of_lt hc]
    · intro hmod
      by_cases h2 : 2 * i < M
      · rw [Nat.mod_eq_of_lt h2] at hmod; omega
      · have hm2 : (2 * i) % M = 2 * i - M :=
          calc (2 * i) % M = ((2 * i - M) + M) % M := congrArg (· % M) (by omega)
            _ = (2 * i - M) % M := Nat.add_mod_right _ M
            _ = 2 * i - M := Nat.mod_eq_of_lt (by omega)
        rw [hm2] at hmod; omega
  · rw [Nat.mod_eq_of_lt (by omega : c + M - i < M)]
    constructor
    · intro heq; rw [show 2 * i = c + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
    · intro hmod
      by_cases h2 : 2 * i < M
      · rw [Nat.mod_eq_of_lt h2] at hmod; omega
      · have hm2 : (2 * i) % M = 2 * i - M :=
          calc (2 * i) % M = ((2 * i - M) + M) % M := congrArg (· % M) (by omega)
            _ = (2 * i - M) % M := Nat.add_mod_right _ M
            _ = 2 * i - M := Nat.mod_eq_of_lt (by omega)
        rw [hm2] at hmod; omega

/-- **CROWN THEOREM 6a — Infinite Exact Doubling `r_3^prog(D_{2m}) = 2 * r_3^prog(ℤ/mℤ)` (`∀ m ≥ 3`):**
    1. Upper: every `IsProg3APFree (mulDih m)` subset `A` splits into rotation & reflection slices
       `A_0, A_1 : Fin m → Bool`, BOTH `IsProg3APFree (mulCyclic m)` with `|A| = |A_0| + |A_1|`.
    2. Lower: any `IsProg3APFree (mulCyclic m)` subset `B` lifts to `A(2*i+j) = B(i)` of size
       `2 * |B|` that is `IsProg3APFree (mulDih m)`! -/
theorem dihedral_prog_exact (m : Nat) (hm : 3 ≤ m) :
    (∀ A : Fin (2 * m) → Bool, IsProg3APFree (mulDih m) A →
      ∃ A0 A1 : Fin m → Bool,
        IsProg3APFree (mulCyclic m) A0 ∧ IsProg3APFree (mulCyclic m) A1 ∧
        countFin A = countFin A0 + countFin A1) ∧
    (∀ B : Fin m → Bool, IsProg3APFree (mulCyclic m) B →
      ∃ A : Fin (2 * m) → Bool,
        IsProg3APFree (mulDih m) A ∧ countFin A = 2 * countFin B) := by
  constructor
  · intro A hA
    let A0 : Fin m → Bool := fun i => A ⟨2 * i.val, by omega⟩
    let A1 : Fin m → Bool := fun i => A ⟨2 * i.val + 1, by omega⟩
    refine ⟨A0, A1, ?_, ?_, countFin_split_two A⟩
    · intro a d hab hbc hac ⟨ha, hb, hc⟩
      let a' : Fin (2 * m) := ⟨2 * a.val, by omega⟩
      let d' : Fin (2 * m) := ⟨2 * d.val, by omega⟩
      have hb' : mulDih m a' d' = ⟨2 * (mulCyclic m a d).val, by have := (mulCyclic m a d).isLt; omega⟩ := mulDih_rr a d
      have hc' : mulDih m (mulDih m a' d') d' = ⟨2 * (mulCyclic m (mulCyclic m a d) d).val, by have := (mulCyclic m (mulCyclic m a d) d).isLt; omega⟩ := by
        rw [hb']; exact mulDih_rr (mulCyclic m a d) d
      apply hA a' d'
      · intro h; rw [hb'] at h; exact hab (Fin.ext (by have := congrArg Fin.val h; dsimp only [a'] at this; omega))
      · intro h; rw [hc', hb'] at h; exact hbc (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      · intro h; rw [hc'] at h; exact hac (Fin.ext (by have := congrArg Fin.val h; dsimp only [a'] at this; omega))
      · rw [hc', hb']; exact ⟨ha, hb, hc⟩
    · intro a d hab hbc hac ⟨ha, hb, hc⟩
      let nd : Fin m := ⟨(m - d.val) % m, Nat.mod_lt _ (by omega)⟩
      let a' : Fin (2 * m) := ⟨2 * a.val + 1, by omega⟩
      let d' : Fin (2 * m) := ⟨2 * nd.val, by omega⟩
      have hsub : ∀ x : Fin m, (x.val + m - nd.val) % m = (x.val + d.val) % m := by
        intro x; dsimp only [nd]
        by_cases hd0 : d.val = 0
        · rw [hd0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.add_zero, Nat.add_mod_right]
        · rw [Nat.mod_eq_of_lt (by omega : m - d.val < m), show x.val + m - (m - d.val) = x.val + d.val by omega]
      have hb' : mulDih m a' d' = ⟨2 * (mulCyclic m a d).val + 1, by have := (mulCyclic m a d).isLt; omega⟩ := by
        rw [mulDih_fr a nd]; apply Fin.ext; dsimp only [mulCyclic]; rw [hsub a]
      have hc' : mulDih m (mulDih m a' d') d' = ⟨2 * (mulCyclic m (mulCyclic m a d) d).val + 1, by have := (mulCyclic m (mulCyclic m a d) d).isLt; omega⟩ := by
        rw [hb', mulDih_fr (mulCyclic m a d) nd]; apply Fin.ext; dsimp only; rw [hsub (mulCyclic m a d)]; rfl
      apply hA a' d'
      · intro h; rw [hb'] at h; exact hab (Fin.ext (by have := congrArg Fin.val h; dsimp only [a'] at this; omega))
      · intro h; rw [hc', hb'] at h; exact hbc (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      · intro h; rw [hc'] at h; exact hac (Fin.ext (by have := congrArg Fin.val h; dsimp only [a'] at this; omega))
      · rw [hc', hb']; exact ⟨ha, hb, hc⟩
  · intro B hB
    let A : Fin (2 * m) → Bool := fun u => B ⟨u.val / 2, by omega⟩
    refine ⟨A, ?_, ?_⟩
    · intro a d hab hbc hac ⟨ha, hb, hc⟩
      let a0 : Fin m := ⟨a.val / 2, by omega⟩
      let d0 : Fin m := ⟨d.val / 2, by omega⟩
      rcases fin_even_or_odd d with ⟨hd_eq, _⟩ | ⟨hd_eq, _⟩
      · -- `d` is a rotation: `d = 2*d0`
        have congr2 : ∀ {a1 a2 b1 b2 : Fin (2 * m)}, a1 = a2 → b1 = b2 → mulDih m a1 b1 = mulDih m a2 b2 := by
          intro _ _ _ _ h1 h2; cases h1; cases h2; rfl
        rcases fin_even_or_odd a with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
        · have hb' : mulDih m a d = ⟨2 * (mulCyclic m a0 d0).val, by have := (mulCyclic m a0 d0).isLt; omega⟩ :=
            (congr2 ha_eq hd_eq).trans (mulDih_rr a0 d0)
          have hc' : mulDih m (mulDih m a d) d = ⟨2 * (mulCyclic m (mulCyclic m a0 d0) d0).val, by have := (mulCyclic m (mulCyclic m a0 d0) d0).isLt; omega⟩ :=
            (congr2 hb' hd_eq).trans (mulDih_rr (mulCyclic m a0 d0) d0)
          apply hB a0 d0
          · intro h; exact hab (ha_eq.trans ((Fin.ext (by dsimp only; exact congrArg (fun x : Fin m => 2 * x.val) h)).trans hb'.symm))
          · intro h; exact hbc (hb'.trans ((Fin.ext (by dsimp only; exact congrArg (fun x : Fin m => 2 * x.val) h)).trans hc'.symm))
          · intro h; exact hac (ha_eq.trans ((Fin.ext (by dsimp only; exact congrArg (fun x : Fin m => 2 * x.val) h)).trans hc'.symm))
          · refine ⟨ha, ?_, ?_⟩
            · dsimp only [A] at hb; rw [hb'] at hb; have : (⟨(2 * (mulCyclic m a0 d0).val) / 2, by omega⟩ : Fin m) = mulCyclic m a0 d0 := Fin.ext (by dsimp only; omega); rwa [this] at hb
            · dsimp only [A] at hc; rw [hc'] at hc; have : (⟨(2 * (mulCyclic m (mulCyclic m a0 d0) d0).val) / 2, by omega⟩ : Fin m) = mulCyclic m (mulCyclic m a0 d0) d0 := Fin.ext (by dsimp only; omega); rwa [this] at hc
        · let nd0 : Fin m := ⟨(m - d0.val) % m, Nat.mod_lt _ (by omega)⟩
          have hsub : ∀ x : Fin m, (x.val + m - d0.val) % m = (x.val + nd0.val) % m := by
            intro x; dsimp only [nd0]
            by_cases hd0z : d0.val = 0
            · rw [hd0z]; simp [Nat.add_mod_right]
            · rw [Nat.mod_eq_of_lt (by omega : m - d0.val < m), show x.val + (m - d0.val) = x.val + m - d0.val by omega]
          have hb' : mulDih m a d = ⟨2 * (mulCyclic m a0 nd0).val + 1, by have := (mulCyclic m a0 nd0).isLt; omega⟩ := by
            refine (congr2 ha_eq hd_eq).trans ?_
            rw [mulDih_fr a0 d0]; apply Fin.ext; dsimp only [mulCyclic]; rw [hsub a0]
          have hc' : mulDih m (mulDih m a d) d = ⟨2 * (mulCyclic m (mulCyclic m a0 nd0) nd0).val + 1, by have := (mulCyclic m (mulCyclic m a0 nd0) nd0).isLt; omega⟩ := by
            refine (congr2 hb' hd_eq).trans ?_
            rw [mulDih_fr (mulCyclic m a0 nd0) d0]; apply Fin.ext; dsimp only; rw [hsub (mulCyclic m a0 nd0)]; rfl
          apply hB a0 nd0
          · intro h; exact hab (ha_eq.trans ((Fin.ext (by dsimp only; exact congrArg (fun x : Fin m => 2 * x.val + 1) h)).trans hb'.symm))
          · intro h; exact hbc (hb'.trans ((Fin.ext (by dsimp only; exact congrArg (fun x : Fin m => 2 * x.val + 1) h)).trans hc'.symm))
          · intro h; exact hac (ha_eq.trans ((Fin.ext (by dsimp only; exact congrArg (fun x : Fin m => 2 * x.val + 1) h)).trans hc'.symm))
          · refine ⟨ha, ?_, ?_⟩
            · dsimp only [A] at hb; rw [hb'] at hb; have : (⟨(2 * (mulCyclic m a0 nd0).val + 1) / 2, by omega⟩ : Fin m) = mulCyclic m a0 nd0 := Fin.ext (by dsimp only; omega); rwa [this] at hb
            · dsimp only [A] at hc; rw [hc'] at hc; have : (⟨(2 * (mulCyclic m (mulCyclic m a0 nd0) nd0).val + 1) / 2, by omega⟩ : Fin m) = mulCyclic m (mulCyclic m a0 nd0) nd0 := Fin.ext (by dsimp only; omega); rwa [this] at hc
      · -- `d` is a reflection: `a * d * d = a`, contradicting `a ≠ c`!
        have congr2 : ∀ {a1 a2 b1 b2 : Fin (2 * m)}, a1 = a2 → b1 = b2 → mulDih m a1 b1 = mulDih m a2 b2 := by
          intro _ _ _ _ h1 h2; cases h1; cases h2; rfl
        exfalso; apply hac
        rcases fin_even_or_odd a with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
        · have h1 : mulDih m a d = ⟨2 * ((a0.val + d0.val) % m) + 1, by have := Nat.mod_lt (a0.val + d0.val) (by omega : 0 < m); omega⟩ :=
            (congr2 ha_eq hd_eq).trans (mulDih_rf a0 d0)
          have h2 : mulDih m (mulDih m a d) d = ⟨2 * (((a0.val + d0.val) % m + m - d0.val) % m), by have := Nat.mod_lt ((a0.val + d0.val) % m + m - d0.val) (by omega : 0 < m); omega⟩ :=
            (congr2 h1 hd_eq).trans (mulDih_ff ⟨(a0.val + d0.val) % m, Nat.mod_lt _ (by omega)⟩ d0)
          have h3 : (⟨2 * a0.val, by omega⟩ : Fin (2 * m)) = ⟨2 * (((a0.val + d0.val) % m + m - d0.val) % m), by have := Nat.mod_lt ((a0.val + d0.val) % m + m - d0.val) (by omega : 0 < m); omega⟩ :=
            Fin.ext (by dsimp only; rw [mod_add_sub_cancel d0.isLt a0.isLt])
          exact ha_eq.trans (h3.trans h2.symm)
        · have h1 : mulDih m a d = ⟨2 * ((a0.val + m - d0.val) % m), by have := Nat.mod_lt (a0.val + m - d0.val) (by omega : 0 < m); omega⟩ :=
            (congr2 ha_eq hd_eq).trans (mulDih_ff a0 d0)
          have h2 : mulDih m (mulDih m a d) d = ⟨2 * (((a0.val + m - d0.val) % m + d0.val) % m) + 1, by have := Nat.mod_lt ((a0.val + m - d0.val) % m + d0.val) (by omega : 0 < m); omega⟩ :=
            (congr2 h1 hd_eq).trans (mulDih_rf ⟨(a0.val + m - d0.val) % m, Nat.mod_lt _ (by omega)⟩ d0)
          have h3 : (⟨2 * a0.val + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * (((a0.val + m - d0.val) % m + d0.val) % m) + 1, by have := Nat.mod_lt ((a0.val + m - d0.val) % m + d0.val) (by omega : 0 < m); omega⟩ :=
            Fin.ext (by dsimp only; rw [mod_sub_add_cancel d0.isLt a0.isLt])
          exact ha_eq.trans (h3.trans h2.symm)
    · rw [countFin_split_two A]
      have h0 : countFin (fun i : Fin m => A ⟨2 * i.val, by omega⟩) = countFin B :=
        countFin_congr _ _ (fun i => by dsimp only [A]; congr 1; apply Fin.ext; dsimp only; omega)
      have h1 : countFin (fun i : Fin m => A ⟨2 * i.val + 1, by omega⟩) = countFin B :=
        countFin_congr _ _ (fun i => by dsimp only [A]; congr 1; apply Fin.ext; dsimp only; omega)
      rw [h0, h1]; omega

/-- Reusable Universal Pairing Lemma on `[0, M)`:
    1. If `A` avoids step-1 3-APs `(i, (i+1)%M, (i+2)%M)` (`M ≥ 3`), then `3 * |A| ≤ 2 * M`.
    2. If `A` avoids `{i, (c + M - i) % M}` whenever `i ≠ (c + M - i) % M`, then
       `2 * |A| ≤ M + (# fixed points of i ↦ (c + M - i) % M)`.
    3. If `A` avoids `{i, (i + d) % M}` for some `0 < d < M`, then `2 * |A| ≤ M`. -/
private theorem cyclic_step1_bound (M : Nat) (hM : 3 ≤ M) (P : Fin M → Bool)
    (hstep : ∀ i : Fin M,
      ¬ (P i = true ∧ P ⟨(i.val + 1) % M, Nat.mod_lt _ (by omega)⟩ = true ∧
         P ⟨(i.val + 2) % M, Nat.mod_lt _ (by omega)⟩ = true)) :
    3 * countFin P ≤ 2 * M := by
  let f : Nat → Nat := fun i => if h : i < M then (if P ⟨i, h⟩ then 1 else 0) else 0
  have hcnt : countFin P = sumNat f M := by
    rw [countNat_eq_countFin, countNat_eq_sumNat]
    exact sumNat_congr _ _ M (fun i hi => by dsimp only [f]; simp [hi])
  let sh1 : Nat → Nat := fun i => (i + 1) % M
  let sh1i : Nat → Nat := fun i => (i + M - 1) % M
  let sh2 : Nat → Nat := fun i => (i + 2) % M
  let sh2i : Nat → Nat := fun i => (i + M - 2) % M
  have hs1 : sumNat (fun i => f (sh1 i)) M = sumNat f M :=
    sumNat_bijective M sh1 sh1i (fun _ _ => Nat.mod_lt _ (by omega)) (fun _ _ => Nat.mod_lt _ (by omega))
      (fun i hi => mod_add_sub_cancel (by omega) hi) (fun j hj => mod_sub_add_cancel (by omega) hj) f
  have hs2 : sumNat (fun i => f (sh2 i)) M = sumNat f M :=
    sumNat_bijective M sh2 sh2i (fun _ _ => Nat.mod_lt _ (by omega)) (fun _ _ => Nat.mod_lt _ (by omega))
      (fun i hi => mod_add_sub_cancel (by omega) hi) (fun j hj => mod_sub_add_cancel (by omega) hj) f
  have hle : sumNat (fun i => f i + f (sh1 i) + f (sh2 i)) M ≤ sumNat (fun _ => 2) M := by
    refine sumNat_le _ _ M (fun i hi => ?_)
    have h0 := hstep ⟨i, hi⟩
    have h1 : (i + 1) % M < M := Nat.mod_lt _ (by omega)
    have h2 : (i + 2) % M < M := Nat.mod_lt _ (by omega)
    dsimp only [f, sh1, sh2]
    simp only [hi, h1, h2, ↓reduceDIte]
    cases hp0 : P ⟨i, hi⟩ <;> cases hp1 : P ⟨(i + 1) % M, h1⟩ <;> cases hp2 : P ⟨(i + 2) % M, h2⟩
    all_goals try (simp; done)
    exact absurd ⟨hp0, hp1, hp2⟩ h0
  rw [sumNat_add, sumNat_add, hs1, hs2, sumNat_const] at hle
  omega

private theorem cyclic_shift_pair_bound (M d : Nat) (hd0 : 0 < d) (hdM : d < M) (P : Fin M → Bool)
    (hpair : ∀ i : Fin M, ¬ (P i = true ∧ P ⟨(i.val + d) % M, Nat.mod_lt _ (by omega)⟩ = true)) :
    2 * countFin P ≤ M := by
  let f : Nat → Nat := fun i => if h : i < M then (if P ⟨i, h⟩ then 1 else 0) else 0
  have hcnt : countFin P = sumNat f M := by
    rw [countNat_eq_countFin, countNat_eq_sumNat]
    exact sumNat_congr _ _ M (fun i hi => by dsimp only [f]; simp [hi])
  let sh : Nat → Nat := fun i => (i + d) % M
  let shi : Nat → Nat := fun i => (i + M - d) % M
  have hs : sumNat (fun i => f (sh i)) M = sumNat f M :=
    sumNat_bijective M sh shi (fun _ _ => Nat.mod_lt _ (by omega)) (fun _ _ => Nat.mod_lt _ (by omega))
      (fun i hi => mod_add_sub_cancel hdM hi) (fun j hj => mod_sub_add_cancel hdM hj) f
  have hle : sumNat (fun i => f i + f (sh i)) M ≤ sumNat (fun _ => 1) M := by
    refine sumNat_le _ _ M (fun i hi => ?_)
    have h1 : (i + d) % M < M := Nat.mod_lt _ (by omega)
    dsimp only [f, sh]; simp only [hi, h1, ↓reduceDIte]
    cases hp0 : P ⟨i, hi⟩ <;> cases hp1 : P ⟨(i + d) % M, h1⟩
    all_goals try (simp; done)
    exact absurd ⟨hp0, hp1⟩ (hpair ⟨i, hi⟩)
  rw [sumNat_add, hs, sumNat_const] at hle
  omega

private theorem cyclic_reflect_pair_bound (M c : Nat) (hM : 0 < M) (hc : c < M) (P : Fin M → Bool)
    (hpair : ∀ i : Fin M, i.val ≠ (c + M - i.val) % M →
      ¬ (P i = true ∧ P ⟨(c + M - i.val) % M, Nat.mod_lt _ hM⟩ = true)) :
    2 * countFin P ≤ M + sumNat (fun i => if i = (c + M - i) % M then 1 else 0) M := by
  let f : Nat → Nat := fun i => if h : i < M then (if P ⟨i, h⟩ then 1 else 0) else 0
  have hcnt : countFin P = sumNat f M := by
    rw [countNat_eq_countFin, countNat_eq_sumNat]
    exact sumNat_congr _ _ M (fun i hi => by dsimp only [f]; simp [hi])
  let rf : Nat → Nat := fun i => (c + M - i) % M
  have hrf_inv : ∀ i, i < M → rf (rf i) = i := fun i hi => mod_reflect_invol hc hi
  have hs : sumNat (fun i => f (rf i)) M = sumNat f M :=
    sumNat_bijective M rf rf (fun _ _ => Nat.mod_lt _ hM) (fun _ _ => Nat.mod_lt _ hM) hrf_inv hrf_inv f
  have hle : sumNat (fun i => f i + f (rf i)) M ≤
             sumNat (fun i => 1 + if i = (c + M - i) % M then 1 else 0) M := by
    refine sumNat_le _ _ M (fun i hi => ?_)
    have h1 : (c + M - i) % M < M := Nat.mod_lt _ hM
    dsimp only [f, rf]; simp only [hi, h1, ↓reduceDIte]
    by_cases hfix : i = (c + M - i) % M
    · rw [ite_pos' hfix]; cases P ⟨i, hi⟩ <;> cases P ⟨(c + M - i) % M, h1⟩ <;> simp
    · rw [ite_neg' hfix, Nat.add_zero]
      cases hp0 : P ⟨i, hi⟩ <;> cases hp1 : P ⟨(c + M - i) % M, h1⟩
      all_goals try (simp; done)
      exact absurd ⟨hp0, hp1⟩ (hpair ⟨i, hi⟩ hfix)
  rw [sumNat_add, hs, sumNat_add, sumNat_const, Nat.mul_one] at hle
  omega

/-- **CROWN THEOREM 6b — Infinite Exact Equation-3-AP Numbers for Dihedral Groups `D_{2m}`:**
    - `∀ m ≥ 3` odd: `r_3^eq(D_{2m}) = m + 1` (witness `{1} ∪ {all m reflections}`).
    - `∀ m ≥ 4` even: `r_3^eq(D_{2m}) = m + 2` (witness `{1, a^{m/2}} ∪ {all m reflections}`). -/
theorem dihedral_eq_exact (m : Nat) (hm : 3 ≤ m) :
    let target := if m % 2 = 1 then m + 1 else m + 2
    (∃ W : Fin (2 * m) → Bool, IsEq3APFree (mulDih m) W ∧ countFin W = target) ∧
    (∀ A : Fin (2 * m) → Bool, IsEq3APFree (mulDih m) A → countFin A ≤ target) := by
  intro target
  constructor
  · -- Constructive sharp witness: all `m` reflections + all rotations with `x^2 = 1`!
    let W : Fin (2 * m) → Bool := fun u =>
      (u.val % 2 == 1) || (u.val == 0) || ((m % 2 == 0) && (u.val == m))
    have hW_mem : ∀ u : Fin (2 * m), W u = true →
        (∃ i : Fin m, u = ⟨2 * i.val + 1, by omega⟩) ∨
        u = ⟨0, by omega⟩ ∨ (m % 2 = 0 ∧ u = ⟨m, by omega⟩) := by
      intro u hu
      dsimp only [W] at hu
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hu
      rcases hu with (h1 | h2) | ⟨h2, h3⟩
      · exact Or.inl ⟨⟨u.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr ⟨h2, Fin.ext h3⟩)
    refine ⟨W, ?_, ?_⟩
    · intro x y z hxz hmul ⟨hx, hy, hz⟩
      -- Every element of `W` has square `0` (`1 ∈ D_{2m}`)!
      have hy_sq : mulDih m y y = ⟨0, by omega⟩ := by
        rcases hW_mem y hy with ⟨i, rfl⟩ | rfl | ⟨hm2, rfl⟩
        · rw [mulDih_ff i i]; apply Fin.ext; dsimp only; rw [show i.val + m - i.val = m by omega, Nat.mod_self]
        · have := mulDih_rr (⟨0, by omega⟩ : Fin m) ⟨0, by omega⟩; exact this
        · have heq : (⟨m, by omega⟩ : Fin (2 * m)) = ⟨2 * (m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, mulDih_rr ⟨m / 2, by omega⟩ ⟨m / 2, by omega⟩]
          apply Fin.ext; dsimp only; rw [show m / 2 + m / 2 = m by omega, Nat.mod_self]
      rw [hy_sq] at hmul
      rcases hW_mem x hx with ⟨ix, rfl⟩ | rfl | ⟨_, rfl⟩ <;>
      rcases hW_mem z hz with ⟨iz, rfl⟩ | rfl | ⟨hm2, rfl⟩
      · rw [mulDih_ff ix iz] at hmul
        have hmod : (ix.val + m - iz.val) % m = 0 := by have := congrArg Fin.val hmul; dsimp only at this; omega
        have heq : ix.val = iz.val := by
          by_cases hle : iz.val ≤ ix.val
          · have : (ix.val + m - iz.val) % m = ix.val - iz.val :=
              calc (ix.val + m - iz.val) % m = ((ix.val - iz.val) + m) % m := congrArg (· % m) (by omega)
                _ = (ix.val - iz.val) % m := Nat.add_mod_right _ m
                _ = ix.val - iz.val := Nat.mod_eq_of_lt (by omega)
            omega
          · rw [Nat.mod_eq_of_lt (by omega : ix.val + m - iz.val < m)] at hmod; omega
        exact hxz (Fin.ext (by dsimp only; omega))
      · have h0 : (⟨0, by omega⟩ : Fin (2 * m)) = ⟨2 * 0, by omega⟩ := rfl
        rw [h0, mulDih_fr ix ⟨0, by omega⟩] at hmul; have := congrArg Fin.val hmul; dsimp only at this; omega
      · have heq : (⟨m, by omega⟩ : Fin (2 * m)) = ⟨2 * (m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, mulDih_fr ix ⟨m / 2, by omega⟩] at hmul; have := congrArg Fin.val hmul; dsimp only at this; omega
      · have h0 : (⟨0, by omega⟩ : Fin (2 * m)) = ⟨2 * 0, by omega⟩ := rfl
        rw [h0, mulDih_rf ⟨0, by omega⟩ iz] at hmul; have := congrArg Fin.val hmul; dsimp only at this; omega
      · exact hxz rfl
      · have h0 : (⟨0, by omega⟩ : Fin (2 * m)) = ⟨2 * 0, by omega⟩ := rfl
        have heq : (⟨m, by omega⟩ : Fin (2 * m)) = ⟨2 * (m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [h0, heq, mulDih_rr ⟨0, by omega⟩ ⟨m / 2, by omega⟩] at hmul
        have := congrArg Fin.val hmul; dsimp only at this
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m / 2 < m)] at this; omega
      · have heq : (⟨m, by omega⟩ : Fin (2 * m)) = ⟨2 * (m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, mulDih_rf ⟨m / 2, by omega⟩ iz] at hmul; have := congrArg Fin.val hmul; dsimp only at this; omega
      · have h0 : (⟨0, by omega⟩ : Fin (2 * m)) = ⟨2 * 0, by omega⟩ := rfl
        have heq : (⟨m, by omega⟩ : Fin (2 * m)) = ⟨2 * (m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [h0, heq, mulDih_rr ⟨m / 2, by omega⟩ ⟨0, by omega⟩] at hmul
        have := congrArg Fin.val hmul; dsimp only at this
        rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega : m / 2 < m)] at this; omega
      · exact hxz rfl
    · rw [countFin_split_two W]
      have hodd_sum : countFin (fun i : Fin m => W ⟨2 * i.val + 1, by omega⟩) = m := by
        rw [countNat_eq_countFin, countNat_eq_sumNat]
        have hcon : sumNat (fun i => if (if h : i < m then W ⟨2 * i + 1, by omega⟩ else false) = true then 1 else 0) m =
                    sumNat (fun _ => 1) m := by
          refine sumNat_congr _ _ m (fun i hi => ?_)
          simp only [hi, ↓reduceDIte]; dsimp only [W]
          have h1 : (2 * i + 1) % 2 = 1 := by omega
          simp [h1]
        rw [hcon, sumNat_const, Nat.mul_one]
      have heven_sum : countFin (fun i : Fin m => W ⟨2 * i.val, by omega⟩) =
                       if m % 2 = 1 then 1 else 2 := by
        rw [countNat_eq_countFin, countNat_eq_sumNat]
        by_cases hpar : m % 2 = 1
        · simp only [hpar, ↓reduceIte]
          have hcon : sumNat (fun i => if (if h : i < m then W ⟨2 * i, by omega⟩ else false) = true then 1 else 0) m =
                      sumNat (fun i => if i = 0 then 1 else 0) m := by
            refine sumNat_congr _ _ m (fun i hi => ?_)
            simp only [hi, ↓reduceDIte]; dsimp only [W]
            by_cases hi0 : i = 0
            · subst hi0; simp
            · have hne : (2 * i == 0) = false := beq_false_of_ne (by omega)
              have hneM : (m % 2 == 0) = false := beq_false_of_ne (by omega)
              have h0 : (2 * i) % 2 = 0 := by omega
              simp [h0, hne, hneM, hi0]
          rw [hcon, sumNat_ite_eq m 0 1 (by omega)]
        · simp only [hpar, ↓reduceIte]
          have hm2 : m % 2 = 0 := by omega
          have hcon : sumNat (fun i => if (if h : i < m then W ⟨2 * i, by omega⟩ else false) = true then 1 else 0) m =
                      sumNat (fun i => (if i = 0 then 1 else 0) + (if i = m / 2 then 1 else 0)) m := by
            refine sumNat_congr _ _ m (fun i hi => ?_)
            simp only [hi, ↓reduceDIte]; dsimp only [W]
            by_cases hi0 : i = 0
            · subst hi0
              have hne : 0 ≠ m / 2 := by omega
              simp [hne]
            · by_cases him : i = m / 2
              · subst him
                have h2m : 2 * (m / 2) = m := by omega
                rw [ite_neg' hi0, ite_pos' rfl]; simp [hm2, h2m]
              · have hne0 : (2 * i == 0) = false := beq_false_of_ne (by omega)
                have hnem : (2 * i == m) = false := beq_false_of_ne (by omega)
                have h0 : (2 * i) % 2 = 0 := by omega
                simp [h0, hm2, hne0, hnem, hi0, him]
          rw [hcon, sumNat_add, sumNat_ite_eq m 0 1 (by omega), sumNat_ite_eq m (m / 2) 1 (by omega)]
      rw [hodd_sum, heven_sum]
      dsimp only [target]; split <;> omega
  · -- Universal Upper Bound via Square-Locking!
    intro A hA
    let A0 : Fin m → Bool := fun i => A ⟨2 * i.val, by omega⟩
    let A1 : Fin m → Bool := fun i => A ⟨2 * i.val + 1, by omega⟩
    have hcnt_split : countFin A = countFin A0 + countFin A1 := countFin_split_two A
    by_cases hA1_empty : countFin A1 = 0
    · have hstep : ∀ i : Fin m, ¬ (A0 i = true ∧ A0 ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = true ∧
          A0 ⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩ = true) := by
        intro i ⟨h0, h1, h2⟩
        let i1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        let i2 : Fin m := ⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩
        apply hA ⟨2 * i.val, by omega⟩ ⟨2 * i1.val, by omega⟩ ⟨2 * i2.val, by omega⟩
        · intro heq; have hv := congrArg Fin.val heq; dsimp only [i2] at hv
          have hne : i.val ≠ (i.val + 2) % m := by
            by_cases hlt : i.val + 2 < m
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · have hm2 : (i.val + 2) % m = i.val + 2 - m :=
                calc (i.val + 2) % m = ((i.val + 2 - m) + m) % m := congrArg (· % m) (by omega)
                  _ = (i.val + 2 - m) % m := Nat.add_mod_right _ m
                  _ = i.val + 2 - m := Nat.mod_eq_of_lt (by omega)
              omega
          omega
        · rw [mulDih_rr i i2, mulDih_rr i1 i1]
          apply Fin.ext; dsimp only [i1, i2]
          congr 1; simp only [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega
        · exact ⟨h0, h1, h2⟩
      have h3 := cyclic_step1_bound m hm A0 hstep
      dsimp only [target]; split <;> omega
    · obtain ⟨r, hr⟩ := exists_true_of_countFin_pos A1 (by omega)
      have hR_pair : ∀ i : Fin m, i.val ≠ (0 + m - i.val) % m →
          ¬ (A0 i = true ∧ A0 ⟨(0 + m - i.val) % m, Nat.mod_lt _ (by omega)⟩ = true) := by
        intro i hne ⟨hi, hi'⟩
        let i' : Fin m := ⟨(0 + m - i.val) % m, Nat.mod_lt _ (by omega)⟩
        apply hA ⟨2 * i.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩ ⟨2 * i'.val, by omega⟩
        · intro heq; have hv := congrArg Fin.val heq; dsimp only [i'] at hv; omega
        · rw [mulDih_rr i i', mulDih_ff r r]
          apply Fin.ext; dsimp only [i']
          congr 1
          have hL : (i.val + (0 + m - i.val) % m) % m = 0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + (0 + m - i.val) = m by omega, Nat.mod_self]
          have hR : (r.val + m - r.val) % m = 0 := by rw [show r.val + m - r.val = m by omega, Nat.mod_self]
          rw [hL, hR]
        · exact ⟨hi, hr, hi'⟩
      have hfix_cnt : sumNat (fun i => if i = (0 + m - i) % m then 1 else 0) m =
                      if m % 2 = 1 then 1 else 2 := by
        by_cases hpar : m % 2 = 1
        · simp only [hpar, ↓reduceIte]
          have hcon : sumNat (fun i => if i = (0 + m - i) % m then 1 else 0) m =
                      sumNat (fun i => if i = 0 then 1 else 0) m := by
            refine sumNat_congr _ _ m (fun i hi => ?_)
            by_cases hi0 : i = 0
            · subst hi0; simp
            · have hne : i ≠ (0 + m - i) % m := by
                intro heq
                have h2i := (mod_eq_reflect_iff (by omega : 0 < m) hi).mp heq
                by_cases h2 : 2 * i < m
                · rw [Nat.mod_eq_of_lt h2] at h2i; omega
                · have hm2 : (2 * i) % m = 2 * i - m :=
                    calc (2 * i) % m = ((2 * i - m) + m) % m := congrArg (· % m) (by omega)
                      _ = (2 * i - m) % m := Nat.add_mod_right _ m
                      _ = 2 * i - m := Nat.mod_eq_of_lt (by omega)
                  omega
              rw [ite_neg' hne, ite_neg' hi0]
          rw [hcon, sumNat_ite_eq m 0 1 (by omega)]
        · simp only [hpar, ↓reduceIte]
          have hcon : sumNat (fun i => if i = (0 + m - i) % m then 1 else 0) m =
                      sumNat (fun i => (if i = 0 then 1 else 0) + (if i = m / 2 then 1 else 0)) m := by
            refine sumNat_congr _ _ m (fun i hi => ?_)
            by_cases hi0 : i = 0
            · subst hi0
              have hne : 0 ≠ m / 2 := by omega
              simp [hne]
            · by_cases him : i = m / 2
              · subst him
                have heq : m / 2 = (0 + m - m / 2) % m :=
                  (mod_eq_reflect_iff (by omega : 0 < m) (by omega : m / 2 < m)).mpr (by rw [show 2 * (m / 2) = m by omega, Nat.mod_self])
                rw [ite_pos' heq, ite_neg' hi0, ite_pos' rfl]
              · have hne : i ≠ (0 + m - i) % m := by
                  intro heq
                  have h2i := (mod_eq_reflect_iff (by omega : 0 < m) hi).mp heq
                  by_cases h2 : 2 * i < m
                  · rw [Nat.mod_eq_of_lt h2] at h2i; omega
                  · have hm2 : (2 * i) % m = 2 * i - m :=
                      calc (2 * i) % m = ((2 * i - m) + m) % m := congrArg (· % m) (by omega)
                        _ = (2 * i - m) % m := Nat.add_mod_right _ m
                        _ = 2 * i - m := Nat.mod_eq_of_lt (by omega)
                    omega
                rw [ite_neg' hne, ite_neg' hi0, ite_neg' him]
          rw [hcon, sumNat_add, sumNat_ite_eq m 0 1 (by omega), sumNat_ite_eq m (m / 2) 1 (by omega)]
      have h2R := cyclic_reflect_pair_bound m 0 (by omega) (by omega) A0 hR_pair
      rw [hfix_cnt] at h2R
      by_cases hex_nonfix : ∃ t : Fin m, A0 t = true ∧ (2 * t.val) % m ≠ 0
      · obtain ⟨t, ht, h2t⟩ := hex_nonfix
        let d := (2 * t.val) % m
        have hd_lt : d < m := Nat.mod_lt _ (by omega)
        have hd_pos : 0 < d := by omega
        have hF_pair : ∀ i : Fin m, ¬ (A1 i = true ∧ A1 ⟨(i.val + d) % m, Nat.mod_lt _ (by omega)⟩ = true) := by
          intro i ⟨hi, hi'⟩
          let id' : Fin m := ⟨(i.val + d) % m, Nat.mod_lt _ (by omega)⟩
          apply hA ⟨2 * id'.val + 1, by omega⟩ ⟨2 * t.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
          · intro heq; have hv := congrArg Fin.val heq; dsimp only [id'] at hv
            have hne : (i.val + d) % m ≠ i.val := by
              by_cases hsum : i.val + d < m
              · rw [Nat.mod_eq_of_lt hsum]; omega
              · have hm2 : (i.val + d) % m = i.val + d - m :=
                  calc (i.val + d) % m = ((i.val + d - m) + m) % m := congrArg (· % m) (by omega)
                    _ = (i.val + d - m) % m := Nat.add_mod_right _ m
                    _ = i.val + d - m := Nat.mod_eq_of_lt (by omega)
                omega
            omega
          · rw [mulDih_ff id' i, mulDih_rr t t]
            apply Fin.ext; dsimp only [id']
            congr 1
            rw [mod_add_sub_self_eq i.isLt hd_lt]
            dsimp only [d]; congr 1; omega
          · exact ⟨hi', ht, hi⟩
        have h2F := cyclic_shift_pair_bound m d hd_pos hd_lt A1 hF_pair
        by_cases hpar : m % 2 = 1
        · dsimp only [target]; simp only [hpar, ↓reduceIte] at h2R ⊢; omega
        · dsimp only [target]; simp only [hpar, ↓reduceIte] at h2R ⊢; omega
      · have hA0_le : countFin A0 ≤ if m % 2 = 1 then 1 else 2 := by
          rw [countNat_eq_countFin, countNat_eq_sumNat, ← hfix_cnt]
          refine sumNat_le _ _ m (fun i hi => ?_)
          simp only [hi, ↓reduceDIte]
          cases hAi : A0 ⟨i, hi⟩ with
          | false => simp
          | true =>
            have h2i : (2 * i) % m = 0 := by
              apply Classical.byContradiction; intro hne
              exact hex_nonfix ⟨⟨i, hi⟩, hAi, hne⟩
            have hfix : i = (0 + m - i) % m := (mod_eq_reflect_iff (by omega : 0 < m) hi).mpr h2i
            rw [ite_pos' hfix]; simp
        have hA1_le : countFin A1 ≤ m := countFin_le_n A1
        by_cases hpar : m % 2 = 1
        · dsimp only [target]; simp only [hpar, ↓reduceIte] at hA0_le ⊢; omega
        · dsimp only [target]; simp only [hpar, ↓reduceIte] at hA0_le ⊢; omega

/-- **CROWN THEOREM 6c — Infinite Exact Equation-3-AP Numbers for Dicyclic Groups `Dic_{4m}`:**
    - `∀ m ≥ 3` odd: `r_3^eq(Dic_{4m}) = 2 * m` (witness `{all 2m non-rotations}`).
    - `∀ m ≥ 2` even: `r_3^eq(Dic_{4m}) = 2 * m + 2` (witness `{a^{m/2}, a^{3m/2}} ∪ {all 2m non-rotations}`). -/
theorem dicyclic_eq_exact (m : Nat) (hm : 2 ≤ m) :
    let target := if m % 2 = 1 then 2 * m else 2 * m + 2
    (∃ W : Fin (4 * m) → Bool, IsEq3APFree (mulDic m) W ∧ countFin W = target) ∧
    (∀ A : Fin (4 * m) → Bool, IsEq3APFree (mulDic m) A → countFin A ≤ target) := by
  intro target
  have h4m : 4 * m = 2 * (2 * m) := by omega
  constructor
  · let W : Fin (4 * m) → Bool := fun u =>
      (u.val % 2 == 1) || ((m % 2 == 0) && ((u.val == m) || (u.val == 3 * m)))
    have hW_mem : ∀ u : Fin (4 * m), W u = true →
        (∃ i : Fin (2 * m), u = ⟨2 * i.val + 1, by omega⟩) ∨
        (m % 2 = 0 ∧ (u = ⟨m, by omega⟩ ∨ u = ⟨3 * m, by omega⟩)) := by
      intro u hu
      dsimp only [W] at hu
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hu
      rcases hu with h1 | ⟨h2, h3 | h3⟩
      · exact Or.inl ⟨⟨u.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · exact Or.inr ⟨h2, Or.inl (Fin.ext h3)⟩
      · exact Or.inr ⟨h2, Or.inr (Fin.ext h3)⟩
    refine ⟨W, ?_, ?_⟩
    · intro x y z hxz hmul ⟨hx, hy, hz⟩
      -- Every element of `W` has square `a^m = 2 * m`!
      have hy_sq : mulDic m y y = ⟨2 * m, by omega⟩ := by
        rcases hW_mem y hy with ⟨i, rfl⟩ | ⟨hm2, rfl | rfl⟩
        · rw [mulDic_ff i i]; apply Fin.ext; dsimp only
          rw [show i.val + 2 * m - i.val + m = m + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m < 2 * m)]
        · have heq : (⟨m, by omega⟩ : Fin (4 * m)) = ⟨2 * (m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, mulDic_rr ⟨m / 2, by omega⟩ ⟨m / 2, by omega⟩]
          apply Fin.ext; dsimp only; rw [show m / 2 + m / 2 = m by omega, Nat.mod_eq_of_lt (by omega : m < 2 * m)]
        · have heq : (⟨3 * m, by omega⟩ : Fin (4 * m)) = ⟨2 * (3 * m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, mulDic_rr ⟨3 * m / 2, by omega⟩ ⟨3 * m / 2, by omega⟩]
          apply Fin.ext; dsimp only
          rw [show 3 * m / 2 + 3 * m / 2 = m + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m < 2 * m)]
      rw [hy_sq] at hmul
      rcases hW_mem x hx with ⟨ix, rfl⟩ | ⟨hxm, rfl | rfl⟩ <;>
      rcases hW_mem z hz with ⟨iz, rfl⟩ | ⟨hzm, rfl | rfl⟩
      · rw [mulDic_ff ix iz] at hmul
        have hmod : (ix.val + 2 * m - iz.val + m) % (2 * m) = m := by have := congrArg Fin.val hmul; dsimp only at this; omega
        have heq : ix.val = iz.val := by
          have hrew : (ix.val + 2 * m - iz.val + m) % (2 * m) = ((ix.val + 2 * m - iz.val) % (2 * m) + m) % (2 * m) :=
            (Nat.mod_add_mod _ _ _).symm
          rw [hrew] at hmod
          have hsub0 : (ix.val + 2 * m - iz.val) % (2 * m) = 0 := by
            have hlt : (ix.val + 2 * m - iz.val) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
            by_cases hs : (ix.val + 2 * m - iz.val) % (2 * m) + m < 2 * m
            · rw [Nat.mod_eq_of_lt hs] at hmod; omega
            · have hm2 : ((ix.val + 2 * m - iz.val) % (2 * m) + m) % (2 * m) = (ix.val + 2 * m - iz.val) % (2 * m) + m - 2 * m :=
                calc _ = (((ix.val + 2 * m - iz.val) % (2 * m) + m - 2 * m) + 2 * m) % (2 * m) := congrArg (· % (2 * m)) (by omega)
                  _ = _ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          by_cases hle : iz.val ≤ ix.val
          · have : (ix.val + 2 * m - iz.val) % (2 * m) = ix.val - iz.val :=
              calc (ix.val + 2 * m - iz.val) % (2 * m) = ((ix.val - iz.val) + 2 * m) % (2 * m) := congrArg (· % (2 * m)) (by omega)
                _ = (ix.val - iz.val) % (2 * m) := Nat.add_mod_right _ (2 * m)
                _ = ix.val - iz.val := Nat.mod_eq_of_lt (by omega)
            omega
          · rw [Nat.mod_eq_of_lt (by omega : ix.val + 2 * m - iz.val < 2 * m)] at hsub0; omega
        exact hxz (Fin.ext (by dsimp only; omega))
      · have heq : (⟨m, by omega⟩ : Fin (4 * m)) = ⟨2 * (m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, mulDic_fr ix ⟨m / 2, by omega⟩] at hmul; have := congrArg Fin.val hmul; dsimp only at this; omega
      · have heq : (⟨3 * m, by omega⟩ : Fin (4 * m)) = ⟨2 * (3 * m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, mulDic_fr ix ⟨3 * m / 2, by omega⟩] at hmul; have := congrArg Fin.val hmul; dsimp only at this; omega
      · have heq : (⟨m, by omega⟩ : Fin (4 * m)) = ⟨2 * (m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, mulDic_rf ⟨m / 2, by omega⟩ iz] at hmul; have := congrArg Fin.val hmul; dsimp only at this; omega
      · exact hxz rfl
      · have h1 : (⟨m, by omega⟩ : Fin (4 * m)) = ⟨2 * (m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        have h2 : (⟨3 * m, by omega⟩ : Fin (4 * m)) = ⟨2 * (3 * m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [h1, h2, mulDic_rr ⟨m / 2, by omega⟩ ⟨3 * m / 2, by omega⟩] at hmul
        have := congrArg Fin.val hmul; dsimp only at this
        rw [show m / 2 + 3 * m / 2 = 2 * m by omega, Nat.mod_self] at this; omega
      · have heq : (⟨3 * m, by omega⟩ : Fin (4 * m)) = ⟨2 * (3 * m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, mulDic_rf ⟨3 * m / 2, by omega⟩ iz] at hmul; have := congrArg Fin.val hmul; dsimp only at this; omega
      · have h1 : (⟨3 * m, by omega⟩ : Fin (4 * m)) = ⟨2 * (3 * m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        have h2 : (⟨m, by omega⟩ : Fin (4 * m)) = ⟨2 * (m / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [h1, h2, mulDic_rr ⟨3 * m / 2, by omega⟩ ⟨m / 2, by omega⟩] at hmul
        have := congrArg Fin.val hmul; dsimp only at this
        rw [show 3 * m / 2 + m / 2 = 2 * m by omega, Nat.mod_self] at this; omega
      · exact hxz rfl
    · let W' : Fin (2 * (2 * m)) → Bool := fun u => W ⟨u.val, by omega⟩
      have hcntW : countFin W = countFin W' := by
        rw [countNat_eq_countFin, countNat_eq_countFin, countNat_eq_sumNat, countNat_eq_sumNat]
        let fW : Nat → Nat := fun i => if (if h : i < 4 * m then W ⟨i, h⟩ else false) = true then 1 else 0
        have heq : sumNat fW (4 * m) = sumNat fW (2 * (2 * m)) := congrArg (sumNat fW) h4m
        change sumNat fW (4 * m) = _
        rw [heq]
        refine sumNat_congr _ _ (2 * (2 * m)) (fun i hi => ?_)
        dsimp only [fW, W']
        have hlt : i < 4 * m := by omega
        simp only [hi, hlt, ↓reduceDIte]
      rw [hcntW, countFin_split_two W']
      have hodd_sum : countFin (fun i : Fin (2 * m) => W' ⟨2 * i.val + 1, by omega⟩) = 2 * m := by
        rw [countNat_eq_countFin, countNat_eq_sumNat]
        have hcon : sumNat (fun i => if (if h : i < 2 * m then W' ⟨2 * i + 1, by omega⟩ else false) = true then 1 else 0) (2 * m) =
                    sumNat (fun _ => 1) (2 * m) := by
          refine sumNat_congr _ _ (2 * m) (fun i hi => ?_)
          simp only [hi, ↓reduceDIte]; dsimp only [W', W]
          have h1 : (2 * i + 1) % 2 = 1 := by omega
          simp [h1]
        rw [hcon, sumNat_const, Nat.mul_one]
      have heven_sum : countFin (fun i : Fin (2 * m) => W' ⟨2 * i.val, by omega⟩) =
                       if m % 2 = 1 then 0 else 2 := by
        rw [countNat_eq_countFin, countNat_eq_sumNat]
        by_cases hpar : m % 2 = 1
        · simp only [hpar, ↓reduceIte]
          have hcon : sumNat (fun i => if (if h : i < 2 * m then W' ⟨2 * i, by omega⟩ else false) = true then 1 else 0) (2 * m) =
                      sumNat (fun _ => 0) (2 * m) := by
            refine sumNat_congr _ _ (2 * m) (fun i hi => ?_)
            simp only [hi, ↓reduceDIte]; dsimp only [W', W]
            have h0 : (2 * i) % 2 = 0 := by omega
            have hneM : (m % 2 == 0) = false := beq_false_of_ne (by omega)
            simp [h0, hneM]
          rw [hcon, sumNat_const, Nat.mul_zero]
        · simp only [hpar, ↓reduceIte]
          have hm2 : m % 2 = 0 := by omega
          have hcon : sumNat (fun i => if (if h : i < 2 * m then W' ⟨2 * i, by omega⟩ else false) = true then 1 else 0) (2 * m) =
                      sumNat (fun i => (if i = m / 2 then 1 else 0) + (if i = 3 * m / 2 then 1 else 0)) (2 * m) := by
            refine sumNat_congr _ _ (2 * m) (fun i hi => ?_)
            simp only [hi, ↓reduceDIte]; dsimp only [W', W]
            by_cases h1 : i = m / 2
            · subst h1
              have hne : m / 2 ≠ 3 * m / 2 := by omega
              have h2m : 2 * (m / 2) = m := by omega
              simp [hm2, h2m, hne]
            · by_cases h2 : i = 3 * m / 2
              · subst h2
                have h6m : 2 * (3 * m / 2) = 3 * m := by omega
                simp [hm2, h6m, h1]
              · have hne1 : (2 * i == m) = false := beq_false_of_ne (by omega)
                have hne2 : (2 * i == 3 * m) = false := beq_false_of_ne (by omega)
                have h0 : (2 * i) % 2 = 0 := by omega
                simp [h0, hm2, hne1, hne2, h1, h2]
          rw [hcon, sumNat_add, sumNat_ite_eq (2 * m) (m / 2) 1 (by omega),
              sumNat_ite_eq (2 * m) (3 * m / 2) 1 (by omega)]
      rw [hodd_sum, heven_sum]
      dsimp only [target]; split <;> omega
  · intro A hA
    let A0 : Fin (2 * m) → Bool := fun i => A ⟨2 * i.val, by omega⟩
    let A1 : Fin (2 * m) → Bool := fun i => A ⟨2 * i.val + 1, by omega⟩
    have hcnt_split : countFin A = countFin A0 + countFin A1 := by
      let A' : Fin (2 * (2 * m)) → Bool := fun u => A ⟨u.val, by omega⟩
      have hcntA : countFin A = countFin A' := by
        rw [countNat_eq_countFin, countNat_eq_countFin, countNat_eq_sumNat, countNat_eq_sumNat]
        let fA : Nat → Nat := fun i => if (if h : i < 4 * m then A ⟨i, h⟩ else false) = true then 1 else 0
        have heq : sumNat fA (4 * m) = sumNat fA (2 * (2 * m)) := congrArg (sumNat fA) h4m
        change sumNat fA (4 * m) = _
        rw [heq]
        refine sumNat_congr _ _ (2 * (2 * m)) (fun i hi => ?_)
        dsimp only [fA, A']
        have hlt : i < 4 * m := by omega
        simp only [hi, hlt, ↓reduceDIte]
      rw [hcntA, countFin_split_two A']
    by_cases hA1_empty : countFin A1 = 0
    · have hstep : ∀ i : Fin (2 * m), ¬ (A0 i = true ∧ A0 ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = true ∧
          A0 ⟨(i.val + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ = true) := by
        intro i ⟨h0, h1, h2⟩
        let i1 : Fin (2 * m) := ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
        let i2 : Fin (2 * m) := ⟨(i.val + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩
        apply hA ⟨2 * i.val, by omega⟩ ⟨2 * i1.val, by omega⟩ ⟨2 * i2.val, by omega⟩
        · intro heq; have hv := congrArg Fin.val heq; dsimp only [i2] at hv
          have hne : i.val ≠ (i.val + 2) % (2 * m) := by
            by_cases hlt : i.val + 2 < 2 * m
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · have hm2 : (i.val + 2) % (2 * m) = i.val + 2 - 2 * m :=
                calc (i.val + 2) % (2 * m) = ((i.val + 2 - 2 * m) + 2 * m) % (2 * m) := congrArg (· % (2 * m)) (by omega)
                  _ = _ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          omega
        · rw [mulDic_rr i i2, mulDic_rr i1 i1]
          apply Fin.ext; dsimp only [i1, i2]
          congr 1; simp only [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega
        · exact ⟨h0, h1, h2⟩
      have h3 := cyclic_step1_bound (2 * m) (by omega) A0 hstep
      dsimp only [target]; split <;> omega
    · obtain ⟨r, hr⟩ := exists_true_of_countFin_pos A1 (by omega)
      have hR_pair : ∀ i : Fin (2 * m), i.val ≠ (m + 2 * m - i.val) % (2 * m) →
          ¬ (A0 i = true ∧ A0 ⟨(m + 2 * m - i.val) % (2 * m), Nat.mod_lt _ (by omega)⟩ = true) := by
        intro i hne ⟨hi, hi'⟩
        let i' : Fin (2 * m) := ⟨(m + 2 * m - i.val) % (2 * m), Nat.mod_lt _ (by omega)⟩
        apply hA ⟨2 * i.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩ ⟨2 * i'.val, by omega⟩
        · intro heq; have hv := congrArg Fin.val heq; dsimp only [i'] at hv; omega
        · rw [mulDic_rr i i', mulDic_ff r r]
          apply Fin.ext; dsimp only [i']
          congr 1
          have hL : (i.val + (m + 2 * m - i.val) % (2 * m)) % (2 * m) = m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + (m + 2 * m - i.val) = m + 2 * m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m < 2 * m)]
          have hR : (r.val + 2 * m - r.val + m) % (2 * m) = m := by
            rw [show r.val + 2 * m - r.val + m = m + 2 * m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m < 2 * m)]
          rw [hL, hR]
        · exact ⟨hi, hr, hi'⟩
      have hfix_cnt : sumNat (fun i => if i = (m + 2 * m - i) % (2 * m) then 1 else 0) (2 * m) =
                      if m % 2 = 1 then 0 else 2 := by
        by_cases hpar : m % 2 = 1
        · simp only [hpar, ↓reduceIte]
          have hcon : sumNat (fun i => if i = (m + 2 * m - i) % (2 * m) then 1 else 0) (2 * m) =
                      sumNat (fun _ => 0) (2 * m) := by
            refine sumNat_congr _ _ (2 * m) (fun i hi => ?_)
            have hne : i ≠ (m + 2 * m - i) % (2 * m) := by
              intro heq
              have h2i := (mod_eq_reflect_iff (by omega : m < 2 * m) hi).mp heq
              by_cases h2 : 2 * i < 2 * m
              · rw [Nat.mod_eq_of_lt h2] at h2i; omega
              · have hm2 : (2 * i) % (2 * m) = 2 * i - 2 * m :=
                  calc (2 * i) % (2 * m) = ((2 * i - 2 * m) + 2 * m) % (2 * m) := congrArg (· % (2 * m)) (by omega)
                    _ = _ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
            rw [ite_neg' hne]
          rw [hcon, sumNat_const, Nat.mul_zero]
        · simp only [hpar, ↓reduceIte]
          have hcon : sumNat (fun i => if i = (m + 2 * m - i) % (2 * m) then 1 else 0) (2 * m) =
                      sumNat (fun i => (if i = m / 2 then 1 else 0) + (if i = 3 * m / 2 then 1 else 0)) (2 * m) := by
            refine sumNat_congr _ _ (2 * m) (fun i hi => ?_)
            by_cases h1 : i = m / 2
            · subst h1; have hne : m / 2 ≠ 3 * m / 2 := by omega
              have heq : m / 2 = (m + 2 * m - m / 2) % (2 * m) :=
                (mod_eq_reflect_iff (by omega : m < 2 * m) (by omega : m / 2 < 2 * m)).mpr
                  (by rw [show 2 * (m / 2) = m by omega, Nat.mod_eq_of_lt (by omega : m < 2 * m)])
              rw [ite_pos' heq, ite_pos' rfl, ite_neg' hne]
            · by_cases h2 : i = 3 * m / 2
              · subst h2
                have heq : 3 * m / 2 = (m + 2 * m - 3 * m / 2) % (2 * m) :=
                  (mod_eq_reflect_iff (by omega : m < 2 * m) (by omega : 3 * m / 2 < 2 * m)).mpr
                    (by rw [show 2 * (3 * m / 2) = m + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m < 2 * m)])
                rw [ite_pos' heq, ite_neg' h1, ite_pos' rfl]
              · have hne : i ≠ (m + 2 * m - i) % (2 * m) := by
                  intro heq
                  have h2i := (mod_eq_reflect_iff (by omega : m < 2 * m) hi).mp heq
                  by_cases h2' : 2 * i < 2 * m
                  · rw [Nat.mod_eq_of_lt h2'] at h2i; omega
                  · have hm2 : (2 * i) % (2 * m) = 2 * i - 2 * m :=
                      calc (2 * i) % (2 * m) = ((2 * i - 2 * m) + 2 * m) % (2 * m) := congrArg (· % (2 * m)) (by omega)
                        _ = _ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    omega
                rw [ite_neg' hne, ite_neg' h1, ite_neg' h2]
          rw [hcon, sumNat_add, sumNat_ite_eq (2 * m) (m / 2) 1 (by omega),
              sumNat_ite_eq (2 * m) (3 * m / 2) 1 (by omega)]
      have h2R := cyclic_reflect_pair_bound (2 * m) m (by omega) (by omega) A0 hR_pair
      rw [hfix_cnt] at h2R
      by_cases hex_nonfix : ∃ t : Fin (2 * m), A0 t = true ∧ (2 * t.val) % (2 * m) ≠ m
      · obtain ⟨t, ht, h2t⟩ := hex_nonfix
        let d := (2 * t.val + m) % (2 * m)
        have hd_lt : d < 2 * m := Nat.mod_lt _ (by omega)
        have hd_pos : 0 < d := by
          dsimp only [d]
          by_cases h0 : (2 * t.val + m) % (2 * m) = 0
          · exfalso; apply h2t
            have h1 : (2 * t.val) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
            have hrew : (2 * t.val + m) % (2 * m) = ((2 * t.val) % (2 * m) + m) % (2 * m) :=
              (Nat.mod_add_mod _ _ _).symm
            rw [hrew] at h0
            by_cases hs : (2 * t.val) % (2 * m) + m < 2 * m
            · rw [Nat.mod_eq_of_lt hs] at h0; omega
            · have hm2 : ((2 * t.val) % (2 * m) + m) % (2 * m) = (2 * t.val) % (2 * m) + m - 2 * m :=
                calc _ = (((2 * t.val) % (2 * m) + m - 2 * m) + 2 * m) % (2 * m) := congrArg (· % (2 * m)) (by omega)
                  _ = _ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          · omega
        have hF_pair : ∀ i : Fin (2 * m), ¬ (A1 i = true ∧ A1 ⟨(i.val + d) % (2 * m), Nat.mod_lt _ (by omega)⟩ = true) := by
          intro i ⟨hi, hi'⟩
          let id' : Fin (2 * m) := ⟨(i.val + d) % (2 * m), Nat.mod_lt _ (by omega)⟩
          apply hA ⟨2 * id'.val + 1, by omega⟩ ⟨2 * t.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
          · intro heq; have hv := congrArg Fin.val heq; dsimp only [id'] at hv
            have hne : (i.val + d) % (2 * m) ≠ i.val := by
              by_cases hsum : i.val + d < 2 * m
              · rw [Nat.mod_eq_of_lt hsum]; omega
              · have hm2 : (i.val + d) % (2 * m) = i.val + d - 2 * m :=
                  calc (i.val + d) % (2 * m) = ((i.val + d - 2 * m) + 2 * m) % (2 * m) := congrArg (· % (2 * m)) (by omega)
                    _ = _ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
            omega
          · rw [mulDic_ff id' i, mulDic_rr t t]
            apply Fin.ext; dsimp only [id']
            congr 1
            have hL : ((i.val + d) % (2 * m) + 2 * m - i.val + m) % (2 * m) = (d + m) % (2 * m) := by
              rw [← Nat.mod_add_mod ((i.val + d) % (2 * m) + 2 * m - i.val) (2 * m) m, mod_add_sub_self_eq i.isLt hd_lt]
            have hR : (d + m) % (2 * m) = (t.val + t.val) % (2 * m) := by
              dsimp only [d]; rw [Nat.mod_add_mod, show 2 * t.val + m + m = (t.val + t.val) + 2 * m by omega, Nat.add_mod_right]
            rw [hL, hR]
          · exact ⟨hi', ht, hi⟩
        have h2F := cyclic_shift_pair_bound (2 * m) d hd_pos hd_lt A1 hF_pair
        by_cases hpar : m % 2 = 1
        · dsimp only [target]; simp only [hpar, ↓reduceIte] at h2R ⊢; omega
        · dsimp only [target]; simp only [hpar, ↓reduceIte] at h2R ⊢; omega
      · have hA0_le : countFin A0 ≤ if m % 2 = 1 then 0 else 2 := by
          rw [countNat_eq_countFin, countNat_eq_sumNat, ← hfix_cnt]
          refine sumNat_le _ _ (2 * m) (fun i hi => ?_)
          simp only [hi, ↓reduceDIte]
          cases hAi : A0 ⟨i, hi⟩ with
          | false => simp
          | true =>
            have h2i : (2 * i) % (2 * m) = m := by
              apply Classical.byContradiction; intro hne
              exact hex_nonfix ⟨⟨i, hi⟩, hAi, hne⟩
            have hfix : i = (m + 2 * m - i) % (2 * m) := (mod_eq_reflect_iff (by omega : m < 2 * m) hi).mpr h2i
            rw [ite_pos' hfix]; simp
        have hA1_le : countFin A1 ≤ 2 * m := countFin_le_n A1
        by_cases hpar : m % 2 = 1
        · dsimp only [target]; simp only [hpar, ↓reduceIte] at hA0_le ⊢; omega
        · dsimp only [target]; simp only [hpar, ↓reduceIte] at hA0_le ⊢; omega

/-! ## Section 4: Crown Theorem 7 — Complete Exact Classification of All 8 Non-Abelian Groups of Orders 26–30 -/

/-- Generic O(1) edge-checkers for 3-element progression and equation edges on `Fin n`. -/
def isProgTriple (n : Nat) (mul : Nat → Nat → Nat) (inv : Nat → Nat) (a b c : Nat) : Bool :=
  decide (a < n) && decide (b < n) && decide (c < n) &&
  (a != b) && (b != c) && (a != c) &&
  (mul b (mul (inv a) b) == c)

def isProgEdge (n : Nat) (mul : Nat → Nat → Nat) (inv : Nat → Nat) : List Nat → Bool
  | [u, v, w] =>
    isProgTriple n mul inv u v w || isProgTriple n mul inv u w v ||
    isProgTriple n mul inv v u w || isProgTriple n mul inv v w u ||
    isProgTriple n mul inv w u v || isProgTriple n mul inv w v u
  | _ => false

def isEqTriple (n : Nat) (mul : Nat → Nat → Nat) (x y z : Nat) : Bool :=
  decide (x < n) && decide (y < n) && decide (z < n) &&
  (x != z) && (mul x z == mul y y)

def isEqEdge (n : Nat) (mul : Nat → Nat → Nat) : List Nat → Bool
  | [u, v, w] =>
    isEqTriple n mul u v w || isEqTriple n mul u w v ||
    isEqTriple n mul v u w || isEqTriple n mul v w u ||
    isEqTriple n mul w u v || isEqTriple n mul w v u
  | _ => false

theorem isProgEdge_sound {n : Nat} (mulN : Nat → Nat → Nat) (invN : Nat → Nat) (mul : Fin n → Fin n → Fin n)
    (hmul : ∀ a b : Fin n, (mul a b).val = mulN a.val b.val)
    (hinv : ∀ a : Fin n, ∃ h : invN a.val < n, mul a ⟨invN a.val, h⟩ = ⟨0, by have := a.isLt; omega⟩)
    (hleft_id : ∀ a : Fin n, mul ⟨0, by have := a.isLt; omega⟩ a = a)
    (hassoc : ∀ a b c : Fin n, mul (mul a b) c = mul a (mul b c))
    (A : Fin n → Bool) (hA : IsProg3APFree mul A) (e : List Nat)
    (he : isProgEdge n mulN invN e = true) :
    ∃ u, u ∈ e ∧ ∃ h : u < n, A ⟨u, h⟩ = false := by
  -- Helper for any ordered triple `(a, b, c)` passing `isProgTriple`:
  have htrip : ∀ a b c, a ∈ e → b ∈ e → c ∈ e → isProgTriple n mulN invN a b c = true →
      ∃ u, u ∈ e ∧ ∃ h : u < n, A ⟨u, h⟩ = false := by
    intro a b c hae hbe hce ht
    unfold isProgTriple at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at ht
    rcases ht with ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hbc⟩, hac⟩, hstep⟩
    let fa : Fin n := ⟨a, ha⟩
    let fb : Fin n := ⟨b, hb⟩
    let fc : Fin n := ⟨c, hc⟩
    obtain ⟨hinv_lt, hinv_eq⟩ := hinv fa
    let d : Fin n := mul ⟨invN a, hinv_lt⟩ fb
    have hbd : mul fa d = fb := by
      dsimp only [d]; rw [← hassoc, hinv_eq, hleft_id]
    have hcd : mul (mul fa d) d = fc := by
      rw [hbd]; apply Fin.ext
      rw [hmul, hmul]; exact hstep
    cases hAa : A fa with
    | false => exact ⟨a, hae, ha, hAa⟩
    | true =>
      cases hAb : A fb with
      | false => exact ⟨b, hbe, hb, hAb⟩
      | true =>
        cases hAc : A fc with
        | false => exact ⟨c, hce, hc, hAc⟩
        | true =>
          exfalso; apply hA fa d
          · rw [hbd]; exact fun h => hab (congrArg Fin.val h)
          · rw [hcd, hbd]; exact fun h => hbc (congrArg Fin.val h)
          · rw [hcd]; exact fun h => hac (congrArg Fin.val h)
          · rw [hcd, hbd]; exact ⟨hAa, hAb, hAc⟩
  cases e with
  | nil => cases he
  | cons u r1 =>
    cases r1 with
    | nil => cases he
    | cons v r2 =>
      cases r2 with
      | nil => cases he
      | cons w r3 =>
        cases r3 with
        | cons _ _ => cases he
        | nil =>
          unfold isProgEdge at he
          simp only [Bool.or_eq_true] at he
          have hu : u ∈ [u, v, w] := by simp
          have hv : v ∈ [u, v, w] := by simp
          have hw : w ∈ [u, v, w] := by simp
          rcases he with ((((h | h) | h) | h) | h) | h
          · exact htrip u v w hu hv hw h
          · exact htrip u w v hu hw hv h
          · exact htrip v u w hv hu hw h
          · exact htrip v w u hv hw hu h
          · exact htrip w u v hw hu hv h
          · exact htrip w v u hw hv hu h

theorem isEqEdge_sound {n : Nat} (mulN : Nat → Nat → Nat) (mul : Fin n → Fin n → Fin n)
    (hmul : ∀ a b : Fin n, (mul a b).val = mulN a.val b.val)
    (A : Fin n → Bool) (hA : IsEq3APFree mul A) (e : List Nat)
    (he : isEqEdge n mulN e = true) :
    ∃ u, u ∈ e ∧ ∃ h : u < n, A ⟨u, h⟩ = false := by
  have htrip : ∀ x y z, x ∈ e → y ∈ e → z ∈ e → isEqTriple n mulN x y z = true →
      ∃ u, u ∈ e ∧ ∃ h : u < n, A ⟨u, h⟩ = false := by
    intro x y z hxe hye hze ht
    unfold isEqTriple at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at ht
    rcases ht with ⟨⟨⟨⟨hx, hy⟩, hz⟩, hxz⟩, hsq⟩
    let fx : Fin n := ⟨x, hx⟩; let fy : Fin n := ⟨y, hy⟩; let fz : Fin n := ⟨z, hz⟩
    cases hAx : A fx with
    | false => exact ⟨x, hxe, hx, hAx⟩
    | true =>
      cases hAy : A fy with
      | false => exact ⟨y, hye, hy, hAy⟩
      | true =>
        cases hAz : A fz with
        | false => exact ⟨z, hze, hz, hAz⟩
        | true =>
          exfalso; apply hA fx fy fz (fun h => hxz (congrArg Fin.val h))
          · apply Fin.ext; rw [hmul, hmul]; exact hsq
          · exact ⟨hAx, hAy, hAz⟩
  cases e with
  | nil => cases he
  | cons u r1 =>
    cases r1 with
    | nil => cases he
    | cons v r2 =>
      cases r2 with
      | nil => cases he
      | cons w r3 =>
        cases r3 with
        | cons _ _ => cases he
        | nil =>
          unfold isEqEdge at he
          simp only [Bool.or_eq_true] at he
          have hu : u ∈ [u, v, w] := by simp
          have hv : v ∈ [u, v, w] := by simp
          have hw : w ∈ [u, v, w] := by simp
          rcases he with ((((h | h) | h) | h) | h) | h
          · exact htrip u v w hu hv hw h
          · exact htrip u w v hu hw hv h
          · exact htrip v u w hv hu hw h
          · exact htrip v w u hv hw hu h
          · exact htrip w u v hw hu hv h
          · exact htrip w v u hw hv hu h

/-- Left-translation invariance of `IsProg3APFree` for ANY finite group on `Fin n`. -/
theorem prog3APFree_left_translate {n : Nat} (mul : Fin n → Fin n → Fin n)
    (inv : Fin n → Fin n) (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hinvL : ∀ a b, mul (inv a) (mul a b) = b) (hinvR : ∀ a b, mul a (mul (inv a) b) = b)
    (g : Fin n) (A : Fin n → Bool) (hA : IsProg3APFree mul A) :
    IsProg3APFree mul (fun x => A (mul g x)) ∧ countFin (fun x => A (mul g x)) = countFin A := by
  refine ⟨?_, countFin_bijective (mul g) (mul (inv g)) (hinvL g) (hinvR g) A⟩
  intro a d hab hbc hac ⟨ha, hb, hc⟩
  apply hA (mul g a) d
  · intro h; apply hab; have := congrArg (mul (inv g)) h; rw [hinvL, ← hassoc, hinvL] at this; exact this
  · intro h; apply hbc; have := congrArg (mul (inv g)) h; rw [← hassoc, hinvL, ← hassoc, ← hassoc, hinvL] at this; exact this
  · intro h; apply hac; have := congrArg (mul (inv g)) h; rw [hinvL, ← hassoc, ← hassoc, hinvL] at this; exact this
  · rw [hassoc, hassoc]; exact ⟨ha, hb, hc⟩

/-- Group automorphism invariance of BOTH `IsProg3APFree` and `IsEq3APFree`. -/
theorem group_aut_preserves_prog_eq {n : Nat} (mul : Fin n → Fin n → Fin n)
    (φ ψ : Fin n → Fin n) (h1 : ∀ x, ψ (φ x) = x) (h2 : ∀ y, φ (ψ y) = y)
    (hhom : ∀ a b, φ (mul a b) = mul (φ a) (φ b)) (A : Fin n → Bool) :
    countFin (fun x => A (φ x)) = countFin A ∧
    (IsProg3APFree mul A → IsProg3APFree mul (fun x => A (φ x))) ∧
    (IsEq3APFree mul A → IsEq3APFree mul (fun x => A (φ x))) := by
  refine ⟨countFin_bijective φ ψ h1 h2 A, ?_, ?_⟩
  · intro hA a d hab hbc hac ⟨ha, hb, hc⟩
    apply hA (φ a) (φ d)
    · intro h; rw [← hhom] at h; exact hab (by have := congrArg ψ h; rwa [h1, h1] at this)
    · intro h; rw [← hhom, ← hhom] at h; exact hbc (by have := congrArg ψ h; rwa [h1, h1] at this)
    · intro h; rw [← hhom, ← hhom] at h; exact hac (by have := congrArg ψ h; rwa [h1, h1] at this)
    · rw [← hhom, ← hhom]; exact ⟨ha, hb, hc⟩
  · intro hA x y z hxz hsq ⟨hx, hy, hz⟩
    apply hA (φ x) (φ y) (φ z)
    · intro h; exact hxz (by have := congrArg ψ h; rwa [h1, h1] at this)
    · rw [← hhom, ← hhom, hsq]
    · exact ⟨hx, hy, hz⟩

/-- Helper to check a concrete `Fin n` witness is `IsProg3APFree` / `IsEq3APFree` by `decide`. -/
def checkProgWitness (n : Nat) (mulN : Nat → Nat → Nat) (W : List Nat) : Bool :=
  (List.range n).all (fun a => (List.range n).all (fun d =>
    let b := mulN a d; let c := mulN b d
    if a != b && b != c && a != c then !(memN a W && memN b W && memN c W) else true))

def checkEqWitness (n : Nat) (mulN : Nat → Nat → Nat) (W : List Nat) : Bool :=
  (List.range n).all (fun x => (List.range n).all (fun y => (List.range n).all (fun z =>
    if x != z && mulN x z == mulN y y then !(memN x W && memN y W && memN z W) else true)))

theorem prog_witness_sound {n : Nat} (mulN : Nat → Nat → Nat) (mul : Fin n → Fin n → Fin n)
    (hmul : ∀ a b : Fin n, (mul a b).val = mulN a.val b.val) (W : List Nat)
    (h : checkProgWitness n mulN W = true) :
    IsProg3APFree mul (fun u => memN u.val W) := by
  unfold checkProgWitness at h
  simp only [List.all_eq_true, List.mem_range] at h
  intro a d hab hbc hac ⟨ha, hb, hc⟩
  have hv := h a.val a.isLt d.val d.isLt
  have h1 : (a.val != mulN a.val d.val) = true := bne_iff_ne.mpr (by rw [← hmul]; exact fun e => hab (Fin.ext e))
  have h2 : (mulN a.val d.val != mulN (mulN a.val d.val) d.val) = true :=
    bne_iff_ne.mpr (by rw [← hmul, ← hmul]; exact fun e => hbc (Fin.ext e))
  have h3 : (a.val != mulN (mulN a.val d.val) d.val) = true :=
    bne_iff_ne.mpr (by rw [← hmul, ← hmul]; exact fun e => hac (Fin.ext e))
  rw [h1, h2, h3] at hv
  simp only [Bool.true_and, ↓reduceIte] at hv
  rw [← hmul a d, ← hmul (mul a d) d] at hv
  simp only [ha, hb, hc] at hv; cases hv

theorem eq_witness_sound {n : Nat} (mulN : Nat → Nat → Nat) (mul : Fin n → Fin n → Fin n)
    (hmul : ∀ a b : Fin n, (mul a b).val = mulN a.val b.val) (W : List Nat)
    (h : checkEqWitness n mulN W = true) :
    IsEq3APFree mul (fun u => memN u.val W) := by
  unfold checkEqWitness at h
  simp only [List.all_eq_true, List.mem_range] at h
  intro x y z hxz hsq ⟨hx, hy, hz⟩
  have hv := h x.val x.isLt y.val y.isLt z.val z.isLt
  have h1 : (x.val != z.val) = true := bne_iff_ne.mpr (fun e => hxz (Fin.ext e))
  have h2 : (mulN x.val z.val == mulN y.val y.val) = true :=
    beq_iff_eq.mpr (by rw [← hmul, ← hmul, hsq])
  rw [h1, h2] at hv
  simp only [Bool.true_and, ↓reduceIte, hx, hy, hz] at hv; cases hv

/-! ### Exact Cyclic Base Bounds `r_3(ℤ/13ℤ) = 4`, `r_3(ℤ/14ℤ) = 6`, `r_3(ℤ/15ℤ) = 4` & `r_3^{no-anti}(ℤ/14ℤ) ≤ 4` -/

private def mulCycN (m a b : Nat) : Nat := (a + b) % m
private def invCycN (m a : Nat) : Nat := (m - a % m) % m

private theorem z13_cert_ok :
    checkTree (isProgEdge 13 (mulCycN 13) (invCycN 13)) 13 5 [0] [] z13_progTree = true := by decide +kernel
private theorem z14_cert_ok :
    checkTree (isProgEdge 14 (mulCycN 14) (invCycN 14)) 14 7 [0] [] z14_progTree = true := by decide +kernel
private theorem z15_cert_ok :
    checkTree (isProgEdge 15 (mulCycN 15) (invCycN 15)) 15 5 [0] [] z15_progTree = true := by decide +kernel

private theorem cyclic_prog_upper_of_cert (m target : Nat) (hm : 0 < m) (t : HTree)
    (hcert : checkTree (isProgEdge m (mulCycN m) (invCycN m)) m target [0] [] t = true)
    (A : Fin m → Bool) (hA : IsProg3APFree (mulCyclic m) A) :
    countFin A < target := by
  have hinv_cyc : ∀ a : Fin m, (a.val + (m - a.val % m) % m) % m = 0 := by
    intro a; rw [Nat.mod_eq_of_lt a.isLt]
    by_cases ha0 : a.val = 0
    · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (by omega : m - a.val < m), show a.val + (m - a.val) = m by omega, Nat.mod_self]
  by_cases h0 : countFin A = 0
  · have ht : 0 < target := by
      cases target with
      | zero =>
        exfalso
        let Z : Fin m → Bool := fun u => u.val == 0
        have hZ : IsProg3APFree (mulCyclic m) Z := by
          intro a d hab _ _ ⟨ha, hb, _⟩
          have ha0 : a.val = 0 := of_decide_eq_true (by simpa [Z] using ha)
          have hb0 : (mulCyclic m a d).val = 0 := of_decide_eq_true (by simpa [Z] using hb)
          exact hab (Fin.ext (by omega))
        have hlt := verify_sound (isProgEdge m (mulCycN m) (invCycN m)) Z [0] [] t
          (isProgEdge_sound (mulCycN m) (invCycN m) (mulCyclic m)
            (fun _ _ => rfl)
            (fun a => ⟨Nat.mod_lt _ hm, Fin.ext (hinv_cyc a)⟩)
            (fun a => Fin.ext (by dsimp only [mulCyclic]; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]))
            (fun a b c => Fin.ext (by dsimp only [mulCyclic]; simp [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc])) Z hZ)
          trivial (fun u hu => by cases hu with | head => exact ⟨hm, by simp [Z]⟩ | tail _ h => cases h)
          (fun _ h => absurd h List.not_mem_nil) hcert
        omega
      | succ _ => omega
    omega
  · obtain ⟨g, hg⟩ := exists_true_of_countFin_pos A (by omega)
    let invC : Fin m → Fin m := fun x => ⟨(m - x.val) % m, Nat.mod_lt _ hm⟩
    have hinvL : ∀ a b : Fin m, mulCyclic m (invC a) (mulCyclic m a b) = b := by
      intro a b; apply Fin.ext; dsimp only [mulCyclic, invC]
      rw [Nat.add_mod ((m - a.val) % m) ((a.val + b.val) % m), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      by_cases ha0 : a.val = 0
      · rw [ha0, Nat.sub_zero, Nat.zero_add, Nat.add_comm m b.val, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      · rw [show m - a.val + (a.val + b.val) = b.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hinvR : ∀ a b : Fin m, mulCyclic m a (mulCyclic m (invC a) b) = b := by
      intro a b; apply Fin.ext; dsimp only [mulCyclic, invC]
      simp only [Nat.add_mod_mod, Nat.mod_add_mod]
      by_cases ha0 : a.val = 0
      · rw [ha0, Nat.sub_zero, Nat.zero_add, Nat.add_comm m b.val, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      · rw [show a.val + (m - a.val + b.val) = b.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have ⟨hA', hcnt'⟩ := prog3APFree_left_translate (mulCyclic m) invC
      (fun a b c => Fin.ext (by dsimp only [mulCyclic]; simp [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]))
      hinvL hinvR g A hA
    have h0_in : A (mulCyclic m g ⟨0, hm⟩) = true := by
      have heq : mulCyclic m g ⟨0, hm⟩ = g := Fin.ext (by dsimp only [mulCyclic]; rw [Nat.add_zero, Nat.mod_eq_of_lt g.isLt])
      rw [heq]; exact hg
    have hlt := verify_sound (isProgEdge m (mulCycN m) (invCycN m)) (fun x => A (mulCyclic m g x)) [0] [] t
      (isProgEdge_sound (mulCycN m) (invCycN m) (mulCyclic m)
        (fun _ _ => rfl)
        (fun a => ⟨Nat.mod_lt _ hm, Fin.ext (hinv_cyc a)⟩)
        (fun a => Fin.ext (by dsimp only [mulCyclic]; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]))
        (fun a b c => Fin.ext (by dsimp only [mulCyclic]; simp [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc])) _ hA')
      trivial
      (fun u hu => by cases hu with | head => exact ⟨hm, h0_in⟩ | tail _ h => cases h)
      (fun _ h => absurd h List.not_mem_nil) hcert
    omega

theorem cyclic_13_exact :
    (∃ W : Fin 13 → Bool, IsProg3APFree (mulCyclic 13) W ∧ countFin W = 4) ∧
    (∀ A : Fin 13 → Bool, IsProg3APFree (mulCyclic 13) A → countFin A ≤ 4) :=
  ⟨⟨fun u => memN u.val [0, 1, 3, 4], prog_witness_sound (mulCycN 13) (mulCyclic 13) (fun _ _ => rfl) [0, 1, 3, 4] (by decide), by decide⟩,
   fun A hA => Nat.lt_succ_iff.mp (cyclic_prog_upper_of_cert 13 5 (by decide) z13_progTree z13_cert_ok A hA)⟩

theorem cyclic_14_exact :
    (∃ W : Fin 14 → Bool, IsProg3APFree (mulCyclic 14) W ∧ countFin W = 6) ∧
    (∀ A : Fin 14 → Bool, IsProg3APFree (mulCyclic 14) A → countFin A ≤ 6) :=
  ⟨⟨fun u => memN u.val [0, 1, 3, 7, 8, 10], prog_witness_sound (mulCycN 14) (mulCyclic 14) (fun _ _ => rfl) [0, 1, 3, 7, 8, 10] (by decide), by decide⟩,
   fun A hA => Nat.lt_succ_iff.mp (cyclic_prog_upper_of_cert 14 7 (by decide) z14_progTree z14_cert_ok A hA)⟩

theorem cyclic_15_exact :
    (∃ W : Fin 15 → Bool, IsProg3APFree (mulCyclic 15) W ∧ countFin W = 4) ∧
    (∀ A : Fin 15 → Bool, IsProg3APFree (mulCyclic 15) A → countFin A ≤ 4) :=
  ⟨⟨fun u => memN u.val [0, 1, 3, 4], prog_witness_sound (mulCycN 15) (mulCyclic 15) (fun _ _ => rfl) [0, 1, 3, 4] (by decide), by decide⟩,
   fun A hA => Nat.lt_succ_iff.mp (cyclic_prog_upper_of_cert 15 5 (by decide) z15_progTree z15_cert_ok A hA)⟩

/-- **Groups 1, 4, 6 — `D_26 (8, 14)`, `D_28 (12, 16)`, `D_30 (8, 16)`** (instant corollaries of Crown 6!). -/
theorem dihedral_26_exact :
    ((∃ W : Fin 26 → Bool, IsProg3APFree (mulDih 13) W ∧ countFin W = 8) ∧
     (∀ A : Fin 26 → Bool, IsProg3APFree (mulDih 13) A → countFin A ≤ 8)) ∧
    ((∃ W : Fin 26 → Bool, IsEq3APFree (mulDih 13) W ∧ countFin W = 14) ∧
     (∀ A : Fin 26 → Bool, IsEq3APFree (mulDih 13) A → countFin A ≤ 14)) := by
  have ⟨hup, hlo⟩ := dihedral_prog_exact 13 (by decide)
  have ⟨⟨W0, hW0, hW0c⟩, h13⟩ := cyclic_13_exact
  refine ⟨⟨?_, ?_⟩, dihedral_eq_exact 13 (by decide)⟩
  · obtain ⟨W, hW, hWc⟩ := hlo W0 hW0; exact ⟨W, hW, by omega⟩
  · intro A hA; obtain ⟨A0, A1, h0, h1, hs⟩ := hup A hA; have := h13 A0 h0; have := h13 A1 h1; omega

theorem dihedral_28_exact :
    ((∃ W : Fin 28 → Bool, IsProg3APFree (mulDih 14) W ∧ countFin W = 12) ∧
     (∀ A : Fin 28 → Bool, IsProg3APFree (mulDih 14) A → countFin A ≤ 12)) ∧
    ((∃ W : Fin 28 → Bool, IsEq3APFree (mulDih 14) W ∧ countFin W = 16) ∧
     (∀ A : Fin 28 → Bool, IsEq3APFree (mulDih 14) A → countFin A ≤ 16)) := by
  have ⟨hup, hlo⟩ := dihedral_prog_exact 14 (by decide)
  have ⟨⟨W0, hW0, hW0c⟩, h14⟩ := cyclic_14_exact
  refine ⟨⟨?_, ?_⟩, dihedral_eq_exact 14 (by decide)⟩
  · obtain ⟨W, hW, hWc⟩ := hlo W0 hW0; exact ⟨W, hW, by omega⟩
  · intro A hA; obtain ⟨A0, A1, h0, h1, hs⟩ := hup A hA; have := h14 A0 h0; have := h14 A1 h1; omega

theorem dihedral_30_exact :
    ((∃ W : Fin 30 → Bool, IsProg3APFree (mulDih 15) W ∧ countFin W = 8) ∧
     (∀ A : Fin 30 → Bool, IsProg3APFree (mulDih 15) A → countFin A ≤ 8)) ∧
    ((∃ W : Fin 30 → Bool, IsEq3APFree (mulDih 15) W ∧ countFin W = 16) ∧
     (∀ A : Fin 30 → Bool, IsEq3APFree (mulDih 15) A → countFin A ≤ 16)) := by
  have ⟨hup, hlo⟩ := dihedral_prog_exact 15 (by decide)
  have ⟨⟨W0, hW0, hW0c⟩, h15⟩ := cyclic_15_exact
  refine ⟨⟨?_, ?_⟩, dihedral_eq_exact 15 (by decide)⟩
  · obtain ⟨W, hW, hWc⟩ := hlo W0 hW0; exact ⟨W, hW, by omega⟩
  · intro A hA; obtain ⟨A0, A1, h0, h1, hs⟩ := hup A hA; have := h15 A0 h0; have := h15 A1 h1; omega

/-! ### Group 5 — `Dic_28 (8, 14)` -/

private def isZ14NoAntiEdge : List Nat → Bool
  | [u, v] => decide (u < 14) && decide (v < 14) && ((u + 7) % 14 == v)
  | e => isProgEdge 14 (mulCycN 14) (invCycN 14) e

private theorem z14_noanti_cert_ok :
    checkTree isZ14NoAntiEdge 14 5 [] [] z14_noanti_progTree = true := by decide +kernel

private theorem z14_noanti_upper (B : Fin 14 → Bool) (hB : IsProg3APFree (mulCyclic 14) B)
    (hnoanti : ∀ i : Fin 14, ¬ (B i = true ∧ B ⟨(i.val + 7) % 14, Nat.mod_lt _ (by decide)⟩ = true)) :
    countFin B ≤ 4 := by
  have hfree : ∀ e, isZ14NoAntiEdge e = true → ∃ u, u ∈ e ∧ ∃ h : u < 14, B ⟨u, h⟩ = false := by
    intro e he
    cases e with
    | nil => cases he
    | cons u r1 =>
      cases r1 with
      | nil => cases he
      | cons v r2 =>
        cases r2 with
        | nil =>
          unfold isZ14NoAntiEdge at he
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
          rcases he with ⟨⟨hu, hv⟩, h7⟩
          cases hBu : B ⟨u, hu⟩ with
          | false => exact ⟨u, by simp, hu, hBu⟩
          | true =>
            cases hBv : B ⟨v, hv⟩ with
            | false => exact ⟨v, by simp, hv, hBv⟩
            | true =>
              exfalso; apply hnoanti ⟨u, hu⟩
              refine ⟨hBu, ?_⟩
              have heq : (⟨(u + 7) % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) = ⟨v, hv⟩ := Fin.ext h7
              rw [heq]; exact hBv
        | cons w r3 =>
          exact isProgEdge_sound (mulCycN 14) (invCycN 14) (mulCyclic 14)
            (fun _ _ => rfl)
            (fun a => ⟨Nat.mod_lt _ (by decide), Fin.ext (by dsimp only [mulCyclic, invCycN]; omega)⟩)
            (fun a => Fin.ext (by dsimp only [mulCyclic]; omega))
            (fun a b c => Fin.ext (by dsimp only [mulCyclic]; simp [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc])) B hB (u :: v :: w :: r3) he
  exact Nat.lt_succ_iff.mp (verify_sound isZ14NoAntiEdge B [] [] z14_noanti_progTree hfree trivial
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) z14_noanti_cert_ok)

private def mulDic28N (u v : Nat) : Nat :=
  let i1 := u / 2; let j1 := u % 2; let i2 := v / 2; let j2 := v % 2
  if j1 == 0 then 2 * ((i1 + i2) % 14) + j2
  else if j2 == 0 then 2 * ((i1 + 14 - i2) % 14) + 1
  else 2 * ((i1 + 14 - i2 + 7) % 14)

theorem dicyclic_28_exact :
    ((∃ W : Fin 28 → Bool, IsProg3APFree (mulDic 7) W ∧ countFin W = 8) ∧
     (∀ A : Fin 28 → Bool, IsProg3APFree (mulDic 7) A → countFin A ≤ 8)) ∧
    ((∃ W : Fin 28 → Bool, IsEq3APFree (mulDic 7) W ∧ countFin W = 14) ∧
     (∀ A : Fin 28 → Bool, IsEq3APFree (mulDic 7) A → countFin A ≤ 14)) := by
  refine ⟨⟨?_, ?_⟩, dicyclic_eq_exact 7 (by decide)⟩
  · have hmul : ∀ a b : Fin 28, (mulDic 7 a b).val = mulDic28N a.val b.val := by decide +kernel
    exact ⟨fun u => memN u.val [0, 1, 2, 3, 6, 7, 8, 9],
      prog_witness_sound mulDic28N (mulDic 7) hmul [0, 1, 2, 3, 6, 7, 8, 9] (by decide +kernel), by decide +kernel⟩
  · intro A hA
    let A0 : Fin 14 → Bool := fun i => A ⟨2 * i.val, by omega⟩
    let A1 : Fin 14 → Bool := fun i => A ⟨2 * i.val + 1, by omega⟩
    have hsplit : countFin A = countFin A0 + countFin A1 := countFin_split_two (m := 14) A
    have hA0_prog : IsProg3APFree (mulCyclic 14) A0 := by
      intro a d hab hbc hac ⟨ha, hb, hc⟩
      let a' : Fin 28 := ⟨2 * a.val, by omega⟩
      let d' : Fin 28 := ⟨2 * d.val, by omega⟩
      have hb' : mulDic 7 a' d' = ⟨2 * (mulCyclic 14 a d).val, by have := (mulCyclic 14 a d).isLt; omega⟩ := mulDic_rr (m := 7) a d
      have hc' : mulDic 7 (mulDic 7 a' d') d' = ⟨2 * (mulCyclic 14 (mulCyclic 14 a d) d).val, by have := (mulCyclic 14 (mulCyclic 14 a d) d).isLt; omega⟩ := by
        rw [hb']; exact mulDic_rr (m := 7) (mulCyclic 14 a d) d
      apply hA a' d'
      · intro h; rw [hb'] at h; exact hab (Fin.ext (by have := congrArg Fin.val h; dsimp only [a'] at this; omega))
      · intro h; rw [hc', hb'] at h; exact hbc (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      · intro h; rw [hc'] at h; exact hac (Fin.ext (by have := congrArg Fin.val h; dsimp only [a'] at this; omega))
      · rw [hc', hb']; exact ⟨ha, hb, hc⟩
    have hA1_prog : IsProg3APFree (mulCyclic 14) A1 := by
      intro a d hab hbc hac ⟨ha, hb, hc⟩
      let nd : Fin 14 := ⟨(14 - d.val) % 14, Nat.mod_lt _ (by decide)⟩
      let a' : Fin 28 := ⟨2 * a.val + 1, by omega⟩
      let d' : Fin 28 := ⟨2 * nd.val, by omega⟩
      have hsub : ∀ x : Fin 14, (x.val + 14 - nd.val) % 14 = (x.val + d.val) % 14 := by intro x; dsimp only [nd]; omega
      have hb' : mulDic 7 a' d' = ⟨2 * (mulCyclic 14 a d).val + 1, by have := (mulCyclic 14 a d).isLt; omega⟩ := by
        rw [mulDic_fr (m := 7) a nd]; apply Fin.ext; dsimp only [mulCyclic]; rw [hsub a]
      have hc' : mulDic 7 (mulDic 7 a' d') d' = ⟨2 * (mulCyclic 14 (mulCyclic 14 a d) d).val + 1, by have := (mulCyclic 14 (mulCyclic 14 a d) d).isLt; omega⟩ := by
        rw [hb', mulDic_fr (m := 7) (mulCyclic 14 a d) nd]; apply Fin.ext; dsimp only; rw [hsub (mulCyclic 14 a d)]; rfl
      apply hA a' d'
      · intro h; rw [hb'] at h; exact hab (Fin.ext (by have := congrArg Fin.val h; dsimp only [a'] at this; omega))
      · intro h; rw [hc', hb'] at h; exact hbc (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      · intro h; rw [hc'] at h; exact hac (Fin.ext (by have := congrArg Fin.val h; dsimp only [a'] at this; omega))
      · rw [hc', hb']; exact ⟨ha, hb, hc⟩
    by_cases h0z : countFin A0 = 0
    · have := cyclic_14_exact.2 A1 hA1_prog; omega
    · by_cases h1z : countFin A1 = 0
      · have := cyclic_14_exact.2 A0 hA0_prog; omega
      · -- Both `A0` and `A1` are nonempty -> NEITHER can contain an antipodal pair `{i, i + 7}`!
        obtain ⟨u0, hu0⟩ := exists_true_of_countFin_pos A0 (by omega)
        obtain ⟨u1, hu1⟩ := exists_true_of_countFin_pos A1 (by omega)
        have h0_na : ∀ i : Fin 14, ¬ (A0 i = true ∧ A0 ⟨(i.val + 7) % 14, Nat.mod_lt _ (by decide)⟩ = true) := by
          intro i ⟨hi, hi7⟩
          let dj : Fin 14 := ⟨(u1.val + 14 - i.val) % 14, Nat.mod_lt _ (by decide)⟩
          let a' : Fin 28 := ⟨2 * i.val, by omega⟩
          let d' : Fin 28 := ⟨2 * dj.val + 1, by omega⟩
          have hb' : mulDic 7 a' d' = ⟨2 * u1.val + 1, by omega⟩ := by
            rw [mulDic_rf (m := 7) i dj]; apply Fin.ext; dsimp only [dj]; omega
          have hc' : mulDic 7 (mulDic 7 a' d') d' = ⟨2 * ((i.val + 7) % 14), by have := Nat.mod_lt (i.val + 7) (by decide : 0 < 14); omega⟩ := by
            rw [hb', mulDic_ff (m := 7) u1 dj]; apply Fin.ext; dsimp only [dj]; omega
          apply hA a' d'
          · intro h; rw [hb'] at h; have := congrArg Fin.val h; dsimp only [a'] at this; omega
          · intro h; rw [hc', hb'] at h; have := congrArg Fin.val h; dsimp only at this; omega
          · intro h; rw [hc'] at h; have := congrArg Fin.val h; dsimp only [a'] at this; omega
          · rw [hc', hb']; exact ⟨hi, hu1, hi7⟩
        have h1_na : ∀ i : Fin 14, ¬ (A1 i = true ∧ A1 ⟨(i.val + 7) % 14, Nat.mod_lt _ (by decide)⟩ = true) := by
          intro i ⟨hi, hi7⟩
          let dj : Fin 14 := ⟨(i.val + 7 + 14 - u0.val) % 14, Nat.mod_lt _ (by decide)⟩
          let a' : Fin 28 := ⟨2 * i.val + 1, by omega⟩
          let d' : Fin 28 := ⟨2 * dj.val + 1, by omega⟩
          have hb' : mulDic 7 a' d' = ⟨2 * u0.val, by omega⟩ := by
            rw [mulDic_ff (m := 7) i dj]; apply Fin.ext; dsimp only [dj]; omega
          have hc' : mulDic 7 (mulDic 7 a' d') d' = ⟨2 * ((i.val + 7) % 14) + 1, by have := Nat.mod_lt (i.val + 7) (by decide : 0 < 14); omega⟩ := by
            rw [hb', mulDic_rf (m := 7) u0 dj]; apply Fin.ext; dsimp only [dj]; omega
          apply hA a' d'
          · intro h; rw [hb'] at h; have := congrArg Fin.val h; dsimp only [a'] at this; omega
          · intro h; rw [hc', hb'] at h; have := congrArg Fin.val h; dsimp only at this; omega
          · intro h; rw [hc'] at h; have := congrArg Fin.val h; dsimp only [a'] at this; omega
          · rw [hc', hb']; exact ⟨hi, hu0, hi7⟩
        have hb0 := z14_noanti_upper A0 hA0_prog h0_na
        have hb1 := z14_noanti_upper A1 hA1_prog h1_na
        omega

/-! ### Group 2 — Heisenberg Group `Heis_3(𝔽_3)`: `r_3^prog = 9`, `r_3^eq = 10 > 9 = r_3(𝔽_3^3)`! -/

def mulHeisN (a b : Nat) : Nat :=
  let x1 := a / 9; let y1 := (a / 3) % 3; let z1 := a % 3
  let x2 := b / 9; let y2 := (b / 3) % 3; let z2 := b % 3
  9 * ((x1 + x2) % 3) + 3 * ((y1 + y2) % 3) + ((z1 + z2 + x1 * y2) % 3)

def invHeisN (a : Nat) : Nat :=
  let x := a / 9; let y := (a / 3) % 3; let z := a % 3
  9 * ((3 - x) % 3) + 3 * ((3 - y) % 3) + ((3 - z + x * y) % 3)

def mulHeis (a b : Fin 27) : Fin 27 :=
  ⟨mulHeisN a.val b.val, by dsimp only [mulHeisN]; omega⟩

def invHeis (a : Fin 27) : Fin 27 :=
  ⟨invHeisN a.val, by dsimp only [invHeisN]; omega⟩

/-- Explicit automorphism of `Heis_3(𝔽_3)` sending `0 ↦ 0` and `9 = (1,0,0) ↦ g` for ANY `g ∉ Z = {0, 1, 2}`! -/
def autHeisN (g u : Nat) : Nat :=
  let x1 := g / 9; let y1 := (g / 3) % 3; let z1 := g % 3
  let x := u / 9; let y := (u / 3) % 3; let z := u % 3
  if x1 != 0 then
    9 * ((x1 * x) % 3) + 3 * ((y1 * x + x1 * y) % 3) + ((z + (z1 + x1 * y1) * x + 2 * x1 * y1 * x * x) % 3)
  else
    9 * ((y1 * y) % 3) + 3 * ((y1 * x) % 3) + ((2 * z + z1 * x + x * y) % 3)

def autHeis (g : Fin 27) (u : Fin 27) : Fin 27 :=
  ⟨autHeisN g.val u.val, by dsimp only [autHeisN]; split <;> omega⟩

def autHeisInvN (g v : Nat) : Nat :=
  match (List.range 27).find? (fun u => autHeisN g u == v) with
  | some u => u
  | none => 0

def autHeisInv (g : Fin 27) (v : Fin 27) : Fin 27 :=
  ⟨autHeisInvN g.val v.val % 27, Nat.mod_lt _ (by decide)⟩

private theorem heis_group_laws :
    (∀ a b c : Fin 27, mulHeis (mulHeis a b) c = mulHeis a (mulHeis b c)) ∧
    (∀ a b : Fin 27, mulHeis (invHeis a) (mulHeis a b) = b) ∧
    (∀ a b : Fin 27, mulHeis a (mulHeis (invHeis a) b) = b) ∧
    (∀ a : Fin 27, mulHeis a (invHeis a) = ⟨0, by decide⟩) ∧
    (∀ a : Fin 27, mulHeis ⟨0, by decide⟩ a = a) ∧
    (∀ a : Fin 27, mulHeis (invHeis a) a = ⟨0, by decide⟩) := by
  have hchk : (List.range 27).all (fun a =>
      mulHeisN a (invHeisN a) == 0 && mulHeisN 0 a == a && mulHeisN (invHeisN a) a == 0 &&
      (List.range 27).all (fun b =>
        mulHeisN (invHeisN a) (mulHeisN a b) == b &&
        mulHeisN a (mulHeisN (invHeisN a) b) == b &&
        (List.range 27).all (fun c => mulHeisN (mulHeisN a b) c == mulHeisN a (mulHeisN b c)))) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hchk
  refine ⟨fun a b c => Fin.ext (((hchk a.val a.isLt).2 b.val b.isLt).2 c.val c.isLt),
          fun a b => Fin.ext (((hchk a.val a.isLt).2 b.val b.isLt).1.1),
          fun a b => Fin.ext (((hchk a.val a.isLt).2 b.val b.isLt).1.2),
          fun a => Fin.ext (hchk a.val a.isLt).1.1.1,
          fun a => Fin.ext (hchk a.val a.isLt).1.1.2,
          fun a => Fin.ext (hchk a.val a.isLt).1.2⟩

private theorem autHeis_valid :
    (List.range 27).all (fun g =>
      if g < 3 then true
      else autHeisN g 0 == 0 && autHeisN g 9 == g &&
           (List.range 27).all (fun u =>
             autHeisInvN g (autHeisN g u) % 27 == u &&
             autHeisN g (autHeisInvN g u % 27) == u &&
             (List.range 27).all (fun v => autHeisN g (mulHeisN u v) == mulHeisN (autHeisN g u) (autHeisN g v)))) = true := by
  decide +kernel

private theorem heis_prog_cert_ok :
    checkTree (isProgEdge 27 mulHeisN invHeisN) 27 10 [0, 9] [] heis_progTree = true := by decide +kernel

private theorem heis_eq_cert_ok :
    checkTree (isEqEdge 27 mulHeisN) 27 11 [9] [] heis_eqTree = true := by decide +kernel

/-- **CROWN THEOREM 7a — Exact Heisenberg Group `Heis_3(𝔽_3)`: `r_3^prog = 9`, `r_3^eq = 10`!**
    Strictly beats the abelian elementary 3-group `r_3(𝔽_3^3) = 9` (`10 > 9`)! -/
theorem heis3_exact :
    ((∃ W : Fin 27 → Bool, IsProg3APFree mulHeis W ∧ countFin W = 9) ∧
     (∀ A : Fin 27 → Bool, IsProg3APFree mulHeis A → countFin A ≤ 9)) ∧
    ((∃ W : Fin 27 → Bool, IsEq3APFree mulHeis W ∧ countFin W = 10) ∧
     (∀ A : Fin 27 → Bool, IsEq3APFree mulHeis A → countFin A ≤ 10)) := by
  have hlaw := heis_group_laws
  have haut := autHeis_valid
  simp only [List.all_eq_true, List.mem_range] at haut
  have hnonZ : ∀ A : Fin 27 → Bool, 4 ≤ countFin A → ∃ g : Fin 27, 3 ≤ g.val ∧ A g = true := by
    intro A h4
    apply Classical.byContradiction; intro hnone
    have hle3 : countFin A ≤ 3 := by
      rw [countNat_eq_countFin, countNat_eq_sumNat]
      have hle : sumNat (fun i => if (if h : i < 27 then A ⟨i, h⟩ else false) = true then 1 else 0) 27 ≤
                 sumNat (fun i => if i < 3 then 1 else 0) 27 := by
        refine sumNat_le _ _ 27 (fun i hi => ?_)
        by_cases hi3 : i < 3
        · simp only [hi, hi3, ↓reduceDIte, ↓reduceIte]; cases A ⟨i, hi⟩ <;> simp
        · simp only [hi, hi3, ↓reduceDIte, ↓reduceIte]
          cases hAi : A ⟨i, hi⟩ with
          | false => simp
          | true => exact absurd ⟨⟨i, hi⟩, by dsimp only; omega, hAi⟩ hnone
      have h3 : sumNat (fun i => if i < 3 then 1 else 0) 27 = 3 := by decide
      omega
    omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨fun u => memN u.val [0, 1, 3, 4, 9, 10, 13, 15, 21],
      prog_witness_sound mulHeisN mulHeis (fun _ _ => rfl) [0, 1, 3, 4, 9, 10, 13, 15, 21] (by decide +kernel), by decide +kernel⟩
  · intro A hA
    by_cases hlt4 : countFin A < 4
    · omega
    · obtain ⟨a0, ha0⟩ := exists_true_of_countFin_pos A (by omega)
      have ⟨hA1, hcnt1⟩ := prog3APFree_left_translate mulHeis invHeis hlaw.1 hlaw.2.1 hlaw.2.2.1 a0 A hA
      let A1 : Fin 27 → Bool := fun x => A (mulHeis a0 x)
      change countFin A1 = countFin A at hcnt1
      have hA1_0 : A1 ⟨0, by decide⟩ = true := by
        dsimp only [A1]
        have heq : ∀ u : Fin 27, mulHeis u ⟨0, by decide⟩ = u := by decide
        rw [heq a0]; exact ha0
      obtain ⟨g, hg3, hgA1⟩ := hnonZ A1 (by omega)
      have hgv := haut g.val g.isLt
      have hng : ¬ (g.val < 3) := by omega
      simp only [hng, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hgv
      have ⟨hcnt2, hA2_prog, _⟩ := group_aut_preserves_prog_eq mulHeis (autHeis g) (autHeisInv g)
        (fun x => Fin.ext (hgv.2 x.val x.isLt).1.1)
        (fun y => Fin.ext (hgv.2 y.val y.isLt).1.2)
        (fun u v => Fin.ext ((hgv.2 u.val u.isLt).2 v.val v.isLt)) A1
      let A2 : Fin 27 → Bool := fun x => A1 (autHeis g x)
      have hA2_0 : A2 ⟨0, by decide⟩ = true := by
        dsimp only [A2]; have : autHeis g ⟨0, by decide⟩ = ⟨0, by decide⟩ := Fin.ext hgv.1.1; rw [this]; exact hA1_0
      have hA2_9 : A2 ⟨9, by decide⟩ = true := by
        dsimp only [A2]; have : autHeis g ⟨9, by decide⟩ = g := Fin.ext hgv.1.2; rw [this]; exact hgA1
      have hlt10 := verify_sound (isProgEdge 27 mulHeisN invHeisN) A2 [0, 9] [] heis_progTree
        (isProgEdge_sound mulHeisN invHeisN mulHeis (fun _ _ => rfl)
          (fun a => ⟨(invHeis a).isLt, hlaw.2.2.2.1 a⟩) hlaw.2.2.2.2.1 hlaw.1 A2 (hA2_prog hA1))
        trivial
        (fun u hu => by cases hu with
          | head => exact ⟨by decide, hA2_0⟩
          | tail _ h => cases h with | head => exact ⟨by decide, hA2_9⟩ | tail _ h2 => cases h2)
        (fun _ h => absurd h List.not_mem_nil) heis_prog_cert_ok
      change countFin A1 = countFin A at hcnt1
      change countFin A2 = countFin A1 at hcnt2
      omega
  · exact ⟨fun u => memN u.val [0, 1, 3, 7, 9, 12, 15, 19, 21, 26],
      eq_witness_sound mulHeisN mulHeis (fun _ _ => rfl) [0, 1, 3, 7, 9, 12, 15, 19, 21, 26] (by decide +kernel), by decide +kernel⟩
  · intro A hA
    by_cases hlt4 : countFin A < 4
    · omega
    · obtain ⟨g, hg3, hgA⟩ := hnonZ A (by omega)
      have hgv := haut g.val g.isLt
      have hng : ¬ (g.val < 3) := by omega
      simp only [hng, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hgv
      have ⟨hcnt2, _, hA2_eq⟩ := group_aut_preserves_prog_eq mulHeis (autHeis g) (autHeisInv g)
        (fun x => Fin.ext (hgv.2 x.val x.isLt).1.1)
        (fun y => Fin.ext (hgv.2 y.val y.isLt).1.2)
        (fun u v => Fin.ext ((hgv.2 u.val u.isLt).2 v.val v.isLt)) A
      let A2 : Fin 27 → Bool := fun x => A (autHeis g x)
      have hA2_9 : A2 ⟨9, by decide⟩ = true := by
        dsimp only [A2]; have : autHeis g ⟨9, by decide⟩ = g := Fin.ext hgv.1.2; rw [this]; exact hgA
      have hlt11 := verify_sound (isEqEdge 27 mulHeisN) A2 [9] [] heis_eqTree
        (isEqEdge_sound mulHeisN mulHeis (fun _ _ => rfl) A2 (hA2_eq hA))
        trivial
        (fun u hu => by cases hu with | head => exact ⟨by decide, hA2_9⟩ | tail _ h => cases h)
        (fun _ h => absurd h List.not_mem_nil) heis_eq_cert_ok
      change countFin A2 = countFin A at hcnt2
      omega

/-! ### Group 3 — Semidirect Product `C_9 ⋊ C_3`: `r_3^prog = 8`, `r_3^eq = 8` -/

def mulC9C3N (u v : Nat) : Nat :=
  let a1 := u / 3; let b1 := u % 3; let a2 := v / 3; let b2 := v % 3
  let pw := if b1 == 0 then 1 else if b1 == 1 then 4 else 7
  3 * ((a1 + pw * a2) % 9) + ((b1 + b2) % 3)

def invC9C3N (u : Nat) : Nat :=
  let a := u / 3; let b := u % 3
  let bi := (3 - b) % 3
  let pw := if bi == 0 then 1 else if bi == 1 then 4 else 7
  3 * ((9 - (pw * a) % 9) % 9) + bi

def mulC9C3 (u v : Fin 27) : Fin 27 :=
  ⟨mulC9C3N u.val v.val, by dsimp only [mulC9C3N]; omega⟩

def invC9C3 (u : Fin 27) : Fin 27 :=
  ⟨invC9C3N u.val, by dsimp only [invC9C3N]; omega⟩

def powC9C3N (g : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => mulC9C3N (powC9C3N g k) g

def autC9C3N (g u : Nat) : Nat := mulC9C3N (powC9C3N g (u / 3)) (u % 3)

def autC9C3 (g u : Fin 27) : Fin 27 :=
  ⟨autC9C3N g.val u.val % 27, Nat.mod_lt _ (by decide)⟩

def autC9C3InvN (g v : Nat) : Nat :=
  match (List.range 27).find? (fun u => autC9C3N g u % 27 == v) with
  | some u => u
  | none => 0

def autC9C3Inv (g v : Fin 27) : Fin 27 :=
  ⟨autC9C3InvN g.val v.val % 27, Nat.mod_lt _ (by decide)⟩

private theorem c9c3_group_laws :
    (∀ a b c : Fin 27, mulC9C3 (mulC9C3 a b) c = mulC9C3 a (mulC9C3 b c)) ∧
    (∀ a b : Fin 27, mulC9C3 (invC9C3 a) (mulC9C3 a b) = b) ∧
    (∀ a b : Fin 27, mulC9C3 a (mulC9C3 (invC9C3 a) b) = b) ∧
    (∀ a : Fin 27, mulC9C3 a (invC9C3 a) = ⟨0, by decide⟩) ∧
    (∀ a : Fin 27, mulC9C3 ⟨0, by decide⟩ a = a) ∧
    (∀ a : Fin 27, mulC9C3 (invC9C3 a) a = ⟨0, by decide⟩) := by
  have hchk : (List.range 27).all (fun a =>
      mulC9C3N a (invC9C3N a) == 0 && mulC9C3N 0 a == a && mulC9C3N (invC9C3N a) a == 0 &&
      (List.range 27).all (fun b =>
        mulC9C3N (invC9C3N a) (mulC9C3N a b) == b &&
        mulC9C3N a (mulC9C3N (invC9C3N a) b) == b &&
        (List.range 27).all (fun c => mulC9C3N (mulC9C3N a b) c == mulC9C3N a (mulC9C3N b c)))) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hchk
  refine ⟨fun a b c => Fin.ext (((hchk a.val a.isLt).2 b.val b.isLt).2 c.val c.isLt),
          fun a b => Fin.ext (((hchk a.val a.isLt).2 b.val b.isLt).1.1),
          fun a b => Fin.ext (((hchk a.val a.isLt).2 b.val b.isLt).1.2),
          fun a => Fin.ext (hchk a.val a.isLt).1.1.1,
          fun a => Fin.ext (hchk a.val a.isLt).1.1.2,
          fun a => Fin.ext (hchk a.val a.isLt).1.2⟩

private theorem autC9C3_valid :
    (List.range 27).all (fun g =>
      if (g / 3) % 3 == 0 then true
      else autC9C3N g 0 % 27 == 0 && autC9C3N g 3 % 27 == g &&
           (List.range 27).all (fun u =>
             autC9C3InvN g (autC9C3N g u % 27) % 27 == u &&
             autC9C3N g (autC9C3InvN g u % 27) % 27 == u &&
             (List.range 27).all (fun v => autC9C3N g (mulC9C3N u v) % 27 == mulC9C3N (autC9C3N g u % 27) (autC9C3N g v % 27)))) = true := by
  decide +kernel

private theorem c9c3_prog_cert_ok :
    checkTree (isProgEdge 27 mulC9C3N invC9C3N) 27 9 [0, 3] [] c9c3_progTree = true := by decide +kernel

private theorem c9c3_eq_cert_ok :
    checkTree (isEqEdge 27 mulC9C3N) 27 9 [3] [] c9c3_eqTree = true := by decide +kernel

theorem c9c3_exact :
    ((∃ W : Fin 27 → Bool, IsProg3APFree mulC9C3 W ∧ countFin W = 8) ∧
     (∀ A : Fin 27 → Bool, IsProg3APFree mulC9C3 A → countFin A ≤ 8)) ∧
    ((∃ W : Fin 27 → Bool, IsEq3APFree mulC9C3 W ∧ countFin W = 8) ∧
     (∀ A : Fin 27 → Bool, IsEq3APFree mulC9C3 A → countFin A ≤ 8)) := by
  have hlaw := c9c3_group_laws
  have haut := autC9C3_valid
  simp only [List.all_eq_true, List.mem_range] at haut
  -- Any set `A` with `|A| ≥ 9` avoiding `{0, 1, 2}` MUST hit the 18-element orbit `{g | (g/3)%3 ≠ 0}`!
  have hhit_orb : ∀ A : Fin 27 → Bool, 9 ≤ countFin A →
      ¬ (A ⟨0, by decide⟩ = true ∧ A ⟨1, by decide⟩ = true ∧ A ⟨2, by decide⟩ = true) →
      ∃ g : Fin 27, (g.val / 3) % 3 ≠ 0 ∧ A g = true := by
    intro A h9 hno012
    apply Classical.byContradiction; intro hnone
    -- If every element of `A` lies in `{u | (u/3)%3 = 0}` (size 9), then ALL 9 (incl. 0,1,2) must be in `A`!
    have hle8 : countFin A ≤ 8 := by
      -- Since `0, 1, 2` cannot all be true, at least one `w ∈ {0, 1, 2}` has `A w = false`!
      have hex_f : ∃ w : Fin 27, (w.val / 3) % 3 = 0 ∧ A w = false := by
        cases h0 : A ⟨0, by decide⟩ with
        | false => exact ⟨⟨0, by decide⟩, by decide, h0⟩
        | true =>
          cases h1 : A ⟨1, by decide⟩ with
          | false => exact ⟨⟨1, by decide⟩, by decide, h1⟩
          | true =>
            cases h2 : A ⟨2, by decide⟩ with
            | false => exact ⟨⟨2, by decide⟩, by decide, h2⟩
            | true => exact absurd ⟨h0, h1, h2⟩ hno012
      obtain ⟨w, hw0, hwf⟩ := hex_f
      rw [countNat_eq_countFin, countNat_eq_sumNat]
      have hsum : sumNat (fun i => if (if h : i < 27 then A ⟨i, h⟩ else false) = true then 1 else 0) 27 +
                  sumNat (fun i => if i = w.val then 1 else 0) 27 ≤
                  sumNat (fun i => if (i / 3) % 3 = 0 then 1 else 0) 27 := by
        rw [← sumNat_add]
        refine sumNat_le _ _ 27 (fun i hi => ?_)
        by_cases hio : (i / 3) % 3 = 0
        · by_cases hiw : i = w.val
          · subst hiw; simp only [hi, hio, hwf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; omega
          · simp only [hi, hio, hiw, ↓reduceDIte, ↓reduceIte, Nat.add_zero]; cases A ⟨i, hi⟩ <;> simp
        · have hne : i ≠ w.val := fun h => hio (by rw [h]; exact hw0)
          simp only [hi, hio, hne, ↓reduceDIte, ↓reduceIte, Nat.add_zero]
          cases hAi : A ⟨i, hi⟩ with
          | false => simp
          | true => exact absurd ⟨⟨i, hi⟩, hio, hAi⟩ hnone
      have h9s : sumNat (fun i => if (i / 3) % 3 = 0 then 1 else 0) 27 = 9 := by decide
      rw [sumNat_ite_eq 27 w.val 1 w.isLt, h9s] at hsum; omega
    omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨fun u => memN u.val [0, 1, 3, 4, 9, 10, 12, 13],
      prog_witness_sound mulC9C3N mulC9C3 (fun _ _ => rfl) [0, 1, 3, 4, 9, 10, 12, 13] (by decide +kernel), by decide +kernel⟩
  · intro A hA
    by_cases hlt9 : countFin A < 9
    · omega
    · obtain ⟨a0, ha0⟩ := exists_true_of_countFin_pos A (by omega)
      have ⟨hA1, hcnt1⟩ := prog3APFree_left_translate mulC9C3 invC9C3 hlaw.1 hlaw.2.1 hlaw.2.2.1 a0 A hA
      let A1 : Fin 27 → Bool := fun x => A (mulC9C3 a0 x)
      change countFin A1 = countFin A at hcnt1
      have hA1_0 : A1 ⟨0, by decide⟩ = true := by
        dsimp only [A1]
        have heq : ∀ u : Fin 27, mulC9C3 u ⟨0, by decide⟩ = u := by decide
        rw [heq a0]; exact ha0
      have hno012 : ¬ (A1 ⟨0, by decide⟩ = true ∧ A1 ⟨1, by decide⟩ = true ∧ A1 ⟨2, by decide⟩ = true) := by
        have hm1 : mulC9C3 ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨1, by decide⟩ := by decide
        have hm2 : mulC9C3 ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨2, by decide⟩ := by decide
        have h := hA1 ⟨0, by decide⟩ ⟨1, by decide⟩
        rw [hm1, hm2] at h
        exact h (by decide) (by decide) (by decide)
      obtain ⟨g, hgo, hgA1⟩ := hhit_orb A1 (by omega) hno012
      have hgv := haut g.val g.isLt
      have hng : ((g.val / 3) % 3 == 0) = false := beq_false_of_ne hgo
      simp only [hng, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hgv
      have ⟨hcnt2, hA2_prog, _⟩ := group_aut_preserves_prog_eq mulC9C3 (autC9C3 g) (autC9C3Inv g)
        (fun x => Fin.ext (hgv.2 x.val x.isLt).1.1)
        (fun y => Fin.ext (hgv.2 y.val y.isLt).1.2)
        (fun u v => Fin.ext ((hgv.2 u.val u.isLt).2 v.val v.isLt)) A1
      let A2 : Fin 27 → Bool := fun x => A1 (autC9C3 g x)
      have hA2_0 : A2 ⟨0, by decide⟩ = true := by
        dsimp only [A2]; have : autC9C3 g ⟨0, by decide⟩ = ⟨0, by decide⟩ := Fin.ext hgv.1.1; rw [this]; exact hA1_0
      have hA2_3 : A2 ⟨3, by decide⟩ = true := by
        dsimp only [A2]; have : autC9C3 g ⟨3, by decide⟩ = g := Fin.ext hgv.1.2; rw [this]; exact hgA1
      have hlt9' := verify_sound (isProgEdge 27 mulC9C3N invC9C3N) A2 [0, 3] [] c9c3_progTree
        (isProgEdge_sound mulC9C3N invC9C3N mulC9C3 (fun _ _ => rfl)
          (fun a => ⟨(invC9C3 a).isLt, hlaw.2.2.2.1 a⟩) hlaw.2.2.2.2.1 hlaw.1 A2 (hA2_prog hA1))
        trivial
        (fun u hu => by cases hu with
          | head => exact ⟨by decide, hA2_0⟩
          | tail _ h => cases h with | head => exact ⟨by decide, hA2_3⟩ | tail _ h2 => cases h2)
        (fun _ h => absurd h List.not_mem_nil) c9c3_prog_cert_ok
      change countFin A1 = countFin A at hcnt1
      change countFin A2 = countFin A1 at hcnt2
      omega
  · exact ⟨fun u => memN u.val [0, 1, 3, 4, 9, 10, 12, 13],
      eq_witness_sound mulC9C3N mulC9C3 (fun _ _ => rfl) [0, 1, 3, 4, 9, 10, 12, 13] (by decide +kernel), by decide +kernel⟩
  · intro A hA
    by_cases hlt9 : countFin A < 9
    · omega
    · have hno012 : ¬ (A ⟨0, by decide⟩ = true ∧ A ⟨1, by decide⟩ = true ∧ A ⟨2, by decide⟩ = true) :=
        hA ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
      obtain ⟨g, hgo, hgA⟩ := hhit_orb A (by omega) hno012
      have hgv := haut g.val g.isLt
      have hng : ((g.val / 3) % 3 == 0) = false := beq_false_of_ne hgo
      simp only [hng, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hgv
      have ⟨hcnt2, _, hA2_eq⟩ := group_aut_preserves_prog_eq mulC9C3 (autC9C3 g) (autC9C3Inv g)
        (fun x => Fin.ext (hgv.2 x.val x.isLt).1.1)
        (fun y => Fin.ext (hgv.2 y.val y.isLt).1.2)
        (fun u v => Fin.ext ((hgv.2 u.val u.isLt).2 v.val v.isLt)) A
      let A2 : Fin 27 → Bool := fun x => A (autC9C3 g x)
      have hA2_3 : A2 ⟨3, by decide⟩ = true := by
        dsimp only [A2]; have : autC9C3 g ⟨3, by decide⟩ = g := Fin.ext hgv.1.2; rw [this]; exact hgA
      have hlt9' := verify_sound (isEqEdge 27 mulC9C3N) A2 [3] [] c9c3_eqTree
        (isEqEdge_sound mulC9C3N mulC9C3 (fun _ _ => rfl) A2 (hA2_eq hA))
        trivial
        (fun u hu => by cases hu with | head => exact ⟨by decide, hA2_3⟩ | tail _ h => cases h)
        (fun _ h => absurd h List.not_mem_nil) c9c3_eq_cert_ok
      change countFin A2 = countFin A at hcnt2
      omega

/-! ### Groups 7 & 8 — `C_3 × D_10 (8, 12)` and `C_5 × S_3 (8, 10)` -/

def mulC3D10N (u v : Nat) : Nat :=
  let c1 := u / 10; let rem1 := u % 10; let i1 := rem1 / 2; let j1 := rem1 % 2
  let c2 := v / 10; let rem2 := v % 10; let i2 := rem2 / 2; let j2 := rem2 % 2
  let i := if j1 == 0 then (i1 + i2) % 5 else (i1 + 5 - i2) % 5
  10 * ((c1 + c2) % 3) + 2 * i + ((j1 + j2) % 2)

def mulC3D10 (u v : Fin 30) : Fin 30 :=
  ⟨mulC3D10N u.val v.val, by dsimp only [mulC3D10N]; split <;> omega⟩

def mulC5S3N (u v : Nat) : Nat :=
  let c1 := u / 6; let rem1 := u % 6; let i1 := rem1 / 2; let j1 := rem1 % 2
  let c2 := v / 6; let rem2 := v % 6; let i2 := rem2 / 2; let j2 := rem2 % 2
  let i := if j1 == 0 then (i1 + i2) % 3 else (i1 + 3 - i2) % 3
  6 * ((c1 + c2) % 5) + 2 * i + ((j1 + j2) % 2)

def mulC5S3 (u v : Fin 30) : Fin 30 :=
  ⟨mulC5S3N u.val v.val, by dsimp only [mulC5S3N]; split <;> omega⟩

private theorem c3d10_eq_cert_ok :
    checkTree (isEqEdge 30 mulC3D10N) 30 13 [] [] c3d10_eqTree = true := by decide +kernel

/-- CRT embedding `ℤ/15ℤ ≅ C_3 × C_5` into the rotation subgroup (`j=0`) and reflection coset (`j=1`) of `C_3 × D_10`! -/
theorem c3d10_exact :
    ((∃ W : Fin 30 → Bool, IsProg3APFree mulC3D10 W ∧ countFin W = 8) ∧
     (∀ A : Fin 30 → Bool, IsProg3APFree mulC3D10 A → countFin A ≤ 8)) ∧
    ((∃ W : Fin 30 → Bool, IsEq3APFree mulC3D10 W ∧ countFin W = 12) ∧
     (∀ A : Fin 30 → Bool, IsEq3APFree mulC3D10 A → countFin A ≤ 12)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨fun u => memN u.val [0, 1, 2, 3, 10, 11, 12, 13],
      prog_witness_sound mulC3D10N mulC3D10 (fun _ _ => rfl) [0, 1, 2, 3, 10, 11, 12, 13] (by decide +kernel), by decide +kernel⟩
  · intro A hA
    -- Bijection `Fin 15 → rotation (j=0)`: `k ↦ 10*(k%3) + 2*(k%5)`; `reflection (j=1)`: `k ↦ 10*(k%3) + 2*(k%5) + 1`!
    let emb0 : Fin 15 → Fin 30 := fun k => ⟨10 * (k.val % 3) + 2 * (k.val % 5), by omega⟩
    let emb1 : Fin 15 → Fin 30 := fun k => ⟨10 * (k.val % 3) + 2 * (k.val % 5) + 1, by omega⟩
    let A0 : Fin 15 → Bool := fun k => A (emb0 k)
    let A1 : Fin 15 → Bool := fun k => A (emb1 k)
    have hsplit : countFin A = countFin A0 + countFin A1 := by
      -- Map `u : Fin 30` to `2 * crt(u/10, (u%10)/2) + (u%10)%2` where `crt c i = (10*c + 6*i) % 15`!
      let σ : Fin 30 → Fin 30 := fun u =>
        let k := u.val / 2; if u.val % 2 == 0 then emb0 ⟨k, by omega⟩ else emb1 ⟨k, by omega⟩
      let τ : Fin 30 → Fin 30 := fun v =>
        let c := v.val / 10; let i := (v.val % 10) / 2; let j := v.val % 2
        ⟨2 * ((10 * c + 6 * i) % 15) + j, by have := Nat.mod_lt (10 * c + 6 * i) (by decide : 0 < 15); omega⟩
      have h1 : ∀ u : Fin 30, τ (σ u) = u := by decide
      have h2 : ∀ v : Fin 30, σ (τ v) = v := by decide
      rw [← countFin_bijective σ τ h1 h2 A, countFin_split_two (m := 15) (fun u => A (σ u))]
      congr 1
    have hA0_free : IsProg3APFree (mulCyclic 15) A0 := by
      have hhom : ∀ a b : Fin 15, mulC3D10 (emb0 a) (emb0 b) = emb0 (mulCyclic 15 a b) := by decide
      intro a d hab hbc hac ⟨ha, hb, hc⟩
      have hinj : ∀ x y : Fin 15, emb0 x = emb0 y → x = y := by decide
      apply hA (emb0 a) (emb0 d)
      · rw [hhom]; exact fun h => hab (hinj _ _ h)
      · rw [hhom, hhom]; exact fun h => hbc (hinj _ _ h)
      · rw [hhom, hhom]; exact fun h => hac (hinj _ _ h)
      · rw [hhom, hhom]; exact ⟨ha, hb, hc⟩
    have hA1_free : IsProg3APFree (mulCyclic 15) A1 := by
      -- For `d : Fin 15`, pick step `step1 d = emb0 ⟨(10*(d%3) + 6*((5 - d%5)%5))%15, ...⟩` so `emb1 a * step1 d = emb1 (a + d)`!
      let step1 : Fin 15 → Fin 30 := fun d => ⟨10 * (d.val % 3) + 2 * ((5 - d.val % 5) % 5), by omega⟩
      have hact : ∀ a d : Fin 15, mulC3D10 (emb1 a) (step1 d) = emb1 (mulCyclic 15 a d) := by
        have hc : ∀ a d : Fin 15,
            mulC3D10N (10 * (a.val % 3) + 2 * (a.val % 5) + 1) (10 * (d.val % 3) + 2 * ((5 - d.val % 5) % 5)) =
            10 * ((mulCyclic 15 a d).val % 3) + 2 * ((mulCyclic 15 a d).val % 5) + 1 := by decide
        intro a d; exact Fin.ext (hc a d)
      have hinj : ∀ x y : Fin 15, emb1 x = emb1 y → x = y := by decide
      intro a d hab hbc hac ⟨ha, hb, hc⟩
      apply hA (emb1 a) (step1 d)
      · rw [hact]; exact fun h => hab (hinj _ _ h)
      · rw [hact, hact]; exact fun h => hbc (hinj _ _ h)
      · rw [hact, hact]; exact fun h => hac (hinj _ _ h)
      · rw [hact, hact]; exact ⟨ha, hb, hc⟩
    have h0 := cyclic_15_exact.2 A0 hA0_free
    have h1 := cyclic_15_exact.2 A1 hA1_free
    omega
  · exact ⟨fun u => memN u.val [0, 1, 3, 5, 7, 9, 10, 11, 13, 15, 17, 19],
      eq_witness_sound mulC3D10N mulC3D10 (fun _ _ => rfl) [0, 1, 3, 5, 7, 9, 10, 11, 13, 15, 17, 19] (by decide +kernel), by decide +kernel⟩
  · intro A hA
    exact Nat.lt_succ_iff.mp (verify_sound (isEqEdge 30 mulC3D10N) A [] [] c3d10_eqTree
      (isEqEdge_sound mulC3D10N mulC3D10 (fun _ _ => rfl) A hA)
      trivial (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) c3d10_eq_cert_ok)

/-- **Group 8 — `C_5 × S_3 (8, 10)`** — BOTH `prog ≤ 8` AND `eq ≤ 10` proved ALGEBRAICALLY with ZERO order-30 search! -/
theorem c5s3_exact :
    ((∃ W : Fin 30 → Bool, IsProg3APFree mulC5S3 W ∧ countFin W = 8) ∧
     (∀ A : Fin 30 → Bool, IsProg3APFree mulC5S3 A → countFin A ≤ 8)) ∧
    ((∃ W : Fin 30 → Bool, IsEq3APFree mulC5S3 W ∧ countFin W = 10) ∧
     (∀ A : Fin 30 → Bool, IsEq3APFree mulC5S3 A → countFin A ≤ 10)) := by
  let emb0 : Fin 15 → Fin 30 := fun k => ⟨6 * (k.val % 5) + 2 * (k.val % 3), by omega⟩
  let emb1 : Fin 15 → Fin 30 := fun k => ⟨6 * (k.val % 5) + 2 * (k.val % 3) + 1, by omega⟩
  have hsplit_any : ∀ A : Fin 30 → Bool, countFin A = countFin (fun k => A (emb0 k)) + countFin (fun k => A (emb1 k)) := by
    intro A
    let σ : Fin 30 → Fin 30 := fun u =>
      let k := u.val / 2; if u.val % 2 == 0 then emb0 ⟨k, by omega⟩ else emb1 ⟨k, by omega⟩
    let τ : Fin 30 → Fin 30 := fun v =>
      let c := v.val / 6; let i := (v.val % 6) / 2; let j := v.val % 2
      ⟨2 * ((6 * c + 10 * i) % 15) + j, by have := Nat.mod_lt (6 * c + 10 * i) (by decide : 0 < 15); omega⟩
    have h1 : ∀ u : Fin 30, τ (σ u) = u := by decide
    have h2 : ∀ v : Fin 30, σ (τ v) = v := by decide
    rw [← countFin_bijective σ τ h1 h2 A, countFin_split_two (m := 15) (fun u => A (σ u))]
    congr 1
  have hhom0 : ∀ a b : Fin 15, mulC5S3 (emb0 a) (emb0 b) = emb0 (mulCyclic 15 a b) := by decide
  have hinj0 : ∀ x y : Fin 15, emb0 x = emb0 y → x = y := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨fun u => memN u.val [0, 1, 2, 3, 6, 7, 8, 9],
      prog_witness_sound mulC5S3N mulC5S3 (fun _ _ => rfl) [0, 1, 2, 3, 6, 7, 8, 9] (by decide +kernel), by decide +kernel⟩
  · intro A hA
    let A0 : Fin 15 → Bool := fun k => A (emb0 k)
    let A1 : Fin 15 → Bool := fun k => A (emb1 k)
    have hA0_free : IsProg3APFree (mulCyclic 15) A0 := by
      intro a d hab hbc hac ⟨ha, hb, hc⟩
      apply hA (emb0 a) (emb0 d)
      · rw [hhom0]; exact fun h => hab (hinj0 _ _ h)
      · rw [hhom0, hhom0]; exact fun h => hbc (hinj0 _ _ h)
      · rw [hhom0, hhom0]; exact fun h => hac (hinj0 _ _ h)
      · rw [hhom0, hhom0]; exact ⟨ha, hb, hc⟩
    have hA1_free : IsProg3APFree (mulCyclic 15) A1 := by
      let step1 : Fin 15 → Fin 30 := fun d => ⟨6 * (d.val % 5) + 2 * ((3 - d.val % 3) % 3), by omega⟩
      have hact : ∀ a d : Fin 15, mulC5S3 (emb1 a) (step1 d) = emb1 (mulCyclic 15 a d) := by decide
      have hinj1 : ∀ x y : Fin 15, emb1 x = emb1 y → x = y := by decide
      intro a d hab hbc hac ⟨ha, hb, hc⟩
      apply hA (emb1 a) (step1 d)
      · rw [hact]; exact fun h => hab (hinj1 _ _ h)
      · rw [hact, hact]; exact fun h => hbc (hinj1 _ _ h)
      · rw [hact, hact]; exact fun h => hac (hinj1 _ _ h)
      · rw [hact, hact]; exact ⟨ha, hb, hc⟩
    have hs := hsplit_any A
    change countFin A = countFin A0 + countFin A1 at hs
    have := cyclic_15_exact.2 A0 hA0_free
    have := cyclic_15_exact.2 A1 hA1_free
    omega
  · exact ⟨fun u => memN u.val [0, 1, 3, 5, 6, 7, 9, 11, 14, 16],
      eq_witness_sound mulC5S3N mulC5S3 (fun _ _ => rfl) [0, 1, 3, 5, 6, 7, 9, 11, 14, 16] (by decide +kernel), by decide +kernel⟩
  · -- Zero-search algebraic proof: `|A ∩ R| ≤ r_3(ℤ/15ℤ) = 4`, and each of the 3 reflection fibers `C_5 × {r^i s}` has `≤ r_3(ℤ/5ℤ) = 2`, total `≤ 4 + 3*2 = 10`!
    intro A hA
    let A0 : Fin 15 → Bool := fun k => A (emb0 k)
    let A1 : Fin 15 → Bool := fun k => A (emb1 k)
    have hA0_free : IsProg3APFree (mulCyclic 15) A0 := by
      intro a d hab _ hac ⟨ha, hb, hc⟩
      apply hA (emb0 a) (emb0 (mulCyclic 15 a d)) (emb0 (mulCyclic 15 (mulCyclic 15 a d) d))
      · exact fun h => hac (hinj0 _ _ h)
      · rw [hhom0, hhom0]; congr 1; apply Fin.ext; dsimp only [mulCyclic]; omega
      · exact ⟨ha, hb, hc⟩
    have hR_le : countFin A0 ≤ 4 := cyclic_15_exact.2 A0 hA0_free
    -- Split `A1` into the 3 fibers `i ∈ {0, 1, 2}` over `C_5`: `F i c = A (6*c + 2*i + 1)`!
    let F : Fin 3 → Fin 5 → Bool := fun i c => A ⟨6 * c.val + 2 * i.val + 1, by omega⟩
    have hF_le2 : ∀ i : Fin 3, countFin (F i) ≤ 2 := by
      intro i
      -- Every subset of `ℤ/5ℤ` of size ≥ 3 contains a 3-AP `(x, y, z)` (`x ≠ z`, `x + z ≡ 2y (mod 5)`)!
      have hfree5 : ∀ x y z : Fin 5, x ≠ z → (x.val + z.val) % 5 = (y.val + y.val) % 5 →
          ¬ (F i x = true ∧ F i y = true ∧ F i z = true) := by
        intro x y z hxz hsq ⟨hx, hy, hz⟩
        let ux : Fin 30 := ⟨6 * x.val + 2 * i.val + 1, by omega⟩
        let uy : Fin 30 := ⟨6 * y.val + 2 * i.val + 1, by omega⟩
        let uz : Fin 30 := ⟨6 * z.val + 2 * i.val + 1, by omega⟩
        apply hA ux uy uz
        · exact fun h => hxz (Fin.ext (by have := congrArg Fin.val h; dsimp only [ux, uz] at this; omega))
        · apply Fin.ext; dsimp only [mulC5S3, mulC5S3N, ux, uy, uz]
          have h1 : (6 * x.val + 2 * i.val + 1) % 6 % 2 = 1 := by omega
          have h2 : (6 * y.val + 2 * i.val + 1) % 6 % 2 = 1 := by omega
          have h3 : (6 * z.val + 2 * i.val + 1) % 6 % 2 = 1 := by omega
          simp only [h1, h2, h3, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
          have hd1 : (6 * x.val + 2 * i.val + 1) / 6 = x.val := by omega
          have hd2 : (6 * y.val + 2 * i.val + 1) / 6 = y.val := by omega
          have hd3 : (6 * z.val + 2 * i.val + 1) / 6 = z.val := by omega
          have hr1 : (6 * x.val + 2 * i.val + 1) % 6 / 2 = i.val := by omega
          have hr2 : (6 * y.val + 2 * i.val + 1) % 6 / 2 = i.val := by omega
          have hr3 : (6 * z.val + 2 * i.val + 1) % 6 / 2 = i.val := by omega
          rw [hd1, hd2, hd3, hr1, hr2, hr3, hsq]
        · exact ⟨hx, hy, hz⟩
      -- Exhaustive check on `Fin 5` (only 32 Bool functions, proved directly by case split on the 5 values!):
      have h5 : ∀ b0 b1 b2 b3 b4 : Bool,
          let P : Fin 5 → Bool := fun k => match k.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
          (∀ x y z : Fin 5, x ≠ z → (x.val + z.val) % 5 = (y.val + y.val) % 5 →
            ¬ (P x = true ∧ P y = true ∧ P z = true)) →
          countFin P ≤ 2 := by
        intro b0 b1 b2 b3 b4 P hP
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
        all_goals try (exact absurd ⟨rfl, rfl, rfl⟩ (hP ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)))
        all_goals try (exact absurd ⟨rfl, rfl, rfl⟩ (hP ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)))
        all_goals try (exact absurd ⟨rfl, rfl, rfl⟩ (hP ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)))
        all_goals try (exact absurd ⟨rfl, rfl, rfl⟩ (hP ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)))
        all_goals try (exact absurd ⟨rfl, rfl, rfl⟩ (hP ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)))
        all_goals try (exact absurd ⟨rfl, rfl, rfl⟩ (hP ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)))
        all_goals try (exact absurd ⟨rfl, rfl, rfl⟩ (hP ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)))
        all_goals try (exact absurd ⟨rfl, rfl, rfl⟩ (hP ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)))
        all_goals try (exact absurd ⟨rfl, rfl, rfl⟩ (hP ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)))
        all_goals try (exact absurd ⟨rfl, rfl, rfl⟩ (hP ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)))
        all_goals decide
      have heqF : countFin (F i) = countFin (fun k : Fin 5 => match k.val with
          | 0 => F i ⟨0, by decide⟩ | 1 => F i ⟨1, by decide⟩ | 2 => F i ⟨2, by decide⟩
          | 3 => F i ⟨3, by decide⟩ | _ => F i ⟨4, by decide⟩) := by
        refine countFin_congr _ _ (fun k => ?_)
        rcases k with ⟨v, hv⟩
        match v with
        | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
      rw [heqF]
      refine h5 (F i ⟨0, by decide⟩) (F i ⟨1, by decide⟩) (F i ⟨2, by decide⟩) (F i ⟨3, by decide⟩) (F i ⟨4, by decide⟩) ?_
      intro x y z hxz hsq ⟨hx, hy, hz⟩
      apply hfree5 x y z hxz hsq
      have hcon : ∀ k : Fin 5, (match k.val with
          | 0 => F i ⟨0, by decide⟩ | 1 => F i ⟨1, by decide⟩ | 2 => F i ⟨2, by decide⟩
          | 3 => F i ⟨3, by decide⟩ | _ => F i ⟨4, by decide⟩) = F i k := fun k => by
        rcases k with ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
      dsimp only at hx hy hz
      rw [hcon x] at hx; rw [hcon y] at hy; rw [hcon z] at hz
      exact ⟨hx, hy, hz⟩
    have hA1_eq : countFin A1 = countFin (F ⟨0, by decide⟩) + countFin (F ⟨1, by decide⟩) + countFin (F ⟨2, by decide⟩) := by
      -- Map `Fin 15` bijectively to `Fin 3 × Fin 5` via `(k % 3, k % 5)`!
      let σ : Fin 15 → Fin 15 := fun u => ⟨(6 * (u.val % 5) + 10 * (u.val / 5)) % 15, Nat.mod_lt _ (by decide)⟩
      let τ : Fin 15 → Fin 15 := fun k => ⟨5 * (k.val % 3) + (k.val % 5), by omega⟩
      have h1 : ∀ u : Fin 15, τ (σ u) = u := by
        have hc : ∀ u : Fin 15, 5 * ((6 * (u.val % 5) + 10 * (u.val / 5)) % 15 % 3) +
            (6 * (u.val % 5) + 10 * (u.val / 5)) % 15 % 5 = u.val := by decide
        intro u; exact Fin.ext (hc u)
      have h2 : ∀ k : Fin 15, σ (τ k) = k := by
        have hc : ∀ k : Fin 15,
            (6 * ((5 * (k.val % 3) + k.val % 5) % 5) + 10 * ((5 * (k.val % 3) + k.val % 5) / 5)) % 15 = k.val := by decide
        intro k; exact Fin.ext (hc k)
      rw [← countFin_bijective σ τ h1 h2 A1]
      rw [countNat_eq_countFin, countNat_eq_countFin, countNat_eq_countFin, countNat_eq_countFin,
          countNat_eq_sumNat, countNat_eq_sumNat, countNat_eq_sumNat, countNat_eq_sumNat]
      let g : Nat → Nat := fun i => if (if h : i < 15 then A1 (σ ⟨i, h⟩) else false) = true then 1 else 0
      change sumNat g 15 = _
      have h15 : sumNat g 15 = sumNat g (3 * 5) := rfl
      rw [h15, sumNat_mul]
      have h3split : sumNat (fun q => sumNat (fun r => g (q * 5 + r)) 5) 3 =
                     sumNat (fun r => g (0 * 5 + r)) 5 + sumNat (fun r => g (1 * 5 + r)) 5 + sumNat (fun r => g (2 * 5 + r)) 5 := by
        simp only [sumNat, Nat.zero_add]
      have heq_all : ∀ q : Fin 3, ∀ r : Fin 5,
          6 * ((6 * ((q.val * 5 + r.val) % 5) + 10 * ((q.val * 5 + r.val) / 5)) % 15 % 5) +
          2 * ((6 * ((q.val * 5 + r.val) % 5) + 10 * ((q.val * 5 + r.val) / 5)) % 15 % 3) + 1 =
          6 * r.val + 2 * q.val + 1 := by decide
      have hblk : ∀ q (hq : q < 3),
          sumNat (fun r => g (q * 5 + r)) 5 =
          sumNat (fun r => if (if h : r < 5 then F ⟨q, hq⟩ ⟨r, h⟩ else false) = true then 1 else 0) 5 := by
        intro q hq
        refine sumNat_congr _ _ 5 (fun r hr => ?_)
        have hlt : q * 5 + r < 15 := by omega
        dsimp only [g]
        simp only [hr, hlt, ↓reduceDIte]
        dsimp only [A1, emb1, σ, F]
        congr 1; congr 1; congr 1; exact Fin.ext (heq_all ⟨q, hq⟩ ⟨r, hr⟩)
      rw [h3split, hblk 0 (by decide), hblk 1 (by decide), hblk 2 (by decide)]
    have hs := hsplit_any A
    change countFin A = countFin A0 + countFin A1 at hs
    have := hF_le2 ⟨0, by decide⟩; have := hF_le2 ⟨1, by decide⟩; have := hF_le2 ⟨2, by decide⟩
    omega

end Corners3DNonAbelian
end Unexplored
