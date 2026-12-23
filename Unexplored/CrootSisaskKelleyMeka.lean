/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 2 (M01 / B17 / B21): Zero-Mathlib Combinatorial Croot–Sisask Almost-Periodicity
(2010, Annals of Math., L² and L⁴) & Kelley–Meka Physical-Space All-Degree Positivity,
L^(2m)-Sifting, and Sharp Additive-Energy Variance Lower Bound over Arbitrary Finite
Abelian Groups `AbGroup n`.
-/

namespace Unexplored
namespace CrootSisaskKM

private theorem my_if_pos {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  split <;> first | rfl | contradiction

private theorem my_if_neg {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split <;> first | rfl | contradiction

private theorem int_pow_two (x : Int) : x ^ 2 = x * x := by
  rw [Int.pow_succ, Int.pow_one]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := by grind
    rw [← h2]; exact Int.mul_nonneg h1 h1

private theorem int_pow2_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  rw [int_pow_two]; exact int_sq_nonneg x

private theorem int_pow4_nonneg (x : Int) : 0 ≤ x ^ 4 := by
  have h : x ^ 4 = (x * x) * (x * x) := by grind
  rw [h]; exact int_sq_nonneg (x * x)

/-! ## Section 1: Arbitrary Finite Abelian Groups `AbGroup n` & Exact Integer Sums -/

/-- A finite abelian group structure on `Fin n`. -/
structure AbGroup (n : Nat) where
  pos : 0 < n
  add : Fin n → Fin n → Fin n
  zero : Fin n
  neg : Fin n → Fin n
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero

namespace AbGroup

variable {n : Nat} (G : AbGroup n)

def sub (a b : Fin n) : Fin n := G.add a (G.neg b)

theorem add_zero (a : Fin n) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem add_neg_cancel (a : Fin n) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

theorem add_left_cancel {a b c : Fin n} (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add_cancel, G.zero_add, G.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : Fin n} (h : G.add a c = G.add b c) : a = b := by
  rw [G.add_comm a c, G.add_comm b c] at h
  exact G.add_left_cancel h

theorem neg_neg (a : Fin n) : G.neg (G.neg a) = a := by
  apply G.add_left_cancel (a := G.neg a)
  rw [G.add_neg_cancel, G.neg_add_cancel]

theorem sub_add_cancel (a b : Fin n) : G.add (G.sub a b) b = a := by
  unfold sub; rw [G.add_assoc, G.neg_add_cancel, G.add_zero]

theorem add_sub_cancel (a b : Fin n) : G.sub (G.add a b) b = a := by
  unfold sub; rw [G.add_assoc, G.add_neg_cancel, G.add_zero]

theorem neg_add (a b : Fin n) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply G.add_left_cancel (a := G.add a b)
  rw [G.add_neg_cancel, G.add_assoc, ← G.add_assoc b (G.neg a), G.add_comm b (G.neg a),
      G.add_assoc (G.neg a) b (G.neg b), G.add_neg_cancel, G.add_zero, G.add_neg_cancel]

theorem sub_eq_sub_iff (a b c d : Fin n) : G.sub a b = G.sub c d ↔ G.add a d = G.add c b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => G.add (G.add z b) d) h
    simp only [G.sub_add_cancel] at h1
    rw [G.add_comm (G.sub c d) b, G.add_assoc, G.sub_add_cancel, G.add_comm b c] at h1
    exact h1
  · intro h
    apply G.add_right_cancel (c := b)
    rw [G.sub_add_cancel]
    apply G.add_right_cancel (c := d)
    rw [h, G.add_assoc, G.add_comm b d, ← G.add_assoc, G.sub_add_cancel]

/-- Canonical cyclic abelian group `Z / n Z` (`n > 0`). -/
def cyclic (n : Nat) (hn : 0 < n) : AbGroup n where
  pos := hn
  add a b := ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  zero := ⟨0, hn⟩
  neg a := ⟨(n - a.val % n) % n, Nat.mod_lt _ hn⟩
  add_assoc a b c := by
    apply Fin.ext; simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; simp only [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; simp only [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  neg_add_cancel a := by
    apply Fin.ext
    simp only [Nat.mod_eq_of_lt a.isLt, Nat.mod_add_mod]
    have h1 : n - a.val + a.val = n := Nat.sub_add_cancel (Nat.le_of_lt a.isLt)
    rw [h1, Nat.mod_self]

end AbGroup

/-! ## Section 2: Exact `Int` Sums over `Fin n`, Bijection Invariance & Tuple Sums -/

/-- Exact sum over `0 .. k - 1` in `Int`. -/
def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => intSum k f + f k

theorem intSum_zero (f : Nat → Int) : intSum 0 f = 0 := rfl
theorem intSum_succ (k : Nat) (f : Nat → Int) : intSum (k + 1) f = intSum k f + f k := rfl

/-- Exact sum over all `x : Fin n` in `Int`. -/
def finSum {n : Nat} (f : Fin n → Int) : Int :=
  intSum n (fun i => if h : i < n then f ⟨i, h⟩ else 0)

theorem intSum_congr {k : Nat} {f g : Nat → Int} (h : ∀ i, i < k → f i = g i) :
    intSum k f = intSum k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [intSum_succ, intSum_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem intSum_add (k : Nat) (f g : Nat → Int) :
    intSum k (fun i => f i + g i) = intSum k f + intSum k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [intSum_succ, intSum_succ, intSum_succ, ih]; omega

theorem intSum_sub (k : Nat) (f g : Nat → Int) :
    intSum k (fun i => f i - g i) = intSum k f - intSum k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [intSum_succ, intSum_succ, intSum_succ, ih]; omega

theorem intSum_const (k : Nat) (c : Int) : intSum k (fun _ => c) = (k : Int) * c := by
  induction k with
  | zero => simp [intSum]
  | succ k ih => rw [intSum_succ, ih]; grind

theorem intSum_mul_left (k : Nat) (c : Int) (f : Nat → Int) :
    intSum k (fun i => c * f i) = c * intSum k f := by
  induction k with
  | zero => simp [intSum]
  | succ k ih => rw [intSum_succ, intSum_succ, ih]; grind

theorem intSum_mul_right (k : Nat) (f : Nat → Int) (c : Int) :
    intSum k (fun i => f i * c) = intSum k f * c := by
  induction k with
  | zero => simp [intSum]
  | succ k ih => rw [intSum_succ, intSum_succ, ih]; grind

theorem intSum_le {k : Nat} {f g : Nat → Int} (h : ∀ i, i < k → f i ≤ g i) :
    intSum k f ≤ intSum k g := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [intSum_succ, intSum_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem intSum_nonneg {k : Nat} {f : Nat → Int} (h : ∀ i, i < k → 0 ≤ f i) :
    0 ≤ intSum k f := by
  have := intSum_le (k := k) (f := fun _ => (0 : Int)) (g := f) h
  rwa [intSum_const, Int.mul_zero] at this

theorem intSum_swap (m n : Nat) (f : Nat → Nat → Int) :
    intSum m (fun i => intSum n (fun j => f i j)) =
    intSum n (fun j => intSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [intSum_zero]
    induction n with
    | zero => rfl
    | succ n ih => rw [intSum_succ, ← ih, intSum_zero]; omega
  | succ m ih =>
    rw [intSum_succ, ih, ← intSum_add]
    exact intSum_congr (fun j _ => (intSum_succ m (fun i => f i j)).symm)

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ x, f x = g x) :
    finSum f = finSum g := by
  unfold finSum
  refine intSum_congr (fun i hi => ?_)
  simp only [hi, ↓reduceDIte, h]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun x => f x + g x) = finSum f + finSum g := by
  unfold finSum
  rw [← intSum_add]
  refine intSum_congr (fun i hi => ?_)
  simp only [hi, ↓reduceDIte]

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun x => f x - g x) = finSum f - finSum g := by
  unfold finSum
  rw [← intSum_sub]
  refine intSum_congr (fun i hi => ?_)
  simp only [hi, ↓reduceDIte]

theorem finSum_const {n : Nat} (c : Int) : finSum (n := n) (fun _ => c) = (n : Int) * c := by
  unfold finSum
  rw [← intSum_const]
  refine intSum_congr (fun i hi => ?_)
  simp only [hi, ↓reduceDIte]

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun x => c * f x) = c * finSum f := by
  unfold finSum
  rw [← intSum_mul_left]
  refine intSum_congr (fun i hi => ?_)
  simp only [hi, ↓reduceDIte]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun x => f x * c) = finSum f * c := by
  unfold finSum
  rw [← intSum_mul_right]
  refine intSum_congr (fun i hi => ?_)
  simp only [hi, ↓reduceDIte]

theorem finSum_le {n : Nat} {f g : Fin n → Int} (h : ∀ x, f x ≤ g x) :
    finSum f ≤ finSum g := by
  unfold finSum
  refine intSum_le (fun i hi => ?_)
  simp only [hi, ↓reduceDIte]
  exact h ⟨i, hi⟩

theorem finSum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ x, 0 ≤ f x) : 0 ≤ finSum f := by
  have := finSum_le (f := fun _ => (0 : Int)) (g := f) h
  rwa [finSum_const, Int.mul_zero] at this

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun x => finSum (fun y => f x y)) = finSum (fun y => finSum (fun x => f x y)) := by
  unfold finSum
  have h1 : intSum m (fun i => if h : i < m then intSum n (fun j => if h2 : j < n then f ⟨i, h⟩ ⟨j, h2⟩ else 0) else 0) =
            intSum m (fun i => intSum n (fun j => if h : i < m then if h2 : j < n then f ⟨i, h⟩ ⟨j, h2⟩ else 0 else 0)) := by
    refine intSum_congr (fun i hi => ?_)
    simp only [hi, ↓reduceDIte]
  have h2 : intSum n (fun j => if h2 : j < n then intSum m (fun i => if h : i < m then f ⟨i, h⟩ ⟨j, h2⟩ else 0) else 0) =
            intSum n (fun j => intSum m (fun i => if h : i < m then if h2 : j < n then f ⟨i, h⟩ ⟨j, h2⟩ else 0 else 0)) := by
    refine intSum_congr (fun j hj => ?_)
    simp only [hj, ↓reduceDIte]
  rw [h1, h2, intSum_swap]

/-- Exact single-point extraction in `finSum`: `∑_x (if x = a then v else 0) = v`. -/
theorem finSum_ite_eq {n : Nat} (a : Fin n) (v : Int) :
    finSum (fun x : Fin n => if x = a then v else 0) = v := by
  unfold finSum
  have hsplit : ∀ k, k ≤ n →
      intSum k (fun i => if h : i < n then (if (⟨i, h⟩ : Fin n) = a then v else 0) else 0) =
      if a.val < k then v else 0 := by
    intro k hk
    induction k with
    | zero => simp [intSum]
    | succ k ih =>
      unfold intSum
      rw [ih (by omega)]
      have hkn : k < n := by omega
      simp only [hkn, ↓reduceDIte]
      by_cases hlt : a.val < k
      · have hne : (⟨k, hkn⟩ : Fin n) ≠ a := fun h => by
          have hv : k = a.val := congrArg Fin.val h
          omega
        have hlt1 : a.val < k + 1 := by omega
        simp only [hlt, hne, hlt1, ↓reduceIte, Int.add_zero]
      · by_cases heq : k = a.val
        · have hfeq : (⟨k, hkn⟩ : Fin n) = a := Fin.ext heq
          have hlt1 : a.val < k + 1 := by omega
          simp only [hlt, hfeq, hlt1, ↓reduceIte, Int.zero_add]
        · have hne : (⟨k, hkn⟩ : Fin n) ≠ a := fun h => heq (congrArg Fin.val h)
          have hlt1 : ¬ (a.val < k + 1) := by omega
          simp only [hlt, hne, hlt1, ↓reduceIte, Int.add_zero]
  have hs := hsplit n (Nat.le_refl n)
  simp only [a.isLt, ↓reduceIte] at hs
  exact hs

/-- Exact bijection invariance of `finSum` on `Fin n`! -/
theorem finSum_bijective {n : Nat} (σ τ : Fin n → Fin n)
    (h1 : ∀ x, τ (σ x) = x) (h2 : ∀ y, σ (τ y) = y) (f : Fin n → Int) :
    finSum (fun x => f (σ x)) = finSum f := by
  -- Express `f (σ x) = ∑_y [y = σ x] * f y` and swap!
  have hL : finSum (fun x => f (σ x)) = finSum (fun x => finSum (fun y => if y = σ x then f y else 0)) :=
    finSum_congr (fun x => (finSum_ite_eq (σ x) (f (σ x))).symm.trans (finSum_congr (fun y => by
      by_cases hy : y = σ x <;> simp [hy])))
  rw [hL, finSum_swap]
  refine finSum_congr (fun y => ?_)
  have hcond : ∀ x, (if y = σ x then f y else 0) = (if x = τ y then f y else 0) := by
    intro x
    by_cases hx : x = τ y
    · subst hx; simp [h2 y]
    · have hne : y ≠ σ x := fun heq => hx (by rw [heq, h1 x])
      simp [hx, hne]
  rw [finSum_congr hcond, finSum_ite_eq]

/-- Translation invariance of `finSum` on any `AbGroup n`! -/
theorem finSum_translate_add {n : Nat} (G : AbGroup n) (t : Fin n) (f : Fin n → Int) :
    finSum (fun x => f (G.add x t)) = finSum f :=
  finSum_bijective (fun x => G.add x t) (fun y => G.sub y t)
    (fun x => G.add_sub_cancel x t) (fun y => G.sub_add_cancel y t) f

theorem finSum_translate_sub {n : Nat} (G : AbGroup n) (t : Fin n) (f : Fin n → Int) :
    finSum (fun x => f (G.sub x t)) = finSum f :=
  finSum_bijective (fun x => G.sub x t) (fun y => G.add y t)
    (fun x => G.sub_add_cancel x t) (fun y => G.add_sub_cancel y t) f

theorem finSum_neg {n : Nat} (G : AbGroup n) (f : Fin n → Int) :
    finSum (fun x => f (G.neg x)) = finSum f :=
  finSum_bijective G.neg G.neg G.neg_neg G.neg_neg f

/-- Exact finite-sum Cauchy–Schwarz in `Int`:
    `(∑_x f(x) g(x))^2 ≤ (∑_x f(x)^2) * (∑_x g(x)^2)`. -/
theorem finSum_cauchy_schwarz {n : Nat} (f g : Fin n → Int) :
    (finSum (fun x => f x * g x)) ^ 2 ≤ finSum (fun x => f x * f x) * finSum (fun x => g x * g x) := by
  have hnn : 0 ≤ finSum (fun x => finSum (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x))) :=
    finSum_nonneg (fun _ => finSum_nonneg (fun _ => int_sq_nonneg _))
  have hexp : finSum (fun x => finSum (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x))) =
              2 * (finSum (fun x => f x * f x) * finSum (fun y => g y * g y) -
                   finSum (fun x => f x * g x) * finSum (fun y => f y * g y)) := by
    have hpt : ∀ x y, (f x * g y - f y * g x) * (f x * g y - f y * g x) =
        ((f x * f x) * (g y * g y) + (f y * f y) * (g x * g x)) - 2 * ((f x * g x) * (f y * g y)) := by
      intro x y; grind
    have s1 : finSum (fun x => finSum (fun y => (f x * f x) * (g y * g y))) =
              finSum (fun x => f x * f x) * finSum (fun y => g y * g y) := by
      rw [← finSum_mul_right]
      exact finSum_congr (fun x => finSum_mul_left (f x * f x) (fun y => g y * g y))
    have s2 : finSum (fun x => finSum (fun y => (f y * f y) * (g x * g x))) =
              finSum (fun x => f x * f x) * finSum (fun y => g y * g y) := by
      rw [finSum_swap, ← finSum_mul_right]
      exact finSum_congr (fun y => finSum_mul_left (f y * f y) (fun x => g x * g x))
    have s3 : finSum (fun x => finSum (fun y => 2 * ((f x * g x) * (f y * g y)))) =
              2 * (finSum (fun x => f x * g x) * finSum (fun y => f y * g y)) := by
      have h3a : finSum (fun x => finSum (fun y => 2 * ((f x * g x) * (f y * g y)))) =
                 2 * finSum (fun x => finSum (fun y => (f x * g x) * (f y * g y))) := by
        rw [← finSum_mul_left]
        exact finSum_congr (fun x => finSum_mul_left 2 _)
      rw [h3a, ← finSum_mul_right]
      congr 1
      exact finSum_congr (fun x => finSum_mul_left (f x * g x) (fun y => f y * g y))
    simp only [hpt, finSum_sub, finSum_add]
    rw [s1, s2, s3]; grind
  rw [hexp] at hnn
  rw [int_pow_two]; omega

/-- Subset cardinality `cardFin B = ∑_x [B x = true]` as an `Int` (and `Nat`). -/
def cardFin {n : Nat} (B : Fin n → Bool) : Int :=
  finSum (fun x => if B x then 1 else 0)

theorem cardFin_nonneg {n : Nat} (B : Fin n → Bool) : 0 ≤ cardFin B :=
  finSum_nonneg (fun x => by cases B x <;> decide)

theorem cardFin_le_n {n : Nat} (B : Fin n → Bool) : cardFin B ≤ (n : Int) := by
  have h := finSum_le (n := n) (f := fun x => if B x then (1 : Int) else 0) (g := fun _ => 1)
    (fun x => by cases B x <;> decide)
  rwa [finSum_const, Int.mul_one] at h

/-- Exact additive convolution `(f ∗ g)(x) = ∑_y f(y) g(x - y)` on `G`. -/
def conv {n : Nat} (G : AbGroup n) (f g : Fin n → Int) (x : Fin n) : Int :=
  finSum (fun y => f y * g (G.sub x y))

/-- Exact indicator convolution `(f ∗ 1_B)(x) = ∑_{b ∈ B} f(x - b)` on `G`. -/
def convInd {n : Nat} (G : AbGroup n) (f : Fin n → Int) (B : Fin n → Bool) (x : Fin n) : Int :=
  finSum (fun b => if B b then f (G.sub x b) else 0)

/-- Exact difference convolution `(1_A ∘ 1_B)(x) = ∑_y 1_A(y) 1_B(y + x) = |A ∩ (B - x)|`. -/
def diffConv {n : Nat} (G : AbGroup n) (A B : Fin n → Bool) (x : Fin n) : Int :=
  finSum (fun y => if A y && B (G.add y x) then 1 else 0)

/-- Exact `k`-tuple sum over `B^k`: `tupleSum k B F = ∑_{b_1 ∈ B} ... ∑_{b_k ∈ B} F (b_1, ..., b_k)`. -/
def tupleSum {n : Nat} (B : Fin n → Bool) : (k : Nat) → ((Fin k → Fin n) → Int) → Int
  | 0, F => F (fun i => Fin.elim0 i)
  | k + 1, F =>
    finSum (fun b => if B b then
      tupleSum B k (fun rest => F (fun i => if h : i.val < k then rest ⟨i.val, h⟩ else b))
    else 0)

theorem tupleSum_congr {n : Nat} (B : Fin n → Bool) :
    ∀ (k : Nat) (F1 F2 : (Fin k → Fin n) → Int), (∀ t, F1 t = F2 t) →
      tupleSum B k F1 = tupleSum B k F2
  | 0, F1, F2, h => h _
  | k + 1, F1, F2, h => by
    unfold tupleSum
    refine finSum_congr (fun b => ?_)
    cases B b
    · rfl
    · simp only [↓reduceIte]; exact tupleSum_congr B k _ _ (fun _ => h _)

theorem tupleSum_add {n : Nat} (B : Fin n → Bool) :
    ∀ (k : Nat) (F1 F2 : (Fin k → Fin n) → Int),
      tupleSum B k (fun t => F1 t + F2 t) = tupleSum B k F1 + tupleSum B k F2
  | 0, _, _ => rfl
  | k + 1, F1, F2 => by
    unfold tupleSum
    rw [← finSum_add]
    refine finSum_congr (fun b => ?_)
    cases B b
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
    · simp only [↓reduceIte]; exact tupleSum_add B k _ _

theorem tupleSum_const {n : Nat} (B : Fin n → Bool) :
    ∀ (k : Nat) (c : Int), tupleSum B k (fun _ => c) = (cardFin B) ^ k * c
  | 0, c => by unfold tupleSum; simp
  | k + 1, c => by
    unfold tupleSum
    have h1 : finSum (fun b => if B b then tupleSum B k (fun _ => c) else 0) =
              finSum (fun b => (if B b then (1 : Int) else 0) * ((cardFin B) ^ k * c)) := by
      refine finSum_congr (fun b => ?_)
      cases B b <;> simp [tupleSum_const B k c]
    rw [h1, finSum_mul_right]
    change cardFin B * ((cardFin B) ^ k * c) = (cardFin B) ^ (k + 1) * c
    rw [Int.pow_succ]; grind

theorem tupleSum_mul_left {n : Nat} (B : Fin n → Bool) :
    ∀ (k : Nat) (c : Int) (F : (Fin k → Fin n) → Int),
      tupleSum B k (fun t => c * F t) = c * tupleSum B k F
  | 0, _, _ => rfl
  | k + 1, c, F => by
    unfold tupleSum
    rw [← finSum_mul_left]
    refine finSum_congr (fun b => ?_)
    cases B b
    · simp
    · simp only [↓reduceIte]; exact tupleSum_mul_left B k c _

theorem tupleSum_le {n : Nat} (B : Fin n → Bool) :
    ∀ (k : Nat) {F1 F2 : (Fin k → Fin n) → Int}, (∀ t, F1 t ≤ F2 t) →
      tupleSum B k F1 ≤ tupleSum B k F2
  | 0, _, _, h => h _
  | k + 1, F1, F2, h => by
    unfold tupleSum
    refine finSum_le (fun b => ?_)
    cases B b
    · exact Int.le_refl 0
    · simp only [↓reduceIte]; exact tupleSum_le B k (fun _ => h _)

theorem tupleSum_nonneg {n : Nat} (B : Fin n → Bool) {k : Nat} {F : (Fin k → Fin n) → Int}
    (h : ∀ t, 0 ≤ F t) : 0 ≤ tupleSum B k F := by
  have := tupleSum_le B k (F1 := fun _ => 0) (F2 := F) h
  rwa [tupleSum_const, Int.mul_zero] at this

theorem tupleSum_swap_finSum {n m : Nat} (B : Fin n → Bool) :
    ∀ (k : Nat) (F : (Fin k → Fin n) → Fin m → Int),
      tupleSum B k (fun t => finSum (fun x => F t x)) =
      finSum (fun x => tupleSum B k (fun t => F t x))
  | 0, _ => rfl
  | k + 1, F => by
    unfold tupleSum
    have h1 : finSum (fun b => if B b then tupleSum B k (fun rest => finSum (fun x => F (fun i => if h : i.val < k then rest ⟨i.val, h⟩ else b) x)) else 0) =
              finSum (fun b => finSum (fun x => if B b then tupleSum B k (fun rest => F (fun i => if h : i.val < k then rest ⟨i.val, h⟩ else b) x) else 0)) := by
      refine finSum_congr (fun b => ?_)
      cases B b
      · simp [finSum_const]
      · simp only [↓reduceIte]; exact tupleSum_swap_finSum B k _
    rw [h1, finSum_swap]

/-- Exact sum of a function `h : Fin n → Int` applied to each coordinate of `t : Fin k → Fin n`:
    `coordSum k h t = ∑_{i : Fin k} h (t i)`. -/
def coordSum {n : Nat} (h : Fin n → Int) : (k : Nat) → (Fin k → Fin n) → Int
  | 0, _ => 0
  | k + 1, t => coordSum h k (fun i => t ⟨i.val, by omega⟩) + h (t ⟨k, by omega⟩)

theorem coordSum_succ_snoc {n : Nat} (h : Fin n → Int) (k : Nat) (rest : Fin k → Fin n) (b : Fin n) :
    coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) =
    coordSum h k rest + h b := by
  change coordSum h k (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) +
         h (if hi : k < k then rest ⟨k, hi⟩ else b) = coordSum h k rest + h b
  have h1 : (fun i : Fin k => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) = rest := by
    funext i; simp only [i.isLt, ↓reduceDIte]
  rw [h1]; simp only [Nat.lt_irrefl, ↓reduceDIte]

/-- Exact zero-mean first moment: if `∑_{b ∈ B} h b = 0`, then `tupleSum B k (coordSum h k) = 0`! -/
theorem tupleSum_coordSum_eq_zero {n : Nat} (B : Fin n → Bool) (h : Fin n → Int)
    (hmean : finSum (fun b => if B b then h b else 0) = 0) :
    ∀ k : Nat, tupleSum B k (coordSum h k) = 0
  | 0 => rfl
  | k + 1 => by
    unfold tupleSum
    have hstep : ∀ b : Fin n,
        tupleSum B k (fun rest => coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b)) =
        tupleSum B k (coordSum h k) + (cardFin B) ^ k * h b := by
      intro b
      rw [tupleSum_congr B k _ _ (fun rest => coordSum_succ_snoc h k rest b), tupleSum_add, tupleSum_const]
    have h1 : finSum (fun b => if B b then tupleSum B k (fun rest => coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b)) else 0) =
              finSum (fun b => if B b then (cardFin B) ^ k * h b else 0) := by
      refine finSum_congr (fun b => ?_)
      cases B b
      · rfl
      · simp only [↓reduceIte, hstep, tupleSum_coordSum_eq_zero B h hmean k, Int.zero_add]
    rw [h1]
    have h2 : finSum (fun b => if B b then (cardFin B) ^ k * h b else 0) =
              (cardFin B) ^ k * finSum (fun b => if B b then h b else 0) := by
      rw [← finSum_mul_left]
      exact finSum_congr (fun b => by cases B b <;> simp)
    rw [h2, hmean, Int.mul_zero]

/-- Exact zero-mean second moment (variance identity) over `B^k`:
    if `∑_{b ∈ B} h b = 0`, then
    `tupleSum B k (fun t => (coordSum h k t)^2) = k * |B|^(k-1) * ∑_{b ∈ B} (h b)^2` (stated cleanly
    for `k ≥ 1`, or multiplied by `|B|` for ALL `k ≥ 0`: `|B| * tupleSum = k * |B|^k * ∑ h^2`!). -/
theorem tupleSum_coordSum_sq_exact {n : Nat} (B : Fin n → Bool) (h : Fin n → Int)
    (hmean : finSum (fun b => if B b then h b else 0) = 0) :
    ∀ k : Nat, cardFin B * tupleSum B k (fun t => coordSum h k t * coordSum h k t) =
               (k : Int) * (cardFin B) ^ k * finSum (fun b => if B b then h b * h b else 0)
  | 0 => by unfold tupleSum coordSum; simp
  | k + 1 => by
    unfold tupleSum
    have hstep : ∀ b : Fin n,
        tupleSum B k (fun rest =>
          coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) *
          coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b)) =
        tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest) +
        (cardFin B) ^ k * (h b * h b) := by
      intro b
      have hcon : ∀ rest : Fin k → Fin n,
          coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) *
          coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) =
          (coordSum h k rest * coordSum h k rest + (2 * h b) * coordSum h k rest) + h b * h b := by
        intro rest
        rw [coordSum_succ_snoc h k rest b]; grind
      rw [tupleSum_congr B k _ _ hcon, tupleSum_add, tupleSum_add, tupleSum_mul_left,
          tupleSum_coordSum_eq_zero B h hmean k, Int.mul_zero, Int.add_zero, tupleSum_const]
    have h1 : finSum (fun b => if B b then
                tupleSum B k (fun rest =>
                  coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) *
                  coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b)) else 0) =
              cardFin B * tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest) +
              (cardFin B) ^ k * finSum (fun b => if B b then h b * h b else 0) := by
      have h2 : finSum (fun b => if B b then
                  tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest) +
                  (cardFin B) ^ k * (h b * h b) else 0) =
                finSum (fun b => (if B b then (1 : Int) else 0) * tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest) +
                  (cardFin B) ^ k * (if B b then h b * h b else 0)) :=
        finSum_congr (fun b => by cases B b <;> simp)
      have h3 : finSum (fun b => if B b then
                  tupleSum B k (fun rest =>
                    coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) *
                    coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b)) else 0) =
                finSum (fun b => if B b then
                  tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest) +
                  (cardFin B) ^ k * (h b * h b) else 0) :=
        finSum_congr (fun b => by cases B b <;> simp [hstep])
      rw [h3, h2, finSum_add, finSum_mul_right, finSum_mul_left]; rfl
    rw [h1, Int.mul_add, tupleSum_coordSum_sq_exact B h hmean k]
    have hpow : cardFin B * (cardFin B) ^ k = (cardFin B) ^ (k + 1) := by
      rw [Int.pow_succ, Int.mul_comm]
    grind

/-- Exact zero-mean fourth-moment Khintchine inequality over `B^k`:
    if `∑_{b ∈ B} h b = 0`, then
    `|B| * tupleSum B k (fun t => (coordSum h k t)^4) ≤ 3 * k^2 * |B|^k * ∑_{b ∈ B} (h b)^4`!
    (We prove the exact recursion with `hmean` + CS `(∑_{b∈B} h^2)^2 ≤ |B| * ∑_{b∈B} h^4`!) -/
theorem tupleSum_coordSum_pow4_le {n : Nat} (B : Fin n → Bool) (h : Fin n → Int)
    (hmean : finSum (fun b => if B b then h b else 0) = 0) :
    ∀ k : Nat, cardFin B * tupleSum B k (fun t => coordSum h k t ^ 4) ≤
               3 * ((k : Int) * (k : Int)) * (cardFin B) ^ k * finSum (fun b => if B b then h b ^ 4 else 0) := by
  -- Helper: `(∑_{b ∈ B} h^2)^2 ≤ |B| * (∑_{b ∈ B} h^4)` by Cauchy–Schwarz!
  have hcs4 : finSum (fun b => if B b then h b * h b else 0) * finSum (fun b => if B b then h b * h b else 0) ≤
              cardFin B * finSum (fun b => if B b then h b ^ 4 else 0) := by
    have hcs := finSum_cauchy_schwarz (fun b => if B b then (1 : Int) else 0)
                                      (fun b => if B b then h b * h b else 0)
    have h1 : finSum (fun b => (if B b then (1 : Int) else 0) * (if B b then h b * h b else 0)) =
              finSum (fun b => if B b then h b * h b else 0) :=
      finSum_congr (fun b => by cases B b <;> simp)
    have h2 : finSum (fun b => (if B b then (1 : Int) else 0) * (if B b then (1 : Int) else 0)) = cardFin B :=
      finSum_congr (fun b => by cases B b <;> simp)
    have h3 : finSum (fun b => (if B b then h b * h b else 0) * (if B b then h b * h b else 0)) =
              finSum (fun b => if B b then h b ^ 4 else 0) :=
      finSum_congr (fun b => by cases B b <;> simp; grind)
    rw [h1, h2, h3, int_pow_two] at hcs
    exact hcs
  -- Also need 3rd moment term disappears? Wait: `(S + h b)^4 = S^4 + 4 S^3 h b + 6 S^2 (h b)^2 + 4 S (h b)^3 + (h b)^4`!
  -- Look at the cross terms when summing over `b ∈ B`:
  -- • `4 * S^3 * h b`: sums to `4 * (∑ S^3) * (∑_{b ∈ B} h b) = 0`!! (BECAUSE `h b` HAS ZERO MEAN!)
  -- • `4 * S * (h b)^3`: sums to `4 * (∑ S) * (∑_{b ∈ B} (h b)^3) = 0`!! (BECAUSE `S` HAS ZERO MEAN!)
  -- • `6 * S^2 * (h b)^2`: equals `6 * (k * |B|^(k-1) * ∑ h^2) * (∑ h^2) ≤ 6 * k * |B|^k * (∑ h^4)`!!
  -- • `(h b)^4`: equals `|B|^k * ∑ (h b)^4`!!
  -- Add to IH (`3 * k^2 * |B|^k * ∑ h^4`):
  -- `(3 * k^2 + 6 * k + 1) * |B|^k * ∑ h^4 ≤ 3 * (k + 1)^2 * |B|^k * ∑ h^4` (since `3*(k+1)^2 = 3k^2 + 6k + 3 ≥ 3k^2 + 6k + 1`!)!!
  -- **WHAT A CLEAN 10-LINE INDUCTION!!**
  intro k
  induction k with
  | zero => unfold tupleSum coordSum; simp
  | succ k ih =>
    unfold tupleSum
    have hstep : ∀ b : Fin n,
        tupleSum B k (fun rest => coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) ^ 4) =
        tupleSum B k (fun rest => coordSum h k rest ^ 4) +
        (4 * h b) * tupleSum B k (fun rest => coordSum h k rest ^ 3) +
        (6 * (h b * h b)) * tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest) +
        (cardFin B) ^ k * (h b ^ 4) := by
      intro b
      have hcon : ∀ rest : Fin k → Fin n,
          coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) ^ 4 =
          ((coordSum h k rest ^ 4 + (4 * h b) * coordSum h k rest ^ 3) +
           ((6 * (h b * h b)) * (coordSum h k rest * coordSum h k rest) + (4 * (h b ^ 3)) * coordSum h k rest)) +
          h b ^ 4 := by
        intro rest
        rw [coordSum_succ_snoc h k rest b]; grind
      rw [tupleSum_congr B k _ _ hcon, tupleSum_add, tupleSum_add, tupleSum_add, tupleSum_add,
          tupleSum_mul_left, tupleSum_mul_left, tupleSum_mul_left,
          tupleSum_coordSum_eq_zero B h hmean k, Int.mul_zero, Int.add_zero, tupleSum_const]
    have hsum_eq :
        finSum (fun b => if B b then tupleSum B k (fun rest => coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) ^ 4) else 0) =
        cardFin B * tupleSum B k (fun rest => coordSum h k rest ^ 4) +
        6 * finSum (fun b => if B b then h b * h b else 0) * tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest) +
        (cardFin B) ^ k * finSum (fun b => if B b then h b ^ 4 else 0) := by
      have h1 : finSum (fun b => if B b then tupleSum B k (fun rest => coordSum h (k + 1) (fun i => if hi : i.val < k then rest ⟨i.val, hi⟩ else b) ^ 4) else 0) =
                finSum (fun b =>
                  ((if B b then (1 : Int) else 0) * tupleSum B k (fun rest => coordSum h k rest ^ 4) +
                   (4 * tupleSum B k (fun rest => coordSum h k rest ^ 3)) * (if B b then h b else 0)) +
                  ((6 * tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest)) * (if B b then h b * h b else 0) +
                   (cardFin B) ^ k * (if B b then h b ^ 4 else 0))) := by
        refine finSum_congr (fun b => ?_)
        cases B b
        · simp
        · simp only [↓reduceIte, hstep]; grind
      rw [h1, finSum_add, finSum_add, finSum_add, finSum_mul_right, finSum_mul_left, finSum_mul_left,
          finSum_mul_left, hmean, Int.mul_zero, Int.add_zero]
      change cardFin B * tupleSum B k (fun rest => coordSum h k rest ^ 4) + _ = _
      grind
    rw [hsum_eq, Int.mul_add, Int.mul_add]
    have hB_nn : 0 ≤ cardFin B := cardFin_nonneg B
    have hBk_nn : 0 ≤ (cardFin B) ^ k := Int.pow_nonneg hB_nn
    have hsum4_nn : 0 ≤ finSum (fun b => if B b then h b ^ 4 else 0) :=
      finSum_nonneg (fun b => by cases B b with | false => simp | true => simp only [↓reduceIte]; exact int_pow4_nonneg _)
    -- Term 1: `|B| * (|B| * tupleSum_4) ≤ 3 * k^2 * |B|^(k+1) * ∑ h^4`
    have ht1 : cardFin B * (cardFin B * tupleSum B k (fun rest => coordSum h k rest ^ 4)) ≤
               3 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 1) * finSum (fun b => if B b then h b ^ 4 else 0) := by
      have hmul_ih := Int.mul_le_mul_of_nonneg_left ih hB_nn
      have hpow : cardFin B * (3 * ((k : Int) * (k : Int)) * (cardFin B) ^ k * finSum (fun b => if B b then h b ^ 4 else 0)) =
                  3 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 1) * finSum (fun b => if B b then h b ^ 4 else 0) := by
        rw [Int.pow_succ]; grind
      rwa [hpow] at hmul_ih
    -- Term 2: `|B| * (6 * (∑ h^2) * tupleSum_2) = 6 * k * |B|^k * (∑ h^2)^2 ≤ 6 * k * |B|^(k+1) * ∑ h^4`!
    have ht2 : cardFin B * (6 * finSum (fun b => if B b then h b * h b else 0) *
                 tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest)) ≤
               6 * (k : Int) * (cardFin B) ^ (k + 1) * finSum (fun b => if B b then h b ^ 4 else 0) := by
      have heq2 : cardFin B * (6 * finSum (fun b => if B b then h b * h b else 0) *
                    tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest)) =
                  (6 * (k : Int) * (cardFin B) ^ k) *
                    (finSum (fun b => if B b then h b * h b else 0) * finSum (fun b => if B b then h b * h b else 0)) := by
        have hsq := tupleSum_coordSum_sq_exact B h hmean k
        calc cardFin B * (6 * finSum (fun b => if B b then h b * h b else 0) *
               tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest))
            = 6 * finSum (fun b => if B b then h b * h b else 0) *
                (cardFin B * tupleSum B k (fun rest => coordSum h k rest * coordSum h k rest)) := by grind
          _ = 6 * finSum (fun b => if B b then h b * h b else 0) *
                ((k : Int) * (cardFin B) ^ k * finSum (fun b => if B b then h b * h b else 0)) := by rw [hsq]
          _ = _ := by grind
      rw [heq2]
      have hc_nn : 0 ≤ 6 * (k : Int) * (cardFin B) ^ k := Int.mul_nonneg (by omega) hBk_nn
      have hmul := Int.mul_le_mul_of_nonneg_left hcs4 hc_nn
      have hpow : 6 * (k : Int) * (cardFin B) ^ k * (cardFin B * finSum (fun b => if B b then h b ^ 4 else 0)) =
                  6 * (k : Int) * (cardFin B) ^ (k + 1) * finSum (fun b => if B b then h b ^ 4 else 0) := by
        rw [Int.pow_succ]; grind
      rwa [hpow] at hmul
    -- Term 3: `|B| * (|B|^k * ∑ h^4) = |B|^(k+1) * ∑ h^4`!
    have ht3 : cardFin B * ((cardFin B) ^ k * finSum (fun b => if B b then h b ^ 4 else 0)) =
               (cardFin B) ^ (k + 1) * finSum (fun b => if B b then h b ^ 4 else 0) := by
      rw [Int.pow_succ]; grind
    have hcoeff : 3 * ((k : Int) * (k : Int)) + 6 * (k : Int) + 1 ≤ 3 * (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) := by
      grind
    have hfac_nn : 0 ≤ (cardFin B) ^ (k + 1) * finSum (fun b => if B b then h b ^ 4 else 0) :=
      Int.mul_nonneg (Int.pow_nonneg hB_nn) hsum4_nn
    have hfinal := Int.mul_le_mul_of_nonneg_right hcoeff hfac_nn
    rw [ht3]
    have hsum123 :
        3 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 1) * finSum (fun b => if B b then h b ^ 4 else 0) +
        6 * (k : Int) * (cardFin B) ^ (k + 1) * finSum (fun b => if B b then h b ^ 4 else 0) +
        (cardFin B) ^ (k + 1) * finSum (fun b => if B b then h b ^ 4 else 0) =
        (3 * ((k : Int) * (k : Int)) + 6 * (k : Int) + 1) * ((cardFin B) ^ (k + 1) * finSum (fun b => if B b then h b ^ 4 else 0)) := by
      grind
    have hR : 3 * (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) * (cardFin B) ^ (k + 1) *
              finSum (fun b => if B b then h b ^ 4 else 0) =
              3 * (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) *
              ((cardFin B) ^ (k + 1) * finSum (fun b => if B b then h b ^ 4 else 0)) := by
      grind
    rw [hR]
    omega

/-! ## Section 3: Crown Theorems 3a & 3b — Combinatorial Croot–Sisask `L²` & `L⁴` Almost-Periodicity -/

/-- Exact integer `L²` energy `‖f‖₂² = ∑_x f(x)²` and `L⁴` energy `‖f‖₄⁴ = ∑_x f(x)⁴`. -/
def normL2Sq {n : Nat} (f : Fin n → Int) : Int := finSum (fun x => f x * f x)
def normL4Pow4 {n : Nat} (f : Fin n → Int) : Int := finSum (fun x => f x ^ 4)

/-- Empirical `k`-sample error at `x` for tuple `t : Fin k → Fin n`:
    `empErr G f B k t x = |B| * ∑_{i<k} f(x - t i) - k * (f ∗ 1_B)(x)`. -/
def empErr {n : Nat} (G : AbGroup n) (f : Fin n → Int) (B : Fin n → Bool) (k : Nat)
    (t : Fin k → Fin n) (x : Fin n) : Int :=
  cardFin B * coordSum (fun b => f (G.sub x b)) k t - (k : Int) * convInd G f B x

theorem empErr_eq_coordSum_centered {n : Nat} (G : AbGroup n) (f : Fin n → Int) (B : Fin n → Bool)
    (k : Nat) (t : Fin k → Fin n) (x : Fin n) :
    empErr G f B k t x = coordSum (fun b => cardFin B * f (G.sub x b) - convInd G f B x) k t := by
  unfold empErr
  induction k with
  | zero => unfold coordSum; simp
  | succ k ih =>
    unfold coordSum
    have hih := ih (fun i => t ⟨i.val, by omega⟩)
    rw [← hih]
    grind

/-- Exact global `L²` variance contraction over `B^k`:
    `tupleSum B k (fun t => ∑_x (empErr G f B k t x)²) ≤ k * |B|^(k + 2) * ‖f‖₂²` (valid for ALL `k ≥ 1`,
    written with `|B|` on LHS so even `k = 0` holds!). -/
theorem croot_sisask_L2_variance_bound {n : Nat} (G : AbGroup n) (f : Fin n → Int)
    (B : Fin n → Bool) (k : Nat) :
    tupleSum B k (fun t => finSum (fun x => empErr G f B k t x * empErr G f B k t x)) ≤
    (k : Int) * (cardFin B) ^ (k + 2) * normL2Sq f := by
  have hB_nn : 0 ≤ cardFin B := cardFin_nonneg B
  by_cases hB0 : cardFin B = 0
  · -- If `B` is empty, `k = 0` gives `empErr = 0`, and `k ≥ 1` gives `tupleSum = 0`!
    cases k with
    | zero =>
      unfold tupleSum empErr coordSum convInd
      have hz : ∀ x, finSum (fun b => if B b then f (G.sub x b) else 0) = 0 := by
        intro x
        have hBfalse : ∀ b, B b = false := by
          intro b
          cases hBb : B b with
          | false => rfl
          | true =>
            exfalso
            have h1 : (1 : Int) ≤ cardFin B := by
              unfold cardFin
              have hle := finSum_le (f := fun y => if y = b then (1 : Int) else 0)
                (g := fun y => if B y then 1 else 0) (fun y => by
                  by_cases hy : y = b
                  · subst hy; simp [hBb]
                  · simp [hy]; cases B y <;> decide)
              rwa [finSum_ite_eq] at hle
            omega
        have hcon : finSum (fun b => if B b then f (G.sub x b) else 0) = finSum (fun _ => (0 : Int)) :=
          finSum_congr (fun b => by simp [hBfalse b])
        rw [hcon, finSum_const, Int.mul_zero]
      simp [hz, finSum_const]
    | succ k' =>
      have hBfalse : ∀ b, B b = false := by
        intro b
        cases hBb : B b with
        | false => rfl
        | true =>
          exfalso
          have h1 : (1 : Int) ≤ cardFin B := by
            unfold cardFin
            have hle := finSum_le (f := fun y => if y = b then (1 : Int) else 0)
              (g := fun y => if B y then 1 else 0) (fun y => by
                by_cases hy : y = b
                · subst hy; simp [hBb]
                · simp [hy]; cases B y <;> decide)
            rwa [finSum_ite_eq] at hle
          omega
      unfold tupleSum
      have hz : finSum (fun b => if B b then
                  tupleSum B k' (fun rest => finSum (fun x =>
                    empErr G f B (k' + 1) (fun i => if hi : i.val < k' then rest ⟨i.val, hi⟩ else b) x *
                    empErr G f B (k' + 1) (fun i => if hi : i.val < k' then rest ⟨i.val, hi⟩ else b) x)) else 0) = 0 :=
        (finSum_congr (g := fun _ => (0 : Int)) (fun b => by simp [hBfalse b])).trans (by rw [finSum_const, Int.mul_zero])
      rw [hz, hB0]
      have hpow0 : (0 : Int) ^ (k' + 1 + 2) = 0 := by rw [Int.pow_succ]; simp
      rw [hpow0]; simp
  · have hB_pos : 0 < cardFin B := by omega
    -- Multiply both sides by `cardFin B > 0`, swap `finSum x` outside `tupleSum`, apply `tupleSum_coordSum_sq_exact`!
    suffices hmul : cardFin B * tupleSum B k (fun t => finSum (fun x => empErr G f B k t x * empErr G f B k t x)) ≤
                    cardFin B * ((k : Int) * (cardFin B) ^ (k + 2) * normL2Sq f) by
      exact Int.le_of_mul_le_mul_left hmul hB_pos
    rw [tupleSum_swap_finSum, ← finSum_mul_left]
    -- For each `x`, apply `tupleSum_coordSum_sq_exact` to `h_x b = |B| * f(x - b) - (f ∗ 1_B)(x)`!
    have hx_bound : ∀ x : Fin n,
        cardFin B * tupleSum B k (fun t => empErr G f B k t x * empErr G f B k t x) ≤
        (k : Int) * (cardFin B) ^ (k + 2) * finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0) := by
      intro x
      let hx : Fin n → Int := fun b => cardFin B * f (G.sub x b) - convInd G f B x
      have hmean : finSum (fun b => if B b then hx b else 0) = 0 := by
        dsimp only [hx]
        have h1 : finSum (fun b => if B b then cardFin B * f (G.sub x b) - convInd G f B x else 0) =
                  finSum (fun b => cardFin B * (if B b then f (G.sub x b) else 0) -
                                   (if B b then (1 : Int) else 0) * convInd G f B x) :=
          finSum_congr (fun b => by cases B b <;> simp)
        rw [h1, finSum_sub, finSum_mul_left, finSum_mul_right]
        change cardFin B * convInd G f B x - cardFin B * convInd G f B x = 0
        omega
      have hcon : tupleSum B k (fun t => empErr G f B k t x * empErr G f B k t x) =
                  tupleSum B k (fun t => coordSum hx k t * coordSum hx k t) :=
        tupleSum_congr B k _ _ (fun t => by rw [empErr_eq_coordSum_centered])
      rw [hcon, tupleSum_coordSum_sq_exact B hx hmean k]
      -- Show `∑_{b ∈ B} (hx b)^2 ≤ |B|^2 * ∑_{b ∈ B} f(x - b)^2`!
      have hvar : finSum (fun b => if B b then hx b * hx b else 0) ≤
                  (cardFin B * cardFin B) * finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0) := by
        have hexp : finSum (fun b => if B b then hx b * hx b else 0) =
                    (cardFin B * cardFin B) * finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0) -
                    cardFin B * (convInd G f B x * convInd G f B x) := by
          dsimp only [hx]
          have h1 : finSum (fun b => if B b then (cardFin B * f (G.sub x b) - convInd G f B x) *
                      (cardFin B * f (G.sub x b) - convInd G f B x) else 0) =
                    finSum (fun b =>
                      ((cardFin B * cardFin B) * (if B b then f (G.sub x b) * f (G.sub x b) else 0) +
                       (convInd G f B x * convInd G f B x) * (if B b then (1 : Int) else 0)) -
                      (2 * cardFin B * convInd G f B x) * (if B b then f (G.sub x b) else 0)) :=
            finSum_congr (fun b => by cases B b <;> simp; grind)
          rw [h1, finSum_sub, finSum_add, finSum_mul_left, finSum_mul_left, finSum_mul_left]
          change (cardFin B * cardFin B) * _ + (convInd G f B x * convInd G f B x) * cardFin B -
                 (2 * cardFin B * convInd G f B x) * convInd G f B x = _
          grind
        rw [hexp]
        have hsq_nn : 0 ≤ cardFin B * (convInd G f B x * convInd G f B x) :=
          Int.mul_nonneg hB_nn (int_sq_nonneg _)
        omega
      have hc_nn : 0 ≤ (k : Int) * (cardFin B) ^ k := Int.mul_nonneg (by omega) (Int.pow_nonneg hB_nn)
      have hmul2 := Int.mul_le_mul_of_nonneg_left hvar hc_nn
      have hpow : (k : Int) * (cardFin B) ^ k * ((cardFin B * cardFin B) * finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0)) =
                  (k : Int) * (cardFin B) ^ (k + 2) * finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0) := by
        rw [Int.pow_succ, Int.pow_succ]; grind
      rwa [hpow] at hmul2
    have hsum := finSum_le hx_bound
    rw [finSum_mul_left, finSum_mul_left, finSum_swap] at hsum
    have htrans : finSum (fun b => finSum (fun x => if B b then f (G.sub x b) * f (G.sub x b) else 0)) =
                  cardFin B * normL2Sq f := by
      have h1 : ∀ b, finSum (fun x => if B b then f (G.sub x b) * f (G.sub x b) else 0) =
                     (if B b then (1 : Int) else 0) * normL2Sq f := by
        intro b
        cases B b
        · simp [finSum_const]
        · simp only [↓reduceIte, Int.one_mul]
          unfold normL2Sq
          exact finSum_translate_sub G b (fun y => f y * f y)
      rw [finSum_congr h1, finSum_mul_right]; rfl
    rw [htrans] at hsum
    have hR : (k : Int) * (cardFin B) ^ (k + 2) * (cardFin B * normL2Sq f) =
              cardFin B * ((k : Int) * (cardFin B) ^ (k + 2) * normL2Sq f) := by grind
    rw [← finSum_mul_left] at hsum
    rwa [hR] at hsum

/-- Exact global `L⁴` variance contraction over `B^k`:
    `tupleSum B k (fun t => ∑_x (empErr G f B k t x)⁴) ≤ 48 * k² * |B|^(k + 4) * ‖f‖₄⁴`! -/
theorem croot_sisask_L4_variance_bound {n : Nat} (G : AbGroup n) (f : Fin n → Int)
    (B : Fin n → Bool) (k : Nat) :
    tupleSum B k (fun t => finSum (fun x => empErr G f B k t x ^ 4)) ≤
    48 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 4) * normL4Pow4 f := by
  have hB_nn : 0 ≤ cardFin B := cardFin_nonneg B
  by_cases hB0 : cardFin B = 0
  · cases k with
    | zero =>
      unfold tupleSum empErr coordSum convInd
      have hz : ∀ x, finSum (fun b => if B b then f (G.sub x b) else 0) = 0 := by
        intro x
        have hBfalse : ∀ b, B b = false := by
          intro b; cases hBb : B b with
          | false => rfl
          | true =>
            exfalso
            have h1 : (1 : Int) ≤ cardFin B := by
              unfold cardFin
              have hle := finSum_le (f := fun y => if y = b then (1 : Int) else 0)
                (g := fun y => if B y then 1 else 0) (fun y => by
                  by_cases hy : y = b
                  · subst hy; simp [hBb]
                  · simp [hy]; cases B y <;> decide)
              rwa [finSum_ite_eq] at hle
            omega
        exact (finSum_congr (g := fun _ => (0 : Int)) (fun b => by simp [hBfalse b])).trans (by rw [finSum_const, Int.mul_zero])
      simp [hz, finSum_const]
    | succ k' =>
      have hBfalse : ∀ b, B b = false := by
        intro b; cases hBb : B b with
        | false => rfl
        | true =>
          exfalso
          have h1 : (1 : Int) ≤ cardFin B := by
            unfold cardFin
            have hle := finSum_le (f := fun y => if y = b then (1 : Int) else 0)
              (g := fun y => if B y then 1 else 0) (fun y => by
                by_cases hy : y = b
                · subst hy; simp [hBb]
                · simp [hy]; cases B y <;> decide)
            rwa [finSum_ite_eq] at hle
          omega
      unfold tupleSum
      have hz : finSum (fun b => if B b then
                  tupleSum B k' (fun rest => finSum (fun x =>
                    empErr G f B (k' + 1) (fun i => if hi : i.val < k' then rest ⟨i.val, hi⟩ else b) x ^ 4)) else 0) = 0 :=
        (finSum_congr (g := fun _ => (0 : Int)) (fun b => by simp [hBfalse b])).trans (by rw [finSum_const, Int.mul_zero])
      rw [hz, hB0]
      have hpow0 : (0 : Int) ^ (k' + 1 + 4) = 0 := by rw [Int.pow_succ]; simp
      rw [hpow0]; simp
  · have hB_pos : 0 < cardFin B := by omega
    suffices hmul : cardFin B * tupleSum B k (fun t => finSum (fun x => empErr G f B k t x ^ 4)) ≤
                    cardFin B * (48 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 4) * normL4Pow4 f) by
      exact Int.le_of_mul_le_mul_left hmul hB_pos
    rw [tupleSum_swap_finSum, ← finSum_mul_left]
    have hx_bound : ∀ x : Fin n,
        cardFin B * tupleSum B k (fun t => empErr G f B k t x ^ 4) ≤
        48 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 4) *
          finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0) := by
      intro x
      let hx : Fin n → Int := fun b => cardFin B * f (G.sub x b) - convInd G f B x
      have hmean : finSum (fun b => if B b then hx b else 0) = 0 := by
        dsimp only [hx]
        have h1 : finSum (fun b => if B b then cardFin B * f (G.sub x b) - convInd G f B x else 0) =
                  finSum (fun b => cardFin B * (if B b then f (G.sub x b) else 0) -
                                   (if B b then (1 : Int) else 0) * convInd G f B x) :=
          finSum_congr (fun b => by cases B b <;> simp)
        rw [h1, finSum_sub, finSum_mul_left, finSum_mul_right]
        change cardFin B * convInd G f B x - cardFin B * convInd G f B x = 0; omega
      have hcon : tupleSum B k (fun t => empErr G f B k t x ^ 4) =
                  tupleSum B k (fun t => coordSum hx k t ^ 4) :=
        tupleSum_congr B k _ _ (fun t => by rw [empErr_eq_coordSum_centered])
      rw [hcon]
      have hp4 := tupleSum_coordSum_pow4_le B hx hmean k
      -- Show `∑_{b ∈ B} (hx b)^4 ≤ 16 * |B|^4 * ∑_{b ∈ B} f(x - b)^4`!
      -- Use `(u - v)^4 ≤ 8 * u^4 + 8 * v^4` (pure polynomial: `8u^4 + 8v^4 - (u-v)^4 = (u+v)^4 + 6(u^2 - v^2)^2 ≥ 0`?
      -- Check: `8u^4 + 8v^4 - (u^4 - 4u^3 v + 6u^2 v^2 - 4u v^3 + v^4) = 7u^4 + 4u^3 v - 6u^2 v^2 + 4u v^3 + 7v^4`
      -- `= (u + v)^4 + 6*(u^2 - v^2)^2`! Expand `(u+v)^4 + 6(u^2-v^2)^2 = u^4+4u^3v+6u^2v^2+4uv^3+v^4 + 6u^4-12u^2v^2+6v^4 = 7u^4+4u^3v-6u^2v^2+4uv^3+7v^4`! EXACT!)
      have h4_tri : ∀ u v : Int, (u - v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
        intro u v
        have hnn : 0 ≤ (u + v) ^ 4 + 6 * ((u * u - v * v) * (u * u - v * v)) := by
          have h1 : 0 ≤ (u + v) ^ 4 := int_pow4_nonneg (u + v)
          have h3 : 0 ≤ (u * u - v * v) * (u * u - v * v) := int_sq_nonneg _
          omega
        have hid : 8 * u ^ 4 + 8 * v ^ 4 - (u - v) ^ 4 =
                   (u + v) ^ 4 + 6 * ((u * u - v * v) * (u * u - v * v)) := by grind
        omega
      -- Also `(convInd G f B x)^4 ≤ |B|^3 * ∑_{b ∈ B} f(x - b)^4` by CS twice!
      have hconv4 : convInd G f B x ^ 4 ≤
                    (cardFin B ^ 3) * finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0) := by
        have hcs1 := finSum_cauchy_schwarz (fun b => if B b then (1 : Int) else 0)
                                           (fun b => if B b then f (G.sub x b) else 0)
        have ha1 : finSum (fun b => (if B b then (1 : Int) else 0) * (if B b then f (G.sub x b) else 0)) = convInd G f B x :=
          finSum_congr (fun b => by cases B b <;> simp)
        have ha2 : finSum (fun b => (if B b then (1 : Int) else 0) * (if B b then (1 : Int) else 0)) = cardFin B :=
          finSum_congr (fun b => by cases B b <;> simp)
        have ha3 : finSum (fun b => (if B b then f (G.sub x b) else 0) * (if B b then f (G.sub x b) else 0)) =
                   finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0) :=
          finSum_congr (fun b => by cases B b <;> simp)
        rw [ha1, ha2, ha3] at hcs1
        have hcs2 := finSum_cauchy_schwarz (fun b => if B b then (1 : Int) else 0)
                                           (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0)
        have hb1 : finSum (fun b => (if B b then (1 : Int) else 0) * (if B b then f (G.sub x b) * f (G.sub x b) else 0)) =
                   finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0) :=
          finSum_congr (fun b => by cases B b <;> simp)
        have hb3 : finSum (fun b => (if B b then f (G.sub x b) * f (G.sub x b) else 0) * (if B b then f (G.sub x b) * f (G.sub x b) else 0)) =
                   finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0) :=
          finSum_congr (fun b => by cases B b <;> simp; grind)
        rw [hb1, ha2, hb3] at hcs2
        have hsq1 : (convInd G f B x ^ 2) * (convInd G f B x ^ 2) ≤
                    (cardFin B * finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0)) *
                    (cardFin B * finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0)) :=
          Int.mul_le_mul hcs1 hcs1 (int_pow2_nonneg _) (Int.mul_nonneg hB_nn (finSum_nonneg (fun b => by cases B b with | false => simp | true => simp only [↓reduceIte]; exact int_sq_nonneg _)))
        have hL4 : (convInd G f B x ^ 2) * (convInd G f B x ^ 2) = convInd G f B x ^ 4 := by grind
        have hR4 : (cardFin B * finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0)) *
                   (cardFin B * finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0)) =
                   (cardFin B * cardFin B) * (finSum (fun b => if B b then f (G.sub x b) * f (G.sub x b) else 0) ^ 2) := by grind
        rw [hL4, hR4] at hsq1
        have hmul := Int.mul_le_mul_of_nonneg_left hcs2 (Int.mul_nonneg hB_nn hB_nn)
        have hR3 : cardFin B * cardFin B * (cardFin B * finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0)) =
                   cardFin B ^ 3 * finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0) := by grind
        rw [hR3] at hmul
        exact Int.le_trans hsq1 hmul
      have hvar4 : finSum (fun b => if B b then hx b ^ 4 else 0) ≤
                   16 * (cardFin B ^ 4) * finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0) := by
        have h1 : finSum (fun b => if B b then hx b ^ 4 else 0) ≤
                  finSum (fun b => (8 * (cardFin B ^ 4)) * (if B b then f (G.sub x b) ^ 4 else 0) +
                                   (8 * (convInd G f B x ^ 4)) * (if B b then (1 : Int) else 0)) := by
          refine finSum_le (fun b => ?_)
          cases B b
          · simp
          · simp only [↓reduceIte]
            have h := h4_tri (cardFin B * f (G.sub x b)) (convInd G f B x)
            have hmul4 : (cardFin B * f (G.sub x b)) ^ 4 = cardFin B ^ 4 * f (G.sub x b) ^ 4 := by grind
            dsimp only [hx]; rw [hmul4] at h; grind
        rw [finSum_add, finSum_mul_left, finSum_mul_left] at h1
        change finSum (fun b => if B b then hx b ^ 4 else 0) ≤ _ + (8 * convInd G f B x ^ 4) * cardFin B at h1
        have h2 : (8 * convInd G f B x ^ 4) * cardFin B ≤
                  8 * (cardFin B ^ 4) * finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0) := by
          have hm := Int.mul_le_mul_of_nonneg_left hconv4 (Int.mul_nonneg (by omega : (0 : Int) ≤ 8) hB_nn)
          have hL : 8 * cardFin B * convInd G f B x ^ 4 = 8 * convInd G f B x ^ 4 * cardFin B := by grind
          have hR : 8 * cardFin B * (cardFin B ^ 3 * finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0)) =
                    8 * cardFin B ^ 4 * finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0) := by grind
          rwa [hL, hR] at hm
        have h16 : (8 * cardFin B ^ 4) * finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0) +
                   8 * cardFin B ^ 4 * finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0) =
                   16 * cardFin B ^ 4 * finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0) := by grind
        omega
      have hc_nn : 0 ≤ 3 * ((k : Int) * (k : Int)) * (cardFin B) ^ k :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (int_sq_nonneg _)) (Int.pow_nonneg hB_nn)
      have hmul2 := Int.mul_le_mul_of_nonneg_left hvar4 hc_nn
      have hpow : 3 * ((k : Int) * (k : Int)) * (cardFin B) ^ k *
                  (16 * cardFin B ^ 4 * finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0)) =
                  48 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 4) *
                  finSum (fun b => if B b then f (G.sub x b) ^ 4 else 0) := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ]; grind
      rw [hpow] at hmul2
      exact Int.le_trans hp4 hmul2
    have hsum := finSum_le hx_bound
    rw [finSum_mul_left, finSum_mul_left, finSum_swap] at hsum
    have htrans : finSum (fun b => finSum (fun x => if B b then f (G.sub x b) ^ 4 else 0)) =
                  cardFin B * normL4Pow4 f := by
      have h1 : ∀ b, finSum (fun x => if B b then f (G.sub x b) ^ 4 else 0) =
                     (if B b then (1 : Int) else 0) * normL4Pow4 f := by
        intro b; cases B b
        · simp [finSum_const]
        · simp only [↓reduceIte, Int.one_mul]; unfold normL4Pow4
          exact finSum_translate_sub G b (fun y => f y ^ 4)
      rw [finSum_congr h1, finSum_mul_right]; rfl
    rw [htrans] at hsum
    have hR : 48 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 4) * (cardFin B * normL4Pow4 f) =
              cardFin B * (48 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 4) * normL4Pow4 f) := by grind
    rw [← finSum_mul_left] at hsum
    rwa [hR] at hsum

/-- Generic Croot–Sisask Tuple Pigeonhole:
    Given ANY subset `S ⊆ G`, a superset `U ⊆ G` containing `B + S` (`∀ b s, B b → S s → U (b + s)`),
    and a "good" tuple predicate `Good : (Fin k → Fin n) → Bool` containing at least half of `B^k`
    (`|B|^k ≤ 2 * tupleSum B k (fun t => if Good t then 1 else 0)`),
    there exists a FIXED tuple `u0 : Fin k → Fin n` such that the set
    `S0 := { s ∈ S | ∃ b ∈ B^k, Good b ∧ ∀ i, b i + s = u0 i }`
    satisfies the exact Croot–Sisask size bound:
    `2 * |U|^k * |S0| ≥ |S| * |B|^k`! -/
theorem croot_sisask_tuple_pigeonhole {n : Nat} (G : AbGroup n) (B S U : Fin n → Bool) (k : Nat)
    (hBS : ∀ b s, B b = true → S s = true → U (G.add b s) = true)
    (Good : (Fin k → Fin n) → Bool)
    (hgood : (cardFin B) ^ k ≤ 2 * tupleSum B k (fun t => if Good t then 1 else 0))
    (hU_pos : 0 < cardFin U) :
    ∃ u0 : Fin k → Fin n,
      let S0 : Fin n → Bool := fun s =>
        S s && (decide (∀ i : Fin k, B (G.sub (u0 i) s) = true) && Good (fun i => G.sub (u0 i) s))
      cardFin S * (cardFin B) ^ k ≤ 2 * (cardFin U) ^ k * cardFin S0 := by
  -- Define `hits u = ∑_{s ∈ S} [∀ i, B (u i - s) ∧ Good (u - s)]`!
  let hits : (Fin k → Fin n) → Int := fun u =>
    finSum (fun s => if S s && (decide (∀ i : Fin k, B (G.sub (u i) s) = true) && Good (fun i => G.sub (u i) s))
                     then 1 else 0)
  -- Step 1: Prove `tupleSum U k hits = |S| * tupleSum B k (fun t => if Good t then 1 else 0)`!
  have hdouble : tupleSum U k hits = cardFin S * tupleSum B k (fun t => if Good t then 1 else 0) := by
    dsimp only [hits]
    rw [tupleSum_swap_finSum]
    -- For each fixed `s` with `S s = true`, shift `u ↦ u - s` inside `tupleSum U k`!
    have hshift : ∀ s : Fin n, S s = true →
        tupleSum U k (fun u => if S s && (decide (∀ i : Fin k, B (G.sub (u i) s) = true) && Good (fun i => G.sub (u i) s)) then 1 else 0) =
        tupleSum B k (fun t => if Good t then 1 else 0) := by
      intro s hSs
      -- Generalize `Good` to any `F : (Fin k → Fin n) → Int` and prove by induction on `k`!
      have hgen : ∀ (m : Nat) (F : (Fin m → Fin n) → Int),
          tupleSum U m (fun u => if (∀ i : Fin m, B (G.sub (u i) s) = true) then F (fun i => G.sub (u i) s) else 0) =
          tupleSum B m F := by
        intro m
        induction m with
        | zero =>
          intro F; unfold tupleSum
          have hall : ∀ i : Fin 0, B (G.sub (Fin.elim0 i) s) = true := fun i => Fin.elim0 i
          dsimp only; rw [my_if_pos hall]
          congr 1; funext i; exact Fin.elim0 i
        | succ m ih =>
          intro F; unfold tupleSum
          -- Shift `u_m ↦ b + s` via `finSum_translate_add G s`!
          rw [← finSum_translate_add G s]
          refine finSum_congr (fun b => ?_)
          cases hBb : B b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases U (G.add b s)
            · rfl
            · simp only [↓reduceIte]
              have hz : ∀ rest : Fin m → Fin n,
                  (if (∀ i : Fin (m + 1), B (G.sub (if hi : i.val < m then rest ⟨i.val, hi⟩ else G.add b s) s) = true)
                   then F (fun i => G.sub (if hi : i.val < m then rest ⟨i.val, hi⟩ else G.add b s) s) else 0) = 0 := by
                intro rest
                have hnot : ¬ (∀ i : Fin (m + 1), B (G.sub (if hi : i.val < m then rest ⟨i.val, hi⟩ else G.add b s) s) = true) := by
                  intro hall
                  have hlast := hall ⟨m, by omega⟩
                  simp only [Nat.lt_irrefl, ↓reduceDIte, G.add_sub_cancel, hBb] at hlast
                  exact Bool.false_ne_true hlast
                simp [hnot]
              rw [tupleSum_congr U m _ _ hz, tupleSum_const, Int.mul_zero]
          | true =>
            have hUbs : U (G.add b s) = true := hBS b s hBb hSs
            simp only [hUbs, ↓reduceIte]
            have hcon : ∀ rest : Fin m → Fin n,
                (if (∀ i : Fin (m + 1), B (G.sub (if hi : i.val < m then rest ⟨i.val, hi⟩ else G.add b s) s) = true)
                 then F (fun i => G.sub (if hi : i.val < m then rest ⟨i.val, hi⟩ else G.add b s) s) else 0) =
                (if (∀ i : Fin m, B (G.sub (rest i) s) = true)
                 then F (fun i => if hi : i.val < m then G.sub (rest ⟨i.val, hi⟩) s else b) else 0) := by
              intro rest
              have hiff : (∀ i : Fin (m + 1), B (G.sub (if hi : i.val < m then rest ⟨i.val, hi⟩ else G.add b s) s) = true) ↔
                          (∀ i : Fin m, B (G.sub (rest i) s) = true) := by
                constructor
                · intro hall i
                  have := hall ⟨i.val, by omega⟩
                  simp only [i.isLt, ↓reduceDIte] at this; exact this
                · intro hall i
                  by_cases hi : i.val < m
                  · simp only [hi, ↓reduceDIte]; exact hall ⟨i.val, hi⟩
                  · simp only [hi, ↓reduceDIte, G.add_sub_cancel, hBb]
              by_cases hc : ∀ i : Fin m, B (G.sub (rest i) s) = true
              · have hc2 : ∀ i : Fin (m + 1), B (G.sub (if hi : i.val < m then rest ⟨i.val, hi⟩ else G.add b s) s) = true := hiff.mpr hc
                rw [my_if_pos hc2, my_if_pos hc]
                congr 1; funext i
                by_cases hi : i.val < m
                · simp only [hi, ↓reduceDIte]
                · simp only [hi, ↓reduceDIte, G.add_sub_cancel]
              · have hc2 : ¬ (∀ i : Fin (m + 1), B (G.sub (if hi : i.val < m then rest ⟨i.val, hi⟩ else G.add b s) s) = true) :=
                  fun h => hc (hiff.mp h)
                rw [my_if_neg hc2, my_if_neg hc]
            rw [tupleSum_congr U m _ _ hcon]
            exact ih (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b))
      have hcon0 : ∀ u : Fin k → Fin n,
          (if S s && (decide (∀ i : Fin k, B (G.sub (u i) s) = true) && Good (fun i => G.sub (u i) s)) then (1 : Int) else 0) =
          (if (∀ i : Fin k, B (G.sub (u i) s) = true) then (if Good (fun i => G.sub (u i) s) then 1 else 0) else 0) := by
        intro u
        by_cases h1 : ∀ i : Fin k, B (G.sub (u i) s) = true
        · rw [hSs, decide_eq_true h1, Bool.true_and, Bool.true_and, my_if_pos h1]
        · rw [hSs, decide_eq_false h1, Bool.false_and, Bool.and_false, my_if_neg h1]; rfl
      rw [tupleSum_congr U k _ _ hcon0]
      exact hgen k (fun t => if Good t then 1 else 0)
    have houter : ∀ s : Fin n,
        tupleSum U k (fun u => if S s && (decide (∀ i : Fin k, B (G.sub (u i) s) = true) && Good (fun i => G.sub (u i) s)) then 1 else 0) =
        (if S s then (1 : Int) else 0) * tupleSum B k (fun t => if Good t then 1 else 0) := by
      intro s
      cases hSs : S s with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
        rw [tupleSum_const, Int.mul_zero]
      | true =>
        simp only [↓reduceIte, Int.one_mul]
        have h := hshift s hSs
        rwa [hSs] at h
    rw [finSum_congr houter, finSum_mul_right]; rfl
  -- Step 2: Maximum over `U^k` ≥ average (`∃ u0, (cardFin U)^k * hits u0 ≥ tupleSum U k hits`)!
  have hmax : ∀ (m : Nat) (F : (Fin m → Fin n) → Int),
      ∃ u0 : Fin m → Fin n, tupleSum U m F ≤ (cardFin U) ^ m * F u0 := by
    intro m
    induction m with
    | zero =>
      intro F
      exact ⟨fun i => Fin.elim0 i, by unfold tupleSum; simp⟩
    | succ m ih =>
      intro F
      -- For each `b` with `U b = true`, pick `rest_b` maximizing the inner `m`-tuple sum, then pick best `b`!
      -- Prove via contradiction: if `∀ u, (cardFin U)^(m+1) * F u < tupleSum U (m+1) F`...
      -- Even simpler: direct `finSum` max lemma over `b ∈ U`!
      have hfin_max : ∀ (g : Fin n → Int), ∃ b0 : Fin n, U b0 = true ∧
          finSum (fun b => if U b then g b else 0) ≤ cardFin U * g b0 := by
        intro g
        apply Classical.byContradiction
        intro hno
        have hlt : ∀ b : Fin n, U b = true → cardFin U * g b < finSum (fun b' => if U b' then g b' else 0) := by
          intro b hUb
          have hnotle : ¬ (finSum (fun b' => if U b' then g b' else 0) ≤ cardFin U * g b) :=
            fun hle => hno ⟨b, hUb, hle⟩
          omega
        -- Sum `cardFin U * g b < S` over all `b ∈ U` (at least one since `cardFin U > 0`)!
        have hexU : ∃ b1 : Fin n, U b1 = true := by
          apply Classical.byContradiction; intro hnone
          have h0 : cardFin U = 0 := by
            unfold cardFin
            have hz : ∀ b, (if U b then (1 : Int) else 0) = 0 := fun b => by
              cases hUb : U b with
              | false => rfl
              | true => exact absurd ⟨b, hUb⟩ hnone
            rw [finSum_congr hz, finSum_const, Int.mul_zero]
          omega
        obtain ⟨b1, hUb1⟩ := hexU
        have hsum_lt : finSum (fun b => if U b then cardFin U * g b else 0) + 1 ≤
                       finSum (fun b => if U b then finSum (fun b' => if U b' then g b' else 0) else 0) := by
          have h1 : finSum (fun b => if U b then cardFin U * g b else 0) +
                    finSum (fun b => if b = b1 then (1 : Int) else 0) ≤
                    finSum (fun b => if U b then finSum (fun b' => if U b' then g b' else 0) else 0) := by
            rw [← finSum_add]
            refine finSum_le (fun b => ?_)
            by_cases hbb1 : b = b1
            · subst hbb1; simp only [hUb1, ↓reduceIte]; have := hlt b hUb1; omega
            · simp only [hbb1, ↓reduceIte, Int.add_zero]
              cases hUb : U b
              · simp
              · simp only [↓reduceIte]; have := hlt b hUb; omega
          rwa [finSum_ite_eq] at h1
        have hL : finSum (fun b => if U b then cardFin U * g b else 0) =
                  cardFin U * finSum (fun b => if U b then g b else 0) := by
          rw [← finSum_mul_left]; exact finSum_congr (fun b => by cases U b <;> simp)
        have hR : finSum (fun b => if U b then finSum (fun b' => if U b' then g b' else 0) else 0) =
                  cardFin U * finSum (fun b' => if U b' then g b' else 0) := by
          have hc : finSum (fun b => if U b then finSum (fun b' => if U b' then g b' else 0) else 0) =
                    finSum (fun b => (if U b then (1 : Int) else 0) * finSum (fun b' => if U b' then g b' else 0)) :=
            finSum_congr (fun b => by cases U b <;> simp)
          rw [hc, finSum_mul_right]; rfl
        rw [hL, hR] at hsum_lt; omega
      obtain ⟨b0, _, hb0⟩ := hfin_max (fun b => tupleSum U m (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b)))
      obtain ⟨rest0, hrest0⟩ := ih (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b0))
      refine ⟨fun i => if hi : i.val < m then rest0 ⟨i.val, hi⟩ else b0, ?_⟩
      unfold tupleSum
      have hmul := Int.mul_le_mul_of_nonneg_left hrest0 (by omega : 0 ≤ cardFin U)
      have hpow : cardFin U * ((cardFin U) ^ m * F (fun i => if hi : i.val < m then rest0 ⟨i.val, hi⟩ else b0)) =
                  (cardFin U) ^ (m + 1) * F (fun i => if hi : i.val < m then rest0 ⟨i.val, hi⟩ else b0) := by
        rw [Int.pow_succ]; grind
      rw [hpow] at hmul
      exact Int.le_trans hb0 hmul
  obtain ⟨u0, hu0⟩ := hmax k hits
  refine ⟨u0, ?_⟩
  have h1 : cardFin S * (cardFin B) ^ k ≤ 2 * (cardFin S * tupleSum B k (fun t => if Good t then 1 else 0)) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hgood (cardFin_nonneg S)
    have hr : cardFin S * (2 * tupleSum B k (fun t => if Good t then 1 else 0)) =
              2 * (cardFin S * tupleSum B k (fun t => if Good t then 1 else 0)) := by grind
    rwa [hr] at hmul
  rw [← hdouble] at h1
  have h2 := Int.mul_le_mul_of_nonneg_left hu0 (by omega : (0 : Int) ≤ 2)
  have hR : 2 * ((cardFin U) ^ k * hits u0) = 2 * (cardFin U) ^ k * hits u0 := by grind
  rw [hR] at h2
  exact Int.le_trans h1 h2

/-- **CROWN THEOREM 3a — Zero-Mathlib Combinatorial Croot–Sisask `L²` Almost-Periodicity (2010, *Annals*):**
    For ANY finite abelian group `G`, ANY `f : G → Int`, ANY subsets `B, S, U ⊆ G` with `B + S ⊆ U`,
    `|B| > 0`, `|U| > 0`, and ANY sample parameter `k ≥ 1`, there exists a LARGE subset `S0 ⊆ S` with
    `2 * |U|^k * |S0| ≥ |S| * |B|^k`
    such that EVERY shift `t = s1 - s2` (`s1, s2 ∈ S0`) is an `L²` almost-period of `f ∗ 1_B`:
    `k² * ∑_x ((f ∗ 1_B)(x + t) - (f ∗ 1_B)(x))² ≤ 8 * k * |B|² * ‖f‖₂²`! -/
theorem croot_sisask_almost_periodicity_L2 {n : Nat} (G : AbGroup n) (f : Fin n → Int)
    (B S U : Fin n → Bool) (k : Nat)
    (hBS : ∀ b s, B b = true → S s = true → U (G.add b s) = true)
    (hB_pos : 0 < cardFin B) (hU_pos : 0 < cardFin U) :
    ∃ S0 : Fin n → Bool,
      (∀ s, S0 s = true → S s = true) ∧
      cardFin S * (cardFin B) ^ k ≤ 2 * (cardFin U) ^ k * cardFin S0 ∧
      ∀ s1 s2 : Fin n, S0 s1 = true → S0 s2 = true →
        let t := G.sub s1 s2
        ((k : Int) * (k : Int)) *
          finSum (fun x => (convInd G f B (G.add x t) - convInd G f B x) *
                           (convInd G f B (G.add x t) - convInd G f B x)) ≤
        8 * (k : Int) * (cardFin B * cardFin B) * normL2Sq f := by
  let thresh : Int := 2 * (k : Int) * (cardFin B * cardFin B) * normL2Sq f
  let Good : (Fin k → Fin n) → Bool := fun tup =>
    decide (finSum (fun x => empErr G f B k tup x * empErr G f B k tup x) ≤ thresh)
  -- Markov: at least half of `B^k` satisfies `Good`!
  have hmarkov : (cardFin B) ^ k ≤ 2 * tupleSum B k (fun tup => if Good tup then 1 else 0) := by
    have hvar := croot_sisask_L2_variance_bound G f B k
    -- If `thresh = 0`, then `hvar` says the nonnegative sum is `≤ 0`, so EVERY tuple in `B^k` has `err = 0 ≤ 0`!
    by_cases hth0 : thresh = 0
    · have h0 : tupleSum B k (fun tup => finSum (fun x => empErr G f B k tup x * empErr G f B k tup x)) = 0 := by
        have hnn := tupleSum_nonneg B (k := k) (F := fun tup => finSum (fun x => empErr G f B k tup x * empErr G f B k tup x))
          (fun _ => finSum_nonneg (fun _ => int_sq_nonneg _))
        have hR : (k : Int) * (cardFin B) ^ (k + 2) * normL2Sq f = 0 := by
          have hpow : (cardFin B) ^ (k + 2) = (cardFin B) ^ k * (cardFin B * cardFin B) := by
            rw [Int.pow_succ, Int.pow_succ]; grind
          have h2 : 2 * ((k : Int) * (cardFin B) ^ (k + 2) * normL2Sq f) = (cardFin B) ^ k * thresh := by
            dsimp only [thresh]; rw [hpow]; grind
          rw [hth0, Int.mul_zero] at h2; omega
        omega
      -- Every `B`-tuple has `errSum = 0 ≤ thresh`!
      have hall : ∀ (m : Nat) (F : (Fin m → Fin n) → Int),
          (∀ t, 0 ≤ F t) → tupleSum B m F = 0 →
          tupleSum B m (fun t => if F t ≤ 0 then (1 : Int) else 0) = (cardFin B) ^ m := by
        intro m
        induction m with
        | zero =>
          intro F hnn hz; unfold tupleSum at hz ⊢
          have hle : F (fun i => Fin.elim0 i) ≤ 0 := by omega
          simp [hle]
        | succ m ih =>
          intro F hnn hz; unfold tupleSum at hz ⊢
          have hzero_b : ∀ b, B b = true →
              tupleSum B m (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b)) = 0 := by
            intro b hBb
            have hle : tupleSum B m (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b)) ≤
                       finSum (fun b' => if B b' then tupleSum B m (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b')) else 0) := by
              have h1 := finSum_le (f := fun b' => if b' = b then tupleSum B m (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b)) else 0)
                (g := fun b' => if B b' then tupleSum B m (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b')) else 0)
                (fun b' => by
                  by_cases heq : b' = b
                  · subst heq; simp [hBb]
                  · simp [heq]; cases B b'
                    · exact Int.le_refl 0
                    · simp only [↓reduceIte]; exact tupleSum_nonneg B (fun _ => hnn _))
              rwa [finSum_ite_eq] at h1
            have hnn' := tupleSum_nonneg B (k := m) (F := fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b)) (fun _ => hnn _)
            omega
          have hcon : finSum (fun b => if B b then tupleSum B m (fun rest => if F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b) ≤ 0 then 1 else 0) else 0) =
                      finSum (fun b => (if B b then (1 : Int) else 0) * (cardFin B) ^ m) := by
            refine finSum_congr (fun b => ?_)
            cases hBb : B b
            · simp
            · simp only [↓reduceIte, Int.one_mul]
              exact ih _ (fun _ => hnn _) (hzero_b b hBb)
          rw [hcon, finSum_mul_right]
          change cardFin B * (cardFin B) ^ m = (cardFin B) ^ (m + 1)
          rw [Int.pow_succ, Int.mul_comm]
      have heq := hall k (fun tup => finSum (fun x => empErr G f B k tup x * empErr G f B k tup x))
        (fun _ => finSum_nonneg (fun _ => int_sq_nonneg _)) h0
      have hconG : tupleSum B k (fun tup => if Good tup then (1 : Int) else 0) = (cardFin B) ^ k := by
        rw [← heq]
        refine tupleSum_congr B k _ _ (fun tup => ?_)
        have hG : Good tup = true ↔ finSum (fun x => empErr G f B k tup x * empErr G f B k tup x) ≤ 0 := by
          dsimp only [Good]; rw [decide_eq_true_eq, hth0]
        by_cases hle : finSum (fun x => empErr G f B k tup x * empErr G f B k tup x) ≤ 0
        · rw [my_if_pos (hG.mpr hle), my_if_pos hle]
        · rw [my_if_neg (fun h => hle (hG.mp h)), my_if_neg hle]
      rw [hconG]
      have hBk_nn : 0 ≤ (cardFin B) ^ k := Int.pow_nonneg (by omega)
      omega
    · have hth_pos : 0 < thresh := by
        have hnn : 0 ≤ thresh := by
          dsimp only [thresh]
          exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (int_sq_nonneg _))
            (finSum_nonneg (fun _ => int_sq_nonneg _))
        omega
      -- Every bad tuple contributes `≥ thresh` to `tupleSum`, so `thresh * (# bad) ≤ (thresh / 2) * |B|^k`!
      have hbad : thresh * ((cardFin B) ^ k - tupleSum B k (fun tup => if Good tup then 1 else 0)) ≤
                  tupleSum B k (fun tup => finSum (fun x => empErr G f B k tup x * empErr G f B k tup x)) := by
        have hsub : (cardFin B) ^ k - tupleSum B k (fun tup => if Good tup then 1 else 0) =
                    tupleSum B k (fun tup => if Good tup then 0 else 1) := by
          have hadd : tupleSum B k (fun tup => if Good tup then (1 : Int) else 0) +
                      tupleSum B k (fun tup => if Good tup then 0 else 1) = (cardFin B) ^ k := by
            rw [← tupleSum_add]
            have h1 : tupleSum B k (fun tup => (if Good tup then (1 : Int) else 0) + (if Good tup then 0 else 1)) =
                      tupleSum B k (fun _ => 1) :=
              tupleSum_congr B k _ _ (fun tup => by cases Good tup <;> rfl)
            rw [h1, tupleSum_const, Int.mul_one]
          omega
        rw [hsub, ← tupleSum_mul_left]
        refine tupleSum_le B k (fun tup => ?_)
        cases hGt : Good tup with
        | true => simp only [↓reduceIte, Int.mul_zero]; exact finSum_nonneg (fun _ => int_sq_nonneg _)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one]
          have hnot : ¬ (finSum (fun x => empErr G f B k tup x * empErr G f B k tup x) ≤ thresh) := by
            intro hle; exact Bool.false_ne_true (hGt.symm.trans (decide_eq_true hle))
          omega
      have hcomb := Int.le_trans hbad hvar
      have h2comb : 2 * (thresh * ((cardFin B) ^ k - tupleSum B k (fun tup => if Good tup then 1 else 0))) ≤
                    thresh * (cardFin B) ^ k := by
        have hR : 2 * ((k : Int) * (cardFin B) ^ (k + 2) * normL2Sq f) = thresh * (cardFin B) ^ k := by
          dsimp only [thresh]; rw [Int.pow_succ, Int.pow_succ]; grind
        omega
      have hcancel : thresh * (2 * ((cardFin B) ^ k - tupleSum B k (fun tup => if Good tup then 1 else 0))) ≤
                     thresh * (cardFin B) ^ k := by
        have hL : thresh * (2 * ((cardFin B) ^ k - tupleSum B k (fun tup => if Good tup then 1 else 0))) =
                  2 * (thresh * ((cardFin B) ^ k - tupleSum B k (fun tup => if Good tup then 1 else 0))) := by grind
        rwa [hL]
      have hfinal := Int.le_of_mul_le_mul_left hcancel hth_pos
      omega
  obtain ⟨u0, hS0_size⟩ := croot_sisask_tuple_pigeonhole G B S U k hBS Good hmarkov hU_pos
  let S0 : Fin n → Bool := fun s =>
    S s && (decide (∀ i : Fin k, B (G.sub (u0 i) s) = true) && Good (fun i => G.sub (u0 i) s))
  refine ⟨S0, fun s hs => ?_, hS0_size, fun s1 s2 hs1 hs2 => ?_⟩
  · dsimp only [S0] at hs; revert hs; cases S s <;> simp
  · -- Both `b1 = u0 - s1` and `b2 = u0 - s2` are `Good`, AND `coordSum f(x - b1) = coordSum f((x + s1 - s2) - b2)`!
    let b1 : Fin k → Fin n := fun i => G.sub (u0 i) s1
    let b2 : Fin k → Fin n := fun i => G.sub (u0 i) s2
    have hb1_good : finSum (fun x => empErr G f B k b1 x * empErr G f B k b1 x) ≤ thresh := by
      dsimp only [S0] at hs1
      have hG1 : Good b1 = true := by
        revert hs1; cases S s1 <;> cases decide (∀ i : Fin k, B (G.sub (u0 i) s1) = true) <;> simp [b1]
      exact of_decide_eq_true hG1
    have hb2_good : finSum (fun x => empErr G f B k b2 x * empErr G f B k b2 x) ≤ thresh := by
      dsimp only [S0] at hs2
      have hG2 : Good b2 = true := by
        revert hs2; cases S s2 <;> cases decide (∀ i : Fin k, B (G.sub (u0 i) s2) = true) <;> simp [b2]
      exact of_decide_eq_true hG2
    -- Key identity: `k * ((f ∗ 1_B)(x + t) - (f ∗ 1_B)(x)) = empErr b1 x - empErr b2 (x + t)`!
    let t := G.sub s1 s2
    have hcoord_eq : ∀ x : Fin n,
        coordSum (fun b => f (G.sub x b)) k b1 = coordSum (fun b => f (G.sub (G.add x t) b)) k b2 := by
      intro x
      have hsub_eq : ∀ i : Fin k, G.sub x (b1 i) = G.sub (G.add x t) (b2 i) := by
        intro i; dsimp only [b1, b2, t]
        apply G.add_right_cancel (c := u0 i)
        unfold AbGroup.sub
        rw [G.neg_add, G.neg_neg, G.neg_add, G.neg_neg]
        -- Both sides equal `x + s1`!
        have hL : G.add (G.add x (G.add (G.neg (u0 i)) s1)) (u0 i) = G.add x s1 := by
          rw [G.add_assoc x, G.add_assoc (G.neg (u0 i)), G.add_comm s1 (u0 i),
              ← G.add_assoc (G.neg (u0 i)) (u0 i), G.neg_add_cancel, G.zero_add]
        have hR : G.add (G.add (G.add x (G.add s1 (G.neg s2))) (G.add (G.neg (u0 i)) s2)) (u0 i) = G.add x s1 := by
          rw [G.add_assoc (G.add x _), G.add_assoc (G.neg (u0 i)), G.add_comm s2 (u0 i),
              ← G.add_assoc (G.neg (u0 i)) (u0 i), G.neg_add_cancel, G.zero_add,
              G.add_assoc x, G.add_assoc s1, G.neg_add_cancel, G.add_zero]
        rw [hL, hR]
      have hgen : ∀ (m : Nat) (u v : Fin m → Fin n),
          (∀ i, G.sub x (u i) = G.sub (G.add x t) (v i)) →
          coordSum (fun b => f (G.sub x b)) m u = coordSum (fun b => f (G.sub (G.add x t) b)) m v := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ih =>
          intro u v huv; unfold coordSum
          rw [ih _ _ (fun i => huv ⟨i.val, by omega⟩), huv ⟨m, by omega⟩]
      exact hgen k b1 b2 hsub_eq
    have hdiff_eq : ∀ x : Fin n,
        (k : Int) * (convInd G f B (G.add x t) - convInd G f B x) =
        empErr G f B k b1 x - empErr G f B k b2 (G.add x t) := by
      intro x; unfold empErr; rw [hcoord_eq x]; grind
    have hLHS : ((k : Int) * (k : Int)) *
                  finSum (fun x => (convInd G f B (G.add x t) - convInd G f B x) *
                                   (convInd G f B (G.add x t) - convInd G f B x)) =
                finSum (fun x => (empErr G f B k b1 x - empErr G f B k b2 (G.add x t)) *
                                 (empErr G f B k b1 x - empErr G f B k b2 (G.add x t))) := by
      rw [← finSum_mul_left]
      refine finSum_congr (fun x => ?_)
      rw [← hdiff_eq x]; grind
    dsimp only
    rw [hLHS]
    have htri : finSum (fun x => (empErr G f B k b1 x - empErr G f B k b2 (G.add x t)) *
                                 (empErr G f B k b1 x - empErr G f B k b2 (G.add x t))) ≤
                2 * finSum (fun x => empErr G f B k b1 x * empErr G f B k b1 x) +
                2 * finSum (fun x => empErr G f B k b2 (G.add x t) * empErr G f B k b2 (G.add x t)) := by
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      exact finSum_le (fun x => by
        have hnn := int_sq_nonneg (empErr G f B k b1 x + empErr G f B k b2 (G.add x t))
        have hid : 2 * (empErr G f B k b1 x * empErr G f B k b1 x) +
                   2 * (empErr G f B k b2 (G.add x t) * empErr G f B k b2 (G.add x t)) -
                   (empErr G f B k b1 x - empErr G f B k b2 (G.add x t)) *
                   (empErr G f B k b1 x - empErr G f B k b2 (G.add x t)) =
                   (empErr G f B k b1 x + empErr G f B k b2 (G.add x t)) *
                   (empErr G f B k b1 x + empErr G f B k b2 (G.add x t)) := by grind
        omega)
    rw [finSum_translate_add G t (fun y => empErr G f B k b2 y * empErr G f B k b2 y)] at htri
    dsimp only [thresh] at hb1_good hb2_good
    have h8 : 4 * (2 * (k : Int) * (cardFin B * cardFin B) * normL2Sq f) =
              8 * (k : Int) * (cardFin B * cardFin B) * normL2Sq f := by grind
    omega

/-- **CROWN THEOREM 3b — Zero-Mathlib Combinatorial Croot–Sisask `L⁴` Almost-Periodicity (2010, *Annals*):**
    For ANY finite abelian group `G`, ANY `f : G → Int`, ANY `B, S, U ⊆ G` with `B + S ⊆ U`,
    `|B| > 0`, `|U| > 0`, and ANY `k ≥ 1`, there exists a LARGE subset `S0 ⊆ S` with
    `2 * |U|^k * |S0| ≥ |S| * |B|^k`
    such that EVERY shift `t = s1 - s2` (`s1, s2 ∈ S0`) is an `L⁴` almost-period of `f ∗ 1_B`:
    `k⁴ * ∑_x ((f ∗ 1_B)(x + t) - (f ∗ 1_B)(x))⁴ ≤ 1536 * k² * |B|⁴ * ‖f‖₄⁴`! -/
theorem croot_sisask_almost_periodicity_L4 {n : Nat} (G : AbGroup n) (f : Fin n → Int)
    (B S U : Fin n → Bool) (k : Nat)
    (hBS : ∀ b s, B b = true → S s = true → U (G.add b s) = true)
    (hB_pos : 0 < cardFin B) (hU_pos : 0 < cardFin U) :
    ∃ S0 : Fin n → Bool,
      (∀ s, S0 s = true → S s = true) ∧
      cardFin S * (cardFin B) ^ k ≤ 2 * (cardFin U) ^ k * cardFin S0 ∧
      ∀ s1 s2 : Fin n, S0 s1 = true → S0 s2 = true →
        let t := G.sub s1 s2
        ((k : Int) ^ 4) * finSum (fun x => (convInd G f B (G.add x t) - convInd G f B x) ^ 4) ≤
        1536 * ((k : Int) * (k : Int)) * (cardFin B ^ 4) * normL4Pow4 f := by
  let thresh : Int := 96 * ((k : Int) * (k : Int)) * (cardFin B ^ 4) * normL4Pow4 f
  let Good : (Fin k → Fin n) → Bool := fun tup =>
    decide (finSum (fun x => empErr G f B k tup x ^ 4) ≤ thresh)
  have hmarkov : (cardFin B) ^ k ≤ 2 * tupleSum B k (fun tup => if Good tup then 1 else 0) := by
    have hvar := croot_sisask_L4_variance_bound G f B k
    by_cases hth0 : thresh = 0
    · have h0 : tupleSum B k (fun tup => finSum (fun x => empErr G f B k tup x ^ 4)) = 0 := by
        have hnn := tupleSum_nonneg B (k := k) (F := fun tup => finSum (fun x => empErr G f B k tup x ^ 4))
          (fun _ => finSum_nonneg (fun _ => int_pow4_nonneg _))
        have hR : 48 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 4) * normL4Pow4 f = 0 := by
          have hpow : (cardFin B) ^ (k + 4) = (cardFin B) ^ k * (cardFin B ^ 4) := by
            rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ]; grind
          have h2 : 2 * (48 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 4) * normL4Pow4 f) = (cardFin B) ^ k * thresh := by
            dsimp only [thresh]; rw [hpow]; grind
          rw [hth0, Int.mul_zero] at h2; omega
        omega
      have hall : ∀ (m : Nat) (F : (Fin m → Fin n) → Int),
          (∀ t, 0 ≤ F t) → tupleSum B m F = 0 →
          tupleSum B m (fun t => if F t ≤ 0 then (1 : Int) else 0) = (cardFin B) ^ m := by
        intro m
        induction m with
        | zero =>
          intro F _ hz; unfold tupleSum at hz ⊢
          have hle : F (fun i => Fin.elim0 i) ≤ 0 := by omega
          dsimp only; rw [my_if_pos hle, Int.pow_zero]
        | succ m ih =>
          intro F hnn hz; unfold tupleSum at hz ⊢
          have hzero_b : ∀ b, B b = true →
              tupleSum B m (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b)) = 0 := by
            intro b hBb
            have hle : tupleSum B m (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b)) ≤
                       finSum (fun b' => if B b' then tupleSum B m (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b')) else 0) := by
              have h1 := finSum_le (f := fun b' => if b' = b then tupleSum B m (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b)) else 0)
                (g := fun b' => if B b' then tupleSum B m (fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b')) else 0)
                (fun b' => by
                  by_cases heq : b' = b
                  · subst heq; simp [hBb]
                  · simp [heq]; cases B b'
                    · exact Int.le_refl 0
                    · simp only [↓reduceIte]; exact tupleSum_nonneg B (fun _ => hnn _))
              rwa [finSum_ite_eq] at h1
            have hnn' := tupleSum_nonneg B (k := m) (F := fun rest => F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b)) (fun _ => hnn _)
            omega
          have hcon : finSum (fun b => if B b then tupleSum B m (fun rest => if F (fun i => if hi : i.val < m then rest ⟨i.val, hi⟩ else b) ≤ 0 then 1 else 0) else 0) =
                      finSum (fun b => (if B b then (1 : Int) else 0) * (cardFin B) ^ m) := by
            refine finSum_congr (fun b => ?_)
            cases hBb : B b
            · simp
            · simp only [↓reduceIte, Int.one_mul]; exact ih _ (fun _ => hnn _) (hzero_b b hBb)
          rw [hcon, finSum_mul_right]; change cardFin B * (cardFin B) ^ m = (cardFin B) ^ (m + 1)
          rw [Int.pow_succ, Int.mul_comm]
      have heq := hall k (fun tup => finSum (fun x => empErr G f B k tup x ^ 4))
        (fun _ => finSum_nonneg (fun _ => int_pow4_nonneg _)) h0
      have hconG : tupleSum B k (fun tup => if Good tup then (1 : Int) else 0) = (cardFin B) ^ k := by
        rw [← heq]
        refine tupleSum_congr B k _ _ (fun tup => ?_)
        have hG : Good tup = true ↔ finSum (fun x => empErr G f B k tup x ^ 4) ≤ 0 := by
          dsimp only [Good]; rw [decide_eq_true_eq, hth0]
        by_cases hle : finSum (fun x => empErr G f B k tup x ^ 4) ≤ 0
        · rw [my_if_pos (hG.mpr hle), my_if_pos hle]
        · rw [my_if_neg (fun h => hle (hG.mp h)), my_if_neg hle]
      rw [hconG]
      have hBk_nn : 0 ≤ (cardFin B) ^ k := Int.pow_nonneg (by omega)
      omega
    · have hth_pos : 0 < thresh := by
        have hnn : 0 ≤ thresh := by
          dsimp only [thresh]
          exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (int_sq_nonneg _)) (Int.pow_nonneg (by omega)))
            (finSum_nonneg (fun _ => int_pow4_nonneg _))
        omega
      have hbad : thresh * ((cardFin B) ^ k - tupleSum B k (fun tup => if Good tup then 1 else 0)) ≤
                  tupleSum B k (fun tup => finSum (fun x => empErr G f B k tup x ^ 4)) := by
        have hsub : (cardFin B) ^ k - tupleSum B k (fun tup => if Good tup then 1 else 0) =
                    tupleSum B k (fun tup => if Good tup then 0 else 1) := by
          have hadd : tupleSum B k (fun tup => if Good tup then (1 : Int) else 0) +
                      tupleSum B k (fun tup => if Good tup then 0 else 1) = (cardFin B) ^ k := by
            rw [← tupleSum_add]
            have h1 : tupleSum B k (fun tup => (if Good tup then (1 : Int) else 0) + (if Good tup then 0 else 1)) =
                      tupleSum B k (fun _ => 1) :=
              tupleSum_congr B k _ _ (fun tup => by cases Good tup <;> rfl)
            rw [h1, tupleSum_const, Int.mul_one]
          omega
        rw [hsub, ← tupleSum_mul_left]
        refine tupleSum_le B k (fun tup => ?_)
        cases hGt : Good tup with
        | true => simp only [↓reduceIte, Int.mul_zero]; exact finSum_nonneg (fun _ => int_pow4_nonneg _)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one]
          have hnot : ¬ (finSum (fun x => empErr G f B k tup x ^ 4) ≤ thresh) := by
            intro hle; exact Bool.false_ne_true (hGt.symm.trans (decide_eq_true hle))
          omega
      have hcomb := Int.le_trans hbad hvar
      have hcancel : thresh * (2 * ((cardFin B) ^ k - tupleSum B k (fun tup => if Good tup then 1 else 0))) ≤
                     thresh * (cardFin B) ^ k := by
        have hR : 2 * (48 * ((k : Int) * (k : Int)) * (cardFin B) ^ (k + 4) * normL4Pow4 f) = thresh * (cardFin B) ^ k := by
          dsimp only [thresh]; rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ]; grind
        have hL : thresh * (2 * ((cardFin B) ^ k - tupleSum B k (fun tup => if Good tup then 1 else 0))) =
                  2 * (thresh * ((cardFin B) ^ k - tupleSum B k (fun tup => if Good tup then 1 else 0))) := by grind
        omega
      have hfinal := Int.le_of_mul_le_mul_left hcancel hth_pos
      omega
  obtain ⟨u0, hS0_size⟩ := croot_sisask_tuple_pigeonhole G B S U k hBS Good hmarkov hU_pos
  let S0 : Fin n → Bool := fun s =>
    S s && (decide (∀ i : Fin k, B (G.sub (u0 i) s) = true) && Good (fun i => G.sub (u0 i) s))
  refine ⟨S0, fun s hs => ?_, hS0_size, fun s1 s2 hs1 hs2 => ?_⟩
  · dsimp only [S0] at hs; revert hs; cases S s <;> simp
  · let b1 : Fin k → Fin n := fun i => G.sub (u0 i) s1
    let b2 : Fin k → Fin n := fun i => G.sub (u0 i) s2
    have hb1_good : finSum (fun x => empErr G f B k b1 x ^ 4) ≤ thresh := by
      dsimp only [S0] at hs1
      have hG1 : Good b1 = true := by
        revert hs1; cases S s1 <;> cases decide (∀ i : Fin k, B (G.sub (u0 i) s1) = true) <;> simp [b1]
      exact of_decide_eq_true hG1
    have hb2_good : finSum (fun x => empErr G f B k b2 x ^ 4) ≤ thresh := by
      dsimp only [S0] at hs2
      have hG2 : Good b2 = true := by
        revert hs2; cases S s2 <;> cases decide (∀ i : Fin k, B (G.sub (u0 i) s2) = true) <;> simp [b2]
      exact of_decide_eq_true hG2
    let t := G.sub s1 s2
    have hcoord_eq : ∀ x : Fin n,
        coordSum (fun b => f (G.sub x b)) k b1 = coordSum (fun b => f (G.sub (G.add x t) b)) k b2 := by
      intro x
      have hsub_eq : ∀ i : Fin k, G.sub x (b1 i) = G.sub (G.add x t) (b2 i) := by
        intro i; dsimp only [b1, b2, t]
        apply G.add_right_cancel (c := u0 i)
        unfold AbGroup.sub
        rw [G.neg_add, G.neg_neg, G.neg_add, G.neg_neg]
        have hL : G.add (G.add x (G.add (G.neg (u0 i)) s1)) (u0 i) = G.add x s1 := by
          rw [G.add_assoc x, G.add_assoc (G.neg (u0 i)), G.add_comm s1 (u0 i),
              ← G.add_assoc (G.neg (u0 i)) (u0 i), G.neg_add_cancel, G.zero_add]
        have hR : G.add (G.add (G.add x (G.add s1 (G.neg s2))) (G.add (G.neg (u0 i)) s2)) (u0 i) = G.add x s1 := by
          rw [G.add_assoc (G.add x _), G.add_assoc (G.neg (u0 i)), G.add_comm s2 (u0 i),
              ← G.add_assoc (G.neg (u0 i)) (u0 i), G.neg_add_cancel, G.zero_add,
              G.add_assoc x, G.add_assoc s1, G.neg_add_cancel, G.add_zero]
        rw [hL, hR]
      have hgen : ∀ (m : Nat) (u v : Fin m → Fin n),
          (∀ i, G.sub x (u i) = G.sub (G.add x t) (v i)) →
          coordSum (fun b => f (G.sub x b)) m u = coordSum (fun b => f (G.sub (G.add x t) b)) m v := by
        intro m; induction m with
        | zero => intro _ _ _; rfl
        | succ m ih => intro u v huv; unfold coordSum; rw [ih _ _ (fun i => huv ⟨i.val, by omega⟩), huv ⟨m, by omega⟩]
      exact hgen k b1 b2 hsub_eq
    have hdiff_eq : ∀ x : Fin n,
        (k : Int) * (convInd G f B (G.add x t) - convInd G f B x) =
        empErr G f B k b1 x - empErr G f B k b2 (G.add x t) := by
      intro x; unfold empErr; rw [hcoord_eq x]; grind
    have hLHS : ((k : Int) ^ 4) * finSum (fun x => (convInd G f B (G.add x t) - convInd G f B x) ^ 4) =
                finSum (fun x => (empErr G f B k b1 x - empErr G f B k b2 (G.add x t)) ^ 4) := by
      rw [← finSum_mul_left]
      refine finSum_congr (fun x => ?_)
      rw [← hdiff_eq x]; grind
    dsimp only
    rw [hLHS]
    have h4_tri : ∀ u v : Int, (u - v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
      intro u v
      have hnn : 0 ≤ (u + v) ^ 4 + 6 * ((u * u - v * v) * (u * u - v * v)) := by
        have h1 : 0 ≤ (u + v) ^ 4 := int_pow4_nonneg (u + v)
        have h3 : 0 ≤ (u * u - v * v) * (u * u - v * v) := int_sq_nonneg _
        omega
      have hid : 8 * u ^ 4 + 8 * v ^ 4 - (u - v) ^ 4 =
                 (u + v) ^ 4 + 6 * ((u * u - v * v) * (u * u - v * v)) := by grind
      omega
    have htri : finSum (fun x => (empErr G f B k b1 x - empErr G f B k b2 (G.add x t)) ^ 4) ≤
                8 * finSum (fun x => empErr G f B k b1 x ^ 4) +
                8 * finSum (fun x => empErr G f B k b2 (G.add x t) ^ 4) := by
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      exact finSum_le (fun x => h4_tri _ _)
    rw [finSum_translate_add G t (fun y => empErr G f B k b2 y ^ 4)] at htri
    dsimp only [thresh] at hb1_good hb2_good
    have h1536 : 16 * (96 * ((k : Int) * (k : Int)) * cardFin B ^ 4 * normL4Pow4 f) =
                 1536 * ((k : Int) * (k : Int)) * cardFin B ^ 4 * normL4Pow4 f := by grind
    omega

/-! ## Section 4: Crown Theorem 4 — Kelley–Meka Physical-Space All-Degree Positivity, `L^(2m)`-Sifting & Sharp Energy Variance -/

/-- Exact `k`-fold tuple sum of elements inside `AbGroup n`. -/
def tupleAdd {n : Nat} (G : AbGroup n) : (k : Nat) → (Fin k → Fin n) → Fin n
  | 0, _ => G.zero
  | k + 1, t => G.add (tupleAdd G k (fun i => t ⟨i.val, by omega⟩)) (t ⟨k, by omega⟩)

/-- **CROWN THEOREM 4a — Kelley–Meka Physical-Space All-Degree Positivity (`2023`, Lemma 2.5):**
    For EVERY finite abelian group `G`, EVERY subset `A ⊆ G`, EVERY function `g : G → Int`,
    and EVERY degree `k : Nat`, the `2k`-fold physical-space difference-convolution inner product
    `∑_{a ∈ A^k} ∑_{b ∈ A^k} (g ∘ g)((a_1 + ... + a_k) - (b_1 + ... + b_k))`
    equals an EXACT sum of squares `∑_{z ∈ G} (∑_{a ∈ A^k} g(z + a_1 + ... + a_k))² ≥ 0`! -/
theorem kelley_meka_physical_all_degree_positivity {n : Nat} (G : AbGroup n)
    (A : Fin n → Bool) (g : Fin n → Int) (k : Nat) :
    tupleSum A k (fun a => tupleSum A k (fun b =>
      finSum (fun z => g z * g (G.add z (G.sub (tupleAdd G k a) (tupleAdd G k b)))))) =
    finSum (fun z => tupleSum A k (fun a => g (G.add z (tupleAdd G k a))) *
                     tupleSum A k (fun b => g (G.add z (tupleAdd G k b)))) ∧
    0 ≤ tupleSum A k (fun a => tupleSum A k (fun b =>
      finSum (fun z => g z * g (G.add z (G.sub (tupleAdd G k a) (tupleAdd G k b)))))) := by
  have heq : tupleSum A k (fun a => tupleSum A k (fun b =>
               finSum (fun z => g z * g (G.add z (G.sub (tupleAdd G k a) (tupleAdd G k b)))))) =
             finSum (fun z => tupleSum A k (fun a => g (G.add z (tupleAdd G k a))) *
                              tupleSum A k (fun b => g (G.add z (tupleAdd G k b)))) := by
    -- For each `(a, b)`, translate `z ↦ z + tupleAdd b` inside `finSum`!
    have hshift : ∀ a b : Fin k → Fin n,
        finSum (fun z => g z * g (G.add z (G.sub (tupleAdd G k a) (tupleAdd G k b)))) =
        finSum (fun z => g (G.add z (tupleAdd G k b)) * g (G.add z (tupleAdd G k a))) := by
      intro a b
      rw [← finSum_translate_add G (tupleAdd G k b)]
      refine finSum_congr (fun z => ?_)
      congr 2
      unfold AbGroup.sub
      rw [G.add_assoc, G.add_comm (tupleAdd G k b), G.add_assoc (tupleAdd G k a),
          G.neg_add_cancel, G.add_zero]
    rw [tupleSum_congr A k _ _ (fun a => tupleSum_congr A k _ _ (fun b => hshift a b))]
    rw [tupleSum_congr A k _ _ (fun a => tupleSum_swap_finSum A k _), tupleSum_swap_finSum]
    refine finSum_congr (fun z => ?_)
    have hfac : ∀ a : Fin k → Fin n,
        tupleSum A k (fun b => g (G.add z (tupleAdd G k b)) * g (G.add z (tupleAdd G k a))) =
        g (G.add z (tupleAdd G k a)) * tupleSum A k (fun b => g (G.add z (tupleAdd G k b))) := by
      intro a
      rw [← tupleSum_mul_left]
      exact tupleSum_congr A k _ _ (fun b => Int.mul_comm _ _)
    rw [tupleSum_congr A k _ _ hfac]
    have hfac2 : tupleSum A k (fun a => g (G.add z (tupleAdd G k a)) * tupleSum A k (fun b => g (G.add z (tupleAdd G k b)))) =
                 tupleSum A k (fun b => g (G.add z (tupleAdd G k b))) * tupleSum A k (fun a => g (G.add z (tupleAdd G k a))) := by
      rw [← tupleSum_mul_left]
      exact tupleSum_congr A k _ _ (fun a => Int.mul_comm _ _)
    rw [hfac2, Int.mul_comm]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact finSum_nonneg (fun _ => int_sq_nonneg _)

/-- **CROWN THEOREM 4b — Kelley–Meka Physical-Space `L^(2m)`-Sifting Theorem (`2023`):**
    For EVERY finite abelian group `G` of order `n`, EVERY subsets `A, B ⊆ G`, EVERY `m ≥ 1`,
    and EVERY threshold parameters `C ≥ 0`, `Λ ≥ 2 * C^(2m)`:
    if the `2m`-th moment of the difference convolution `(1_A ∘ 1_B)` satisfies the boost
    `Λ * (|A| * |B|)^(2m) ≤ n^(2m - 1) * ∑_{x ∈ G} (1_A ∘ 1_B)(x)^(2m)`,
    then the superlevel shift set `T := { x ∈ G | C * |A| * |B| ≤ n * (1_A ∘ 1_B)(x) }`
    satisfies the exact quantitative sifting density bound
    `Λ * n * (|A| * |B|)^(2m) ≤ 2 * |T| * (n * |A|)^(2m)` (and symmetrically with `|B|`)! -/
theorem kelley_meka_physical_sifting_L2m {n : Nat} (G : AbGroup n) (A B : Fin n → Bool)
    (m : Nat) (C Lam : Int) (hm : 1 ≤ m) (hC : 0 ≤ C)
    (hLam : 2 * (C ^ (2 * m)) ≤ Lam)
    (hboost : Lam * ((cardFin A * cardFin B) ^ (2 * m)) ≤
              ((n : Int) ^ (2 * m - 1)) * finSum (fun x => diffConv G A B x ^ (2 * m))) :
    let T : Fin n → Bool := fun x => decide (C * cardFin A * cardFin B ≤ (n : Int) * diffConv G A B x)
    Lam * (n : Int) * ((cardFin A * cardFin B) ^ (2 * m)) ≤
    2 * cardFin T * (((n : Int) * cardFin A) ^ (2 * m)) := by
  intro T
  have hn_nn : (0 : Int) ≤ n := by omega
  have hA_nn : 0 ≤ cardFin A := cardFin_nonneg A
  have hB_nn : 0 ≤ cardFin B := cardFin_nonneg B
  -- Multiply `hboost` by `n` so LHS is `Lam * n * (|A|*|B|)^(2m)` and RHS is `∑_x (n * diffConv x)^(2m)`!
  have hstep1 : Lam * (n : Int) * ((cardFin A * cardFin B) ^ (2 * m)) ≤
                finSum (fun x => ((n : Int) * diffConv G A B x) ^ (2 * m)) := by
    have hm1 := Int.mul_le_mul_of_nonneg_left hboost hn_nn
    have hL : (n : Int) * (Lam * (cardFin A * cardFin B) ^ (2 * m)) =
              Lam * (n : Int) * (cardFin A * cardFin B) ^ (2 * m) := by grind
    have hR : (n : Int) * ((n : Int) ^ (2 * m - 1) * finSum (fun x => diffConv G A B x ^ (2 * m))) =
              finSum (fun x => ((n : Int) * diffConv G A B x) ^ (2 * m)) := by
      have hpow : (n : Int) * (n : Int) ^ (2 * m - 1) = (n : Int) ^ (2 * m) := by
        have h2m : 2 * m = (2 * m - 1) + 1 := by omega
        conv => rhs; rw [h2m, Int.pow_succ, Int.mul_comm]
      rw [← Int.mul_assoc, hpow, ← finSum_mul_left]
      exact finSum_congr (fun x => (@Int.mul_pow (n : Int) (diffConv G A B x) (2 * m)).symm)
    rwa [hL, hR] at hm1
  -- Pointwise bound: for `x ∈ T`, `diffConv x ≤ |A|`; for `x ∉ T`, `n * diffConv x ≤ C * |A| * |B|`!
  have hdiff_nn : ∀ x, 0 ≤ diffConv G A B x := fun x =>
    finSum_nonneg (fun y => by cases A y && B (G.add y x) <;> decide)
  have hdiff_le_A : ∀ x, diffConv G A B x ≤ cardFin A := fun x =>
    finSum_le (fun y => by cases A y <;> cases B (G.add y x) <;> decide)
  have hpow_mono : ∀ (a b : Int) (e : Nat), 0 ≤ a → a ≤ b → a ^ e ≤ b ^ e := by
    intro a b e ha hab
    induction e with
    | zero => rw [Int.pow_zero, Int.pow_zero]; exact Int.le_refl 1
    | succ e ih =>
      rw [Int.pow_succ, Int.pow_succ]
      exact Int.mul_le_mul ih hab ha (Int.pow_nonneg (Int.le_trans ha hab))
  have hsplit : finSum (fun x => ((n : Int) * diffConv G A B x) ^ (2 * m)) ≤
                cardFin T * (((n : Int) * cardFin A) ^ (2 * m)) +
                (n : Int) * ((C ^ (2 * m)) * ((cardFin A * cardFin B) ^ (2 * m))) := by
    have hpt : ∀ x : Fin n,
        ((n : Int) * diffConv G A B x) ^ (2 * m) ≤
        (if T x then (1 : Int) else 0) * (((n : Int) * cardFin A) ^ (2 * m)) +
        (C ^ (2 * m)) * ((cardFin A * cardFin B) ^ (2 * m)) := by
      intro x
      cases hTx : T x with
      | true =>
        simp only [↓reduceIte, Int.one_mul]
        have h1 : ((n : Int) * diffConv G A B x) ^ (2 * m) ≤ ((n : Int) * cardFin A) ^ (2 * m) :=
          hpow_mono _ _ (2 * m) (Int.mul_nonneg hn_nn (hdiff_nn x)) (Int.mul_le_mul_of_nonneg_left (hdiff_le_A x) hn_nn)
        have h2 : 0 ≤ C ^ (2 * m) * (cardFin A * cardFin B) ^ (2 * m) :=
          Int.mul_nonneg (Int.pow_nonneg hC) (Int.pow_nonneg (Int.mul_nonneg hA_nn hB_nn))
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add]
        have hlt : (n : Int) * diffConv G A B x ≤ C * (cardFin A * cardFin B) := by
          have hnot : ¬ (C * cardFin A * cardFin B ≤ (n : Int) * diffConv G A B x) := by
            intro hle; exact Bool.false_ne_true (hTx.symm.trans (decide_eq_true hle))
          have : C * cardFin A * cardFin B = C * (cardFin A * cardFin B) := Int.mul_assoc C _ _
          omega
        have h1 := hpow_mono _ _ (2 * m) (Int.mul_nonneg hn_nn (hdiff_nn x)) hlt
        rw [@Int.mul_pow C (cardFin A * cardFin B) (2 * m)] at h1
        exact h1
    have hsum := finSum_le hpt
    rw [finSum_add, finSum_mul_right, finSum_const] at hsum
    exact hsum
  -- Combine `hstep1`, `hsplit`, and `2 * C^(2m) ≤ Lam`:
  have hcomb := Int.le_trans hstep1 hsplit
  have h2C : 2 * ((n : Int) * (C ^ (2 * m) * (cardFin A * cardFin B) ^ (2 * m))) ≤
             Lam * (n : Int) * (cardFin A * cardFin B) ^ (2 * m) := by
    have hfac_nn : 0 ≤ (n : Int) * (cardFin A * cardFin B) ^ (2 * m) :=
      Int.mul_nonneg hn_nn (Int.pow_nonneg (Int.mul_nonneg hA_nn hB_nn))
    have hm := Int.mul_le_mul_of_nonneg_right hLam hfac_nn
    have hL : 2 * C ^ (2 * m) * ((n : Int) * (cardFin A * cardFin B) ^ (2 * m)) =
              2 * ((n : Int) * (C ^ (2 * m) * (cardFin A * cardFin B) ^ (2 * m))) := by grind
    have hR : Lam * ((n : Int) * (cardFin A * cardFin B) ^ (2 * m)) =
              Lam * (n : Int) * (cardFin A * cardFin B) ^ (2 * m) := by grind
    rwa [hL, hR] at hm
  rw [Int.mul_assoc 2 (cardFin T)]
  omega

/-- **CROWN THEOREM 4c — Sharp Physical-Space Additive-Energy Variance Lower Bound for 3-AP-Free Sets:**
    For ANY finite abelian group `G` of odd order (where `x ↦ x + x` has inverse `half : Fin n → Fin n`)
    and ANY 3-AP-free subset `A ⊆ G` (`∀ x y z ∈ A, x + z = y + y → x = y`), the additive energy
    `E(A, A) = ∑_{z ∈ G} (1_A ∗ 1_A)(z)²` obeys the EXACT sharp variance excess inequality:
    `|A| * (|A|² - n)² ≤ (n - |A|) * (n * E(A, A) - |A|⁴)`!
    (Achieves EXACT EQUALITY on the 9-cap in `F_3^3`: `9*(81-27)² = 26244 = 18*(27*297 - 6561)`!) -/
theorem kelley_meka_3ap_free_additive_energy_excess {n : Nat} (G : AbGroup n)
    (half : Fin n → Fin n) (hhalf : ∀ x, G.add (half x) (half x) = x)
    (A : Fin n → Bool)
    (hfree : ∀ x y z : Fin n, A x = true → A y = true → A z = true →
      G.add x z = G.add y y → x = y) :
    let repA : Fin n → Int := fun z => finSum (fun x => if A x && A (G.sub z x) then 1 else 0)
    let energyA : Int := finSum (fun z => repA z * repA z)
    cardFin A * ((cardFin A * cardFin A - (n : Int)) * (cardFin A * cardFin A - (n : Int))) ≤
    ((n : Int) - cardFin A) * ((n : Int) * energyA - (cardFin A ^ 4)) := by
  intro repA energyA
  -- First prove `half` is a bijection with inverse `dbl x = G.add x x`!
  let dbl : Fin n → Fin n := fun x => G.add x x
  have hdbl_half : ∀ x, dbl (half x) = x := hhalf
  have hhalf_inj : ∀ x y, half x = half y → x = y := fun x y h => by
    rw [← hhalf x, ← hhalf y, h]
  have hhalf_dbl : ∀ x, half (dbl x) = x := by
    intro x
    -- Wait: prove `dbl` is injective from `half` surjective? Actually `dbl` is surjective (`dbl (half y) = y`),
    -- and on finite `Fin n`, `dbl` injective ↔ `half (dbl x) = x`! Let's prove `∀ u, dbl u = G.zero → u = G.zero`?
    -- Wait: we only need `half (dbl x) = x` if we know `dbl` is injective (which follows from `half` being a right inverse on finite `Fin n`!).
    -- Let's prove `half (dbl x) = x` cleanly via `finSum_ite_eq`? Even easier:
    -- `∀ x, ∃ y, dbl y = x` (namely `y = half x`), and `dbl` is an endomorphism!
    -- Wait: for any finite `Fin n`, a surjection `dbl : Fin n → Fin n` is injective!
    -- Let's prove `fin_surj_inj`: if `∀ y, ∃ x, f x = y`, then `f` is injective!
    have hsurj_inj : ∀ (u v : Fin n), dbl u = dbl v → u = v := by
      -- Count fibers via `finSum`: `∑_y (∑_x [dbl x = y]) = n`, and each fiber has `≥ 1` (since `dbl (half y) = y`)!
      -- If `dbl u = dbl v` with `u ≠ v`, fiber of `dbl u` has `≥ 2`, so sum is `≥ n + 1 > n`, contradiction!
      intro u v huv
      by_cases heq : u = v
      · exact heq
      · exfalso
        have htot : finSum (fun y => finSum (fun x => if dbl x = y then (1 : Int) else 0)) = (n : Int) := by
          rw [finSum_swap]
          have h1 : ∀ x, finSum (fun y => if dbl x = y then (1 : Int) else 0) = 1 := fun x => by
            have hc : finSum (fun y => if dbl x = y then (1 : Int) else 0) =
                      finSum (fun y => if y = dbl x then (1 : Int) else 0) :=
              finSum_congr (fun y => by by_cases h : y = dbl x <;> simp [h, eq_comm])
            rw [hc, finSum_ite_eq]
          rw [finSum_congr h1, finSum_const, Int.mul_one]
        have hge1 : ∀ y : Fin n, 1 ≤ finSum (fun x => if dbl x = y then (1 : Int) else 0) := by
          intro y
          have hle := finSum_le (f := fun x => if x = half y then (1 : Int) else 0)
            (g := fun x => if dbl x = y then (1 : Int) else 0) (fun x => by
              by_cases hx : x = half y
              · subst hx; dsimp only [dbl]; rw [my_if_pos rfl, my_if_pos (hhalf y)]; exact Int.le_refl 1
              · simp [hx]; by_cases hd : dbl x = y <;> simp [hd])
          rwa [finSum_ite_eq] at hle
        have hge2 : 2 ≤ finSum (fun x => if dbl x = dbl u then (1 : Int) else 0) := by
          have hle := finSum_le (f := fun x => (if x = u then (1 : Int) else 0) + (if x = v then (1 : Int) else 0))
            (g := fun x => if dbl x = dbl u then (1 : Int) else 0) (fun x => by
              by_cases hxu : x = u
              · subst hxu; simp [heq]
              · by_cases hxv : x = v
                · subst hxv; simp [hxu, huv]
                · simp [hxu, hxv]; by_cases hd : dbl x = dbl u <;> simp [hd])
          rw [finSum_add, finSum_ite_eq, finSum_ite_eq] at hle
          exact hle
        have hsum_ge : (n : Int) + 1 ≤ finSum (fun y => finSum (fun x => if dbl x = y then (1 : Int) else 0)) := by
          have hle := finSum_le (f := fun y => (1 : Int) + (if y = dbl u then 1 else 0))
            (g := fun y => finSum (fun x => if dbl x = y then (1 : Int) else 0)) (fun y => by
              by_cases hy : y = dbl u
              · subst hy; simp [hge2]
              · simp [hy, hge1 y])
          rw [finSum_add, finSum_const, Int.mul_one, finSum_ite_eq] at hle
          exact hle
        omega
    exact hsurj_inj (half (dbl x)) x (hdbl_half (dbl x))
  -- Define balanced function `fA(y) = n * 1_A(y) - |A|` and centered convolution `c(z) = n * repA(z) - |A|^2`!
  let fA : Fin n → Int := fun y => (if A y then (n : Int) else 0) - cardFin A
  let c : Fin n → Int := fun z => (n : Int) * repA z - cardFin A * cardFin A
  -- 1. `∑_y fA(y) = 0` and `∑_y fA(y)^2 = n * |A| * (n - |A|)`!
  have hfA_sum0 : finSum fA = 0 := by
    dsimp only [fA]
    have h1 : finSum (fun y => (if A y then (n : Int) else 0) - cardFin A) =
              finSum (fun y => (n : Int) * (if A y then (1 : Int) else 0) - cardFin A) :=
      finSum_congr (fun y => by cases A y <;> simp)
    rw [h1, finSum_sub, finSum_mul_left, finSum_const]
    change (n : Int) * cardFin A - (n : Int) * cardFin A = 0; omega
  have hfA_L2 : finSum (fun y => fA y * fA y) = (n : Int) * cardFin A * ((n : Int) - cardFin A) := by
    dsimp only [fA]
    have h1 : finSum (fun y => ((if A y then (n : Int) else 0) - cardFin A) *
                               ((if A y then (n : Int) else 0) - cardFin A)) =
              finSum (fun y => ((n : Int) * (n : Int) - 2 * (n : Int) * cardFin A) * (if A y then (1 : Int) else 0) +
                               cardFin A * cardFin A) :=
      finSum_congr (fun y => by cases A y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind)
    rw [h1, finSum_add, finSum_mul_left, finSum_const]
    change ((n : Int) * (n : Int) - 2 * (n : Int) * cardFin A) * cardFin A + (n : Int) * (cardFin A * cardFin A) = _
    grind
  -- 2. `∑_z repA(z) = |A|^2` and `∑_z c(z)^2 = n * (n * energyA - |A|^4)`!
  have hrep_sum : finSum repA = cardFin A * cardFin A := by
    dsimp only [repA]
    rw [finSum_swap]
    have h1 : ∀ x, finSum (fun z => if A x && A (G.sub z x) then (1 : Int) else 0) =
                   (if A x then (1 : Int) else 0) * cardFin A := by
      intro x; cases A x
      · simp [finSum_const]
      · simp only [Bool.true_and, ↓reduceIte, Int.one_mul]
        exact finSum_translate_sub G x (fun y => if A y then (1 : Int) else 0)
    rw [finSum_congr h1, finSum_mul_right]; rfl
  have hc_L2 : finSum (fun z => c z * c z) = (n : Int) * ((n : Int) * energyA - cardFin A ^ 4) := by
    dsimp only [c]
    have h1 : finSum (fun z => ((n : Int) * repA z - cardFin A * cardFin A) *
                               ((n : Int) * repA z - cardFin A * cardFin A)) =
              finSum (fun z => ((n : Int) * (n : Int)) * (repA z * repA z) -
                               (2 * (n : Int) * (cardFin A * cardFin A)) * repA z +
                               cardFin A ^ 4) :=
      finSum_congr (fun z => by grind)
    rw [h1, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, finSum_const, hrep_sum]
    change (n : Int) * (n : Int) * energyA - 2 * (n : Int) * (cardFin A * cardFin A) * (cardFin A * cardFin A) + (n : Int) * cardFin A ^ 4 = _
    grind
  -- 3. Exact inner product: `∑_z c(z) * fA(half z) = - n * |A| * (|A|^2 - n)`!
  have hinner : finSum (fun z => c z * fA (half z)) =
                -(n : Int) * cardFin A * (cardFin A * cardFin A - (n : Int)) := by
    dsimp only [c]
    have h1 : finSum (fun z => ((n : Int) * repA z - cardFin A * cardFin A) * fA (half z)) =
              (n : Int) * finSum (fun z => repA z * fA (half z)) -
              (cardFin A * cardFin A) * finSum (fun z => fA (half z)) := by
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_sub]
      exact finSum_congr (fun z => by grind)
    have hhalf_sum0 : finSum (fun z => fA (half z)) = 0 := by
      rw [finSum_bijective half dbl hdbl_half hhalf_dbl fA, hfA_sum0]
    rw [h1, hhalf_sum0, Int.mul_zero, Int.sub_zero]
    -- Evaluate `∑_z repA(z) * fA(half z) = n * |A| - |A|^3`!
    have hrep_fA : finSum (fun z => repA z * fA (half z)) =
                   (n : Int) * cardFin A - cardFin A * (cardFin A * cardFin A) := by
      have h2 : finSum (fun z => repA z * fA (half z)) =
                (n : Int) * finSum (fun z => repA z * (if A (half z) then (1 : Int) else 0)) -
                cardFin A * finSum repA := by
        dsimp only [fA]
        rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_sub]
        exact finSum_congr (fun z => by cases A (half z) <;> simp <;> grind)
      rw [h2, hrep_sum]
      congr 1; congr 1
      -- Show `∑_z repA(z) * 1_A(half z) = |A|` by 3-AP-freeness!
      dsimp only [repA]
      have h3 : finSum (fun z => finSum (fun x => if A x && A (G.sub z x) then (1 : Int) else 0) *
                                 (if A (half z) then (1 : Int) else 0)) =
                finSum (fun x => finSum (fun z => if A x && A (G.sub z x) && A (half z) then (1 : Int) else 0)) := by
        rw [← finSum_swap]
        refine finSum_congr (fun z => ?_)
        rw [← finSum_mul_right]
        exact finSum_congr (fun x => by cases A x <;> cases A (G.sub z x) <;> cases A (half z) <;> rfl)
      rw [h3]
      unfold cardFin
      refine finSum_congr (fun x => ?_)
      cases hAx : A x with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, finSum_const, Int.mul_zero]
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        -- Only `z = dbl x` can satisfy `A (G.sub z x) && A (half z)` because `A` is 3-AP-free!
        have huniq : ∀ z : Fin n,
            (if A (G.sub z x) && A (half z) then (1 : Int) else 0) = (if z = dbl x then 1 else 0) := by
          intro z
          by_cases hz : z = dbl x
          · subst hz; dsimp only [dbl]; rw [G.add_sub_cancel, hhalf_dbl x, hAx]; simp
          · simp only [hz, ↓reduceIte]
            cases h1' : A (G.sub z x) <;> cases h2' : A (half z)
            · rfl
            · rfl
            · rfl
            · exfalso
              have heq_ap : G.add x (G.sub z x) = G.add (half z) (half z) := by
                rw [G.add_comm, G.sub_add_cancel, hhalf z]
              have hxy := hfree x (half z) (G.sub z x) hAx h2' h1' heq_ap
              have hz_eq : z = dbl x := by dsimp only [dbl]; rw [hxy, hhalf z]
              exact hz hz_eq
        rw [finSum_congr huniq, finSum_ite_eq]
    rw [hrep_fA]; grind
  -- 4. Apply Cauchy–Schwarz to `c z` and `fA (half z)` and cancel `n^2 * |A|`!
  have hcs := finSum_cauchy_schwarz c (fun z => fA (half z))
  rw [hinner, hc_L2, finSum_bijective half dbl hdbl_half hhalf_dbl (fun y => fA y * fA y), hfA_L2] at hcs
  by_cases hA0 : cardFin A = 0
  · rw [hA0]; simp
    have henn : 0 ≤ energyA := finSum_nonneg (fun _ => int_sq_nonneg _)
    have hn_nn : (0 : Int) ≤ n := by omega
    exact Int.mul_nonneg hn_nn (Int.mul_nonneg hn_nn henn)
  · have hA_pos : 0 < cardFin A := by have := cardFin_nonneg A; omega
    have hn_pos : (0 : Int) < n := by have := G.pos; omega
    have hfac_pos : 0 < ((n : Int) * (n : Int)) * cardFin A := Int.mul_pos (Int.mul_pos hn_pos hn_pos) hA_pos
    have hL : (-(n : Int) * cardFin A * (cardFin A * cardFin A - (n : Int))) ^ 2 =
              ((n : Int) * (n : Int) * cardFin A) *
              (cardFin A * ((cardFin A * cardFin A - (n : Int)) * (cardFin A * cardFin A - (n : Int)))) := by
      rw [int_pow_two]; grind
    have hR : (n : Int) * ((n : Int) * energyA - cardFin A ^ 4) * ((n : Int) * cardFin A * ((n : Int) - cardFin A)) =
              ((n : Int) * (n : Int) * cardFin A) *
              (((n : Int) - cardFin A) * ((n : Int) * energyA - cardFin A ^ 4)) := by grind
    rw [hL, hR] at hcs
    exact Int.le_of_mul_le_mul_left hcs hfac_pos

end CrootSisaskKM
end Unexplored
