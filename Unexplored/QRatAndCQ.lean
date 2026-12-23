/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Zero-Mathlib exact ordered rational field `Q` (via Quotient on `Int × {d : Int // 0 < d}`)
and exact Gaussian rational field `CQ = Q[i]` with finite sums, Cauchy-Schwarz,
and geometric series identities — powering the zero-Mathlib quantitative integer Roth
proof and Croot-Sisask / Kelley-Meka modules.
-/

namespace Unexplored

/-- Raw fraction `num / den` with strictly positive integer denominator. -/
structure QRaw where
  num : Int
  den : Int
  den_pos : 0 < den

def QRaw.equiv (a b : QRaw) : Prop := a.num * b.den = b.num * a.den

theorem QRaw.equiv_refl (a : QRaw) : QRaw.equiv a a := rfl
theorem QRaw.equiv_symm {a b : QRaw} (h : QRaw.equiv a b) : QRaw.equiv b a := h.symm
theorem QRaw.equiv_trans {a b c : QRaw} (h1 : QRaw.equiv a b) (h2 : QRaw.equiv b c) :
    QRaw.equiv a c := by
  unfold QRaw.equiv at *
  have hb : b.den ≠ 0 := Int.ne_of_gt b.den_pos
  have h : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by grind
  exact Int.eq_of_mul_eq_mul_right hb h

instance qRawSetoid : Setoid QRaw where
  r := QRaw.equiv
  iseqv := ⟨QRaw.equiv_refl, QRaw.equiv_symm, QRaw.equiv_trans⟩

/-- Exact rational numbers `Q` without `Nat.gcd` normalization overhead. -/
def Q : Type := Quotient qRawSetoid

namespace Q

def mk (n d : Int) (hd : 0 < d) : Q := Quotient.mk qRawSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : Q := mk n 1 (by omega)
def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : Zero Q := ⟨ofInt 0⟩
instance : One Q := ⟨ofInt 1⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

theorem int_le_of_mul_pos_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  exact Classical.byContradiction fun hgt => by
    have hlt : b < a := by omega
    have := Int.mul_lt_mul_of_pos_right hlt hc
    omega

theorem int_pos_of_mul_pos_right {a c : Int} (hc : 0 < c) (h : 0 < a * c) : 0 < a := by
  exact Classical.byContradiction fun hle => by
    have hle' : a ≤ 0 := by omega
    have := Int.mul_nonpos_of_nonpos_of_nonneg hle' (Int.le_of_lt hc)
    omega

theorem int_neg_of_mul_neg_right {a c : Int} (hc : 0 < c) (h : a * c < 0) : a < 0 := by
  exact Classical.byContradiction fun hge => by
    have hge' : 0 ≤ a := by omega
    have := Int.mul_nonneg hge' (Int.le_of_lt hc)
    omega

def add : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => Quotient.mk qRawSetoid ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩)
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      change (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den) =
             (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den)
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      grind)

def neg : Q → Q :=
  Quotient.lift
    (fun a => Quotient.mk qRawSetoid ⟨-a.num, a.den, a.den_pos⟩)
    (by
      intro a₁ a₂ ha
      apply Quotient.sound
      change (-a₁.num) * a₂.den = (-a₂.num) * a₁.den
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      grind)

def sub (x y : Q) : Q := add x (neg y)

def mul : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => Quotient.mk qRawSetoid ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩)
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      change (a₁.num * b₁.num) * (a₂.den * b₂.den) =
             (a₂.num * b₂.num) * (a₁.den * b₁.den)
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      grind)

def inv : Q → Q :=
  Quotient.lift
    (fun a =>
      if hpos : 0 < a.num then Quotient.mk qRawSetoid ⟨a.den, a.num, hpos⟩
      else if hneg : a.num < 0 then Quotient.mk qRawSetoid ⟨-a.den, -a.num, by omega⟩
      else 0)
    (by
      intro a₁ a₂ ha
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      have hd1 := a₁.den_pos
      have hd2 := a₂.den_pos
      by_cases h1 : 0 < a₁.num
      · have h2 : 0 < a₂.num := int_pos_of_mul_pos_right hd1 (by rw [← ha]; exact Int.mul_pos h1 hd2)
        simp only [h1, h2, ↓reduceDIte]
        apply Quotient.sound
        change a₁.den * a₂.num = a₂.den * a₁.num
        grind
      · by_cases h1n : a₁.num < 0
        · have h2n : a₂.num < 0 := int_neg_of_mul_neg_right hd1 (by rw [← ha]; exact Int.mul_neg_of_neg_of_pos h1n hd2)
          have h2 : ¬ 0 < a₂.num := by omega
          simp only [h1, h1n, h2, h2n, ↓reduceDIte]
          apply Quotient.sound
          change (-a₁.den) * (-a₂.num) = (-a₂.den) * (-a₁.num)
          grind
        · have hz1 : a₁.num = 0 := by omega
          have hz2 : a₂.num = 0 := by
            rw [hz1, Int.zero_mul] at ha
            rcases Int.mul_eq_zero.mp ha.symm with h | h
            · exact h
            · omega
          simp only [hz1, hz2, Int.lt_irrefl, ↓reduceDIte])

def div (x y : Q) : Q := mul x (inv y)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

def pow (x : Q) : Nat → Q
  | 0 => 1
  | n + 1 => pow x n * x

instance : HPow Q Nat Q := ⟨pow⟩

def le : Q → Q → Prop :=
  Quotient.lift₂
    (fun a b => a.num * b.den ≤ b.num * a.den)
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      have hda1 := a₁.den_pos; have hdb1 := b₁.den_pos
      have hda2 := a₂.den_pos; have hdb2 := b₂.den_pos
      apply propext
      constructor
      · intro h
        have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hda2 hdb2))
        have eq1 : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by grind
        have eq2 : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by grind
        exact int_le_of_mul_pos_right (Int.mul_pos hda1 hdb1) (by omega)
      · intro h
        have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hda1 hdb1))
        have eq1 : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by grind
        have eq2 : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by grind
        exact int_le_of_mul_pos_right (Int.mul_pos hda2 hdb2) (by omega))

def lt (x y : Q) : Prop := le x y ∧ x ≠ y

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

-- Core ring & field laws
theorem add_comm (x y : Q) : x + y = y + x := by
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den); grind

theorem add_assoc (x y z : Q) : (x + y) + z = x + (y + z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound ?_)
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den); grind

theorem zero_add (x : Q) : (0 : Q) + x = x := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den); grind

theorem add_zero (x : Q) : x + (0 : Q) = x := by rw [add_comm, zero_add]

theorem neg_zero : -(0 : Q) = 0 := by
  apply Quotient.sound; change (-0) * 1 = 0 * 1; omega

theorem add_neg_cancel (x : Q) : x + (-x) = 0 := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change (a.num * a.den + (-a.num) * a.den) * 1 = 0 * (a.den * a.den); grind

theorem neg_add_cancel (x : Q) : (-x) + x = 0 := by rw [add_comm, add_neg_cancel]
theorem sub_eq_add_neg (x y : Q) : x - y = x + (-y) := rfl
theorem sub_self (x : Q) : x - x = 0 := add_neg_cancel x

theorem mul_comm (x y : Q) : x * y = y * x := by
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den); grind

theorem mul_assoc (x y z : Q) : (x * y) * z = x * (y * z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound ?_)
  change ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den); grind

theorem one_mul (x : Q) : (1 : Q) * x = x := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change (1 * a.num) * a.den = a.num * (1 * a.den); grind

theorem mul_one (x : Q) : x * (1 : Q) = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : Q) : (0 : Q) * x = 0 := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change (0 * a.num) * 1 = 0 * (1 * a.den); grind

theorem mul_zero (x : Q) : x * (0 : Q) = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (x y z : Q) : x * (y + z) = x * y + x * z := by
  refine Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound ?_)
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den)); grind

theorem right_distrib (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : Q) : (-x) * y = -(x * y) := by
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  change ((-a.num) * b.num) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den); grind

theorem mul_neg (x y : Q) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (x : Q) : -(-x) = x := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change (-(-a.num)) * a.den = a.num * a.den; grind

theorem neg_add (x y : Q) : -(x + y) = (-x) + (-y) := by
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  change (-(a.num * b.den + b.num * a.den)) * (a.den * b.den) =
         ((-a.num) * b.den + (-b.num) * a.den) * (a.den * b.den); grind

theorem mul_sub (x y z : Q) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : Q) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_inv_cancel {x : Q} (hx : x ≠ 0) : x * inv x = 1 := by
  revert hx
  refine Quotient.inductionOn x (fun a hx => ?_)
  have hne : a.num ≠ 0 := fun hz => hx (Quotient.sound (by change a.num * 1 = 0 * a.den; omega))
  by_cases hp : 0 < a.num
  · have hinv : inv (Quotient.mk qRawSetoid a) = Quotient.mk qRawSetoid ⟨a.den, a.num, hp⟩ := by
      change (if hpos : 0 < a.num then _ else _) = _; simp only [hp, ↓reduceDIte]; rfl
    change mul (Quotient.mk qRawSetoid a) (inv (Quotient.mk qRawSetoid a)) = 1
    rw [hinv]
    apply Quotient.sound
    change (a.num * a.den) * 1 = 1 * (a.den * a.num); grind
  · have hn : a.num < 0 := by omega
    have hinv : inv (Quotient.mk qRawSetoid a) = Quotient.mk qRawSetoid ⟨-a.den, -a.num, by omega⟩ := by
      change (if hpos : 0 < a.num then _ else _) = _; simp only [hp, hn, ↓reduceDIte]; rfl
    change mul (Quotient.mk qRawSetoid a) (inv (Quotient.mk qRawSetoid a)) = 1
    rw [hinv]
    apply Quotient.sound
    change (a.num * (-a.den)) * 1 = 1 * (a.den * (-a.num)); grind

theorem div_mul_cancel {x y : Q} (hy : y ≠ 0) : (x / y) * y = x := by
  change (x * inv y) * y = x
  rw [mul_assoc, mul_comm (inv y) y, mul_inv_cancel hy, mul_one]

theorem mul_div_cancel {x y : Q} (hy : y ≠ 0) : (x * y) / y = x := by
  change (x * y) * inv y = x
  rw [mul_assoc, mul_inv_cancel hy, mul_one]

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply Quotient.sound; change (a + b) * (1 * 1) = (a * 1 + b * 1) * 1; grind

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply Quotient.sound; change (a * b) * (1 * 1) = (a * b) * 1; grind

theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by
  apply Quotient.sound; change (-a) * 1 = (-a) * 1; rfl

theorem ofNat_add (a b : Nat) : ofNat (a + b) = ofNat a + ofNat b := by
  unfold ofNat; rw [Int.natCast_add, ofInt_add]

theorem ofNat_mul (a b : Nat) : ofNat (a * b) = ofNat a * ofNat b := by
  unfold ofNat; rw [Int.natCast_mul, ofInt_mul]

theorem ofNat_zero : ofNat 0 = (0 : Q) := rfl
theorem ofNat_one : ofNat 1 = (1 : Q) := rfl
theorem ofNat_two : ofNat 2 = (1 : Q) + 1 := by
  apply Quotient.sound; change 2 * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega

-- Order laws
theorem le_refl (x : Q) : x ≤ x := Quotient.inductionOn x (fun _ => Int.le_refl _)

theorem le_trans {x y z : Q} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  revert h1 h2
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_)
  change a.num * b.den ≤ b.num * a.den at h1
  change b.num * c.den ≤ c.num * b.den at h2
  change a.num * c.den ≤ c.num * a.den
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_pos)
  have e1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by grind
  have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by grind
  have e3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by grind
  exact int_le_of_mul_pos_right b.den_pos (by omega)

theorem le_antisymm {x y : Q} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  revert h1 h2
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => Quotient.sound ?_)
  change a.num * b.den ≤ b.num * a.den at h1
  change b.num * a.den ≤ a.num * b.den at h2
  change a.num * b.den = b.num * a.den; omega

theorem le_total (x y : Q) : x ≤ y ∨ y ≤ x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  change a.num * b.den ≤ b.num * a.den ∨ b.num * a.den ≤ a.num * b.den; omega

theorem lt_iff_not_le {x y : Q} : x < y ↔ ¬ (y ≤ x) := by
  constructor
  · intro ⟨hle, hne⟩ hyx; exact hne (le_antisymm hle hyx)
  · intro hn
    rcases le_total x y with h | h
    · exact ⟨h, fun heq => hn (heq ▸ le_refl x)⟩
    · exact absurd h hn

theorem le_of_lt {x y : Q} (h : x < y) : x ≤ y := h.1
theorem lt_of_le_of_lt {x y z : Q} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩
theorem lt_of_lt_of_le {x y z : Q} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩
theorem lt_trans {x y z : Q} (h1 : x < y) (h2 : y < z) : x < z := lt_of_lt_of_le h1 h2.1

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  revert h1 h2
  refine Quotient.inductionOn₂ a b (fun a b => Quotient.inductionOn₂ c d (fun c d h1 h2 => ?_))
  change a.num * b.den ≤ b.num * a.den at h1
  change c.num * d.den ≤ d.num * c.den at h2
  change (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
         (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos c.den_pos d.den_pos))
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos a.den_pos b.den_pos))
  have e1 : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
            (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by grind
  have e2 : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
            (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) := by grind
  omega

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := add_le_add (le_refl c) h
theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := add_le_add h (le_refl c)

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  revert h
  refine Quotient.inductionOn₂ a b (fun a b h => ?_)
  change a.num * b.den ≤ b.num * a.den at h
  change (-b.num) * a.den ≤ (-a.num) * b.den
  have e1 : (-b.num) * a.den = -(b.num * a.den) := by grind
  have e2 : (-a.num) * b.den = -(a.num * b.den) := by grind
  omega

theorem sub_nonneg {a b : Q} : (0 : Q) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h2 := add_le_add_right h b
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h2
    exact h2
  · intro h
    have h2 := add_le_add_right h (-b)
    rw [add_neg_cancel] at h2
    exact h2

theorem mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  revert ha hb
  refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_)
  change 0 * a.den ≤ a.num * 1 at ha
  change 0 * b.den ≤ b.num * 1 at hb
  change 0 * (a.den * b.den) ≤ (a.num * b.num) * 1
  have := Int.mul_nonneg (by omega : 0 ≤ a.num) (by omega : 0 ≤ b.num)
  omega

theorem mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b := by
  revert ha hb
  refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_)
  have ha1 : 0 < a.num := by
    have h1 := ha.1; change 0 * a.den ≤ a.num * 1 at h1
    have hne : a.num ≠ 0 := fun hz => ha.2 (Quotient.sound (by change 0 * a.den = a.num * 1; omega))
    omega
  have hb1 : 0 < b.num := by
    have h1 := hb.1; change 0 * b.den ≤ b.num * 1 at h1
    have hne : b.num ≠ 0 := fun hz => hb.2 (Quotient.sound (by change 0 * b.den = b.num * 1; omega))
    omega
  have hp := Int.mul_pos ha1 hb1
  refine ⟨by change 0 * (a.den * b.den) ≤ (a.num * b.num) * 1; omega, fun heq => ?_⟩
  have h0 := Quotient.exact heq; change 0 * (a.den * b.den) = (a.num * b.num) * 1 at h0; omega

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : c * a ≤ c * b := by
  rw [← sub_nonneg, ← mul_sub]; exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) (hc : (0 : Q) ≤ c) (hb : (0 : Q) ≤ b) :
    a * c ≤ b * d := le_trans (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem inv_pos {a : Q} (ha : (0 : Q) < a) : (0 : Q) < inv a := by
  rw [lt_iff_not_le]
  intro hle
  have h1 : (0 : Q) ≤ -inv a := by have := neg_le_neg hle; rwa [neg_zero] at this
  have hprod : (0 : Q) ≤ a * (-inv a) := mul_nonneg (le_of_lt ha) h1
  rw [mul_neg, mul_inv_cancel (Ne.symm ha.2)] at hprod
  change 0 * 1 ≤ (-1) * 1 at hprod; omega

theorem div_le_div_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem le_div_iff {a b c : Q} (hc : (0 : Q) < c) : a ≤ b / c ↔ a * c ≤ b :=
  ⟨fun h => by have h2 := mul_le_mul_of_nonneg_right h (le_of_lt hc); rwa [div_mul_cancel (Ne.symm hc.2)] at h2,
   fun h => by have h2 := div_le_div_of_nonneg_right h hc; rwa [mul_div_cancel (Ne.symm hc.2)] at h2⟩

theorem div_le_iff {a b c : Q} (hc : (0 : Q) < c) : a / c ≤ b ↔ a ≤ b * c :=
  ⟨fun h => by have h2 := mul_le_mul_of_nonneg_right h (le_of_lt hc); rwa [div_mul_cancel (Ne.symm hc.2)] at h2,
   fun h => by have h2 := div_le_div_of_nonneg_right h hc; rwa [mul_div_cancel (Ne.symm hc.2)] at h2⟩

theorem sq_nonneg (x : Q) : (0 : Q) ≤ x * x := by
  rcases le_total (0 : Q) x with h | h
  · exact mul_nonneg h h
  · have hn : (0 : Q) ≤ -x := by have := neg_le_neg h; rwa [neg_zero] at this
    have := mul_nonneg hn hn; rwa [neg_mul, mul_neg, neg_neg] at this

theorem sub_sq (x y : Q) : (x - y) * (x - y) = x * x + y * y + -(ofNat 2 * (x * y)) := by
  rw [ofNat_two]
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  change ((a.num * b.den + (-b.num) * a.den) * (a.num * b.den + (-b.num) * a.den)) *
         (((a.den * a.den) * (b.den * b.den)) * ((1 * 1) * (a.den * b.den))) =
         (((a.num * a.num) * (b.den * b.den) + (b.num * b.num) * (a.den * a.den)) * ((1 * 1) * (a.den * b.den)) +
          (-((1 * 1 + 1 * 1) * (a.num * b.num))) * ((a.den * a.den) * (b.den * b.den))) *
         ((a.den * b.den) * (a.den * b.den))
  grind

theorem add_sq (x y : Q) : (x + y) * (x + y) = x * x + y * y + ofNat 2 * (x * y) := by
  rw [ofNat_two]
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  change ((a.num * b.den + b.num * a.den) * (a.num * b.den + b.num * a.den)) *
         (((a.den * a.den) * (b.den * b.den)) * ((1 * 1) * (a.den * b.den))) =
         (((a.num * a.num) * (b.den * b.den) + (b.num * b.num) * (a.den * a.den)) * ((1 * 1) * (a.den * b.den)) +
          ((1 * 1 + 1 * 1) * (a.num * b.num)) * ((a.den * a.den) * (b.den * b.den))) *
         ((a.den * b.den) * (a.den * b.den))
  grind

theorem two_mul_le_sq_add_sq (x y : Q) : ofNat 2 * (x * y) ≤ x * x + y * y := by
  have h := sq_nonneg (x - y)
  rw [sub_sq, ← sub_eq_add_neg] at h
  exact sub_nonneg.mp h

theorem ofNat_le_ofNat {a b : Nat} (h : a ≤ b) : ofNat a ≤ ofNat b := by
  change (a : Int) * 1 ≤ (b : Int) * 1; omega

theorem ofNat_lt_ofNat {a b : Nat} (h : a < b) : ofNat a < ofNat b := by
  refine ⟨ofNat_le_ofNat (Nat.le_of_lt h), fun heq => ?_⟩
  have hraw := Quotient.exact heq; change (a : Int) * 1 = (b : Int) * 1 at hraw; omega

theorem ofNat_nonneg (a : Nat) : (0 : Q) ≤ ofNat a := ofNat_le_ofNat (Nat.zero_le a)
theorem ofNat_pos {a : Nat} (h : 0 < a) : (0 : Q) < ofNat a := ofNat_lt_ofNat h

theorem pow_zero (x : Q) : x ^ (0 : Nat) = 1 := rfl
theorem pow_succ (x : Q) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : Q) : x ^ (1 : Nat) = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : Q) : x ^ (2 : Nat) = x * x := by rw [pow_succ, pow_one]

theorem pow_nonneg {x : Q} (hx : (0 : Q) ≤ x) : ∀ n : Nat, (0 : Q) ≤ x ^ n
  | 0 => ofNat_nonneg 1
  | n + 1 => mul_nonneg (pow_nonneg hx n) hx

theorem pow_pos {x : Q} (hx : (0 : Q) < x) : ∀ n : Nat, (0 : Q) < x ^ n
  | 0 => ofNat_pos (a := 1) (by omega)
  | n + 1 => mul_pos (pow_pos hx n) hx

theorem mul_pow (x y : Q) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y n, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (y ^ n) x y, mul_comm (y ^ n) x, mul_assoc]

-- Finite sums over `0 .. n-1`
def qSum : Nat → (Nat → Q) → Q
  | 0, _ => 0
  | n + 1, f => qSum n f + f n

theorem qSum_zero (f : Nat → Q) : qSum 0 f = 0 := rfl
theorem qSum_succ (n : Nat) (f : Nat → Q) : qSum (n + 1) f = qSum n f + f n := rfl

theorem qSum_congr {n : Nat} {f g : Nat → Q} (h : ∀ i, i < n → f i = g i) :
    qSum n f = qSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qSum_succ, qSum_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem qSum_add (n : Nat) (f g : Nat → Q) :
    qSum n (fun i => f i + g i) = qSum n f + qSum n g := by
  induction n with
  | zero => rw [qSum_zero, qSum_zero, qSum_zero, zero_add]
  | succ n ih =>
    rw [qSum_succ, qSum_succ, qSum_succ, ih, add_assoc, add_assoc]
    congr 1; rw [← add_assoc (qSum n g), add_comm (qSum n g) (f n), add_assoc]

theorem qSum_neg (n : Nat) (f : Nat → Q) :
    qSum n (fun i => -(f i)) = -(qSum n f) := by
  induction n with
  | zero => exact neg_zero.symm
  | succ n ih => rw [qSum_succ, qSum_succ, ih, neg_add]

theorem qSum_mul_left (n : Nat) (c : Q) (f : Nat → Q) :
    qSum n (fun i => c * f i) = c * qSum n f := by
  induction n with
  | zero => rw [qSum_zero, qSum_zero, mul_zero]
  | succ n ih => rw [qSum_succ, qSum_succ, ih, left_distrib]

theorem qSum_mul_right (n : Nat) (f : Nat → Q) (c : Q) :
    qSum n (fun i => f i * c) = qSum n f * c := by
  induction n with
  | zero => rw [qSum_zero, qSum_zero, zero_mul]
  | succ n ih => rw [qSum_succ, qSum_succ, ih, right_distrib]

theorem qSum_const (n : Nat) (c : Q) : qSum n (fun _ => c) = ofNat n * c := by
  induction n with
  | zero => rw [qSum_zero, ofNat_zero, zero_mul]
  | succ n ih => rw [qSum_succ, ih, ofNat_add, ofNat_one, right_distrib, one_mul]

theorem qSum_le_qSum {n : Nat} {f g : Nat → Q} (h : ∀ i, i < n → f i ≤ g i) :
    qSum n f ≤ qSum n g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => rw [qSum_succ, qSum_succ]; exact add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem qSum_nonneg {n : Nat} {f : Nat → Q} (h : ∀ i, i < n → (0 : Q) ≤ f i) :
    (0 : Q) ≤ qSum n f := by
  have h0 : qSum n (fun _ => (0 : Q)) = 0 := by rw [qSum_const, mul_zero]
  rw [← h0]; exact qSum_le_qSum h

theorem qSum_swap (m n : Nat) (f : Nat → Nat → Q) :
    qSum m (fun i => qSum n (fun j => f i j)) =
    qSum n (fun j => qSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [qSum_zero]; symm
    have h0 : qSum n (fun j => qSum 0 (fun i => f i j)) = qSum n (fun _ => (0 : Q)) :=
      qSum_congr (fun _ _ => rfl)
    rw [h0, qSum_const, mul_zero]
  | succ m ih =>
    rw [qSum_succ, ih, ← qSum_add]
    exact qSum_congr (fun j _ => (qSum_succ m (fun i => f i j)).symm)

/-- Exact finite-sum Cauchy-Schwarz in `Q`. -/
theorem cauchy_schwarz_q (n : Nat) (f g : Nat → Q) :
    (qSum n (fun i => f i * g i)) ^ (2 : Nat) ≤
    qSum n (fun i => (f i) ^ (2 : Nat)) * qSum n (fun i => (g i) ^ (2 : Nat)) := by
  have hnn : (0 : Q) ≤ qSum n (fun i => qSum n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) :=
    qSum_nonneg (fun _ _ => qSum_nonneg (fun _ _ => sq_nonneg _))
  have hsum :
      qSum n (fun i => qSum n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
      ofNat 2 * (qSum n (fun i => (f i) ^ (2 : Nat)) * qSum n (fun i => (g i) ^ (2 : Nat)) -
                 (qSum n (fun i => f i * g i)) ^ (2 : Nat)) := by
    have h1 : qSum n (fun i => qSum n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
              qSum n (fun i => qSum n (fun j => (f i) ^ (2 : Nat) * (g j) ^ (2 : Nat) +
                                                (f j) ^ (2 : Nat) * (g i) ^ (2 : Nat) +
                                                -(ofNat 2 * ((f i * g i) * (f j * g j))))) := by
      refine qSum_congr (fun i _ => qSum_congr (fun j _ => ?_))
      rw [sub_sq]
      have p1 : (f i * g j) * (f i * g j) = (f i) ^ (2 : Nat) * (g j) ^ (2 : Nat) := by
        rw [pow_two, pow_two, mul_assoc, ← mul_assoc (g j) (f i) (g j), mul_comm (g j) (f i), mul_assoc, ← mul_assoc]
      have p2 : (f j * g i) * (f j * g i) = (f j) ^ (2 : Nat) * (g i) ^ (2 : Nat) := by
        rw [pow_two, pow_two, mul_assoc, ← mul_assoc (g i) (f j) (g i), mul_comm (g i) (f j), mul_assoc, ← mul_assoc]
      have p3 : (f i * g j) * (f j * g i) = (f i * g i) * (f j * g j) := by
        rw [mul_assoc, ← mul_assoc (g j) (f j) (g i), mul_comm (g j) (f j), mul_assoc,
            mul_comm (g j) (g i), ← mul_assoc (f j) (g i) (g j), mul_comm (f j) (g i),
            ← mul_assoc (f i), ← mul_assoc (f i), mul_assoc (f i * g i)]
      rw [p1, p2, p3]
    rw [h1]; simp only [qSum_add]
    have s1 : qSum n (fun i => qSum n (fun j => (f i) ^ (2 : Nat) * (g j) ^ (2 : Nat))) =
              qSum n (fun i => (f i) ^ (2 : Nat)) * qSum n (fun j => (g j) ^ (2 : Nat)) :=
      calc _ = qSum n (fun i => (f i) ^ (2 : Nat) * qSum n (fun j => (g j) ^ (2 : Nat))) :=
               qSum_congr (fun i _ => qSum_mul_left n _ _)
           _ = _ := qSum_mul_right n _ _
    have s2 : qSum n (fun i => qSum n (fun j => (f j) ^ (2 : Nat) * (g i) ^ (2 : Nat))) =
              qSum n (fun i => (f i) ^ (2 : Nat)) * qSum n (fun j => (g j) ^ (2 : Nat)) := by
      rw [qSum_swap]
      exact calc _ = qSum n (fun j => (f j) ^ (2 : Nat) * qSum n (fun i => (g i) ^ (2 : Nat))) :=
                     qSum_congr (fun j _ => qSum_mul_left n _ _)
                 _ = _ := qSum_mul_right n _ _
    have s3 : qSum n (fun i => qSum n (fun j => -(ofNat 2 * ((f i * g i) * (f j * g j))))) =
              -(ofNat 2 * (qSum n (fun i => f i * g i)) ^ (2 : Nat)) :=
      calc _ = qSum n (fun i => -(qSum n (fun j => ofNat 2 * ((f i * g i) * (f j * g j))))) :=
               qSum_congr (fun i _ => qSum_neg n _)
           _ = -(qSum n (fun i => qSum n (fun j => ofNat 2 * ((f i * g i) * (f j * g j))))) := qSum_neg n _
           _ = -(qSum n (fun i => ofNat 2 * ((f i * g i) * qSum n (fun j => f j * g j)))) := by
               congr 1; exact qSum_congr (fun i _ => by rw [qSum_mul_left, qSum_mul_left])
           _ = -(ofNat 2 * (qSum n (fun i => f i * g i)) ^ (2 : Nat)) := by
               congr 1; rw [qSum_mul_left, qSum_mul_right, pow_two]
    rw [s1, s2, s3, mul_sub, sub_eq_add_neg]
    congr 1
    rw [ofNat_two, right_distrib, one_mul]
  rw [hsum] at hnn
  have h2pos : (0 : Q) < ofNat 2 := ofNat_pos (by omega)
  have hdiv := div_le_div_of_nonneg_right hnn h2pos
  have h0 : (0 : Q) / ofNat 2 = 0 := zero_mul _
  rw [h0, mul_comm (ofNat 2), mul_div_cancel (Ne.symm h2pos.2)] at hdiv
  exact sub_nonneg.mp hdiv

end Q

/-- Exact Gaussian rationals `CQ = Q[i]`. -/
structure CQ where
  re : Q
  im : Q

namespace CQ

def zero : CQ := ⟨0, 0⟩
def one : CQ := ⟨1, 0⟩
def I : CQ := ⟨0, 1⟩
def ofQ (x : Q) : CQ := ⟨x, 0⟩

def add (z w : CQ) : CQ := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : CQ) : CQ := ⟨-z.re, -z.im⟩
def sub (z w : CQ) : CQ := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : CQ) : CQ := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : CQ) : CQ := ⟨z.re, -z.im⟩
def normSq (z : CQ) : Q := z.re * z.re + z.im * z.im
def smul (c : Q) (z : CQ) : CQ := ⟨c * z.re, c * z.im⟩

instance : Zero CQ := ⟨zero⟩
instance : One CQ := ⟨one⟩
instance : Add CQ := ⟨add⟩
instance : Neg CQ := ⟨neg⟩
instance : Sub CQ := ⟨sub⟩
instance : Mul CQ := ⟨mul⟩

def pow (z : CQ) : Nat → CQ
  | 0 => 1
  | n + 1 => pow z n * z

instance : HPow CQ Nat CQ := ⟨pow⟩

theorem ext {z w : CQ} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; subst hre; subst him; rfl

theorem add_comm (z w : CQ) : z + w = w + z := ext (Q.add_comm _ _) (Q.add_comm _ _)
theorem add_assoc (a b c : CQ) : (a + b) + c = a + (b + c) := ext (Q.add_assoc _ _ _) (Q.add_assoc _ _ _)
theorem zero_add (z : CQ) : 0 + z = z := ext (Q.zero_add _) (Q.zero_add _)
theorem add_zero (z : CQ) : z + 0 = z := ext (Q.add_zero _) (Q.add_zero _)
theorem sub_eq_add_neg (z w : CQ) : z - w = z + (-w) := rfl

theorem mul_comm (z w : CQ) : z * w = w * z := by
  apply ext
  · change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [Q.mul_comm z.re w.re, Q.mul_comm z.im w.im]
  · change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [Q.mul_comm z.re w.im, Q.mul_comm z.im w.re, Q.add_comm]

theorem mul_assoc (a b c : CQ) : (a * b) * c = a * (b * c) := by
  apply ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [Q.sub_mul, Q.right_distrib, Q.mul_sub, Q.left_distrib]
    simp only [Q.mul_assoc, Q.sub_eq_add_neg, Q.neg_add]
    rw [Q.add_assoc, Q.add_assoc]; congr 1
    rw [← Q.add_assoc, Q.add_comm (-(a.im * (b.im * c.re))), Q.add_assoc]; congr 1; rw [Q.add_comm]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [Q.sub_mul, Q.right_distrib, Q.left_distrib, Q.mul_sub]
    simp only [Q.mul_assoc, Q.sub_eq_add_neg]
    rw [Q.add_assoc, Q.add_assoc]; congr 1
    rw [← Q.add_assoc, Q.add_comm (-(a.im * (b.im * c.im))), Q.add_assoc]; congr 1; rw [Q.add_comm]

theorem one_mul (z : CQ) : 1 * z = z := by
  apply ext
  · change 1 * z.re - 0 * z.im = z.re
    rw [Q.one_mul, Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  · change 1 * z.im + 0 * z.re = z.im
    rw [Q.one_mul, Q.zero_mul, Q.add_zero]

theorem mul_one (z : CQ) : z * 1 = z := by rw [mul_comm, one_mul]

theorem zero_mul (z : CQ) : 0 * z = 0 := by
  apply ext
  · change 0 * z.re - 0 * z.im = 0; rw [Q.zero_mul, Q.zero_mul, Q.sub_self]
  · change 0 * z.im + 0 * z.re = 0; rw [Q.zero_mul, Q.zero_mul, Q.add_zero]

theorem mul_zero (z : CQ) : z * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : CQ) : a * (b + c) = a * b + a * c := by
  apply ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
           (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [Q.left_distrib, Q.left_distrib]; simp only [Q.sub_eq_add_neg, Q.neg_add]
    rw [Q.add_assoc, Q.add_assoc]; congr 1
    rw [← Q.add_assoc (a.re * c.re), Q.add_comm (a.re * c.re), Q.add_assoc]
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
           (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [Q.left_distrib, Q.left_distrib, Q.add_assoc, Q.add_assoc]; congr 1
    rw [← Q.add_assoc (a.re * c.im), Q.add_comm (a.re * c.im), Q.add_assoc]

theorem right_distrib (a b c : CQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_sub (a b c : CQ) : a * (b - c) = a * b - a * c := by
  apply ext
  · change a.re * (b.re - c.re) - a.im * (b.im - c.im) =
           (a.re * b.re - a.im * b.im) - (a.re * c.re - a.im * c.im)
    rw [Q.mul_sub, Q.mul_sub]; simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    rw [Q.add_assoc, Q.add_assoc]; congr 1
    rw [← Q.add_assoc (-(a.re * c.re)), Q.add_comm (-(a.re * c.re)), Q.add_assoc]
  · change a.re * (b.im - c.im) + a.im * (b.re - c.re) =
           (a.re * b.im + a.im * b.re) - (a.re * c.im + a.im * c.re)
    rw [Q.mul_sub, Q.mul_sub]; simp only [Q.sub_eq_add_neg, Q.neg_add]
    rw [Q.add_assoc, Q.add_assoc]; congr 1
    rw [← Q.add_assoc (-(a.re * c.im)), Q.add_comm (-(a.re * c.im)), Q.add_assoc]

theorem sub_mul (a b c : CQ) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem conj_mul (u v : CQ) : conj (u * v) = conj u * conj v := by
  apply ext
  · change u.re * v.re - u.im * v.im = u.re * v.re - (-u.im) * (-v.im)
    rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
  · change -(u.re * v.im + u.im * v.re) = u.re * (-v.im) + (-u.im) * v.re
    rw [Q.neg_add, Q.mul_neg, Q.neg_mul]

theorem conj_conj (u : CQ) : conj (conj u) = u := by
  apply ext; rfl; change -(-u.im) = u.im; exact Q.neg_neg _

theorem normSq_nonneg (z : CQ) : (0 : Q) ≤ normSq z :=
  Q.add_le_add (Q.sq_nonneg z.re) (Q.sq_nonneg z.im)

theorem normSq_conj (z : CQ) : normSq (conj z) = normSq z := by
  unfold normSq conj; simp only; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]

theorem normSq_mul (z w : CQ) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  rw [Q.sub_sq, Q.add_sq]
  have heq : z.re * w.re * (z.im * w.im) = z.re * w.im * (z.im * w.re) := by
    rw [Q.mul_assoc, ← Q.mul_assoc w.re z.im w.im, Q.mul_comm w.re z.im, Q.mul_assoc,
        Q.mul_comm w.re w.im, ← Q.mul_assoc z.im w.im w.re, Q.mul_comm z.im w.im,
        ← Q.mul_assoc z.re, ← Q.mul_assoc z.re, Q.mul_assoc (z.re * w.im)]
  rw [heq]
  -- Cancel ±2*(z.re*w.im*(z.im*w.re)) and factor
  let A := z.re * w.re * (z.re * w.re)
  let B := z.im * w.im * (z.im * w.im)
  let C := z.re * w.im * (z.re * w.im)
  let D := z.im * w.re * (z.im * w.re)
  let T := Q.ofNat 2 * (z.re * w.im * (z.im * w.re))
  have hcancel : (A + B + -T) + (C + D + T) = (A + C) + (D + B) := by
    calc (A + B + -T) + (C + D + T)
        = (A + B) + (-T + ((C + D) + T)) := by rw [Q.add_assoc]
      _ = (A + B) + ((-T + T) + (C + D)) := by congr 1; rw [Q.add_comm (C + D) T, ← Q.add_assoc]
      _ = (A + B) + (C + D) := by rw [Q.neg_add_cancel, Q.zero_add]
      _ = A + (B + (C + D)) := by rw [Q.add_assoc]
      _ = A + (C + (D + B)) := by congr 1; rw [Q.add_comm B (C + D), Q.add_assoc, Q.add_comm D B]
      _ = (A + C) + (D + B) := by rw [← Q.add_assoc]
  rw [hcancel]
  have f1 : A = (z.re * z.re) * (w.re * w.re) := by
    dsimp only [A]; rw [Q.mul_assoc, ← Q.mul_assoc w.re z.re w.re, Q.mul_comm w.re z.re, Q.mul_assoc, ← Q.mul_assoc]
  have f2 : C = (z.re * z.re) * (w.im * w.im) := by
    dsimp only [C]; rw [Q.mul_assoc, ← Q.mul_assoc w.im z.re w.im, Q.mul_comm w.im z.re, Q.mul_assoc, ← Q.mul_assoc]
  have f3 : D = (z.im * z.im) * (w.re * w.re) := by
    dsimp only [D]; rw [Q.mul_assoc, ← Q.mul_assoc w.re z.im w.re, Q.mul_comm w.re z.im, Q.mul_assoc, ← Q.mul_assoc]
  have f4 : B = (z.im * z.im) * (w.im * w.im) := by
    dsimp only [B]; rw [Q.mul_assoc, ← Q.mul_assoc w.im z.im w.im, Q.mul_comm w.im z.im, Q.mul_assoc, ← Q.mul_assoc]
  rw [f1, f2, f3, f4, ← Q.left_distrib, ← Q.left_distrib, ← Q.right_distrib]

theorem pow_zero (z : CQ) : z ^ (0 : Nat) = 1 := rfl
theorem pow_succ (z : CQ) (n : Nat) : z ^ (n + 1) = z ^ n * z := rfl
theorem pow_one (z : CQ) : z ^ (1 : Nat) = z := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (z : CQ) (a b : Nat) : z ^ (a + b) = z ^ a * z ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ b ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (z : CQ) (a b : Nat) : z ^ (a * b) = (z ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ b ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem normSq_one : normSq (1 : CQ) = 1 := by
  unfold normSq; change (1 : Q) * 1 + 0 * 0 = 1; rw [Q.one_mul, Q.zero_mul, Q.add_zero]

theorem normSq_pow (z : CQ) : ∀ n : Nat, normSq (z ^ n) = (normSq z) ^ n
  | 0 => normSq_one
  | n + 1 => by rw [pow_succ, Q.pow_succ, normSq_mul, normSq_pow z n]

theorem normSq_ofQ (x : Q) : normSq (ofQ x) = x * x := by
  unfold normSq ofQ; simp only; rw [Q.zero_mul, Q.add_zero]

theorem sq_add_le (x y : Q) : (x + y) * (x + y) ≤ Q.ofNat 2 * (x * x) + Q.ofNat 2 * (y * y) := by
  rw [Q.add_sq]
  have hle := Q.add_le_add_left (Q.two_mul_le_sq_add_sq x y) (x * x + y * y)
  have hr : (x * x + y * y) + (x * x + y * y) = Q.ofNat 2 * (x * x) + Q.ofNat 2 * (y * y) := by
    rw [Q.ofNat_two, Q.right_distrib, Q.right_distrib, Q.one_mul, Q.one_mul]
    rw [Q.add_assoc, Q.add_assoc]; congr 1
    rw [← Q.add_assoc (y * y), Q.add_comm (y * y) (x * x), Q.add_assoc]
  rwa [hr] at hle

theorem normSq_add_le (z w : CQ) : normSq (z + w) ≤ Q.ofNat 2 * normSq z + Q.ofNat 2 * normSq w := by
  unfold normSq
  change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) ≤
         Q.ofNat 2 * (z.re * z.re + z.im * z.im) + Q.ofNat 2 * (w.re * w.re + w.im * w.im)
  have hsum := Q.add_le_add (sq_add_le z.re w.re) (sq_add_le z.im w.im)
  have hr : Q.ofNat 2 * (z.re * z.re) + Q.ofNat 2 * (w.re * w.re) +
            (Q.ofNat 2 * (z.im * z.im) + Q.ofNat 2 * (w.im * w.im)) =
            Q.ofNat 2 * (z.re * z.re + z.im * z.im) + Q.ofNat 2 * (w.re * w.re + w.im * w.im) := by
    rw [Q.left_distrib, Q.left_distrib, Q.add_assoc, Q.add_assoc]; congr 1
    rw [← Q.add_assoc (Q.ofNat 2 * (w.re * w.re)), Q.add_comm (Q.ofNat 2 * (w.re * w.re)), Q.add_assoc]
  rwa [hr] at hsum

-- Finite sums in `CQ`
def cqSum : Nat → (Nat → CQ) → CQ
  | 0, _ => 0
  | n + 1, f => cqSum n f + f n

theorem cqSum_zero (f : Nat → CQ) : cqSum 0 f = 0 := rfl
theorem cqSum_succ (n : Nat) (f : Nat → CQ) : cqSum (n + 1) f = cqSum n f + f n := rfl

theorem cqSum_re (n : Nat) (f : Nat → CQ) : (cqSum n f).re = Q.qSum n (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cqSum_succ, Q.qSum_succ]; change (cqSum n f).re + (f n).re = _; rw [ih]

theorem cqSum_im (n : Nat) (f : Nat → CQ) : (cqSum n f).im = Q.qSum n (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cqSum_succ, Q.qSum_succ]; change (cqSum n f).im + (f n).im = _; rw [ih]

theorem cqSum_congr {n : Nat} {f g : Nat → CQ} (h : ∀ i, i < n → f i = g i) :
    cqSum n f = cqSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cqSum_succ, cqSum_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem cqSum_add (n : Nat) (f g : Nat → CQ) :
    cqSum n (fun i => f i + g i) = cqSum n f + cqSum n g := by
  apply ext
  · rw [cqSum_re]; change Q.qSum n (fun i => (f i).re + (g i).re) = (cqSum n f).re + (cqSum n g).re
    rw [Q.qSum_add, cqSum_re, cqSum_re]
  · rw [cqSum_im]; change Q.qSum n (fun i => (f i).im + (g i).im) = (cqSum n f).im + (cqSum n g).im
    rw [Q.qSum_add, cqSum_im, cqSum_im]

theorem cqSum_mul_left (n : Nat) (c : CQ) (f : Nat → CQ) :
    cqSum n (fun i => c * f i) = c * cqSum n f := by
  induction n with
  | zero => rw [cqSum_zero, cqSum_zero, mul_zero]
  | succ n ih => rw [cqSum_succ, cqSum_succ, ih, left_distrib]

theorem cqSum_mul_right (n : Nat) (f : Nat → CQ) (c : CQ) :
    cqSum n (fun i => f i * c) = cqSum n f * c := by
  induction n with
  | zero => rw [cqSum_zero, cqSum_zero, zero_mul]
  | succ n ih => rw [cqSum_succ, cqSum_succ, ih, right_distrib]

theorem cqSum_swap (m n : Nat) (f : Nat → Nat → CQ) :
    cqSum m (fun i => cqSum n (fun j => f i j)) =
    cqSum n (fun j => cqSum m (fun i => f i j)) := by
  apply ext
  · rw [cqSum_re, cqSum_re]
    exact calc Q.qSum m (fun i => (cqSum n (fun j => f i j)).re)
        = Q.qSum m (fun i => Q.qSum n (fun j => (f i j).re)) := Q.qSum_congr (fun i _ => cqSum_re n _)
      _ = Q.qSum n (fun j => Q.qSum m (fun i => (f i j).re)) := Q.qSum_swap m n _
      _ = Q.qSum n (fun j => (cqSum m (fun i => f i j)).re) := Q.qSum_congr (fun j _ => (cqSum_re m _).symm)
  · rw [cqSum_im, cqSum_im]
    exact calc Q.qSum m (fun i => (cqSum n (fun j => f i j)).im)
        = Q.qSum m (fun i => Q.qSum n (fun j => (f i j).im)) := Q.qSum_congr (fun i _ => cqSum_im n _)
      _ = Q.qSum n (fun j => Q.qSum m (fun i => (f i j).im)) := Q.qSum_swap m n _
      _ = Q.qSum n (fun j => (cqSum m (fun i => f i j)).im) := Q.qSum_congr (fun j _ => (cqSum_im m _).symm)

/-- Exact geometric sum in `CQ`: `(1 - w) * ∑_{r=0}^{P-1} w^r = 1 - w^P`. -/
theorem geom_sum_cq (w : CQ) (P : Nat) :
    (1 - w) * cqSum P (fun r => w ^ r) = 1 - w ^ P := by
  induction P with
  | zero =>
    rw [cqSum_zero, pow_zero, mul_zero]
    apply ext
    · change (0 : Q) = 1 - 1; exact (Q.sub_self 1).symm
    · change (0 : Q) = 0 - 0; exact (Q.sub_self 0).symm
  | succ P ih =>
    rw [cqSum_succ, left_distrib, ih, pow_succ]
    have hmul : (1 - w) * (w ^ P) = w ^ P - w ^ P * w := by rw [mul_comm, mul_sub, mul_one]
    rw [hmul]
    apply ext
    · change (1 - (w ^ P).re) + ((w ^ P).re - (w ^ P * w).re) = 1 - (w ^ P * w).re
      simp only [Q.sub_eq_add_neg, Q.add_assoc]; congr 1
      rw [← Q.add_assoc (-(w ^ P).re), Q.neg_add_cancel, Q.zero_add]
    · change (0 - (w ^ P).im) + ((w ^ P).im - (w ^ P * w).im) = 0 - (w ^ P * w).im
      simp only [Q.sub_eq_add_neg, Q.add_assoc]; congr 1
      rw [← Q.add_assoc (-(w ^ P).im), Q.neg_add_cancel, Q.zero_add]

/-- Exact finite-sum Cauchy-Schwarz in `CQ`: `|∑_{i<n} f_i|² ≤ n * ∑_{i<n} |f_i|²`. -/
theorem normSq_cqSum_le (n : Nat) (f : Nat → CQ) :
    normSq (cqSum n f) ≤ Q.ofNat n * Q.qSum n (fun i => normSq (f i)) := by
  unfold normSq
  rw [cqSum_re, cqSum_im]
  have hre := Q.cauchy_schwarz_q n (fun _ => (1 : Q)) (fun i => (f i).re)
  have him := Q.cauchy_schwarz_q n (fun _ => (1 : Q)) (fun i => (f i).im)
  have h1 : Q.qSum n (fun _ => (1 : Q) ^ (2 : Nat)) = Q.ofNat n := by
    have hsq : ∀ i, i < n → (1 : Q) ^ (2 : Nat) = 1 := fun _ _ => by rw [Q.pow_two, Q.one_mul]
    rw [Q.qSum_congr hsq, Q.qSum_const, Q.mul_one]
  rw [h1] at hre him
  have hr1 : Q.qSum n (fun i => (1 : Q) * (f i).re) = Q.qSum n (fun i => (f i).re) :=
    Q.qSum_congr (fun _ _ => Q.one_mul _)
  have hi1 : Q.qSum n (fun i => (1 : Q) * (f i).im) = Q.qSum n (fun i => (f i).im) :=
    Q.qSum_congr (fun _ _ => Q.one_mul _)
  rw [hr1, Q.pow_two] at hre
  rw [hi1, Q.pow_two] at him
  have hsum := Q.add_le_add hre him
  rw [← Q.left_distrib, ← Q.qSum_add] at hsum
  have hcon : Q.qSum n (fun i => (f i).re ^ (2 : Nat) + (f i).im ^ (2 : Nat)) =
              Q.qSum n (fun i => (f i).re * (f i).re + (f i).im * (f i).im) :=
    Q.qSum_congr (fun _ _ => by rw [Q.pow_two, Q.pow_two])
  rwa [hcon] at hsum

/-- Exact Cauchy-Schwarz for products in `CQ`:
    `|∑_{i<n} f_i * g_i|² ≤ (∑_{i<n} |f_i|²) * (∑_{i<n} |g_i|²)`. -/
theorem cauchy_schwarz_cq (n : Nat) (f g : Nat → CQ) :
    normSq (cqSum n (fun i => f i * g i)) ≤
    Q.qSum n (fun i => normSq (f i)) * Q.qSum n (fun i => normSq (g i)) := by
  have hnn : (0 : Q) ≤ Q.qSum n (fun i => Q.qSum n (fun j => normSq (f i * conj (g j) - f j * conj (g i)))) :=
    Q.qSum_nonneg (fun _ _ => Q.qSum_nonneg (fun _ _ => normSq_nonneg _))
  have hsub : ∀ u v : CQ, normSq (u - v) = normSq u + normSq v + -(Q.ofNat 2 * (u.re * v.re + u.im * v.im)) := by
    intro u v
    unfold normSq
    change (u.re - v.re) * (u.re - v.re) + (u.im - v.im) * (u.im - v.im) = _
    rw [Q.sub_sq, Q.sub_sq, Q.left_distrib, Q.neg_add]
    let x1 := u.re * u.re; let x2 := v.re * v.re; let x3 := -(Q.ofNat 2 * (u.re * v.re))
    let y1 := u.im * u.im; let y2 := v.im * v.im; let y3 := -(Q.ofNat 2 * (u.im * v.im))
    calc (x1 + x2 + x3) + (y1 + y2 + y3)
        = x1 + ((x2 + x3) + (y1 + (y2 + y3))) := by rw [Q.add_assoc x1, Q.add_assoc x2, Q.add_assoc y1, Q.add_assoc x1, ← Q.add_assoc x2]
      _ = x1 + (y1 + ((x2 + x3) + (y2 + y3))) := by congr 1; rw [← Q.add_assoc, Q.add_comm (x2 + x3) y1, Q.add_assoc]
      _ = (x1 + y1) + ((x2 + y2) + (x3 + y3)) := by
          rw [← Q.add_assoc]; congr 1
          calc (x2 + x3) + (y2 + y3) = x2 + (x3 + (y2 + y3)) := Q.add_assoc _ _ _
            _ = x2 + (y2 + (x3 + y3)) := by congr 1; rw [← Q.add_assoc, Q.add_comm x3 y2, Q.add_assoc]
            _ = (x2 + y2) + (x3 + y3) := (Q.add_assoc _ _ _).symm
      _ = (x1 + y1) + (x2 + y2) + (x3 + y3) := (Q.add_assoc _ _ _).symm
  have hid : ∀ a b c d : CQ,
      normSq (a * conj d - c * conj b) =
      normSq a * normSq d + normSq c * normSq b +
      -(Q.ofNat 2 * ((a * b).re * (c * d).re + (a * b).im * (c * d).im)) := by
    intro a b c d
    rw [hsub, normSq_mul, normSq_mul, normSq_conj, normSq_conj]
    congr 2
    have hpair : ∀ u v : CQ, (u * conj v).re = u.re * v.re + u.im * v.im := by
      intro u v
      change u.re * v.re - u.im * (-v.im) = u.re * v.re + u.im * v.im
      rw [Q.mul_neg, Q.sub_eq_add_neg, Q.neg_neg]
    rw [← hpair (a * conj d) (c * conj b), ← hpair (a * b) (c * d), conj_mul, conj_mul, conj_conj]
    have heq : (a * conj d) * (conj c * b) = (a * b) * (conj c * conj d) := by
      rw [mul_assoc, ← mul_assoc (conj d), mul_comm (conj d) (conj c), mul_assoc (conj c),
          mul_comm (conj d) b, ← mul_assoc (conj c), mul_comm (conj c) b, ← mul_assoc a, ← mul_assoc a, mul_assoc (a * b)]
    rw [heq]
  have hsum :
      Q.qSum n (fun i => Q.qSum n (fun j => normSq (f i * conj (g j) - f j * conj (g i)))) =
      Q.ofNat 2 * (Q.qSum n (fun i => normSq (f i)) * Q.qSum n (fun i => normSq (g i)) -
                   normSq (cqSum n (fun i => f i * g i))) := by
    have h1 : Q.qSum n (fun i => Q.qSum n (fun j => normSq (f i * conj (g j) - f j * conj (g i)))) =
              Q.qSum n (fun i => Q.qSum n (fun j =>
                normSq (f i) * normSq (g j) + normSq (f j) * normSq (g i) +
                -(Q.ofNat 2 * ((f i * g i).re * (f j * g j).re + (f i * g i).im * (f j * g j).im)))) :=
      Q.qSum_congr (fun i _ => Q.qSum_congr (fun j _ => hid (f i) (g i) (f j) (g j)))
    rw [h1]; simp only [Q.qSum_add]
    have s1 : Q.qSum n (fun i => Q.qSum n (fun j => normSq (f i) * normSq (g j))) =
              Q.qSum n (fun i => normSq (f i)) * Q.qSum n (fun j => normSq (g j)) :=
      calc _ = Q.qSum n (fun i => normSq (f i) * Q.qSum n (fun j => normSq (g j))) :=
               Q.qSum_congr (fun i _ => Q.qSum_mul_left n _ _)
           _ = _ := Q.qSum_mul_right n _ _
    have s2 : Q.qSum n (fun i => Q.qSum n (fun j => normSq (f j) * normSq (g i))) =
              Q.qSum n (fun i => normSq (f i)) * Q.qSum n (fun j => normSq (g j)) := by
      rw [Q.qSum_swap]
      exact calc _ = Q.qSum n (fun j => normSq (f j) * Q.qSum n (fun i => normSq (g i))) :=
                     Q.qSum_congr (fun j _ => Q.qSum_mul_left n _ _)
                 _ = _ := Q.qSum_mul_right n _ _
    have s3 : Q.qSum n (fun i => Q.qSum n (fun j =>
                -(Q.ofNat 2 * ((f i * g i).re * (f j * g j).re + (f i * g i).im * (f j * g j).im)))) =
              -(Q.ofNat 2 * normSq (cqSum n (fun i => f i * g i))) :=
      calc _ = Q.qSum n (fun i => -(Q.qSum n (fun j => Q.ofNat 2 * ((f i * g i).re * (f j * g j).re + (f i * g i).im * (f j * g j).im)))) :=
               Q.qSum_congr (fun i _ => Q.qSum_neg n _)
           _ = -(Q.qSum n (fun i => Q.qSum n (fun j => Q.ofNat 2 * ((f i * g i).re * (f j * g j).re + (f i * g i).im * (f j * g j).im)))) := Q.qSum_neg n _
           _ = -(Q.qSum n (fun i => Q.ofNat 2 * ((f i * g i).re * Q.qSum n (fun j => (f j * g j).re) +
                                                 (f i * g i).im * Q.qSum n (fun j => (f j * g j).im)))) := by
               congr 1; exact Q.qSum_congr (fun i _ => by rw [Q.qSum_mul_left, Q.qSum_add, Q.qSum_mul_left, Q.qSum_mul_left])
           _ = -(Q.ofNat 2 * normSq (cqSum n (fun i => f i * g i))) := by
               congr 1; unfold normSq; rw [cqSum_re, cqSum_im, Q.qSum_mul_left, Q.qSum_add, Q.qSum_mul_right, Q.qSum_mul_right]
    rw [s1, s2, s3, Q.mul_sub, Q.sub_eq_add_neg]
    congr 1
    rw [Q.ofNat_two, Q.right_distrib, Q.one_mul]
  rw [hsum] at hnn
  have h2pos : (0 : Q) < Q.ofNat 2 := Q.ofNat_pos (by omega)
  have hdiv := Q.div_le_div_of_nonneg_right hnn h2pos
  have h0 : (0 : Q) / Q.ofNat 2 = 0 := Q.zero_mul _
  rw [h0, Q.mul_comm (Q.ofNat 2), Q.mul_div_cancel (Ne.symm h2pos.2)] at hdiv
  exact Q.sub_nonneg.mp hdiv

end CQ
end Unexplored
