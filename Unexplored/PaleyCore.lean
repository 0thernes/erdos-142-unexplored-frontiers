/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Zero-Mathlib Depth-10 `BoolTree` (`p ≤ 1024`) + Universal Greedy Independent-Set Peeling
Clique Engine (`peelIndep` / `hasCliquePeel`) for Exact Paley–Sárközy Closures `449 ≤ p ≤ 541`.
-/

namespace Unexplored
namespace PaleyCore

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsQR (p r : Nat) : Prop :=
  r % p ≠ 0 ∧ ∃ x : Nat, x < p ∧ (x * x) % p = r % p

def IsQNR (p r : Nat) : Prop :=
  r % p ≠ 0 ∧ ¬ ∃ x : Nat, x < p ∧ (x * x) % p = r % p

def IsModSet (p : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ ∀ a ∈ A, a < p

def IsSqDiffFree (p : Nat) (A : List Nat) : Prop :=
  IsModSet p A ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ IsQR p ((a + p - b) % p)

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a t ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem nodup_map_of_injOn {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a t ih =>
    intro hnd hinj
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have heq := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy
    exact hnd.1 (heq ▸ hy)

theorem ne_of_mem_erase_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α} {x b : α}, l.Nodup → b ∈ l.erase x → b ≠ x := by
  intro l
  induction l with
  | nil => intro _ _ _ h; cases h
  | cons a t ih =>
    intro x b hnd hmem
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax; rw [List.erase_cons_head] at hmem
      intro h; subst h; exact hnd.1 hmem
    · rw [List.erase_cons_tail (by simp [hax])] at hmem
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact hax
      · exact ih hnd.2 ht

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
      · exact h1
      · exfalso; exact ha (hp' ▸ Nat.gcd_dvd_right p a)
    exact hcop.dvd_of_dvd_mul_left h

theorem prime_mul_mod_eq_zero {p a b : Nat} (hp : IsPrimeNat p)
    (h : (a * b) % p = 0) : a % p = 0 ∨ b % p = 0 := by
  rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h) with h1 | h2
  · exact Or.inl (Nat.mod_eq_zero_of_dvd h1)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd h2)

theorem mod_add_cancel_right {p x y z : Nat} (hp : 0 < p) (hx : x < p) (hy : y < p)
    (h : (x + z) % p = (y + z) % p) : x = y := by
  have h1 : (x + z % p) % p = (y + z % p) % p := by
    calc (x + z % p) % p = (x % p + (z % p) % p) % p := Nat.add_mod x (z % p) p
      _ = (x % p + z % p) % p := by rw [Nat.mod_mod]
      _ = (x + z) % p := (Nat.add_mod x z p).symm
      _ = (y + z) % p := h
      _ = (y % p + z % p) % p := Nat.add_mod y z p
      _ = (y % p + (z % p) % p) % p := by rw [Nat.mod_mod]
      _ = (y + z % p) % p := (Nat.add_mod y (z % p) p).symm
  have hz : z % p < p := Nat.mod_lt z hp
  by_cases c1 : x + z % p < p <;> by_cases c2 : y + z % p < p
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · have h2 : (y + z % p) % p = y + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt c1, h2] at h1; omega
  · have h2 : (x + z % p) % p = x + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, Nat.mod_eq_of_lt c2] at h1; omega
  · have h2a : (x + z % p) % p = x + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2b : (y + z % p) % p = y + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2a, h2b] at h1; omega

theorem prime_mul_cancel_left {p a b c : Nat} (hp : IsPrimeNat p)
    (ha : a % p ≠ 0) (hb : b < p) (hc : c < p) (h : (a * b) % p = (a * c) % p) : b = c := by
  have haux : ∀ x y : Nat, x < p → y < p → y ≤ x → (a * x) % p = (a * y) % p → x = y := by
    intro x y hx hy hle heq
    have hsub : (a * (x - y)) % p = 0 := by
      have hmul : a * (x - y) + a * y = a * x := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h1 : (a * (x - y) + a * y) % p = (a * y) % p := by rw [hmul, heq]
      have h2 : (((a * (x - y)) % p) + a * y) % p = (0 + a * y) % p := by
        rw [Nat.add_mod ((a * (x - y)) % p), Nat.mod_mod, ← Nat.add_mod, h1, Nat.zero_add]
      exact mod_add_cancel_right (by have := hp.1; omega)
        (Nat.mod_lt _ (by have := hp.1; omega)) (by have := hp.1; omega) h2
    rcases prime_mul_mod_eq_zero hp hsub with h0 | hxy
    · exact False.elim (ha h0)
    · rw [Nat.mod_eq_of_lt (by omega)] at hxy; omega
  rcases Nat.le_total b c with hbc | hcb
  · exact (haux c b hc hb hbc h.symm).symm
  · exact haux b c hb hc hcb h

theorem prime_exists_inv {p a : Nat} (hp : IsPrimeNat p) (ha : a % p ≠ 0) :
    ∃ b : Nat, b < p ∧ (a * b) % p = 1 := by
  let M := (List.range p).map (fun b => (a * b) % p)
  have hMnd : M.Nodup := by
    refine nodup_map_of_injOn List.nodup_range ?_
    intro x hx y hy hxy
    exact prime_mul_cancel_left hp ha (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  by_cases h1 : 1 ∈ M
  · rcases List.mem_map.mp h1 with ⟨b, hb, hfb⟩
    exact ⟨b, List.mem_range.mp hb, hfb⟩
  · exfalso
    have hsub : ∀ x ∈ M, x ∈ (List.range p).erase 1 := by
      intro x hx
      have hne : x ≠ 1 := fun h => h1 (h ▸ hx)
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (Nat.mod_lt _ (by have := hp.1; omega)))
    have hle := nodup_length_le_of_subset hMnd hsub
    have h1mem : 1 ∈ List.range p := List.mem_range.mpr (by have := hp.1; omega)
    rw [List.length_map, List.length_range, List.length_erase_of_mem h1mem, List.length_range] at hle
    have := hp.1; omega

theorem sq_mod_eq_iff {p x y : Nat} (hp : IsPrimeNat p) (hx : x < p) (hy : y < p)
    (h : (x * x) % p = (y * y) % p) : x = y ∨ x + y = p := by
  have haux : ∀ a b : Nat, a < p → b < p → b ≤ a → (a * a) % p = (b * b) % p → a = b ∨ a + b = p := by
    intro a b ha hb hba heq
    have hdiff : ((a - b) * (a + b)) % p = 0 := by
      have hid : (a - b) * (a + b) + b * b = a * a := by
        have h1 : (a - b) * a + b * a = a * a := by rw [← Nat.add_mul, Nat.sub_add_cancel hba]
        have h2 : (a - b) * b + b * b = a * b := by rw [← Nat.add_mul, Nat.sub_add_cancel hba]
        have hcomm : a * b = b * a := Nat.mul_comm a b
        rw [Nat.mul_add]; omega
      have hmod : ((a - b) * (a + b) + b * b) % p = (b * b) % p := by rw [hid, heq]
      have h2 : (((a - b) * (a + b)) % p + b * b) % p = (0 + b * b) % p := by
        rw [Nat.add_mod ((a - b) * (a + b) % p), Nat.mod_mod, ← Nat.add_mod, hmod, Nat.zero_add]
      exact mod_add_cancel_right (by have := hp.1; omega) (Nat.mod_lt _ (by have := hp.1; omega))
        (by have := hp.1; omega) h2
    rcases prime_mul_mod_eq_zero hp hdiff with h1 | h2
    · left; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · by_cases hab0 : a + b = 0
      · left; omega
      · right
        by_cases hlt : a + b < p
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · have hsub := Nat.mod_eq_sub_mod (show p ≤ a + b by omega)
          rw [hsub, Nat.mod_eq_of_lt (by omega)] at h2; omega
  rcases Nat.le_total x y with hxy | hyx
  · rcases haux y x hy hx hxy h.symm with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr (by omega)
  · exact haux x y hx hy hyx h

def qrList (p : Nat) : List Nat :=
  (List.range ((p - 1) / 2)).map (fun k => ((k + 1) * (k + 1)) % p)

theorem qrList_nodup {p : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) : (qrList p).Nodup := by
  unfold qrList
  refine nodup_map_of_injOn List.nodup_range ?_
  intro k1 hk1 k2 hk2 heq
  have h1 := List.mem_range.mp hk1; have h2 := List.mem_range.mp hk2
  rcases sq_mod_eq_iff hp (by omega) (by omega) heq with h | h <;> omega

theorem mem_qrList_iff {p r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) (hr : r < p) :
    r ∈ qrList p ↔ IsQR p r := by
  constructor
  · intro hmem
    unfold qrList at hmem
    rcases List.mem_map.mp hmem with ⟨k, hk, rfl⟩
    have hlt := List.mem_range.mp hk
    refine ⟨?_, k + 1, by omega, by rw [Nat.mod_mod]⟩
    intro h0; rw [Nat.mod_mod] at h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h <;> (rw [Nat.mod_eq_of_lt (by omega)] at h; omega)
  · rintro ⟨hr0, x, hxp, hxsq⟩
    rw [Nat.mod_eq_of_lt hr] at hr0 hxsq
    have hx0 : x ≠ 0 := by intro h; subst h; simp at hxsq; omega
    unfold qrList
    by_cases hhalf : x ≤ (p - 1) / 2
    · exact List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by rw [show x - 1 + 1 = x by omega, hxsq]⟩
    · have hmir : (p - x) * (p - x) % p = (x * x) % p := by
        have hsum : (p - x) * (p - x) + 2 * x * p = p * p + x * x := by
          have h1 : (p - x) * p + x * p = p * p := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h2 : (p - x) * x + x * x = p * x := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h3 : (p - x) * (p - x) + (p - x) * x = (p - x) * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have hcomm : p * x = x * p := Nat.mul_comm p x
          have h2x : 2 * x * p = x * p + x * p := by rw [Nat.two_mul, Nat.add_mul]
          omega
        have hL : ((p - x) * (p - x) + 2 * x * p) % p = ((p - x) * (p - x)) % p := Nat.add_mul_mod_self_right ..
        have hR : (p * p + x * x) % p = (x * x) % p := by rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [← hL, hsum, hR]
      exact List.mem_map.mpr ⟨p - x - 1, List.mem_range.mpr (by omega), by rw [show p - x - 1 + 1 = p - x by omega, hmir, hxsq]⟩

theorem qnr_mul_qr_is_qnr {p g r : Nat} (hp : IsPrimeNat p)
    (hg : IsQNR p g) (hr : IsQR p r) : IsQNR p ((g * r) % p) := by
  rcases hr with ⟨hr0, x, _, hxsq⟩
  have hx0 : x % p ≠ 0 := by
    intro h0; have : (x * x) % p = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  have hgr0 : ((g * r) % p) % p ≠ 0 := by
    rw [Nat.mod_mod]; intro h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h
    · exact hg.1 h
    · exact hr0 h
  refine ⟨hgr0, ?_⟩
  rintro ⟨y, _, hysq⟩
  rw [Nat.mod_mod] at hysq
  obtain ⟨xi, _, hinv⟩ := prime_exists_inv hp hx0
  apply hg.2
  refine ⟨(y * xi) % p, Nat.mod_lt _ (by have := hp.1; omega), ?_⟩
  have h1 : (((y * xi) % p) * ((y * xi) % p)) % p = ((y * y) % p * ((xi * xi) % p)) % p := by
    have hL : (((y * xi) % p) * ((y * xi) % p)) % p = (y * xi * (y * xi)) % p := by
      rw [Nat.mul_mod ((y * xi) % p), Nat.mod_mod, ← Nat.mul_mod]
    have hR : ((y * y) % p * ((xi * xi) % p)) % p = (y * y * (xi * xi)) % p := by rw [← Nat.mul_mod]
    have hassoc : y * xi * (y * xi) = y * y * (xi * xi) := by grind
    rw [hL, hR, hassoc]
  rw [h1, hysq]
  have h2 : ((g * r) % p * ((xi * xi) % p)) % p = (g % p * (((x * xi) % p) * ((x * xi) % p) % p)) % p := by
    have hA : ((g * r) % p * ((xi * xi) % p)) % p = (g * (x * x) * (xi * xi)) % p := by
      calc ((g * r) % p * ((xi * xi) % p)) % p
          = (g % p * (r % p) % p * ((xi * xi) % p)) % p := by rw [← Nat.mul_mod g r]
        _ = (g % p * ((x * x) % p) % p * ((xi * xi) % p)) % p := by rw [hxsq]
        _ = ((g * (x * x)) % p * ((xi * xi) % p)) % p := by rw [← Nat.mul_mod g (x * x)]
        _ = (g * (x * x) * (xi * xi)) % p := by rw [← Nat.mul_mod]
    have hassoc : g * (x * x) * (xi * xi) = g * ((x * xi) * (x * xi)) := by grind
    have hB : (g * ((x * xi) * (x * xi))) % p = (g % p * (((x * xi) % p) * ((x * xi) % p) % p)) % p := by
      rw [Nat.mul_mod g ((x * xi) * (x * xi)), Nat.mul_mod (x * xi) (x * xi)]
    rw [hA, hassoc, hB]
  rw [h2, hinv]
  have hp1 : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
  simp [hp1]

theorem qnr_mul_qnr_is_qr {p g r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hg : IsQNR p g) (hr : IsQNR p r) : IsQR p ((g * r) % p) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hrlt : r % p < p := Nat.mod_lt r hp_pos
  let Q := qrList p
  let gQ := Q.map (fun x => (g * x) % p)
  have hQnd : Q.Nodup := qrList_nodup hp hodd
  have hQlt : ∀ x ∈ Q, x < p := by
    intro x hx; unfold Q qrList at hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp_pos
  have hgQnd : gQ.Nodup := by
    refine nodup_map_of_injOn hQnd ?_
    intro x hx y hy hxy; exact prime_mul_cancel_left hp hg.1 (hQlt x hx) (hQlt y hy) hxy
  have hdisj : ∀ x ∈ Q, x ∉ gQ := by
    intro x hx hxg
    rcases List.mem_map.mp hxg with ⟨q, hq, hxq⟩
    have hqr_q : IsQR p q := (mem_qrList_iff hp hodd (hQlt q hq)).mp hq
    have hqnr_x : IsQNR p x := hxq ▸ qnr_mul_qr_is_qnr hp hg hqr_q
    have hqr_x : IsQR p x := (mem_qrList_iff hp hodd (hQlt x hx)).mp hx
    exact hqnr_x.2 hqr_x.2
  have hnd_all : (Q ++ gQ).Nodup := by
    rw [List.nodup_append]; exact ⟨hQnd, hgQnd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hlen_all : (Q ++ gQ).length = p - 1 := by
    rw [List.length_append, List.length_map]; unfold Q qrList; rw [List.length_map, List.length_range]; omega
  have hr_mem : r % p ∈ Q ++ gQ := by
    by_cases hm : r % p ∈ Q ++ gQ
    · exact hm
    · exfalso
      let nz := (List.range (p - 1)).map (fun k => k + 1)
      have hsub : ∀ x ∈ Q ++ gQ, x ∈ nz.erase (r % p) := by
        intro x hx
        have hne : x ≠ r % p := fun h => hm (h ▸ hx)
        have hxpos : 1 ≤ x ∧ x < p := by
          rcases List.mem_append.mp hx with hxQ | hxgQ
          · have hqr := (mem_qrList_iff hp hodd (hQlt x hxQ)).mp hxQ
            have hlt := hQlt x hxQ; have h0 := hqr.1; rw [Nat.mod_eq_of_lt hlt] at h0; omega
          · rcases List.mem_map.mp hxgQ with ⟨q, hq, rfl⟩
            have hqr := (mem_qrList_iff hp hodd (hQlt q hq)).mp hq
            have hqnr := qnr_mul_qr_is_qnr hp hg hqr
            have hlt := Nat.mod_lt (g * q) hp_pos; have h0 := hqnr.1; rw [Nat.mod_eq_of_lt hlt] at h0; omega
        exact (List.mem_erase_of_ne hne).mpr (List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩)
      have hle := nodup_length_le_of_subset hnd_all hsub
      have hrmem_nz : r % p ∈ nz := by
        have h0 := hr.1
        exact List.mem_map.mpr ⟨r % p - 1, List.mem_range.mpr (by omega), by omega⟩
      rw [hlen_all, List.length_erase_of_mem hrmem_nz, List.length_map, List.length_range] at hle
      have := hp.1; omega
  rcases List.mem_append.mp hr_mem with hrQ | hrgQ
  · exfalso
    have hqr := (mem_qrList_iff hp hodd hrlt).mp hrQ
    have : ∃ x < p, (x * x) % p = r % p := by
      rcases hqr.2 with ⟨x, hxp, hx⟩; rw [Nat.mod_mod] at hx; exact ⟨x, hxp, hx⟩
    exact hr.2 this
  · rcases List.mem_map.mp hrgQ with ⟨q, hq, hqg⟩
    have hqr_q : IsQR p q := (mem_qrList_iff hp hodd (hQlt q hq)).mp hq
    rcases hqr_q with ⟨_, x, _, hxsq⟩
    have hgr0 : ((g * r) % p) % p ≠ 0 := by
      rw [Nat.mod_mod]; intro h0
      rcases prime_mul_mod_eq_zero hp h0 with h | h
      · exact hg.1 h
      · exact hr.1 h
    refine ⟨hgr0, (g * x) % p, Nat.mod_lt _ hp_pos, ?_⟩
    rw [Nat.mod_mod]
    have h1 : (((g * x) % p) * ((g * x) % p)) % p = (g * ((g * q) % p)) % p := by
      have hL : (((g * x) % p) * ((g * x) % p)) % p = (g * x * (g * x)) % p := by
        rw [Nat.mul_mod ((g * x) % p), Nat.mod_mod, ← Nat.mul_mod]
      have hassoc : g * x * (g * x) = g * (g * (x * x)) := by grind
      calc (((g * x) % p) * ((g * x) % p)) % p
          = (g * (g * (x * x))) % p := by rw [hL, hassoc]
        _ = (g % p * ((g * (x * x)) % p)) % p := Nat.mul_mod g (g * (x * x)) p
        _ = (g % p * ((g % p * ((x * x) % p)) % p)) % p := by rw [Nat.mul_mod g (x * x) p]
        _ = (g % p * ((g % p * (q % p)) % p)) % p := by rw [hxsq]
        _ = (g % p * ((g * q) % p)) % p := by rw [← Nat.mul_mod g q p]
        _ = (g % p * (((g * q) % p) % p)) % p := by rw [Nat.mod_mod]
        _ = (g * ((g * q) % p)) % p := (Nat.mul_mod g ((g * q) % p) p).symm
    rw [h1, hqg, Nat.mul_mod g (r % p), Nat.mod_mod, ← Nat.mul_mod]

theorem qr_mul_qr_is_qr {p a b : Nat} (hp : IsPrimeNat p)
    (ha : IsQR p a) (hb : IsQR p b) : IsQR p ((a * b) % p) := by
  rcases ha with ⟨ha0, x, _, hx⟩; rcases hb with ⟨hb0, y, _, hy⟩
  have hp_pos : 0 < p := by have := hp.1; omega
  have hab0 : ((a * b) % p) % p ≠ 0 := by
    rw [Nat.mod_mod]; intro h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h
    · exact ha0 h
    · exact hb0 h
  refine ⟨hab0, (x * y) % p, Nat.mod_lt _ hp_pos, ?_⟩
  rw [Nat.mod_mod]
  have h1 : (((x * y) % p) * ((x * y) % p)) % p = ((x * x) % p * ((y * y) % p)) % p := by
    have hL : (((x * y) % p) * ((x * y) % p)) % p = (x * y * (x * y)) % p := by
      rw [Nat.mul_mod ((x * y) % p), Nat.mod_mod, ← Nat.mul_mod]
    have hR : ((x * x) % p * ((y * y) % p)) % p = (x * x * (y * y)) % p := by rw [← Nat.mul_mod]
    have hassoc : x * y * (x * y) = x * x * (y * y) := by grind
    rw [hL, hR, hassoc]
  rw [h1, hx, hy, ← Nat.mul_mod]

theorem inv_qnr_is_qnr {p d di : Nat} (hp : IsPrimeNat p)
    (hd : IsQNR p d) (hinv : (d * di) % p = 1) : IsQNR p di := by
  have hdi0 : di % p ≠ 0 := by
    intro h0; have : (d * di) % p = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
    omega
  refine ⟨hdi0, fun hqr => ?_⟩
  have hprod := qnr_mul_qr_is_qnr hp hd ⟨hdi0, hqr⟩
  rw [hinv] at hprod; apply hprod.2
  refine ⟨1, by have := hp.1; omega, by simp⟩

def isPrimeBool (p : Nat) : Bool :=
  (2 ≤ p) && (List.range p).all (fun d => if d ≤ 1 then true else p % d != 0)

theorem isPrimeNat_of_bool {p : Nat} (h : isPrimeBool p = true) : IsPrimeNat p := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun d hd => ?_⟩
  rcases hd with ⟨q, hq⟩
  have hd_le : d ≤ p := by
    cases q with
    | zero => simp at hq; omega
    | succ q' => have : d * (q' + 1) = d * q' + d := Nat.mul_succ d q'; omega
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h0 : d = 0
    · subst h0; simp at hq; omega
    · by_cases hpe : d = p
      · exact Or.inr hpe
      · exfalso
        have hall := h.2 d (by omega)
        have hnotle : ¬ (d ≤ 1) := by omega
        simp only [hnotle, ↓reduceIte, bne_iff_ne, ne_eq] at hall
        exact hall (by rw [hq, Nat.mul_mod_right])

def isQRBool (p r : Nat) : Bool :=
  (r % p != 0) && (List.range ((p - 1) / 2 + 1)).any (fun x => (x * x) % p == r % p)

theorem isQRBool_eq_true_iff {p r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) :
    isQRBool p r = true ↔ IsQR p r := by
  unfold isQRBool IsQR
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨h0, x, hx, hsq⟩; exact ⟨h0, x, by have := hp.1; omega, hsq⟩
  · rintro ⟨h0, x, hxp, hsq⟩
    refine ⟨h0, ?_⟩
    by_cases hhalf : x ≤ (p - 1) / 2
    · exact ⟨x, by omega, hsq⟩
    · refine ⟨p - x, by omega, ?_⟩
      have hmir : (p - x) * (p - x) % p = (x * x) % p := by
        have hsum : (p - x) * (p - x) + 2 * x * p = p * p + x * x := by
          have h1 : (p - x) * p + x * p = p * p := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h2 : (p - x) * x + x * x = p * x := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h3 : (p - x) * (p - x) + (p - x) * x = (p - x) * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have hcomm : p * x = x * p := Nat.mul_comm p x
          have h2x : 2 * x * p = x * p + x * p := by rw [Nat.two_mul, Nat.add_mul]
          omega
        have hL : ((p - x) * (p - x) + 2 * x * p) % p = ((p - x) * (p - x)) % p := Nat.add_mul_mod_self_right ..
        have hR : (p * p + x * x) % p = (x * x) % p := by rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [← hL, hsum, hR]
      rw [hmir, hsq]

/-! ## Depth-10 `BoolTree` (`p ≤ 1024`) & Universal Greedy-Peeling Clique Engine -/

inductive BoolTree where
  | leaf (b : Bool)
  | node (l r : BoolTree)

def BoolTree.ofFn (f : Nat → Bool) : Nat → Nat → BoolTree
  | 0, base => .leaf (f base)
  | d + 1, base => .node (BoolTree.ofFn f d base) (BoolTree.ofFn f d (base + 2 ^ d))

def BoolTree.get : BoolTree → Nat → Nat → Bool
  | .leaf b, _, _ => b
  | .node l r, d + 1, idx =>
      if idx < 2 ^ d then l.get d idx else r.get d (idx - 2 ^ d)
  | .node _ _, 0, _ => false

theorem BoolTree.get_ofFn (f : Nat → Bool) :
    ∀ (d base idx : Nat), idx < 2 ^ d →
      (BoolTree.ofFn f d base).get d idx = f (base + idx) := by
  intro d
  induction d with
  | zero =>
    intro base idx hlt; have : idx = 0 := by simp at hlt; omega
    subst this; simp [BoolTree.ofFn, BoolTree.get]
  | succ d ih =>
    intro base idx hlt
    simp only [BoolTree.ofFn, BoolTree.get]
    by_cases h : idx < 2 ^ d
    · simp only [h, ↓reduceIte]; exact ih base idx h
    · simp only [h, ↓reduceIte]
      have hsub : idx - 2 ^ d < 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        omega
      rw [ih (base + 2 ^ d) (idx - 2 ^ d) hsub]; congr 1; omega

def qrTree10 (p : Nat) : BoolTree := BoolTree.ofFn (isQRBool p) 10 0

theorem qrTree10_get_iff {p r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hr1024 : r < 1024) :
    (qrTree10 p).get 10 r = true ↔ IsQR p r := by
  unfold qrTree10
  have hget := BoolTree.get_ofFn (isQRBool p) 10 0 r (by omega)
  rw [Nat.zero_add] at hget
  rw [hget, isQRBool_eq_true_iff hp hodd]

def peelIndep (adj : Nat → Nat → Bool) : Nat → List Nat → List Nat
  | 0, V => V
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
      (xs.filter (fun y => adj x y)) ++ peelIndep adj fuel (xs.filter (fun y => !adj x y))

theorem filter_len_partition {α : Type} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  intro L; induction L with
  | nil => simp
  | cons a t ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega

theorem peelIndep_drops_at_most_one (adj : Nat → Nat → Bool) :
    ∀ (fuel : Nat) (V B : List Nat),
      V.length ≤ fuel → B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      ∃ B' : List Nat, B'.Nodup ∧ (∀ b ∈ B', b ∈ B) ∧
        (∀ b ∈ B', b ∈ peelIndep adj fuel V) ∧ B.length ≤ B'.length + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro V B hlen hnd hsub _
    have hV : V = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hV; exact ⟨B, hnd, fun _ h => h, hsub, by omega⟩
  | succ fuel ih =>
    intro V B hlen hnd hsub hadj
    cases V with
    | nil => exact ⟨B, hnd, fun _ h => h, hsub, by omega⟩
    | cons x xs =>
      simp only [peelIndep]
      by_cases hx : x ∈ B
      · refine ⟨B.erase x, hnd.erase x, fun b hb => List.mem_of_mem_erase hb, ?_, ?_⟩
        · intro b hb
          have hne : b ≠ x := ne_of_mem_erase_nodup hnd hb
          have hbB : b ∈ B := List.mem_of_mem_erase hb
          have hbxs : b ∈ xs := by
            rcases List.mem_cons.mp (hsub b hbB) with rfl | h
            · exact absurd rfl hne
            · exact h
          exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hbxs, hadj x hx b hbB hne.symm⟩))
        · have hlenE := List.length_erase_of_mem hx
          have hpos : 0 < B.length := List.length_pos_of_mem hx; omega
      · let B1 := B.filter (fun y => adj x y)
        let B2 := B.filter (fun y => !adj x y)
        have hB2_sub : ∀ b ∈ B2, b ∈ xs.filter (fun y => !adj x y) := by
          intro b hb; have hb' := List.mem_filter.mp hb
          have hbxs : b ∈ xs := by
            rcases List.mem_cons.mp (hsub b hb'.1) with rfl | h
            · exact absurd hb'.1 hx
            · exact h
          exact List.mem_filter.mpr ⟨hbxs, hb'.2⟩
        have hxs_len : (xs.filter (fun y => !adj x y)).length ≤ fuel := by
          have h1 := List.length_filter_le (fun y => !adj x y) xs
          simp only [List.length_cons] at hlen; omega
        obtain ⟨B2', hB2'nd, hB2'subB2, hB2'in, hB2'len⟩ :=
          ih (xs.filter (fun y => !adj x y)) B2 hxs_len (hnd.filter _) hB2_sub
            (fun a ha b hb hab => hadj a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hab)
        refine ⟨B1 ++ B2', ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd.filter _, hB2'nd, fun a ha b hb hab => ?_⟩
          subst hab
          have ha1 := (List.mem_filter.mp ha).2
          have ha2 := (List.mem_filter.mp (hB2'subB2 a hb)).2
          rw [ha1] at ha2; cases ha2
        · intro b hb; rcases List.mem_append.mp hb with hb1 | hb2
          · exact (List.mem_filter.mp hb1).1
          · exact (List.mem_filter.mp (hB2'subB2 b hb2)).1
        · intro b hb; rcases List.mem_append.mp hb with hb1 | hb2
          · have hb1' := List.mem_filter.mp hb1
            have hbxs : b ∈ xs := by
              rcases List.mem_cons.mp (hsub b hb1'.1) with rfl | h
              · exact absurd hb1'.1 hx
              · exact h
            exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hbxs, hb1'.2⟩))
          · exact List.mem_append.mpr (Or.inr (hB2'in b hb2))
        · rw [List.length_append]
          have hpart := filter_len_partition (fun y => adj x y) B
          dsimp only [B1, B2] at hB2'len ⊢; omega

def peelK (adj : Nat → Nat → Bool) : Nat → List Nat → List Nat
  | 0, V => V
  | k + 1, V =>
      match V with
      | [] => []
      | _ => peelK adj k (peelIndep adj V.length V)

theorem peelK_hits_clique (adj : Nat → Nat → Bool) :
    ∀ (m : Nat) (V B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      m < B.length →
      ∃ v ∈ peelK adj m V, v ∈ B := by
  intro m; induction m with
  | zero =>
    intro V B _ hsub _ hpos
    cases B with | nil => simp at hpos | cons b _ => exact ⟨b, hsub b (List.mem_cons_self ..), List.mem_cons_self ..⟩
  | succ m ih =>
    intro V B hnd hsub hadj hlt
    cases V with
    | nil => cases B with | nil => simp at hlt | cons b _ => exact absurd (hsub b (List.mem_cons_self ..)) (by simp)
    | cons x xs =>
      simp only [peelK]
      obtain ⟨B', hB'nd, hB'subB, hB'in, hB'len⟩ :=
        peelIndep_drops_at_most_one adj (x :: xs).length (x :: xs) B (Nat.le_refl _) hnd hsub hadj
      obtain ⟨v, hvP, hvB'⟩ :=
        ih (peelIndep adj (x :: xs).length (x :: xs)) B' hB'nd hB'in
          (fun a ha b hb hab => hadj a (hB'subB a ha) b (hB'subB b hb) hab) (by omega)
      exact ⟨v, hvP, hB'subB v hvB'⟩

def scanPeel (adj : Nat → Nat → Bool) (step : List Nat → Bool) : List Nat → List Nat → Bool
  | [], _ => false
  | v :: vs, avail =>
      let avail' := avail.erase v
      step (avail'.filter (fun u => adj v u)) || scanPeel adj step vs avail'

def hasCliquePeel (adj : Nat → Nat → Bool) : Nat → List Nat → Bool
  | 0, _ => true
  | k + 1, V =>
      match peelK adj k V with
      | [] => false
      | R => scanPeel adj (hasCliquePeel adj k) R V

theorem scanPeel_sound (adj : Nat → Nat → Bool) (step : List Nat → Bool) (k : Nat)
    (hstep : ∀ (L B : List Nat), B.Nodup → (∀ b ∈ B, b ∈ L) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) → k ≤ B.length → step L = true) :
    ∀ (R avail B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ avail) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      k + 1 ≤ B.length → (∃ v ∈ R, v ∈ B) →
      scanPeel adj step R avail = true := by
  intro R; induction R with
  | nil => intro _ _ _ _ _ _ ⟨_, h, _⟩; cases h
  | cons v vs ih =>
    intro avail B hnd hsub hadj hk ⟨w, hwR, hwB⟩
    unfold scanPeel; rw [Bool.or_eq_true]
    by_cases hvB : v ∈ B
    · left
      refine hstep (avail.erase v |>.filter (fun u => adj v u)) (B.erase v) (hnd.erase v) ?_ ?_ ?_
      · intro b hb
        have hne : b ≠ v := ne_of_mem_erase_nodup hnd hb
        have hbB : b ∈ B := List.mem_of_mem_erase hb
        exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne hne).mpr (hsub b hbB), hadj v hvB b hbB hne.symm⟩
      · intro a ha b hb hab; exact hadj a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hab
      · have := List.length_erase_of_mem hvB; omega
    · right
      have hwvs : w ∈ vs := by
        rcases List.mem_cons.mp hwR with rfl | h
        · exact absurd hwB hvB
        · exact h
      refine ih (avail.erase v) B hnd ?_ hadj hk ⟨w, hwvs, hwB⟩
      intro b hb
      have hne : b ≠ v := fun h => hvB (h ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b hb)

theorem clique_mem_imp_hasCliquePeel (adj : Nat → Nat → Bool) :
    ∀ (k : Nat) (V B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      k ≤ B.length → hasCliquePeel adj k V = true := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
    intro V B hnd hsub hadj hk
    unfold hasCliquePeel
    obtain ⟨v, hvR, hvB⟩ := peelK_hits_clique adj k V B hnd hsub hadj (by omega)
    cases hR : peelK adj k V with
    | nil => rw [hR] at hvR; cases hvR
    | cons r rs =>
      rw [hR] at hvR
      exact scanPeel_sound adj (hasCliquePeel adj k) k ih (r :: rs) V B hnd hsub hadj hk ⟨v, hvR, hvB⟩

theorem sqDiffFree_translate {p t : Nat} (hp : 0 < p) {A : List Nat}
    (hA : IsSqDiffFree p A) : IsSqDiffFree p (A.map (fun x => (x + t) % p)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine nodup_map_of_injOn hA.1.1 ?_
    intro x hx y hy hxy; exact mod_add_cancel_right hp (hA.1.2 x hx) (hA.1.2 y hy) hxy
  · intro u hu; rcases List.mem_map.mp hu with ⟨x, _, rfl⟩; exact Nat.mod_lt _ hp
  · intro u hu v hv huv
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (by rw [h])
    have hdiff : ((x + t) % p + p - (y + t) % p) % p = (x + p - y) % p := by
      have hxlt := hA.1.2 x hx; have hylt := hA.1.2 y hy
      have hxt := Nat.mod_lt (x + t) hp; have hyt := Nat.mod_lt (y + t) hp
      have hL : (((x + t) % p + p - (y + t) % p) + (y + t) % p) % p = (x + t) % p := by
        rw [show ((x + t) % p + p - (y + t) % p) + (y + t) % p = (x + t) % p + p by omega,
            Nat.add_mod_right, Nat.mod_mod]
      have hR : ((x + p - y) + (y + t)) % p = (x + t) % p := by
        rw [show (x + p - y) + (y + t) = (x + t) + p by omega, Nat.add_mod_right]
      have hsame : (((x + t) % p + p - (y + t) % p) % p + (y + t)) % p =
                   ((x + p - y) % p + (y + t)) % p := by
        calc (((x + t) % p + p - (y + t) % p) % p + (y + t)) % p
            = ((((x + t) % p + p - (y + t) % p) % p) % p + (y + t) % p) % p := Nat.add_mod _ _ p
          _ = (((x + t) % p + p - (y + t) % p) % p + ((y + t) % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
          _ = (((x + t) % p + p - (y + t) % p) + (y + t) % p) % p := (Nat.add_mod _ _ p).symm
          _ = (x + t) % p := hL
          _ = ((x + p - y) + (y + t)) % p := hR.symm
          _ = ((x + p - y) % p + (y + t) % p) % p := Nat.add_mod _ _ p
          _ = (((x + p - y) % p) % p + (y + t) % p) % p := by rw [Nat.mod_mod]
          _ = ((x + p - y) % p + (y + t)) % p := (Nat.add_mod _ _ p).symm
      exact mod_add_cancel_right hp (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hsame
    rw [hdiff]; exact hA.2 x hx y hy hxy

theorem sqDiffFree_scale_qr {p r : Nat} (hp : IsPrimeNat p) (hr : IsQR p r) {A : List Nat}
    (hA : IsSqDiffFree p A) : IsSqDiffFree p (A.map (fun x => (r * x) % p)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  obtain ⟨ri, _, hrinv⟩ := prime_exists_inv hp hr.1
  have hri_qr : IsQR p ri := by
    have hri0 : ri % p ≠ 0 := by
      intro h0; have : (r * ri) % p = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
      omega
    obtain ⟨hr0, x, _, hx⟩ := hr
    have hx0 : x % p ≠ 0 := by
      intro h0; have : (x * x) % p = 0 := by rw [Nat.mul_mod, h0]; simp
      omega
    obtain ⟨xi, _, hxinv⟩ := prime_exists_inv hp hx0
    refine ⟨hri0, xi % p, Nat.mod_lt _ hp_pos, ?_⟩
    have hmul : (r * ((xi * xi) % p)) % p = (r * (ri % p)) % p := by
      have hL : (r * ((xi * xi) % p)) % p = (((x * xi) % p) * ((x * xi) % p)) % p := by
        have hA' : (r * ((xi * xi) % p)) % p = (x * x * (xi * xi)) % p := by
          calc (r * ((xi * xi) % p)) % p
              = (r % p * (((xi * xi) % p) % p)) % p := Nat.mul_mod _ _ p
            _ = ((x * x) % p * ((xi * xi) % p)) % p := by rw [Nat.mod_mod, hx]
            _ = (x * x * (xi * xi)) % p := (Nat.mul_mod _ _ p).symm
        have hB' : x * x * (xi * xi) = (x * xi) * (x * xi) := by grind
        rw [hA', hB', Nat.mul_mod (x * xi) (x * xi)]
      rw [hL, hxinv]
      have hR : (r * (ri % p)) % p = (r * ri) % p := by rw [Nat.mul_mod r (ri % p), Nat.mod_mod, ← Nat.mul_mod]
      rw [hR, hrinv, Nat.one_mul, Nat.mod_eq_of_lt (by have := hp.1; omega)]
    have hxi_eq := prime_mul_cancel_left hp hr0 (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) hmul
    rw [Nat.mul_mod (xi % p), Nat.mod_mod, ← Nat.mul_mod, hxi_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine nodup_map_of_injOn hA.1.1 ?_
    intro x hx y hy hxy; exact prime_mul_cancel_left hp hr.1 (hA.1.2 x hx) (hA.1.2 y hy) hxy
  · intro u hu; rcases List.mem_map.mp hu with ⟨x, _, rfl⟩; exact Nat.mod_lt _ hp_pos
  · intro u hu v hv huv hqr
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (by rw [h])
    have hdiff : ((r * x) % p + p - (r * y) % p) % p = (r * ((x + p - y) % p)) % p := by
      have hxlt := hA.1.2 x hx; have hylt := hA.1.2 y hy
      have hrx := Nat.mod_lt (r * x) hp_pos; have hry := Nat.mod_lt (r * y) hp_pos
      have hL : (((r * x) % p + p - (r * y) % p) + (r * y) % p) % p = (r * x) % p := by
        rw [show ((r * x) % p + p - (r * y) % p) + (r * y) % p = (r * x) % p + p by omega, Nat.add_mod_right, Nat.mod_mod]
      have hR : (r * (x + p - y) + r * y) % p = (r * x) % p := by
        have hid : r * (x + p - y) + r * y = r * x + r * p := by
          have h1 : r * (x + p - y) + r * y = r * (x + p) := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          rw [Nat.mul_add] at h1; omega
        rw [hid, Nat.add_mul_mod_self_right]
      have hsame : (((r * x) % p + p - (r * y) % p) % p + r * y) % p =
                   ((r * ((x + p - y) % p)) % p + r * y) % p := by
        have hLHS : (((r * x) % p + p - (r * y) % p) % p + r * y) % p = (r * x) % p := by
          calc (((r * x) % p + p - (r * y) % p) % p + r * y) % p
              = ((((r * x) % p + p - (r * y) % p) % p) % p + (r * y) % p) % p := Nat.add_mod _ _ p
            _ = (((r * x) % p + p - (r * y) % p) % p + ((r * y) % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
            _ = (((r * x) % p + p - (r * y) % p) + (r * y) % p) % p := (Nat.add_mod _ _ p).symm
            _ = (r * x) % p := hL
        have hRHS : ((r * ((x + p - y) % p)) % p + r * y) % p = (r * x) % p := by
          have hrm : (r * ((x + p - y) % p)) % p = (r * (x + p - y)) % p := by
            rw [Nat.mul_mod r ((x + p - y) % p), Nat.mod_mod, ← Nat.mul_mod]
          rw [hrm, Nat.add_mod ((r * (x + p - y)) % p), Nat.mod_mod, ← Nat.add_mod, hR]
        rw [hLHS, hRHS]
      exact mod_add_cancel_right hp_pos (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) hsame
    rw [hdiff] at hqr
    have hprod := qr_mul_qr_is_qr hp hri_qr hqr
    have hcancel : (ri * ((r * ((x + p - y) % p)) % p)) % p = (x + p - y) % p := by
      calc (ri * ((r * ((x + p - y) % p)) % p)) % p
          = (ri % p * (((r * ((x + p - y) % p)) % p) % p)) % p := Nat.mul_mod _ _ p
        _ = (ri % p * ((r * ((x + p - y) % p)) % p)) % p := by rw [Nat.mod_mod]
        _ = (ri * (r * ((x + p - y) % p))) % p := (Nat.mul_mod _ _ p).symm
        _ = ((r * ri) * ((x + p - y) % p)) % p := by rw [← Nat.mul_assoc, Nat.mul_comm ri r]
        _ = ((r * ri) % p * (((x + p - y) % p) % p)) % p := Nat.mul_mod _ _ p
        _ = (1 * ((x + p - y) % p)) % p := by rw [hrinv, Nat.mod_mod]
        _ = (x + p - y) % p := by rw [Nat.one_mul, Nat.mod_mod]
    rw [hcancel] at hprod; exact hA.2 x hx y hy hxy hprod

def commonQNRsTree10 (p : Nat) (T : BoolTree) (g : Nat) : List Nat :=
  (List.range p).filter (fun x => x != 0 && x != g && !T.get 10 x && !T.get 10 ((x + p - g) % p))

def qnrAdjTree10 (p : Nat) (T : BoolTree) (a b : Nat) : Bool :=
  !T.get 10 ((a + p - b) % p) && !T.get 10 ((b + p - a) % p)

def isSqFreeWitnessTree10 (p : Nat) (T : BoolTree) (W : List Nat) : Bool :=
  W.Nodup && W.all (fun a => a < p) &&
  W.all (fun a => W.all (fun b => if a == b then true else !T.get 10 ((a + p - b) % p)))

def isQNRTree10 (p : Nat) (T : BoolTree) (g : Nat) : Bool :=
  (g % p != 0) && !T.get 10 g

theorem sqDiffFree_length_le_of_no_clique_peel {p g k : Nat}
    (hp : IsPrimeNat p) (hodd : p % 2 = 1) (hp1024 : p ≤ 1024)
    (hg : IsQNR p g) (hglt : g < p)
    (hno : let T := qrTree10 p; hasCliquePeel (qnrAdjTree10 p T) k (commonQNRsTree10 p T g) = false)
    (A : List Nat) (hA : IsSqDiffFree p A) :
    A.length ≤ k + 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  by_cases hlen : A.length ≤ 1
  · omega
  · cases A with
    | nil => simp at hlen
    | cons a0 rest =>
      cases rest with
      | nil => simp at hlen
      | cons a1 rest' =>
        have ha0lt : a0 < p := hA.1.2 a0 (List.mem_cons_self ..)
        have ha1lt : a1 < p := hA.1.2 a1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hne01 : a1 ≠ a0 := by
          have hnd := (List.nodup_cons.mp hA.1.1).1
          intro h; subst h; exact hnd (List.mem_cons_self ..)
        let A1 := (a0 :: a1 :: rest').map (fun x => (x + (p - a0)) % p)
        have hA1 : IsSqDiffFree p A1 := sqDiffFree_translate hp_pos hA
        have h0_mem : 0 ∈ A1 := List.mem_map.mpr ⟨a0, List.mem_cons_self .., by rw [Nat.add_sub_of_le (by omega), Nat.mod_self]⟩
        let d := (a1 + (p - a0)) % p
        have hd_mem : d ∈ A1 := List.mem_map.mpr ⟨a1, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
        have hd0 : d % p ≠ 0 := by
          rw [Nat.mod_mod]; intro h0
          by_cases hle : a0 ≤ a1
          · have : (a1 + (p - a0)) % p = a1 - a0 := by
              rw [show a1 + (p - a0) = (a1 - a0) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        have hd_ne0 : d ≠ 0 := by intro h; rw [h, Nat.zero_mod] at hd0; exact hd0 rfl
        have hd_qnr : IsQNR p d := by
          refine ⟨hd0, fun hsq => ?_⟩
          have hd_eq : (d + p - 0) % p = d := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)]
          exact hA1.2 d hd_mem 0 h0_mem hd_ne0 (by rw [hd_eq]; exact ⟨hd0, hsq⟩)
        obtain ⟨di, _, hdi_inv⟩ := prime_exists_inv hp hd0
        have hdi_qnr : IsQNR p di := inv_qnr_is_qnr hp hd_qnr hdi_inv
        let r := (g * di) % p
        have hr_qr : IsQR p r := qnr_mul_qnr_is_qr hp hodd hg hdi_qnr
        let A2 := A1.map (fun x => (r * x) % p)
        have hA2 : IsSqDiffFree p A2 := sqDiffFree_scale_qr hp hr_qr hA1
        have h0_A2 : 0 ∈ A2 := List.mem_map.mpr ⟨0, h0_mem, by simp⟩
        have hg_A2 : g ∈ A2 := by
          refine List.mem_map.mpr ⟨d, hd_mem, ?_⟩
          calc (r * d) % p = (((g * di) % p) * d) % p := rfl
            _ = (((g * di) % p) % p * (d % p)) % p := Nat.mul_mod _ _ p
            _ = ((g * di) % p * (d % p)) % p := by rw [Nat.mod_mod]
            _ = ((g * di) * d) % p := (Nat.mul_mod _ _ p).symm
            _ = (g * (d * di)) % p := by rw [Nat.mul_assoc, Nat.mul_comm di d]
            _ = (g % p * ((d * di) % p)) % p := Nat.mul_mod _ _ p
            _ = (g % p * 1) % p := by rw [hdi_inv]
            _ = g := by rw [Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hglt]
        have hg_ne0 : g ≠ 0 := by intro h; have h0 := hg.1; rw [h, Nat.zero_mod] at h0; exact h0 rfl
        let T := qrTree10 p
        let B := (A2.erase 0).erase g
        have hB_nd : B.Nodup := List.Nodup.erase g (List.Nodup.erase 0 hA2.1.1)
        have hB_sub : ∀ b ∈ B, b ∈ commonQNRsTree10 p T g := by
          intro b hb
          have hbg : b ≠ g := ne_of_mem_erase_nodup (List.Nodup.erase 0 hA2.1.1) hb
          have hb1 : b ∈ A2.erase 0 := List.mem_of_mem_erase hb
          have hb0 : b ≠ 0 := ne_of_mem_erase_nodup hA2.1.1 hb1
          have hbA2 : b ∈ A2 := List.mem_of_mem_erase hb1
          have hblt : b < p := hA2.1.2 b hbA2
          have hb_nqr : ¬ IsQR p b := by
            have h1 := hA2.2 b hbA2 0 h0_A2 hb0
            have h2 : (b + p - 0) % p = b := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hblt]
            rwa [h2] at h1
          have hbg_nqr : ¬ IsQR p ((b + p - g) % p) := hA2.2 b hbA2 g hg_A2 hbg
          unfold commonQNRsTree10; rw [List.mem_filter]
          refine ⟨List.mem_range.mpr hblt, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
          refine ⟨⟨⟨hb0, hbg⟩, ?_⟩, ?_⟩
          · cases hq : T.get 10 b
            · rfl
            · exact absurd ((qrTree10_get_iff hp hodd (by omega)).mp hq) hb_nqr
          · cases hq : T.get 10 ((b + p - g) % p)
            · rfl
            · have hmlt := Nat.mod_lt (b + p - g) hp_pos
              exact absurd ((qrTree10_get_iff hp hodd (by omega)).mp hq) hbg_nqr
        have hB_adj : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → qnrAdjTree10 p T a b = true := by
          intro a ha b hb hab
          have haA2 : a ∈ A2 := List.mem_of_mem_erase (List.mem_of_mem_erase ha)
          have hbA2 : b ∈ A2 := List.mem_of_mem_erase (List.mem_of_mem_erase hb)
          unfold qnrAdjTree10
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
          constructor
          · cases hq : T.get 10 ((a + p - b) % p)
            · rfl
            · have hmlt := Nat.mod_lt (a + p - b) hp_pos
              exact absurd ((qrTree10_get_iff hp hodd (by omega)).mp hq) (hA2.2 a haA2 b hbA2 hab)
          · cases hq : T.get 10 ((b + p - a) % p)
            · rfl
            · have hmlt := Nat.mod_lt (b + p - a) hp_pos
              exact absurd ((qrTree10_get_iff hp hodd (by omega)).mp hq) (hA2.2 b hbA2 a haA2 hab.symm)
        have hB_len : B.length + 2 = (a0 :: a1 :: rest').length := by
          have hlen2 : A2.length = (a0 :: a1 :: rest').length := by simp [A2, A1]
          have hg_er : g ∈ A2.erase 0 := (List.mem_erase_of_ne hg_ne0).mpr hg_A2
          have h1 : (A2.erase 0).length = A2.length - 1 := List.length_erase_of_mem h0_A2
          have h2 : B.length = (A2.erase 0).length - 1 := List.length_erase_of_mem hg_er
          have hpos : 2 ≤ A2.length := by rw [hlen2]; simp
          omega
        by_cases hgt : k ≤ B.length
        · have htrue := clique_mem_imp_hasCliquePeel (qnrAdjTree10 p T) k (commonQNRsTree10 p T g) B hB_nd hB_sub hB_adj hgt
          dsimp only at hno; rw [hno] at htrue; cases htrue
        · omega

def checkPaleyPrimePeel10 (p g m : Nat) (W : List Nat) : Bool :=
  let T := qrTree10 p
  isPrimeBool p && (p % 2 == 1) && (p ≤ 1024) && (g < p) && (1 ≤ m) &&
  isQNRTree10 p T g && isSqFreeWitnessTree10 p T W && (W.length == m) &&
  !hasCliquePeel (qnrAdjTree10 p T) (m - 1) (commonQNRsTree10 p T g)

theorem exact_sarkozy_of_check10 {p g m : Nat} {W : List Nat}
    (h : checkPaleyPrimePeel10 p g m W = true) :
    (IsSqDiffFree p W ∧ W.length = m) ∧ (∀ A : List Nat, IsSqDiffFree p A → A.length ≤ m) := by
  unfold checkPaleyPrimePeel10 at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  have hp' := isPrimeNat_of_bool h.1.1.1.1.1.1.1.1
  have hodd := h.1.1.1.1.1.1.1.2
  have hp1024 := h.1.1.1.1.1.1.2
  have hglt := h.1.1.1.1.1.2
  have hm1 := h.1.1.1.1.2
  have hg := h.1.1.1.2
  have hW := h.1.1.2
  have hWlen := h.1.2
  have hno := h.2
  have hp_pos : 0 < p := by have := hp'.1; omega
  have hg' : IsQNR p g := by
    unfold isQNRTree10 at hg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hg
    refine ⟨hg.1, fun hsq => ?_⟩
    have ht := (qrTree10_get_iff hp' hodd (by omega)).mpr ⟨hg.1, hsq⟩
    rw [hg.2] at ht; cases ht
  have hW' : IsSqDiffFree p W := by
    unfold isSqFreeWitnessTree10 at hW
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hW
    refine ⟨⟨hW.1.1, hW.1.2⟩, fun a ha b hb hab hqr => ?_⟩
    have hall := hW.2 a ha b hb
    have hbeq : (a == b) = false := beq_false_of_ne hab
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hall
    have hmlt := Nat.mod_lt (a + p - b) hp_pos
    have ht := (qrTree10_get_iff hp' hodd (by omega)).mpr hqr
    rw [hall] at ht; cases ht
  refine ⟨⟨hW', hWlen⟩, fun A hA => ?_⟩
  have hle := sqDiffFree_length_le_of_no_clique_peel hp' hodd hp1024 hg' hglt hno A hA
  omega

end PaleyCore
end Unexplored
