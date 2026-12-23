/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Zero-Mathlib, zero-bitwise Direct Binary-Tree Proof-Carrying Hypergraph Branch-and-Bound
Certificate Verifier (`HyperTree`). Because tree height is bounded by `n ≤ 30`, kernel
reduction stays well below default `maxRecDepth` and certifies all Module 3 finite bounds
in milliseconds.
-/

namespace Unexplored
namespace HyperTree

def countNat (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countNat P k + if P k then 1 else 0

def countFinAux {n : Nat} (A : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => countFinAux A k (by omega) + if A ⟨k, by omega⟩ then 1 else 0

def countFin {n : Nat} (A : Fin n → Bool) : Nat := countFinAux A n (Nat.le_refl n)

theorem countNat_le_of_imp (P Q : Nat → Bool) (m : Nat)
    (h : ∀ i, i < m → P i = true → Q i = true) :
    countNat P m ≤ countNat Q m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    unfold countNat
    have h1 := ih (fun i hi => h i (by omega))
    cases hPm : P m with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    | true => simp only [h m (by omega) hPm, ↓reduceIte]; omega

theorem countNat_add_disj (P Q : Nat → Bool) (m : Nat)
    (hdisj : ∀ i, i < m → P i = true → Q i = false) :
    countNat P m + countNat Q m = countNat (fun i => P i || Q i) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold countNat
    have h1 := ih (fun i hi => hdisj i (by omega))
    cases hPm : P m with
    | false =>
      cases hQm : Q m <;> simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] <;> omega
    | true =>
      have hQm := hdisj m (by omega) hPm
      simp only [hQm, Bool.true_or, Bool.false_eq_true, ↓reduceIte]; omega

theorem countNat_const_true (m : Nat) : countNat (fun _ => true) m = m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold countNat; simp only [↓reduceIte]; omega

theorem countNat_eq_countFin {n : Nat} (A : Fin n → Bool) :
    countFin A = countNat (fun i => if h : i < n then A ⟨i, h⟩ else false) n := by
  unfold countFin
  have hgen : ∀ k (hk : k ≤ n),
      countFinAux A k hk = countNat (fun i => if h : i < n then A ⟨i, h⟩ else false) k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      unfold countFinAux countNat
      have hkn : k < n := by omega
      simp only [hkn, ↓reduceDIte, ih (by omega)]
  exact hgen n (Nat.le_refl n)

def memN (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memN x ys

theorem memN_eq_true_iff (x : Nat) (L : List Nat) : memN x L = true ↔ x ∈ L := by
  induction L with
  | nil => simp [memN]
  | cons y ys ih =>
    unfold memN
    by_cases h : x = y
    · subst h; simp
    · simp [beq_false_of_ne h, ih, h]

theorem memN_eq_false_iff (x : Nat) (L : List Nat) : memN x L = false ↔ x ∉ L := by
  constructor
  · intro h hm; have := (memN_eq_true_iff x L).mpr hm; rw [h] at this; exact Bool.false_ne_true this
  · intro hn; cases h : memN x L with
    | false => rfl
    | true => exact absurd ((memN_eq_true_iff x L).mp h) hn

def allB (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => if p x then allB p xs else false

theorem allB_eq_true_iff (p : Nat → Bool) (L : List Nat) :
    allB p L = true ↔ ∀ x, x ∈ L → p x = true := by
  induction L with
  | nil => simp [allB]
  | cons y ys ih =>
    unfold allB
    cases hpy : p y with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro h; have hy := h y (List.Mem.head ys); rw [hpy] at hy; exact Bool.false_ne_true hy
    | true =>
      simp only [↓reduceIte, ih]
      constructor
      · intro h x hx; cases hx with
        | head => exact hpy
        | tail _ hm => exact h x hm
      · intro h x hx; exact h x (List.Mem.tail y hx)

/-- Proof-carrying hypergraph refutation tree (height `≤ n ≤ 30`). -/
inductive HTree where
  | contra (e : List Nat)
  | pack (disj : List (List Nat))
  | force (v : Nat) (e : List Nat) (rest : HTree)
  | branch (v : Nat) (tIn tOut : HTree)

def checkDisj (isEdge : List Nat → Bool) (n : Nat) (inL outL : List Nat) :
    List Nat → List (List Nat) → Bool
  | _, [] => true
  | used, e :: es =>
    if isEdge e && allB (fun u => decide (u < n) && !memN u outL) e then
      let rem := e.filter (fun u => !memN u inL)
      if !rem.isEmpty && allB (fun u => !memN u used) rem then
        checkDisj isEdge n inL outL (rem ++ used) es
      else false
    else false

def checkTree (isEdge : List Nat → Bool) (n target : Nat) (inL outL : List Nat) : HTree → Bool
  | .contra e => isEdge e && allB (fun u => memN u inL) e
  | .pack disj =>
    decide (n - outL.length < target + disj.length) && checkDisj isEdge n inL outL [] disj
  | .force v e rest =>
    if decide (v < n) && !memN v inL && !memN v outL &&
       isEdge e && memN v e && allB (fun u => (u == v) || memN u inL) e then
      checkTree isEdge n target inL (v :: outL) rest
    else false
  | .branch v tIn tOut =>
    if decide (v < n) && !memN v inL && !memN v outL then
      checkTree isEdge n target (v :: inL) outL tIn &&
      checkTree isEdge n target inL (v :: outL) tOut
    else false

def nodupB (n : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x < n ∧ x ∉ xs ∧ nodupB n xs

theorem countNat_memN_eq_length (n : Nat) (L : List Nat) (h : nodupB n L) :
    countNat (fun i => memN i L) n = L.length := by
  induction L with
  | nil =>
    have hz : ∀ m, countNat (fun _ => false) m = 0 := by
      intro m; induction m with | zero => rfl | succ m ih => unfold countNat; simp [ih]
    exact hz n
  | cons x xs ih =>
    rcases h with ⟨hxn, hxnot, hxs⟩
    have hdisj : ∀ i, i < n → (i == x) = true → memN i xs = false := by
      intro i _ h1; have heq : i = x := eq_of_beq h1; subst heq
      exact (memN_eq_false_iff i xs).mpr hxnot
    have hcon : ∀ m, countNat (fun i => memN i (x :: xs)) m =
                     countNat (fun i => (i == x) || memN i xs) m := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        change countNat (fun i => memN i (x :: xs)) m + (if memN m (x :: xs) then 1 else 0) =
               countNat (fun i => (i == x) || memN i xs) m + (if ((m == x) || memN m xs) then 1 else 0)
        rw [ihm]
        have hpt : memN m (x :: xs) = ((m == x) || memN m xs) := by
          change (if (m == x) = true then true else memN m xs) = ((m == x) || memN m xs)
          cases (m == x) <;> rfl
        rw [hpt]
    rw [hcon n, ← countNat_add_disj (fun i => i == x) (fun i => memN i xs) n hdisj, ih hxs]
    have hsingle : ∀ m, countNat (fun i => i == x) m = if x < m then 1 else 0 := by
      intro m; induction m with
      | zero => simp [countNat]
      | succ m ihm =>
        unfold countNat; rw [ihm]
        by_cases hlt : x < m
        · simp [hlt, beq_false_of_ne (by omega : m ≠ x), show x < m + 1 by omega]
        · by_cases heq : m = x
          · subst heq; simp [hlt, show m < m + 1 by omega]
          · simp [hlt, beq_false_of_ne heq, show ¬ (x < m + 1) by omega]
    rw [hsingle n]; simp [hxn, Nat.add_comm]

theorem checkDisj_sound {n : Nat} (isEdge : List Nat → Bool) (A : Fin n → Bool)
    (hfree : ∀ e, isEdge e = true → ∃ u, u ∈ e ∧ ∃ h : u < n, A ⟨u, h⟩ = false)
    (inL outL : List Nat)
    (hIn : ∀ u, u ∈ inL → ∃ h : u < n, A ⟨u, h⟩ = true) :
    ∀ (disj : List (List Nat)) (used : List Nat),
      checkDisj isEdge n inL outL used disj = true →
      ∃ dropped : List Nat,
        dropped.length = disj.length ∧ nodupB n dropped ∧
        (∀ u, u ∈ dropped → u ∉ outL ∧ u ∉ used ∧ ∃ h : u < n, A ⟨u, h⟩ = false) := by
  intro disj
  induction disj with
  | nil => intro used _; exact ⟨[], rfl, trivial, fun _ h => absurd h List.not_mem_nil⟩
  | cons e es ih =>
    intro used hchk
    unfold checkDisj at hchk
    split at hchk
    · rename_i hc1
      dsimp only at hchk
      split at hchk
      · rename_i hc2
        have hisE : isEdge e = true := (Bool.and_eq_true _ _).mp hc1 |>.1
        have hall_e : allB (fun u => decide (u < n) && !memN u outL) e = true :=
          (Bool.and_eq_true _ _).mp hc1 |>.2
        have hall_used : allB (fun u => !memN u used) (e.filter (fun u => !memN u inL)) = true :=
          (Bool.and_eq_true _ _).mp hc2 |>.2
        obtain ⟨u0, hu0_e, hu0_lt, hu0_false⟩ := hfree e hisE
        have hu0_notIn : u0 ∉ inL := by
          intro hm; obtain ⟨_, ht⟩ := hIn u0 hm; rw [ht] at hu0_false; exact Bool.false_ne_true hu0_false.symm
        have hu0_rem : u0 ∈ e.filter (fun u => !memN u inL) := by
          rw [List.mem_filter]; exact ⟨hu0_e, by rw [(memN_eq_false_iff u0 inL).mpr hu0_notIn]; rfl⟩
        have hu0_notOut : u0 ∉ outL := by
          have hnot := (Bool.and_eq_true _ _).mp ((allB_eq_true_iff _ e).mp hall_e u0 hu0_e) |>.2
          exact (memN_eq_false_iff u0 outL).mp (by revert hnot; cases memN u0 outL <;> simp)
        have hu0_notUsed : u0 ∉ used := by
          have hnot := (allB_eq_true_iff _ _).mp hall_used u0 hu0_rem
          exact (memN_eq_false_iff u0 used).mp (by revert hnot; cases memN u0 used <;> simp)
        obtain ⟨dr, hdr_len, hdr_nd, hdr_prop⟩ := ih (e.filter (fun u => !memN u inL) ++ used) hchk
        have hu0_notDr : u0 ∉ dr := fun hm => (hdr_prop u0 hm).2.1 (List.mem_append_left used hu0_rem)
        refine ⟨u0 :: dr, by simp [hdr_len], ⟨hu0_lt, hu0_notDr, hdr_nd⟩, fun u hu => ?_⟩
        cases hu with
        | head => exact ⟨hu0_notOut, hu0_notUsed, hu0_lt, hu0_false⟩
        | tail _ hm =>
          have hp := hdr_prop u hm
          exact ⟨hp.1, fun hmu => hp.2.1 (List.mem_append_right _ hmu), hp.2.2⟩
      · cases hchk
    · cases hchk

theorem checkTree_sound {n target : Nat} (isEdge : List Nat → Bool) (A : Fin n → Bool)
    (hfree : ∀ e, isEdge e = true → ∃ u, u ∈ e ∧ ∃ h : u < n, A ⟨u, h⟩ = false)
    (hcnt : target ≤ countFin A) :
    ∀ (t : HTree) (inL outL : List Nat),
      nodupB n outL →
      (∀ u, u ∈ inL → ∃ h : u < n, A ⟨u, h⟩ = true) →
      (∀ u, u ∈ outL → ∃ h : u < n, A ⟨u, h⟩ = false) →
      checkTree isEdge n target inL outL t = true → False := by
  intro t
  induction t with
  | contra e =>
    intro inL _ _ hIn _ hchk
    unfold checkTree at hchk
    have hc := (Bool.and_eq_true _ _).mp hchk
    obtain ⟨u, hu_e, _, hu_false⟩ := hfree e hc.1
    have hu_in := (memN_eq_true_iff u inL).mp ((allB_eq_true_iff _ e).mp hc.2 u hu_e)
    obtain ⟨_, hu_true⟩ := hIn u hu_in
    rw [hu_true] at hu_false; exact Bool.false_ne_true hu_false.symm
  | pack disj =>
    intro inL outL hnd_out hIn hOut hchk
    unfold checkTree at hchk
    have hc := (Bool.and_eq_true _ _).mp hchk
    have hlt : n - outL.length < target + disj.length := of_decide_eq_true hc.1
    obtain ⟨dr, hdr_len, hdr_nd, hdr_prop⟩ := checkDisj_sound isEdge A hfree inL outL hIn disj [] hc.2
    have hnd_both : nodupB n (dr ++ outL) := by
      clear hc hchk hlt hdr_len
      induction dr with
      | nil => exact hnd_out
      | cons x xs ihd =>
        rcases hdr_nd with ⟨hxn, hxnot, hxs⟩
        have hx_notOut := (hdr_prop x (List.Mem.head xs)).1
        refine ⟨hxn, fun hm => ?_, ihd hxs (fun u hu => hdr_prop u (List.Mem.tail x hu))⟩
        cases List.mem_append.mp hm with
        | inl h1 => exact hxnot h1
        | inr h2 => exact hx_notOut h2
    have hA_disj : ∀ i, i < n →
        (if h : i < n then A ⟨i, h⟩ else false) = true → memN i (dr ++ outL) = false := by
      intro i hi hAi; simp only [hi, ↓reduceDIte] at hAi
      apply (memN_eq_false_iff i (dr ++ outL)).mpr
      intro hm; cases List.mem_append.mp hm with
      | inl hm1 => obtain ⟨_, _, _, hf⟩ := hdr_prop i hm1; rw [hAi] at hf; exact Bool.false_ne_true hf.symm
      | inr hm2 => obtain ⟨_, hf⟩ := hOut i hm2; rw [hAi] at hf; exact Bool.false_ne_true hf.symm
    have hsum := countNat_add_disj (fun i => if h : i < n then A ⟨i, h⟩ else false)
      (fun i => memN i (dr ++ outL)) n hA_disj
    have hle_n : countNat (fun i => (if h : i < n then A ⟨i, h⟩ else false) || memN i (dr ++ outL)) n ≤ n :=
      Nat.le_trans (countNat_le_of_imp _ (fun _ => true) n (fun _ _ _ => rfl))
        (by rw [countNat_const_true]; exact Nat.le_refl n)
    rw [← countNat_eq_countFin, countNat_memN_eq_length n (dr ++ outL) hnd_both, List.length_append, hdr_len] at hsum
    omega
  | force v e rest ih =>
    intro inL outL hnd_out hIn hOut hchk
    unfold checkTree at hchk
    split at hchk
    · rename_i hcond
      have hc1 := (Bool.and_eq_true _ _).mp hcond
      have hc2 := (Bool.and_eq_true _ _).mp hc1.1
      have hc3 := (Bool.and_eq_true _ _).mp hc2.1
      have hc4 := (Bool.and_eq_true _ _).mp hc3.1
      have hc5 := (Bool.and_eq_true _ _).mp hc4.1
      have hv_lt : v < n := of_decide_eq_true hc5.1
      have hv_notOut : v ∉ outL :=
        (memN_eq_false_iff v outL).mp (by have := hc4.2; revert this; cases memN v outL <;> simp)
      have hv_false : A ⟨v, hv_lt⟩ = false := by
        obtain ⟨u, hu_e, _, hu_false⟩ := hfree e hc3.2
        have huv := (allB_eq_true_iff _ e).mp hc1.2 u hu_e
        cases hbeq : (u == v) with
        | true => have heq : u = v := eq_of_beq hbeq; subst heq; exact hu_false
        | false =>
          simp only [hbeq, Bool.false_or] at huv
          obtain ⟨_, hu_true⟩ := hIn u ((memN_eq_true_iff u inL).mp huv)
          rw [hu_true] at hu_false; exact absurd hu_false.symm Bool.false_ne_true
      exact ih inL (v :: outL) ⟨hv_lt, hv_notOut, hnd_out⟩ hIn
        (fun u hu => by cases hu with | head => exact ⟨hv_lt, hv_false⟩ | tail _ hm => exact hOut u hm) hchk
    · cases hchk
  | branch v tIn tOut ihIn ihOut =>
    intro inL outL hnd_out hIn hOut hchk
    unfold checkTree at hchk
    split at hchk
    · rename_i hcond
      have hc1 := (Bool.and_eq_true _ _).mp hcond
      have hc2 := (Bool.and_eq_true _ _).mp hc1.1
      have hv_lt : v < n := of_decide_eq_true hc2.1
      have hv_notOut : v ∉ outL :=
        (memN_eq_false_iff v outL).mp (by have := hc1.2; revert this; cases memN v outL <;> simp)
      have hboth := (Bool.and_eq_true _ _).mp hchk
      cases hAv : A ⟨v, hv_lt⟩ with
      | true =>
        exact ihIn (v :: inL) outL hnd_out
          (fun u hu => by cases hu with | head => exact ⟨hv_lt, hAv⟩ | tail _ hm => exact hIn u hm) hOut hboth.1
      | false =>
        exact ihOut inL (v :: outL) ⟨hv_lt, hv_notOut, hnd_out⟩ hIn
          (fun u hu => by cases hu with | head => exact ⟨hv_lt, hAv⟩ | tail _ hm => exact hOut u hm) hboth.2
    · cases hchk

theorem verify_sound {n target : Nat} (isEdge : List Nat → Bool) (A : Fin n → Bool)
    (initIn initOut : List Nat) (t : HTree)
    (hfree : ∀ e, isEdge e = true → ∃ u, u ∈ e ∧ ∃ h : u < n, A ⟨u, h⟩ = false)
    (hnd_out : nodupB n initOut)
    (hIn : ∀ u, u ∈ initIn → ∃ h : u < n, A ⟨u, h⟩ = true)
    (hOut : ∀ u, u ∈ initOut → ∃ h : u < n, A ⟨u, h⟩ = false)
    (hver : checkTree isEdge n target initIn initOut t = true) :
    countFin A < target := by
  apply Classical.byContradiction
  intro hnot
  exact checkTree_sound isEdge A hfree (by omega) t initIn initOut hnd_out hIn hOut hver

end HyperTree
end Unexplored
