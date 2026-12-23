/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar-grade Problem Specification (`Challenge.lean`) for
`0thernes/erdos-142-unexplored-frontiers` (`0TH-2026-086`).
Contains ONLY pure `Prop` definitions (`C1`..`C6`) — ZERO `sorry`, ZERO axioms —
discharged completely in `Solution.lean`.
-/
import Unexplored.IntegerRothFinal
import Unexplored.CrootSisaskKelleyMeka
import Unexplored.Corners3DAndNonAbelian30
import Unexplored.Paley541AndErdos160
import Unexplored.SaturationK4AndShannonTower

namespace Challenge

open Unexplored.IntegerRoth
open Unexplored.CrootSisaskKM
open Unexplored.HyperTree
open Unexplored.Corners3DNonAbelian
open Unexplored.PaleyCore
open Unexplored.PaleyErdos160
open Unexplored.SatK4Shannon

/-- **Challenge C1 (Crowns 1 & 2):**
    Effective quantitative integer Roth's Theorem (1953) with machine-checked
    double-exponential upper bound `rothN0 D ≤ 2^(2^(16384 * D))` (`r_3(N) = O(N / log log N)`),
    together with quantitative Varnavides (1959) integer 3-AP supersaturation. -/
def C1_IntegerRothAndVarnavides : Prop :=
  (∀ D : Nat, 1 ≤ D → ∀ N : Nat, ∀ A : Nat → Bool, rothN0 D ≤ N → ThreeAPFree N A →
      D * countIn N A < N) ∧
  (∀ D : Nat, 1 ≤ D → rothN0 D ≤ 2 ^ (2 ^ (16384 * D))) ∧
  (∀ D N : Nat, ∀ A : Nat → Bool, 1 ≤ D → 8 * D * rothN0 (2 * D) ≤ N → N ≤ D * countIn N A →
      N * N ≤ 64 * (D * D) * (rothN0 (2 * D) ^ 3) * count3AP N A)

/-- **Challenge C2 (Crowns 3 & 4):**
    Zero-Mathlib combinatorial Croot–Sisask almost-periodicity in `L²` and `L⁴` plus
    Kelley–Meka physical-space all-degree positivity, `L^(2m)`-sifting, and sharp
    additive-energy variance lower bound over every finite abelian group `AbGroup n`. -/
def C2_CrootSisaskAndKelleyMeka : Prop :=
  (∀ (n : Nat) (G : AbGroup n) (f : Fin n → Int) (B S U : Fin n → Bool) (k : Nat),
      (∀ b s, B b = true → S s = true → U (G.add b s) = true) →
      0 < cardFin B → 0 < cardFin U →
      ∃ S0 : Fin n → Bool,
        (∀ s, S0 s = true → S s = true) ∧
        cardFin S * (cardFin B) ^ k ≤ 2 * (cardFin U) ^ k * cardFin S0 ∧
        ∀ s1 s2 : Fin n, S0 s1 = true → S0 s2 = true →
          let t := G.sub s1 s2
          ((k : Int) * (k : Int)) *
            finSum (fun x => (convInd G f B (G.add x t) - convInd G f B x) *
                             (convInd G f B (G.add x t) - convInd G f B x)) ≤
          8 * (k : Int) * (cardFin B * cardFin B) * normL2Sq f) ∧
  (∀ (n : Nat) (G : AbGroup n) (f : Fin n → Int) (B S U : Fin n → Bool) (k : Nat),
      (∀ b s, B b = true → S s = true → U (G.add b s) = true) →
      0 < cardFin B → 0 < cardFin U →
      ∃ S0 : Fin n → Bool,
        (∀ s, S0 s = true → S s = true) ∧
        cardFin S * (cardFin B) ^ k ≤ 2 * (cardFin U) ^ k * cardFin S0 ∧
        ∀ s1 s2 : Fin n, S0 s1 = true → S0 s2 = true →
          let t := G.sub s1 s2
          ((k : Int) ^ 4) * finSum (fun x => (convInd G f B (G.add x t) - convInd G f B x) ^ 4) ≤
          1536 * ((k : Int) * (k : Int)) * (cardFin B ^ 4) * normL4Pow4 f) ∧
  (∀ (n : Nat) (G : AbGroup n) (A : Fin n → Bool) (g : Fin n → Int) (k : Nat),
      tupleSum A k (fun a => tupleSum A k (fun b =>
        finSum (fun z => g z * g (G.add z (G.sub (tupleAdd G k a) (tupleAdd G k b)))))) =
      finSum (fun z => tupleSum A k (fun a => g (G.add z (tupleAdd G k a))) *
                       tupleSum A k (fun b => g (G.add z (tupleAdd G k b)))) ∧
      0 ≤ tupleSum A k (fun a => tupleSum A k (fun b =>
        finSum (fun z => g z * g (G.add z (G.sub (tupleAdd G k a) (tupleAdd G k b))))))) ∧
  (∀ (n : Nat) (G : AbGroup n) (A B : Fin n → Bool) (m : Nat) (C Lam : Int),
      1 ≤ m → 0 ≤ C → 2 * (C ^ (2 * m)) ≤ Lam →
      Lam * ((cardFin A * cardFin B) ^ (2 * m)) ≤
        ((n : Int) ^ (2 * m - 1)) * finSum (fun x => diffConv G A B x ^ (2 * m)) →
      let T : Fin n → Bool := fun x => decide (C * cardFin A * cardFin B ≤ (n : Int) * diffConv G A B x)
      Lam * (n : Int) * ((cardFin A * cardFin B) ^ (2 * m)) ≤
      2 * cardFin T * (((n : Int) * cardFin A) ^ (2 * m))) ∧
  (∀ (n : Nat) (G : AbGroup n) (half : Fin n → Fin n),
      (∀ x, G.add (half x) (half x) = x) →
      ∀ (A : Fin n → Bool),
        (∀ x y z : Fin n, A x = true → A y = true → A z = true →
          G.add x z = G.add y y → x = y) →
        let repA : Fin n → Int := fun z => finSum (fun x => if A x && A (G.sub z x) then 1 else 0)
        let energyA : Int := finSum (fun z => repA z * repA z)
        cardFin A * ((cardFin A * cardFin A - (n : Int)) * (cardFin A * cardFin A - (n : Int))) ≤
        ((n : Int) - cardFin A) * ((n : Int) * energyA - (cardFin A ^ 4)))

/-- **Challenge C3 (Crowns 5, 6, 7):**
    Exact 3D corners `c_3(ℤ/3ℤ) = 18` with strict `20 → 18` LP gap and all-`n` ceiling
    `3 · c_3(𝔽_3^n) ≤ 2 · 27^n`; infinite exact `D_{2m}` & `Dic_{4m}` closed forms; and
    complete exact classification of all 8 non-abelian groups of orders 26–30. -/
def C3_Corners3DAndNonAbelian : Prop :=
  ((Is3DCornerFree3 corners3DWitness ∧ countFin corners3DWitness = 18) ∧
   (∀ A : Fin 27 → Bool, Is3DCornerFree3 A → countFin A ≤ 18) ∧
   (27 * 3 = 81 ∧ 81 / 4 = 20 ∧ 18 < 20)) ∧
  (∀ n : Nat, 1 ≤ n → ∀ A : Fin (pow27 n) → Bool, Is3DCornerFreeFn n A →
      3 * countFin A ≤ 2 * pow27 n) ∧
  (∀ m : Nat, 3 ≤ m →
      (∀ A : Fin (2 * m) → Bool, IsProg3APFree (mulDih m) A →
        ∃ A0 A1 : Fin m → Bool, IsProg3APFree (mulCyclic m) A0 ∧
          IsProg3APFree (mulCyclic m) A1 ∧ countFin A = countFin A0 + countFin A1) ∧
      (∀ B : Fin m → Bool, IsProg3APFree (mulCyclic m) B →
        ∃ A : Fin (2 * m) → Bool, IsProg3APFree (mulDih m) A ∧ countFin A = 2 * countFin B)) ∧
  (∀ m : Nat, 3 ≤ m →
      let target := if m % 2 = 1 then m + 1 else m + 2
      (∃ W : Fin (2 * m) → Bool, IsEq3APFree (mulDih m) W ∧ countFin W = target) ∧
      (∀ A : Fin (2 * m) → Bool, IsEq3APFree (mulDih m) A → countFin A ≤ target)) ∧
  (∀ m : Nat, 2 ≤ m →
      let target := if m % 2 = 1 then 2 * m else 2 * m + 2
      (∃ W : Fin (4 * m) → Bool, IsEq3APFree (mulDic m) W ∧ countFin W = target) ∧
      (∀ A : Fin (4 * m) → Bool, IsEq3APFree (mulDic m) A → countFin A ≤ target)) ∧
  (((∃ W : Fin 26 → Bool, IsProg3APFree (mulDih 13) W ∧ countFin W = 8) ∧
    (∀ A : Fin 26 → Bool, IsProg3APFree (mulDih 13) A → countFin A ≤ 8)) ∧
   ((∃ W : Fin 26 → Bool, IsEq3APFree (mulDih 13) W ∧ countFin W = 14) ∧
    (∀ A : Fin 26 → Bool, IsEq3APFree (mulDih 13) A → countFin A ≤ 14))) ∧
  (((∃ W : Fin 27 → Bool, IsProg3APFree mulHeis W ∧ countFin W = 9) ∧
    (∀ A : Fin 27 → Bool, IsProg3APFree mulHeis A → countFin A ≤ 9)) ∧
   ((∃ W : Fin 27 → Bool, IsEq3APFree mulHeis W ∧ countFin W = 10) ∧
    (∀ A : Fin 27 → Bool, IsEq3APFree mulHeis A → countFin A ≤ 10))) ∧
  (((∃ W : Fin 27 → Bool, IsProg3APFree mulC9C3 W ∧ countFin W = 8) ∧
    (∀ A : Fin 27 → Bool, IsProg3APFree mulC9C3 A → countFin A ≤ 8)) ∧
   ((∃ W : Fin 27 → Bool, IsEq3APFree mulC9C3 W ∧ countFin W = 8) ∧
    (∀ A : Fin 27 → Bool, IsEq3APFree mulC9C3 A → countFin A ≤ 8))) ∧
  (((∃ W : Fin 28 → Bool, IsProg3APFree (mulDih 14) W ∧ countFin W = 12) ∧
    (∀ A : Fin 28 → Bool, IsProg3APFree (mulDih 14) A → countFin A ≤ 12)) ∧
   ((∃ W : Fin 28 → Bool, IsEq3APFree (mulDih 14) W ∧ countFin W = 16) ∧
    (∀ A : Fin 28 → Bool, IsEq3APFree (mulDih 14) A → countFin A ≤ 16))) ∧
  (((∃ W : Fin 28 → Bool, IsProg3APFree (mulDic 7) W ∧ countFin W = 8) ∧
    (∀ A : Fin 28 → Bool, IsProg3APFree (mulDic 7) A → countFin A ≤ 8)) ∧
   ((∃ W : Fin 28 → Bool, IsEq3APFree (mulDic 7) W ∧ countFin W = 14) ∧
    (∀ A : Fin 28 → Bool, IsEq3APFree (mulDic 7) A → countFin A ≤ 14))) ∧
  (((∃ W : Fin 30 → Bool, IsProg3APFree (mulDih 15) W ∧ countFin W = 8) ∧
    (∀ A : Fin 30 → Bool, IsProg3APFree (mulDih 15) A → countFin A ≤ 8)) ∧
   ((∃ W : Fin 30 → Bool, IsEq3APFree (mulDih 15) W ∧ countFin W = 16) ∧
    (∀ A : Fin 30 → Bool, IsEq3APFree (mulDih 15) A → countFin A ≤ 16))) ∧
  (((∃ W : Fin 30 → Bool, IsProg3APFree mulC3D10 W ∧ countFin W = 8) ∧
    (∀ A : Fin 30 → Bool, IsProg3APFree mulC3D10 A → countFin A ≤ 8)) ∧
   ((∃ W : Fin 30 → Bool, IsEq3APFree mulC3D10 W ∧ countFin W = 12) ∧
    (∀ A : Fin 30 → Bool, IsEq3APFree mulC3D10 A → countFin A ≤ 12))) ∧
  (((∃ W : Fin 30 → Bool, IsProg3APFree mulC5S3 W ∧ countFin W = 8) ∧
    (∀ A : Fin 30 → Bool, IsProg3APFree mulC5S3 A → countFin A ≤ 8)) ∧
   ((∃ W : Fin 30 → Bool, IsEq3APFree mulC5S3 W ∧ countFin W = 10) ∧
    (∀ A : Fin 30 → Bool, IsEq3APFree mulC5S3 A → countFin A ≤ 10)))

/-- **Challenge C4 (Crown 8):**
    Unconditional all-`N` `k = 4` saturation bound `3 * (N - 1) ≤ 2 * |A|²`
    (`s_4(N) ≥ √(3/2) √(N - 1)`, zero linear error term) and its corollary `25(N - 1) ≤ 18|A|²`. -/
def C4_SaturationK4AllN : Prop :=
  ∀ N : Nat, ∀ A : Nat → Bool, IsMaximal4APFree N A →
    3 * (N - 1) ≤ 2 * (countB A N * countB A N) ∧
    25 * (N - 1) ≤ 18 * (countB A N * countB A N)

/-- **Challenge C5 (Crowns 9 & 10):**
    All-`t` Erdős #160 towers `h(43^t) ≤ 9^t`, `h(41^t) ≤ 9^t`, `h(31^t) ≤ 8^t` strictly beating
    `log_23(7)`, plus all 6 consecutive exact Paley–Sárközy closures `449 ≤ p ≤ 541`. -/
def C5_Erdos160TowerAndPaley541 : Prop :=
  ((∀ t : Nat, IsErdos160Coloring (43 ^ t) (9 ^ t) (liftColoring 43 9 (fun r => erdos160Base43.getD r 0) t)) ∧
   (43 ^ 584 < 9 ^ 1000 ∧ 9 ^ 1000 < 43 ^ 585 ∧ 23 ^ 620 < 7 ^ 1000)) ∧
  ((∀ t : Nat, IsErdos160Coloring (41 ^ t) (9 ^ t) (liftColoring 41 9 (fun r => erdos160Base41.getD r 0) t)) ∧
   (41 ^ 591 < 9 ^ 1000 ∧ 9 ^ 1000 < 41 ^ 592)) ∧
  ((∀ t : Nat, IsErdos160Coloring (31 ^ t) (8 ^ t) (liftColoring 31 8 (fun r => erdos160Base31.getD r 0) t)) ∧
   (31 ^ 605 < 8 ^ 1000 ∧ 8 ^ 1000 < 31 ^ 606)) ∧
  ((IsSqDiffFree 449 paleyW449 ∧ paleyW449.length = 9) ∧ (∀ A, IsSqDiffFree 449 A → A.length ≤ 9)) ∧
  ((IsSqDiffFree 457 paleyW457 ∧ paleyW457.length = 11) ∧ (∀ A, IsSqDiffFree 457 A → A.length ≤ 11)) ∧
  ((IsSqDiffFree 461 paleyW461 ∧ paleyW461.length = 11) ∧ (∀ A, IsSqDiffFree 461 A → A.length ≤ 11)) ∧
  ((IsSqDiffFree 509 paleyW509 ∧ paleyW509.length = 9) ∧ (∀ A, IsSqDiffFree 509 A → A.length ≤ 9)) ∧
  ((IsSqDiffFree 521 paleyW521 ∧ paleyW521.length = 9) ∧ (∀ A, IsSqDiffFree 521 A → A.length ≤ 9)) ∧
  ((IsSqDiffFree 541 paleyW541 ∧ paleyW541.length = 11) ∧ (∀ A, IsSqDiffFree 541 A → A.length ≤ 11))

/-- **Challenge C6 (Crown 11):**
    Universal 2-parameter infinite Shannon capacity tower, Fermat tower `C_{4^b+1}`, exact
    12-decimal `C_65` & `C_257` world records, and 8 zero-overlap `D = 8` records (`C_47..C_83`). -/
def C6_ShannonFermatAndD8Records : Prop :=
  (∀ b j n : Nat, 1 ≤ b → 2 ^ b ≤ j → 2 ^ b * j + 1 ≤ n →
      HasCycleStrongPowIndep n (2 * b) ((j * j + 1) * n ^ (2 * b - 2))) ∧
  (∀ b : Nat, 1 ≤ b → HasCycleStrongPowIndep (4 ^ b + 1) (2 * b) ((4 ^ b + 1) ^ (2 * b - 1))) ∧
  ((HasCycleStrongPowIndep 65 6 (65 ^ 5) ∧ 32416127400968 ^ 6 ≤ 65 ^ 5 * (10 ^ 12) ^ 6) ∧
   (HasCycleStrongPowIndep 257 8 (257 ^ 7) ∧ 128437393344614 ^ 8 ≤ 257 ^ 7 * (10 ^ 12) ^ 8)) ∧
  (HasCycleStrongPowIndep 47 8 80729442464 ∧ 23087610877827 ^ 8 ≤ 80729442464 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 51 8 157311218853 ∧ 25095448517506 ^ 8 ≤ 157311218853 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 55 8 291145435625 ∧ 27102774284188 ^ 8 ≤ 291145435625 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 59 8 515460419579 ∧ 29108807586956 ^ 8 ≤ 515460419579 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 71 8 2308041338506 ∧ 35107948117170 ^ 8 ≤ 2308041338506 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 75 8 3588046875000 ∧ 37098578019097 ^ 8 ≤ 3588046875000 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 79 8 5466371217783 ∧ 39103208184813 ^ 8 ≤ 5466371217783 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 83 8 8153814131010 ∧ 41107408702360 ^ 8 ≤ 8153814131010 * (10 ^ 12) ^ 8)

end Challenge
