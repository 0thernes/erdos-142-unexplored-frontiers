# Six Unexplored Frontiers of Additive Combinatorics and Erdős Problem #142 in Zero-Mathlib Lean 4 (`0TH-2026-087`)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
**Toolchain:** Lean `4.36.0` (zero Mathlib, `autoImplicit = false`, `warningAsError = true`, `leanchecker --fresh` verified)
**Licenses:** Code (`Apache-2.0`, see `LICENSE`) · Monograph & Docs (`CC-BY-4.0`, see `LICENSE-DOCS`)
**Status:** Research preprint — **not externally peer reviewed**; AI assistance under human direction is explicitly disclosed (`LIMITATIONS.md`).

---

## Executive Summary (6 Pillars · 11 Crowns · 16 Lean Files · 13,989 Lines · 481 Theorems)

This repository delivers a standalone, zero-Mathlib, zero-floating-point Lean 4.36.0 formalization across six additive-combinatorial and extremal frontiers surrounding Erdős Problem #142:

1. **Pillar 1 — Effective Double-Exponential Fourier Roth (1953) & Varnavides (1959) (`Unexplored/IntegerRoth*.lean`):**
   - **Crown 1 (`roth_1953_integer_effective_quantitative` + `rothN0_double_exp_upper`):** Zero-Mathlib, zero-real-analysis formalization of Roth's original 1953 Fourier-analytic density increment over exact Gaussian rationals $\mathbb{Q}(i)$ (no Szemerédi Regularity Lemma), proving $\forall D \ge 1, N \ge \mathrm{rothN0}(D), A \subseteq [0, N)$ 3-AP-free $\implies D |A| < N$ with machine-checked double-exponential bound $\mathrm{rothN0}(D) \le 2^{2^{16384 D}}$ ($r_3(N) = O(N/\log\log N)$, zero `Classical.choice` in the bound!), strictly strengthening the tower-type regularity proof in `0TH-2026-086`.
   - **Crown 2 (`varnavides_integer_3ap_supersaturation`):** Quantitative integer 3-AP supersaturation $N^2 \le 64 D^2 (\mathrm{rothN0}(2D))^3 \cdot \#\mathrm{3AP}(A)$.
2. **Pillar 2 — Croot–Sisask (2010, *GAFA*) Almost-Periodicity & Kelley–Meka (2023) Physical-Space Engine (`Unexplored/CrootSisaskKelleyMeka.lean`):**
   - **Crown 3 (`croot_sisask_almost_periodicity_L2`, `_L4`):** Exact cleared-integer combinatorial Croot–Sisask almost-periodicity in both $L^2$ ($8 k |B|^2 \|f\|_2^2$) and $L^4$ ($1536 k^2 |B|^4 \|f\|_4^4$) over arbitrary finite abelian groups `AbGroup n`.
   - **Crown 4 (`kelley_meka_physical_all_degree_positivity`, `_sifting_L2m`, `_3ap_free_additive_energy_excess`):** Fourier-free physical-space all-degree positivity ($\forall k \in \mathbb{N}$), $L^{2m}$-sifting density lower bound, and sharp 3-AP-free additive-energy variance bound $|A|(|A|^2-n)^2 \le (n-|A|)(nE(A)-|A|^4)$.
3. **Pillar 3 — 3D Corners, Infinite Non-Abelian Closed Forms, and Complete Order 26–30 Classification (`Unexplored/Corners3DAndNonAbelian30.lean`):**
   - **Crown 5 (`corners3D_Z3_exact_and_lp_gap`, `corners3D_F3n_all_n_upper`):** Strict $20 \to 18$ LP fractional packing integrality gap in $(\mathbb{Z}/3\mathbb{Z})^3$ and unconditional all-$n \ge 1$ ceiling $3 c_3(\mathbb{F}_3^n) \le 2 \cdot 27^n$ (independently cross-verifying $c_3(\mathbb{Z}/3\mathbb{Z}) = 18$, which is credited to `0TH-2026-085`).
   - **Crown 6 (`dihedral_prog_exact`, `dihedral_eq_exact`, `dicyclic_eq_exact`):** Brand-new unconditional all-$m$ exact equation-3-AP formulas via square-locking: $r_3^{\mathrm{eq}}(D_{2m}) = m + 1$ (odd) / $m + 2$ (even) ($\forall m \ge 3$) and $r_3^{\mathrm{eq}}(\mathrm{Dic}_{4m}) = 2m$ (odd) / $2m + 2$ (even) ($\forall m \ge 2$), alongside $r_3^{\mathrm{prog}}(D_{2m}) = 2 r_3(\mathbb{Z}/m\mathbb{Z})$ (credited to `0TH-2026-084`).
   - **Crown 7 (All 8 non-abelian groups of orders 26–30):** Seven brand-new exact determinations $D_{26}(8,14)$, $C_9 \rtimes C_3(8,8)$, $D_{28}(12,16)$, $\mathrm{Dic}_{28}(8,14)$, $D_{30}(8,16)$, $C_3 \times D_{10}(8,12)$, and $C_5 \times S_3(8,10)$, plus independent `HyperTree` + explicit `autHeis` cross-verification of $\mathrm{Heis}_3(\mathbb{F}_3)(9,10)$ (credited to `0TH-2026-085`).
4. **Pillar 4 — Unconditional All-$N$ $k=4$ Saturation (`Unexplored/SaturationK4AndShannonTower.lean`):**
   - **Crown 8 (`saturation_k4_all_N`):** For EVERY $N \in \mathbb{N}$ and EVERY maximal 4-AP-free subset $A \subseteq [0, N)$, $3(N-1) \le 2|A|^2$ ($s_4(N) \ge \sqrt{3/2}\sqrt{N-1} \approx 1.224745\sqrt{N-1}$, zero linear error term) and corollary $25(N-1) \le 18|A|^2$.
5. **Pillar 5 — All-$t$ Erdős #160 Cyclic-Lift Towers & Consecutive Paley–Sárközy Closures Through $p = 541$ (`Unexplored/Paley541AndErdos160.lean`):**
   - **Crown 9 (`erdos160_cyclic_lift_all_t`, `erdos160_tower_43_9_all_t`, `_41_9_all_t`, `_31_8_all_t`):** Universal base-$m$ cyclic product-coloring lift $h(m^t) \le C^t$ ($\forall t \in \mathbb{N}$), instantiated with $h(43^t) \le 9^t$ ($\log_{43} 9 \approx 0.584182$), $h(41^t) \le 9^t$, and $h(31^t) \le 8^t$, strictly improving `0TH-2026-082`'s formalized $h(23^t) \le 7^t$ (while explicitly noting Zach Hunter's sharper non-cyclic asymptotic bound $N^{\log 3/\log 22 + o(1)}$).
   - **Crown 10 (`paley_sarkozy_449..541_exact`):** Three brand-new consecutive pure-kernel Paley–Sárközy closures $\alpha(P_{509}) = 9$, $\alpha(P_{521}) = 9$, and $\alpha(P_{541}) = 11$, extending unbroken formal coverage from 44 primes ($\le 461$, `0TH-2026-086`) to **47 consecutive primes $p \equiv 1 \pmod 4$ through $p = 541$** (cross-verifying $449, 457, 461$ from `0TH-2026-086`).
6. **Pillar 6 — Universal 2-Parameter & Fermat Odd-Cycle Shannon Capacity Towers + 8 Zero-Overlap $D=8$ Records (`Unexplored/SaturationK4AndShannonTower.lean`):**
   - **Crown 11a–11b (`shannon_capacity_two_param_infinite_tower`, `_fermat_tower_all_b`, `shannon_fermat_c65_and_c257_records`):** $\forall b \ge 1, j \ge 2^b, n \ge 2^b j + 1$: $\alpha(C_n^{2b}) \ge (j^2+1)n^{2b-2}$, specializing at $n = 4^b+1$ to $\alpha(C_{4^b+1}^{2b}) \ge (4^b+1)^{2b-1}$ — certifying $\Theta(C_{65}) \ge 65^{5/6} > 32.416127400968$ (strictly beating `0TH-2026-084`'s $32.358681$) and $\Theta(C_{257}) \ge 257^{7/8} > 128.437393344614$.
   - **Crown 11c (`c47..c83_shannon_d8_record`):** Eight new zero-overlap $D=8$ records ($C_{47}, C_{51}, C_{55}, C_{59}, C_{71}, C_{75}, C_{79}, C_{83}$) with exact 12-decimal integer floors.

---

## Honest Scope & Open Problems

Erdős Problem #142 (\$10,000), asymptotic bounds on $r_3(N), r_4(N), r_k(N)$ beyond Kelley–Meka / Green–Tao / Leng–Sah--Sawhney, asymptotic Erdős Problem #160, exact values of $\Theta(C_n)$ ($n \ge 7$), and Singularities `S1`–`S5` remain **OPEN**. See `CLAIMS.md`, `LIMITATIONS.md`, and `STATEMENT_FIDELITY.md` for full epistemic boundaries and prior-work attribution.

---

## Quick Verification Commands

```bash
lake build UnexploredFrontiers Challenge Solution VerifyAxioms
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env leanchecker --fresh UnexploredFrontiers
lake env leanchecker --fresh Solution
python3 scripts/verify_unexplored.py --with-lean
```

---

## Verbatim `VerifyAxioms.lean` Output (64 / 64 Audited Declarations)

```text
'UnexploredFrontiers.unexplored_frontiers_master_crown_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_all_unexplored_frontiers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.IntegerRoth.roth_1953_integer_effective_quantitative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Unexplored.IntegerRoth.rothN0_double_exp_upper' depends on axioms: [propext, Quot.sound]
'Unexplored.IntegerRoth.varnavides_integer_3ap_supersaturation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Unexplored.CrootSisaskKM.croot_sisask_almost_periodicity_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.CrootSisaskKM.croot_sisask_almost_periodicity_L4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.CrootSisaskKM.kelley_meka_physical_all_degree_positivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Unexplored.CrootSisaskKM.kelley_meka_physical_sifting_L2m' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.CrootSisaskKM.kelley_meka_3ap_free_additive_energy_excess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Unexplored.Corners3DNonAbelian.corners3D_Z3_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.corners3D_Z3_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.corners3D_Z3_exact_and_lp_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Unexplored.Corners3DNonAbelian.corners3D_F3n_all_n_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.dihedral_prog_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.dihedral_eq_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.dicyclic_eq_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.dihedral_26_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.heis3_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.c9c3_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.dihedral_28_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.dicyclic_28_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.dihedral_30_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.c3d10_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.Corners3DNonAbelian.c5s3_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.SatK4Shannon.saturation_k4_all_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.PaleyErdos160.erdos160_cyclic_lift_all_t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.PaleyErdos160.erdos160_tower_43_9_all_t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.PaleyErdos160.erdos160_tower_41_9_all_t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.PaleyErdos160.erdos160_tower_31_8_all_t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.PaleyErdos160.paley_sarkozy_449_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.PaleyErdos160.paley_sarkozy_457_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.PaleyErdos160.paley_sarkozy_461_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.PaleyErdos160.paley_sarkozy_509_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.PaleyErdos160.paley_sarkozy_521_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.PaleyErdos160.paley_sarkozy_541_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.SatK4Shannon.shannon_capacity_two_param_infinite_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Unexplored.SatK4Shannon.shannon_capacity_fermat_tower_all_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.SatK4Shannon.shannon_fermat_c65_and_c257_records' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.SatK4Shannon.c47_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.SatK4Shannon.c51_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.SatK4Shannon.c55_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.SatK4Shannon.c59_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.SatK4Shannon.c71_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.SatK4Shannon.c75_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.SatK4Shannon.c79_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Unexplored.SatK4Shannon.c83_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.NonVacuity.roth_nonvacuity' depends on axioms: [propext, Quot.sound]
'Solution.NonVacuity.croot_sisask_kelley_meka_nonvacuity' depends on axioms: [propext]
'Solution.NonVacuity.saturation_k4_nonvacuity' depends on axioms: [propext, Quot.sound]
'Solution.NonVacuity.erdos160_and_paley_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.NonVacuity.shannon_fermat_b1_recovers_c5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.AdversarialTests.empty_4ap_free_violates_saturation' does not depend on any axioms
'Solution.AdversarialTests.corners3D_Z3_no_size_19' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.AdversarialTests.heis3_eq_beats_f3_3_and_stops_at_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.AdversarialTests.erdos160_strict_exponent_beat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.AdversarialTests.shannon_c65_strictly_beats_084' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.AdversarialTests.paley_541_no_size_12' depends on axioms: [propext, Classical.choice, Quot.sound]
```
