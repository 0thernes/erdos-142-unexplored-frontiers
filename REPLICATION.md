# Replication Guide — `erdos-142-unexplored-frontiers` (`0TH-2026-087`)

All commands below assume a clean checkout of `https://github.com/0thernes/erdos-142-unexplored-frontiers` with `elan` (Lean 4) and Python 3.10+ installed. Zero external Lean packages (zero Mathlib) and zero third-party Python packages are required.

## 1. Verify Checksums

```bash
sha256sum -c CHECKSUMS.sha256
```

## 2. Clean Zero-Mathlib Lean 4.36.0 Build

```bash
# Toolchain is pinned in lean-toolchain (leanprover/lean4:v4.36.0)
lake build UnexploredFrontiers Challenge Solution VerifyAxioms
```

Expected: exit code `0`, zero warnings (`warningAsError = true`, `autoImplicit = false`). Note that `Unexplored.Paley541AndErdos160` evaluates six pure-kernel (`decide +kernel`) Paley–Sárközy clique-exhaustion trees through $p = 541$ and takes approximately 4–6 minutes on a single core.

## 3. Kernel Axiom Audit

```bash
lake env lean -DwarningAsError=true VerifyAxioms.lean
```

Expected: exit code `0`, 64 audited declarations, every single one depending strictly on a subset of `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms). Compare against `audit_artifacts/verify_axioms_output.txt`.

## 4. Independent Fresh Kernel Replay (`leanchecker --fresh`)

```bash
lake env leanchecker --fresh UnexploredFrontiers
lake env leanchecker --fresh Solution
```

Expected: both commands exit with status `0`.

## 5. Independent Zero-Float Python Oracle & Live Kernel Tamper Test

```bash
python3 scripts/verify_unexplored.py --with-lean
```

This script:
1. Self-audits its own AST to confirm zero floating-point literals, zero `float()` calls, zero `/` (`ast.Div`), and zero float-math imports.
2. Independently checks exact-integer witnesses, algebraic identities, negative controls, cyclic quotient coverings, and exact 12-decimal integer power brackets across all 6 pillars.
3. Scans all 16 `.lean` files for banned tokens (`sorry`, `admit`, `native_decide`, `decide +native`, `unsafe`, `partial`, `@[extern]`, `@[implemented_by]`, custom `axiom`).
4. Runs `VerifyAxioms.lean` and checks every axiom list programmatically.
5. Compiles two isolated temporary tamper files (`theorem tamper_sorry : 1 = 2 := by sorry` and `theorem tamper_false : 1 = 2 := by decide`) and asserts both fail with non-zero exit code.

## 6. Recompile AMS-LaTeX Monograph (Optional)

```bash
cd paper
tectonic -X compile main.tex --outdir build --keep-intermediates
```
