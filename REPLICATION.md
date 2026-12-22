# Independent Replication Guide (`Campaign v64.0`)

## Prerequisites

- **Lean 4.36.0** (`elan` automatically installs the pinned toolchain from [`lean-toolchain`](lean-toolchain): `leanprover/lean4:v4.36.0`; zero Mathlib downloads required).
- **Python 3.11+** (pure standard library only — zero third-party packages).
- **Optional (PDF rebuild):** `tectonic` or `pdflatex` (AMS-LaTeX).

## Step-by-Step Verification

### 1. Build All 27 Zero-Mathlib Lean 4.36.0 Modules

```bash
lake build CampaignV64 VerifyAxioms
```

Expected: `0` errors, `0` warnings (`autoImplicit = false`, `warningAsError = true`).

### 2. Verify All 34 Crown Axiom Prints

```bash
lake env lean -DwarningAsError=true VerifyAxioms.lean
```

Expected: Exact match with [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt). Every declaration must depend strictly on standard axioms within `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).

### 3. Independent Fresh Kernel Replay (`leanchecker`)

```bash
lake env leanchecker --fresh CampaignV64
```

Expected: Exit code `0` with empty error output, re-checking every `.olean` environment term from scratch through Lean's standalone C++ kernel checker.

### 4. Independent Zero-Float, Zero-`ast.Div` Python Verification

```bash
python3 -I -B scripts/verify_v64.py
```

Expected: Exit code `0` in `~1.0`s, confirming:
- AST self-audit (`0` float literals, `0` `float()` calls, `0` `ast.Div` operators),
- All 32 records and all `288,312` modular/Howell words re-verified in exact `fractions.Fraction`/`int` arithmetic,
- All 8 adversarial negative controls deterministically rejected.

### 5. Cryptographic Integrity Manifest

```bash
sha256sum --strict -c CHECKSUMS.sha256
```

Expected: `OK` on every tracked file.
