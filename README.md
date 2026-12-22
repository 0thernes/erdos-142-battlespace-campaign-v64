# Erdős Problem #142 — Battlespace Campaign v64.0

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Zero--Mathlib-brightgreen.svg)](lean-toolchain)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](VerifyAxioms.lean)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington, USA`)  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art`  
**Archive ID:** `0TH-2026-074` · **Version:** `1.0.0` (22 December 2026)  
**Toolchain:** Standalone **Zero-Mathlib** Lean `4.36.0` (`autoImplicit = false`, `warningAsError = true`, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, `lake env leanchecker --fresh CampaignV64` exit `0`) + AST-audited zero-float, zero-`ast.Div` Python 3 verifier.

---

## Executive Summary

**Campaign v64.0** is a 100% pure-kernel zero-Mathlib Lean 4.36.0 certification suite exhaustively proving **`288,312` modular and Howell-normal-form words** across Stages 2, 3, 4, and 5 of the higher-$k$ Rankin polynomial-lift program for Erdős Problem #142, strictly beating Zachary J. Lewis (`2026`) at **32 progression lengths** (`k ∈ {8} ∪ {14..21, 26, 27} ∪ {44..64}`).

### Unique Milestones Over Both Zachary J. Lewis (2026) and Sibling Campaigns v59–v63

| Front | Campaign v64.0 Breakthrough | Pure-Kernel Words Certified | Fleet Positioning (Honest Comparison) |
| :--- | :--- | :---: | :--- |
| **`M39` Stage-2 (`k = 44, 48, 52, 56, 62`)** | **ALL 5 new all-time fleet Stage-2 densities $\rho_2$:** `2823/4900`, `101/175`, `56719/98000`, `281957/486332`, `6949/11700` | **`57,948`** | **Strict `#1` over Lewis AND Campaigns `v60`, `v61`, `v62` at ALL 5 Stage-2 breakpoints!** First-ever 100% pure-kernel proof of `k = 44, 48, 52, 56, 62`. |
| **`M39` Stage-5 (`k = 50, 51, 54, 56, 60, 62`)** | All 6 `Φ_2 Δ^17` Howell normal-form lifts over `ℤ/3ℤ` (`3 × 3^7 = 6,561` words each) + 21 Tier-6 constants `C_44..C_64` | **`39,366`** | **11 strict new all-time fleet `C_k` world records (`k = 44..51, 62..64`)**, all 21 beat Lewis, `v60`, and `v62`; first-ever 100% pure-kernel proof of all 6 Stage-5 Howell lifts (`v61` holds slightly sharper Python-checked $\rho_{16}$ ratios at `k = 52..61`). |
| **`M14` Stage-4 `k = 26 S4_M27`** | **First-ever 100% pure-kernel `m = 27` Howell lift** (`ρ_8 = 13513/1093500 > 1/81`, all 4 Howell axioms over `ℤ/27ℤ`, 55 minimal integer duals, 270-bit GMP LUT `sShift26Packed`) | **`177,147`** | First pure-kernel `m = 27` Howell exhaustion in the fleet (`v63` holds sharper combined `C_{26..31}` via Stage-2 `1133/2240`). |
| **`M14` Stage-3 `D4_M3` (`k = 14..21`) & `k = 27 D9_m3`** | All 8 Stage-3 `D4_M3` lifts (`pure_d5` & `mod_u2`), 12 monotone mixed-`(u_2 + u_3)` duals (`U_max = 2/125`), `k = 27` octic certificate (`19` Lagrange witnesses) | **`13,851`** (`11,664 + 2,187`) | Strictly beats Lewis at all 10 lengths and beats `v60` at `k = 18..21` (`v62` combines `D4_M3` with `D2_P5` for sharper composite `C_{14,17..21}`). |
| **`M13` `k = 8` Symmetric Quadratic Lift** | Independent 7-parameter optimization (`B = 136,900,001,480,000,004`, 18/18 inequalities, Lemma 1 exhaustion, 55-term `atanh` enclosure `C_0 - C_8 > 7.285581e-49`) | Lemma 1 exact | `+64.86` OOM over Lewis and `4.85×` sharper than `v60` (`v63` holds overall `#1` at `k = 8` with `+75` OOM). |
| **TOTAL** | **34 crown declarations · 27 Lean modules** | **`288,312` words** | Zero Mathlib · Zero `sorry` · Zero `native_decide` · `leanchecker --fresh` exit `0` |

---

## Honest Open-Problem Boundaries

This repository **does NOT solve** Erdős Problem #142, does **NOT** improve asymptotic upper bounds for $r_k(N)$ (Kelley–Meka, Green–Tao, Leng–Sah–Sawhney), and does **NOT** break Rankin's asymptotic exponent $1/\lceil\log_2 k\rceil$. On `k = 9..13` (`tier-four-lifts`), Zachary J. Lewis retains the world records. On `k = 8` and `k = 26..31`, companion Campaign v63 (`0TH-2026-073`) holds the overall sharpest constants; on `k = 14, 17..21`, companion Campaign v62 (`0TH-2026-072`) holds the sharpest composite constants; on `k = 52..61`, companion Campaign v61 (`0TH-2026-070`) holds slightly sharper Python-checked Stage-5 $\rho_{16}$ ratios while Campaign v64.0 holds the sharpest Stage-2 $\rho_2$ densities and the first complete pure-kernel Lean proof. See [`CLAIMS.md`](CLAIMS.md) and [`LIMITATIONS.md`](LIMITATIONS.md).

---

## Architecture (`CampaignV64` — 27 Standalone Zero-Mathlib Lean 4.36.0 Modules)

- [`CampaignV64/RatLog.lean`](CampaignV64/RatLog.lean) — Exact `QRat`, `geom_tail_nat_bound`, certified `atanh` `log2Lo`/`log2Hi`.
- [`CampaignV64/K8SymmetricLift.lean`](CampaignV64/K8SymmetricLift.lean) — Independent 7-parameter `k = 8` symmetric quadratic lift (`+64.86` OOM over Lewis).
- [`CampaignV64/Tier4And5Records.lean`](CampaignV64/Tier4And5Records.lean) — All 8 Stage-3 `D4_M3` lifts (`11,664` words), 12 `k = 26` mixed duals, `k = 27` octic cert (`2,187` pairs), and 10 Tier-4/5 Rankin bounds.
- [`CampaignV64/Tier4And5K26Common.lean`](CampaignV64/Tier4And5K26Common.lean), `Tier4And5K26F{0,1,2}.lean`, `Tier4And5K26.lean` — First pure-kernel `m = 27` Stage-4 Howell lift (`177,147` words, 270-bit GMP LUT `sShift26Packed`).
- [`CampaignV64/Tier6Stage2Common.lean`](CampaignV64/Tier6Stage2Common.lean), `Tier6Stage2K{44,48,52A,52B,52,56A,56B,56,62}.lean` — All 5 Tier-6 Stage-2 lifts (`57,948` words, unboxed 56-bit `WitStream` + `BTree`).
- [`CampaignV64/Tier6Stage5Common.lean`](CampaignV64/Tier6Stage5Common.lean), `Tier6Stage5K{50,51,54,56,60,62}.lean` — All 6 Tier-6 Stage-5 `Φ_2 Δ^17` Howell lifts (`39,366` words over `ℤ/3ℤ`).
- [`CampaignV64/Tier6Table.lean`](CampaignV64/Tier6Table.lean) — All 21 Tier-6 Rankin constants `k = 44..64`.
- [`CampaignV64.lean`](CampaignV64.lean) & [`VerifyAxioms.lean`](VerifyAxioms.lean) — Root aggregator & 34-declaration `#print axioms` audit.
- [`scripts/verify_v64.py`](scripts/verify_v64.py) & [`data/v64_certs.json`](data/v64_certs.json) — AST-audited zero-float, zero-`ast.Div` pure-stdlib independent verifier + 8 adversarial tamper controls.
- [`paper/main.tex`](paper/main.tex) & [`paper/main.pdf`](paper/main.pdf) — AMS-LaTeX preprint monograph (0 TeX warnings).

---

## Quick Independent Reproduction

```bash
# 1. Build entire zero-Mathlib Lean 4.36.0 suite (0 warnings, autoImplicit = false)
lake build CampaignV64 VerifyAxioms

# 2. Verify all 34 crown theorems use strictly standard axioms [propext, Classical.choice, Quot.sound]
lake env lean -DwarningAsError=true VerifyAxioms.lean

# 3. Independent full kernel replay from scratch
lake env leanchecker --fresh CampaignV64

# 4. Run zero-float, zero-ast.Div pure-stdlib Python verifier + 8 adversarial negative controls (~1.0s)
python3 -I -B scripts/verify_v64.py

# 5. Verify SHA-256 manifest
sha256sum --strict -c CHECKSUMS.sha256
```

See [`REPLICATION.md`](REPLICATION.md) and [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) for complete reproduction details.
