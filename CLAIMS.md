# Claims Inventory & Verification Matrix (`Campaign v64.0`)

Every mathematical claim in `erdos-142-battlespace-campaign-v64` (`0TH-2026-074`) is classified strictly by its verification mechanism and domain of validity.

## 1. Machine-Checked Pure-Kernel Lean 4.36.0 Theorems (`34` Crown Declarations)

All 34 declarations audited in [`VerifyAxioms.lean`](VerifyAxioms.lean) compile with `-DautoImplicit=false -DwarningAsError=true`, zero Mathlib imports, zero `sorry`, zero `admit`, zero `native_decide`, depend strictly on standard axioms within `[propext, Classical.choice, Quot.sound]`, and pass `lake env leanchecker --fresh CampaignV64`.

| Claim Group | Lean Declarations | Scope & Mathematical Guarantee |
| :--- | :--- | :--- |
| **Rational `atanh` Arithmetic** | `QRat.mkRed_eqv`, `QRat.geom_tail_nat_bound` | Exact rational reduction equivalence and unconditional geometric-tail bound for rational `log₂` enclosures. |
| **Signed-Split & Bucket Bridges** | `signed_split_mul`, `natShift_iff_intDot`, `allLe32_kills`, `sym7_bucket_identity`, `sym3_s5_bridge` | Unconditional algebraic equivalence proving every `Nat`-only inner-loop check is logically equivalent to the signed integer dual inequality. |
| **`k = 8` Symmetric Quadratic Lift (`M13`)** | `k8_weight_moments_and_kernels`, `k8_radial_curvature_and_lambda_margins`, `k8_forbidden_displacement_lemma1`, `k8_all_15_parameter_margins`, `k8_beats_lewis_by_64_oom` | Exact verification of all 18 coupled inequalities, Lemma 1 displacement exhaustion, and 55-term `atanh` bracket `C_0 - C_8 ∈ (7.285581199773e-49, 7.285581199774e-49)` (`+64.86` OOM over Lewis; conditional on the published continuum transfer framework of Lewis 2026; Campaign v63 holds `#1` at `+75` OOM). |
| **Tier-4/5 Stage-3 & Stage-4 (`M14`, `190,998` words)** | `d4_m3_all_8_certified`, `k26_d8_mixed_12_duals_certified`, `k27_d9_m3_octic_certified`, `m14_ten_world_records_beat_lewis`, `k26_s4_m27_density_valid`, `fam{0,1,2}_all_59049_words`, `k26_s4_m27_certified` | Complete pure-kernel certification of 8 Stage-3 `D4_M3` lifts (`11,664` words), 12 monotone `k = 26` mixed duals (`U_max = 2/125`), first-ever pure-kernel `m = 27` Stage-4 Howell lift (`k = 26 S4_M27`, `ρ_8 = 13513/1093500`, `177,147` words), `k = 27` octic certificate (`2,187` pairs), and 10 Rankin bounds strictly beating Lewis (`k = 14..21, 26, 27`). |
| **Tier-6 Stage-2 & Stage-5 (`M39`, `97,314` words)** | `s2_k{44,48,52,56,62}_certified`, `s5_k{50,51,54,56,60,62}_certified`, `tier6_twentyone_world_records_beat_lewis` | Complete pure-kernel certification of all 5 Tier-6 Stage-2 lifts (`57,948` words — **all 5 setting new all-time fleet `ρ_2` records**), all 6 Tier-6 Stage-5 `Φ_2 Δ^17` Howell lifts (`39,366` words over `ℤ/3ℤ`), and all 21 Tier-6 constants `k = 44..64` (**11 setting new all-time fleet `C_k` records at `k = 44..51, 62..64`**; all 21 beating Lewis, `v60`, and `v62`). |
| **Master Certificate** | `CampaignV64.campaign_v64_master_certificate` | Single umbrella declaration referencing every certified sub-theorem across all 27 modules. |

## 2. Independent Zero-Float Python Oracle (`scripts/verify_v64.py`)

- Built-in AST self-audit confirms `0` float literals, `0` `float()` calls, and `0` `ast.Div` operators.
- Re-verifies all 32 records and all `288,312` modular/Howell words directly from `data/v64_certs.json` using Python stdlib `fractions.Fraction` and `int`.
- Executes 8 message-tagged adversarial negative controls verifying that tampering with any dual weight, Howell row, `k = 8` inequality, or Rankin bound causes deterministic rejection.

## 3. Explicit Non-Claims

- Does **not** solve Erdős Problem #142.
- Does **not** improve asymptotic upper bounds for $r_k(N)$ (`M01`, `M03`, `M04`).
- Does **not** break the Behrend–Rankin exponent $1/\lceil\log_2 k\rceil$.
- Does **not** beat Lewis at $k \in \{9,\dots,13\}$, Campaign v63 at $k \in \{8, 26,\dots,31\}$, Campaign v62's combined Stage-2+3 constants at $k \in \{14, 17,\dots,21\}$, or Campaign v61's Python-checked Stage-5 $\rho_{16}$ at $k \in \{52,\dots,61\}$.
