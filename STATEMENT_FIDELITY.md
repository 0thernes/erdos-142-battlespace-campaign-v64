# Statement Fidelity Audit (`Campaign v64.0`)

This document maps every mathematical statement in [`paper/main.tex`](paper/main.tex) directly to its exact Lean 4.36.0 declaration and verifies there are no silent weakenings, hidden hypotheses, or unproved shortcuts.

## 1. Zero-Trust Kernel Bridge Fidelity

- **`signed_split_mul`** (`CampaignV64.Tier4And5Records`): Proves `((aP : Int) - aN) * ((bP : Int) - bN) = (aP*bP + aN*bN : Int) - (aP*bN + aN*bP : Int)`, certifying that `convSignedNat` computes exact signed polynomial convolution $w = h \cdot Q$ over $\mathbb{Z}$.
- **`natShift_iff_intDot`** & **`allLe32_kills`** (`CampaignV64.Tier4And5K26Common`): Proves that for non-negative weights $w_i \ge 0$, $\sum_{i=0}^8 w_i s_i \le 32 \sum_{i=0}^8 w_i \iff \sum_{i=0}^8 w_i (s_i - 32) \le 0$, and that whenever all $s_i \le 32$ the dual inequality holds unconditionally. Combined with `(List.range 27).all (fun r => (sShift26 r : Int) - 32 == sInt26.getD r 0) = true` in `k26_s4_m27_density_valid`, this establishes 100% fidelity of the 270-bit GMP lookup table `sShift26Packed`.
- **`sym7_bucket_identity`** (`CampaignV64.Tier6Stage2Common`): Proves the exact algebraic identity turning signed $m = 7$ bucket evaluation at symmetric defect $d \le u_{\max}$ into a pure-`Nat` deficit inequality over the `mask6` bitset.
- **`sym3_s5_bridge`** (`CampaignV64.Tier6Stage5Common`): Proves `(sDen + cAbs) * zSum ≤ cAbs * wSum ↔ zSum * sDen + (wSum - zSum) * (-cAbs) ≤ 0` for $z_{\text{sum}} \le w_{\text{sum}}$, matching the Stage-5 `Φ_2 Δ^17` half-space inequality verbatim.

## 2. Witness-Stream Soundness Invariant

In `Tier6Stage2Common` (`check343Mask6Wit`) and `Tier6Stage5Common` (`enumHowell3Wit`), the packed 56-bit `WitStream` supplies **only an untrusted hint index** `di` selecting one dual from `BTree`:
1. Every dual stored in `BTree` is parsed from its cofactor polynomial `(hP, hN)` inside the Lean kernel (`parseSym7Dual`, `parseS5Dual`), proving exact divisibility $w = h \cdot Q$, exact support/sign constraints, and exact right-hand side.
2. Any out-of-bounds index `di`, truncated stream, or non-killing dual immediately returns `false` / `none`.
3. Thus witness indexing accelerates kernel proof checking from O($N_{\text{duals}}$) to O($\log N_{\text{duals}}$) per word with **zero** expansion of the trusted computing base.

## 3. Crown Theorem Inventory (34 Declarations in `VerifyAxioms.lean`)

All 34 declarations in [`VerifyAxioms.lean`](VerifyAxioms.lean) are verified verbatim against `audit_artifacts/verify_axioms_output.txt` in CI, confirming every declaration uses strictly axioms within `[propext, Classical.choice, Quot.sound]`.
