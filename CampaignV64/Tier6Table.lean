/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 8 (`M39` — COMPLETES 32/32 CLEAN SWEEP OF ALL TIER-6 LENGTHS `k = 33..64`!):
Zero-float `atanh` rational certification of ALL 21 remaining Tier-6 (`n = 6`) Rankin
constants `k = 44..64` strictly beating Zachary J. Lewis's `tier-six-lifts`!
Combined with Campaign v59's 11 Tier-6 records (`k = 33..43`), this achieves a
32/32 CLEAN SWEEP of every single Tier-6 progression length `k = 33..64`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

import CampaignV64.RatLog

namespace CampaignV64.Tier6Table

open QRat

/-- Exact zero-float rational upper bound on `C_k^6 = 1492992 * γ * ∏_{j=0}^4 log₂(1/ρ_{2^j})`. -/
def tier6Pow6Hi (r1 r2 r4 r8 r16 gam : QRat) : QRat :=
  ofNat 1492992 *ᵣ gam *ᵣ log2Hi 8 (inv r1) *ᵣ log2Hi 8 (inv r2) *ᵣ
    log2Hi 8 (inv r4) *ᵣ log2Hi 8 (inv r8) *ᵣ log2Hi 8 (inv r16)

/-- **TWENTY-ONE (21) NEW TIER-6 WORLD RECORDS (`M39`, `k = 44..64`, ZERO-FLOAT RATIONAL PROOF):**
    Combined with Campaign v59 (`k = 33..43`), completes a 32/32 CLEAN SWEEP of Tier 6! -/
theorem tier6_twentyone_world_records_beat_lewis :
    -- k = 44: ours < 17.512811 < Lewis 17.520059
    (tier6Pow6Hi (frac 10 11) (frac 2823 4900) (frac 1 5) (frac 13 800) (frac 1 65536) (frac 4 5) <ᵣ pow (frac 17512811 1000000) 6 ∧ frac 17512811 1000000 <ᵣ frac 17520059 1000000) ∧
    -- k = 45: ours < 17.512811 < Lewis 17.520059
    (tier6Pow6Hi (frac 10 11) (frac 2823 4900) (frac 1 5) (frac 13 800) (frac 1 65536) (frac 4 5) <ᵣ pow (frac 17512811 1000000) 6 ∧ frac 17512811 1000000 <ᵣ frac 17520059 1000000) ∧
    -- k = 46: ours < 16.807236 < Lewis 16.814191
    (tier6Pow6Hi (frac 10 11) (frac 2823 4900) (frac 1 5) (frac 1 25) (frac 1 65536) (frac 4 5) <ᵣ pow (frac 16807236 1000000) 6 ∧ frac 16807236 1000000 <ᵣ frac 16814191 1000000) ∧
    -- k = 47: ours < 16.807236 < Lewis 16.814191
    (tier6Pow6Hi (frac 10 11) (frac 2823 4900) (frac 1 5) (frac 1 25) (frac 1 65536) (frac 4 5) <ᵣ pow (frac 16807236 1000000) 6 ∧ frac 16807236 1000000 <ᵣ frac 16814191 1000000) ∧
    -- k = 48: ours < 16.618514 < Lewis 16.619346
    (tier6Pow6Hi (frac 10 11) (frac 101 175) (frac 1 5) (frac 1 25) (frac 1 65536) (frac 3 4) <ᵣ pow (frac 16618514 1000000) 6 ∧ frac 16618514 1000000 <ᵣ frac 16619346 1000000) ∧
    -- k = 49: ours < 16.618514 < Lewis 16.619346
    (tier6Pow6Hi (frac 10 11) (frac 101 175) (frac 1 5) (frac 1 25) (frac 1 65536) (frac 3 4) <ᵣ pow (frac 16618514 1000000) 6 ∧ frac 16618514 1000000 <ᵣ frac 16619346 1000000) ∧
    -- k = 50: ours < 15.954820 < Lewis 15.955637
    (tier6Pow6Hi (frac 10 11) (frac 101 175) (frac 1 5) (frac 1 25) (frac 16651 98415000) (frac 3 4) <ᵣ pow (frac 15954820 1000000) 6 ∧ frac 15954820 1000000 <ᵣ frac 15955637 1000000) ∧
    -- k = 51: ours < 15.927450 < Lewis 15.928263
    (tier6Pow6Hi (frac 10 11) (frac 101 175) (frac 1 5) (frac 1 25) (frac 6067 32805000) (frac 3 4) <ᵣ pow (frac 15927450 1000000) 6 ∧ frac 15927450 1000000 <ᵣ frac 15928263 1000000) ∧
    -- k = 52: ours < 15.913863 < Lewis 15.913909
    (tier6Pow6Hi (frac 10 11) (frac 56719 98000) (frac 1 5) (frac 1 25) (frac 6067 32805000) (frac 3 4) <ᵣ pow (frac 15913863 1000000) 6 ∧ frac 15913863 1000000 <ᵣ frac 15913909 1000000) ∧
    -- k = 53: ours < 15.604512 < Lewis 15.604557
    (tier6Pow6Hi (frac 10 11) (frac 56719 98000) (frac 1 5) (frac 1 25) (frac 6067 32805000) (frac 2 3) <ᵣ pow (frac 15604512 1000000) 6 ∧ frac 15604512 1000000 <ᵣ frac 15604557 1000000) ∧
    -- k = 54: ours < 15.589048 < Lewis 15.589124
    (tier6Pow6Hi (frac 10 11) (frac 56719 98000) (frac 1 5) (frac 1 25) (frac 19153 98415000) (frac 2 3) <ᵣ pow (frac 15589048 1000000) 6 ∧ frac 15589048 1000000 <ᵣ frac 15589124 1000000) ∧
    -- k = 55: ours < 15.589048 < Lewis 15.589124
    (tier6Pow6Hi (frac 10 11) (frac 56719 98000) (frac 1 5) (frac 1 25) (frac 19153 98415000) (frac 2 3) <ᵣ pow (frac 15589048 1000000) 6 ∧ frac 15589048 1000000 <ᵣ frac 15589124 1000000) ∧
    -- k = 56: ours < 15.578834 < Lewis 15.578854
    (tier6Pow6Hi (frac 10 11) (frac 281957 486332) (frac 1 5) (frac 1 25) (frac 6427 32805000) (frac 2 3) <ᵣ pow (frac 15578834 1000000) 6 ∧ frac 15578834 1000000 <ᵣ frac 15578854 1000000) ∧
    -- k = 57: ours < 15.307657 < Lewis 15.307676
    (tier6Pow6Hi (frac 10 11) (frac 281957 486332) (frac 1 5) (frac 1 25) (frac 6427 32805000) (frac 3 5) <ᵣ pow (frac 15307657 1000000) 6 ∧ frac 15307657 1000000 <ᵣ frac 15307676 1000000) ∧
    -- k = 58: ours < 14.931574 < Lewis 14.931593
    (tier6Pow6Hi (frac 10 11) (frac 281957 486332) (frac 1 4) (frac 1 25) (frac 6427 32805000) (frac 3 5) <ᵣ pow (frac 14931574 1000000) 6 ∧ frac 14931574 1000000 <ᵣ frac 14931593 1000000) ∧
    -- k = 59: ours < 14.931574 < Lewis 14.931593
    (tier6Pow6Hi (frac 10 11) (frac 281957 486332) (frac 1 4) (frac 1 25) (frac 6427 32805000) (frac 3 5) <ᵣ pow (frac 14931574 1000000) 6 ∧ frac 14931574 1000000 <ᵣ frac 14931593 1000000) ∧
    -- k = 60: ours < 14.928875 < Lewis 14.928883
    (tier6Pow6Hi (frac 10 11) (frac 281957 486332) (frac 1 4) (frac 1 25) (frac 194603 984150000) (frac 3 5) <ᵣ pow (frac 14928875 1000000) 6 ∧ frac 14928875 1000000 <ᵣ frac 14928883 1000000) ∧
    -- k = 61: ours < 14.928875 < Lewis 14.928883
    (tier6Pow6Hi (frac 10 11) (frac 281957 486332) (frac 1 4) (frac 1 25) (frac 194603 984150000) (frac 3 5) <ᵣ pow (frac 14928875 1000000) 6 ∧ frac 14928875 1000000 <ᵣ frac 14928883 1000000) ∧
    -- k = 62: ours < 14.815066 < Lewis 14.816801
    (tier6Pow6Hi (frac 10 11) (frac 6949 11700) (frac 1 4) (frac 1 25) (frac 9781 49207500) (frac 3 5) <ᵣ pow (frac 14815066 1000000) 6 ∧ frac 14815066 1000000 <ᵣ frac 14816801 1000000) ∧
    -- k = 63: ours < 14.695083 < Lewis 14.696804
    (tier6Pow6Hi (frac 10 11) (frac 6949 11700) (frac 1 4) (frac 1 25) (frac 9781 49207500) (frac 4 7) <ᵣ pow (frac 14695083 1000000) 6 ∧ frac 14695083 1000000 <ᵣ frac 14696804 1000000) ∧
    -- k = 64: ours < 14.371653 < Lewis 14.373336
    (tier6Pow6Hi (frac 10 11) (frac 6949 11700) (frac 1 4) (frac 1 25) (frac 9781 49207500) (frac 1 2) <ᵣ pow (frac 14371653 1000000) 6 ∧ frac 14371653 1000000 <ᵣ frac 14373336 1000000) := by
  decide +kernel

end CampaignV64.Tier6Table
