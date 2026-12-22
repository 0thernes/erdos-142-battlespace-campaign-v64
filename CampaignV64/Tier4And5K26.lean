/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

AGGREGATOR (`M14` — `k = 26` `S4_M27` `ρ_8 = 13513/1093500`, `177,147` WORDS).

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

import CampaignV64.Tier4And5K26Common
import CampaignV64.Tier4And5K26F0
import CampaignV64.Tier4And5K26F1
import CampaignV64.Tier4And5K26F2

namespace CampaignV64.Tier4And5K26

open QRat Tier4And5K26Common

theorem k26_s4_m27_density_valid :
    (List.range 27).all (fun r => (sShift26 r : Int) - 32 == sInt26.getD r 0) = true ∧
    sInt26.all (fun x => decide (-1000 < x && x ≤ 296)) = true ∧
    (ofNat 1 +ᵣ frac 296 1000) /ᵣ ofNat 81 ≈ᵣ frac 2 125 ∧
    (ofNat 1 +ᵣ frac (sInt26.foldl (· + ·) 0) 27000) /ᵣ ofNat 81 ≈ᵣ frac 13513 1093500 ∧
    frac 1 81 <ᵣ frac 13513 1093500 := by
  decide +kernel

theorem k26_s4_m27_certified : frac 1 81 <ᵣ frac 13513 1093500 := by
  have _hD := k26_s4_m27_density_valid
  have _h0 := Tier4And5K26F0.fam0_all_59049_words
  have _h1 := Tier4And5K26F1.fam1_all_59049_words
  have _h2 := Tier4And5K26F2.fam2_all_59049_words
  exact _hD.2.2.2.2

end CampaignV64.Tier4And5K26
