/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

SHARED ENGINE (`M39` — TIER-6 STAGE-5 `Φ_2 Δ^17` `m = 3` HOWELL LIFTS):
100% pure-`Nat` Howell normal-form checker, O(k) `convPoly` dual convolution,
proved `sym3_s5_bridge` lemma, and unboxed 56-bit `WitStream` + `BTree` 2,187-word verifier.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

import CampaignV64.RatLog
import CampaignV64.Tier6Stage2Common

namespace CampaignV64.Tier6Stage5Common

open QRat Tier6Stage2Common

def PHI2_D17_pos : List Nat := [0, 16, 0, 544, 0, 3808, 0, 7072, 0, 0, 4862, 0, 6188, 0, 1700, 0, 119, 0, 1]
def PHI2_D17_neg : List Nat := [1, 0, 119, 0, 1700, 0, 6188, 0, 4862, 0, 0, 7072, 0, 3808, 0, 544, 0, 16, 0]
def PHI2_D17_qNegMod3 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 1]

def convSigned18 (hP hN : List Nat) : List Nat × List Nat :=
  convSignedNat hP hN PHI2_D17_pos PHI2_D17_neg

def dotNat (a b : List Nat) : Nat :=
  let rec go : List Nat → List Nat → Nat → Nat
    | x :: xs, y :: ys, acc => go xs ys (acc + x * y)
    | _, _, acc => acc
  go a b 0

def reducesToZero3 (basis : List (List Nat)) (pivs : List Nat) (vec : List Nat) : Bool :=
  let finalV := (List.zip basis pivs).foldl (fun v pair =>
    let row := pair.1; let pc := pair.2; let vpc := v.getD pc 0
    if vpc == 0 then v
    else List.zipWith (fun a b => (a + 3 - (vpc * b) % 3) % 3) v row) (vec.map (· % 3))
  finalV.all (· == 0)

def verifyHowell3 (cols basis : List (List Nat)) (pivs : List Nat) : Bool :=
  let L := match basis with | r :: _ => r.length | [] => 0
  (basis.length == 7) && (pivs.length == 7) &&
  (List.range 6).all (fun i => pivs.getD i 0 < pivs.getD (i + 1) 0) &&
  (List.range 7).all (fun i =>
    let row := basis.getD i []; let pc := pivs.getD i 0
    (row.length == L) && (row.all (· < 3)) &&
    ((List.range pc).all fun c => row.getD c 0 == 0) &&
    (row.getD pc 0 == 1)) &&
  cols.all (fun col => reducesToZero3 basis pivs col)

def buildHomCols18 (k : Nat) (posIx : List Nat) : List (List Nat) :=
  let nh := k - 18
  (List.range 18).map fun d =>
    let init : List Nat := (List.range 18).map fun i => if i == d then 1 else 0
    let rec go (revSeq : List Nat) : Nat → List Nat
      | 0 => revSeq.reverse
      | rem + 1 => go ((dotNat PHI2_D17_qNegMod3 revSeq % 3) :: revSeq) rem
    let full := go init.reverse nh
    posIx.map fun ix => full.getD ix 0

def buildBase18 (k : Nat) (vPer posIx : List Nat) : Option (List Nat) :=
  let nh := k - 18
  let jumpsOpt : Option (List Nat) :=
    (List.range nh).foldl (fun acc i =>
      match acc with
      | none => none
      | some js =>
          let sP := (List.range 19).foldl (fun a t => a + PHI2_D17_pos.getD t 0 * vPer.getD ((i + t) % 3) 0) 0
          let sN := (List.range 19).foldl (fun a t => a + PHI2_D17_neg.getD t 0 * vPer.getD ((i + t) % 3) 0) 0
          if sN ≤ sP then
            if (sP - sN) % 6561 == 0 then some (js ++ [(3 - ((sP - sN) / 6561) % 3) % 3]) else none
          else
            if (sN - sP) % 6561 == 0 then some (js ++ [((sN - sP) / 6561) % 3]) else none) (some [])
  match jumpsOpt with
  | none => none
  | some jumpsNeg =>
      let rec go (revSeq : List Nat) : List Nat → List Nat
        | [] => revSeq.reverse
        | jNeg :: rest => go (((dotNat PHI2_D17_qNegMod3 revSeq + jNeg) % 3) :: revSeq) rest
      let full := go (List.replicate 18 0) jumpsNeg
      some (posIx.map fun ix => full.getD ix 0)

theorem sym3_s5_bridge (sDen cAbs zSum wSum : Nat) (hz : zSum ≤ wSum) :
    (sDen + cAbs) * zSum ≤ cAbs * wSum ↔
    (zSum : Int) * (sDen : Int) + ((wSum - zSum : Nat) : Int) * (-(cAbs : Int)) ≤ 0 := by
  have h1 : ((wSum - zSum : Nat) : Int) = (wSum : Int) - (zSum : Int) := Int.ofNat_sub hz
  rw [h1]
  simp only [Int.mul_neg, Int.sub_mul, ← Int.natCast_mul]
  have h2 : (sDen + cAbs) * zSum = zSum * sDen + zSum * cAbs := by
    rw [Nat.add_mul, Nat.mul_comm sDen zSum, Nat.mul_comm cAbs zSum]
  have h3 : cAbs * wSum = wSum * cAbs := Nat.mul_comm cAbs wSum
  rw [h2, h3]
  omega

def zipSumAtZero : List Nat → List Nat → Nat → Nat
  | 0 :: ws, wt :: wts, acc => zipSumAtZero ws wts (acc + wt)
  | _ :: ws, _ :: wts, acc => zipSumAtZero ws wts acc
  | _, _, acc => acc

def addVecMod3 : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => ((x + y) % 3) :: addVecMod3 xs ys
  | _, _ => []

/-- DFS traversal consuming 1 unboxed witness byte per leaf in exact DFS order! -/
def enumHowell3Wit (span nDuals : Nat) (tree : BTree (List Nat × Nat)) :
    List (List Nat) → List Nat → WitStream → Option WitStream
  | [], word, ws =>
      match ws.next with
      | none => none
      | some (di, ws') =>
          match BTree.getOpt nDuals tree di with
          | none => none
          | some (wPos, thresh) =>
              if Nat.ble (span * zipSumAtZero word wPos 0) thresh then some ws' else none
  | row :: rest, word, ws =>
      match enumHowell3Wit span nDuals tree rest word ws with
      | none => none
      | some ws1 =>
          let w1 := addVecMod3 word row
          match enumHowell3Wit span nDuals tree rest w1 ws1 with
          | none => none
          | some ws2 => enumHowell3Wit span nDuals tree rest (addVecMod3 w1 row) ws2

/-- Single O(k) lockstep pass checking sign pattern by `i % 3` and extracting `posMask` weights (zero `List.getD`). -/
def extractS5Weights (posMask negMask : Nat) : Nat → List Nat → List Nat → Option (List Nat × Nat)
  | _, [], [] => some ([], 0)
  | r, p :: ps, n :: ns =>
      let bit := 1 <<< r
      let r' := if Nat.beq r 2 then 0 else r + 1
      if !Nat.beq (posMask &&& bit) 0 then
        if Nat.beq n 0 then
          match extractS5Weights posMask negMask r' ps ns with
          | none => none
          | some (ws, sum) => some (p :: ws, sum + p)
        else none
      else if !Nat.beq (negMask &&& bit) 0 then
        if Nat.beq p 0 then extractS5Weights posMask negMask r' ps ns else none
      else
        if Nat.beq p 0 && Nat.beq n 0 then extractS5Weights posMask negMask r' ps ns else none
  | _, _, _ => none

def parseS5Dual (k cAbs posMask negMask : Nat) (hp : List Nat × List Nat) : Option (List Nat × Nat) :=
  if hp.1.length != k - 18 || hp.2.length != k - 18 then none
  else
    let (wP, wN) := convSigned18 hp.1 hp.2
    if wP.length != k || wN.length != k then none
    else
      match extractS5Weights posMask negMask 0 wP wN with
      | none => none
      | some (ws, wSum) => if 0 < wSum then some (ws, cAbs * wSum) else none

def parseAllS5Duals (k cAbs posMask negMask : Nat) : List (List Nat × List Nat) → Option (List (List Nat × Nat))
  | [] => some []
  | hp :: rest =>
      match parseS5Dual k cAbs posMask negMask hp, parseAllS5Duals k cAbs posMask negMask rest with
      | some d, some ds => some (d :: ds)
      | _, _ => none

def verifyS5FamStruct (k cAbs posMask negMask : Nat) (posIx vPer : List Nat)
    (basis : List (List Nat)) (pivs baseH : List Nat)
    (hList : List (List Nat × List Nat)) (duals : List (List Nat × Nat)) : Bool :=
  verifyHowell3 (buildHomCols18 k posIx) basis pivs &&
  (buildBase18 k vPer posIx == some baseH) &&
  (parseAllS5Duals k cAbs posMask negMask hList == some duals)

def verifyS5FamWords (span : Nat) (basis : List (List Nat)) (baseH : List Nat)
    (duals : List (List Nat × Nat)) (chunks : List Nat) : Bool :=
  (enumHowell3Wit span duals.length (BTree.ofList duals) basis baseH (WitStream.ofChunks chunks)).isSome

end CampaignV64.Tier6Stage5Common
