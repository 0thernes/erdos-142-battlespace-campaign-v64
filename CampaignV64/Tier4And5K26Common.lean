/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

SHARED ENGINE (`M14` — `k = 26` STAGE-4 `m = 27` HOWELL LIFT):
Pure-`Nat` Howell normal-form checker, signed-split `Δ^9` dual extractor,
270-bit O(1) GMP lookup table `sShift26`, proved `natShift_iff_intDot` & `allLe32_kills` bridges.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

import CampaignV64.RatLog

namespace CampaignV64.Tier4And5K26Common

open QRat

def D9_pos : List Nat := [0, 9, 0, 84, 0, 126, 0, 36, 0, 1]
def D9_neg : List Nat := [1, 0, 36, 0, 126, 0, 84, 0, 9, 0]
def D9_qNegMod27 : List Nat := [9, 18, 3, 9, 18, 24, 9, 18, 1]
def sInt26 : List Int := [-5, -32, -2, -17, -12, 18, -2, -21, -9, -8, -32, -6, 18, -17, -9, -31, -13, -2, -8, -32, -9, 18, -12, -2, -29, 296, -14]
def sShift26Packed : Nat := 0x1252003078140c81700018078130041703c32068000601702c1e0c81403c1e0001b

/-- O(1) native GMP shift-and-mask lookup table for `sInt26[r] + 32` (`10` bits/entry). -/
def sShift26 (r : Nat) : Nat := (sShift26Packed >>> (10 * r)) &&& 1023

def addScaled (c : Nat) : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs.map (fun x => c * x)
  | x :: xs, y :: ys => (c * x + y) :: addScaled c xs ys

def convPoly (a : List Nat) : List Nat → List Nat
  | [] => []
  | [b] => if Nat.beq b 0 then a.map (fun _ => 0) else a.map (fun x => b * x)
  | b :: bs =>
      let tail := 0 :: convPoly a bs
      if Nat.beq b 0 then tail else addScaled b a tail

def convSignedNat (hP hN qP qN : List Nat) : List Nat × List Nat :=
  let posRaw := List.zipWith (· + ·) (convPoly hP qP) (convPoly hN qN)
  let negRaw := List.zipWith (· + ·) (convPoly hP qN) (convPoly hN qP)
  (List.zipWith (fun p n => if Nat.ble n p then p - n else 0) posRaw negRaw,
   List.zipWith (fun p n => if Nat.ble (p + 1) n then n - p else 0) posRaw negRaw)

def dotNat (a b : List Nat) : Nat :=
  let rec go : List Nat → List Nat → Nat → Nat
    | x :: xs, y :: ys, acc => go xs ys (acc + x * y)
    | _, _, acc => acc
  go a b 0

def reducesToZero27 (basis : List (List Nat)) (pivs : List Nat) (vec : List Nat) : Bool :=
  let finalV := (List.zip basis pivs).foldl (fun v pair =>
    let row := pair.1; let pc := pair.2; let vpc := v.getD pc 0
    if vpc == 0 then v
    else
      let g := row.getD pc 1
      if vpc % g != 0 then [1]
      else
        let q := vpc / g
        List.zipWith (fun a b => (a + 27 - (q * b) % 27) % 27) v row) (vec.map (· % 27))
  finalV.all (· == 0)

def verifyHowell27 (cols basis : List (List Nat)) (pivs ords : List Nat) : Bool :=
  let L := match basis with | r :: _ => r.length | [] => 0
  (0 < basis.length) && (basis.length == pivs.length) && (basis.length == ords.length) &&
  (List.range (pivs.length - 1)).all (fun i => pivs.getD i 0 < pivs.getD (i + 1) 0) &&
  (List.range basis.length).all (fun i =>
    let row := basis.getD i []; let pc := pivs.getD i 0; let ordR := ords.getD i 0; let g := row.getD pc 0
    (row.length == L) && (row.all (· < 27)) &&
    ((List.range pc).all fun c => row.getD c 0 == 0) &&
    (0 < g && g < 27 && 27 % g == 0 && ordR == 27 / g) &&
    (if 1 < g then reducesToZero27 (basis.drop (i + 1)) (pivs.drop (i + 1)) (row.map fun x => (x * ordR) % 27) else true)) &&
  cols.all (fun col => reducesToZero27 basis pivs col)

def buildHomCols27 (posIx : List Nat) : List (List Nat) :=
  (List.range 9).map fun d =>
    let init : List Nat := (List.range 9).map fun i => if i == d then 1 else 0
    let rec go (revSeq : List Nat) : Nat → List Nat
      | 0 => revSeq.reverse
      | rem + 1 => go ((dotNat D9_qNegMod27 revSeq % 27) :: revSeq) rem
    let full := go init.reverse 17
    posIx.map fun ix => full.getD ix 0

def buildBase27 (vPer : List Nat) (posIx : List Nat) : Option (List Nat) :=
  let jumpsOpt : Option (List Nat) :=
    (List.range 17).foldl (fun acc i =>
      match acc with
      | none => none
      | some js =>
          let sP := (List.range 10).foldl (fun a t => a + D9_pos.getD t 0 * vPer.getD ((i + t) % 3) 0) 0
          let sN := (List.range 10).foldl (fun a t => a + D9_neg.getD t 0 * vPer.getD ((i + t) % 3) 0) 0
          if sN ≤ sP then
            if (sP - sN) % 81 == 0 then some (js ++ [(27 - ((sP - sN) / 81) % 27) % 27]) else none
          else
            if (sN - sP) % 81 == 0 then some (js ++ [((sN - sP) / 81) % 27]) else none) (some [])
  match jumpsOpt with
  | none => none
  | some jumpsNeg =>
      let rec go (revSeq : List Nat) : List Nat → List Nat
        | [] => revSeq.reverse
        | jNeg :: rest => go (((dotNat D9_qNegMod27 revSeq + jNeg) % 27) :: revSeq) rest
      let full := go [0, 0, 0, 0, 0, 0, 0, 0, 0] jumpsNeg
      some (posIx.map fun ix => full.getD ix 0)

structure Dual9 where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  w8 : Nat
  rhs : Nat
deriving DecidableEq

structure Vec9 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
deriving DecidableEq

def toVec9 (xs : List Nat) : Vec9 :=
  ⟨xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0,
   xs.getD 5 0, xs.getD 6 0, xs.getD 7 0, xs.getD 8 0⟩

def extractDual9 (posIx negIx zIx : List Nat) (hPair : List Nat × List Nat) : Option Dual9 :=
  if hPair.1.length != 17 || hPair.2.length != 17 then none
  else
    let (wP, wN) := convSignedNat hPair.1 hPair.2 D9_pos D9_neg
    if (wP.length == 26) &&
       posIx.all (fun i => wN.getD i 0 == 0) &&
       negIx.all (fun i => wP.getD i 0 == 0) &&
       zIx.all (fun i => wP.getD i 0 == 0 && wN.getD i 0 == 0) then
      let ws := posIx.map fun i => wP.getD i 0
      let wSum := ws.foldl (· + ·) 0
      if 0 < wSum && ws.length == 9 then
        some ⟨ws.getD 0 0, ws.getD 1 0, ws.getD 2 0, ws.getD 3 0, ws.getD 4 0,
              ws.getD 5 0, ws.getD 6 0, ws.getD 7 0, ws.getD 8 0, 32 * wSum⟩
      else none
    else none

theorem natShift_iff_intDot (w0 w1 w2 w3 w4 w5 w6 w7 w8 s0 s1 s2 s3 s4 s5 s6 s7 s8 : Nat) :
    w0 * s0 + w1 * s1 + w2 * s2 + w3 * s3 + w4 * s4 + w5 * s5 + w6 * s6 + w7 * s7 + w8 * s8
      ≤ 32 * (w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8) ↔
    (w0 : Int) * ((s0 : Int) - 32) + (w1 : Int) * ((s1 : Int) - 32) + (w2 : Int) * ((s2 : Int) - 32) +
    (w3 : Int) * ((s3 : Int) - 32) + (w4 : Int) * ((s4 : Int) - 32) + (w5 : Int) * ((s5 : Int) - 32) +
    (w6 : Int) * ((s6 : Int) - 32) + (w7 : Int) * ((s7 : Int) - 32) + (w8 : Int) * ((s8 : Int) - 32) ≤ 0 := by
  simp only [Int.mul_sub, ← Int.natCast_mul]
  omega

theorem allLe32_kills (w0 w1 w2 w3 w4 w5 w6 w7 w8 s0 s1 s2 s3 s4 s5 s6 s7 s8 : Nat)
    (h0 : s0 ≤ 32) (h1 : s1 ≤ 32) (h2 : s2 ≤ 32) (h3 : s3 ≤ 32) (h4 : s4 ≤ 32)
    (h5 : s5 ≤ 32) (h6 : s6 ≤ 32) (h7 : s7 ≤ 32) (h8 : s8 ≤ 32) :
    w0 * s0 + w1 * s1 + w2 * s2 + w3 * s3 + w4 * s4 + w5 * s5 + w6 * s6 + w7 * s7 + w8 * s8
      ≤ 32 * (w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8) := by
  have m0 := Nat.mul_le_mul_left w0 h0; have m1 := Nat.mul_le_mul_left w1 h1
  have m2 := Nat.mul_le_mul_left w2 h2; have m3 := Nat.mul_le_mul_left w3 h3
  have m4 := Nat.mul_le_mul_left w4 h4; have m5 := Nat.mul_le_mul_left w5 h5
  have m6 := Nat.mul_le_mul_left w6 h6; have m7 := Nat.mul_le_mul_left w7 h7
  have m8 := Nat.mul_le_mul_left w8 h8
  omega

def anyDual9Kills (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Nat) : List Dual9 → Bool
  | [] => false
  | d :: rest =>
      if Nat.ble (d.w0 * s0 + d.w1 * s1 + d.w2 * s2 + d.w3 * s3 + d.w4 * s4 +
                  d.w5 * s5 + d.w6 * s6 + d.w7 * s7 + d.w8 * s8) d.rhs then true
      else anyDual9Kills s0 s1 s2 s3 s4 s5 s6 s7 s8 rest

def checkC3 (ds : List Dual9) (b3 : Vec9) (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
      let s0 := sShift26 x0; let s1 := sShift26 x1; let s2 := sShift26 x2
      let s3 := sShift26 x3; let s4 := sShift26 x4; let s5 := sShift26 x5
      let s6 := sShift26 x6; let s7 := sShift26 x7; let s8 := sShift26 x8
      let ok : Bool :=
        if Nat.ble s0 32 && Nat.ble s1 32 && Nat.ble s2 32 && Nat.ble s3 32 &&
           Nat.ble s4 32 && Nat.ble s5 32 && Nat.ble s6 32 && Nat.ble s7 32 && Nat.ble s8 32 then true
        else anyDual9Kills s0 s1 s2 s3 s4 s5 s6 s7 s8 ds
      if ok then
        checkC3 ds b3 ((x0 + b3.v0) % 27) ((x1 + b3.v1) % 27) ((x2 + b3.v2) % 27)
                      ((x3 + b3.v3) % 27) ((x4 + b3.v4) % 27) ((x5 + b3.v5) % 27)
                      ((x6 + b3.v6) % 27) ((x7 + b3.v7) % 27) ((x8 + b3.v8) % 27) c
      else false

def checkC2 (ds : List Dual9) (b2 b3 : Vec9) (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
      if checkC3 ds b3 x0 x1 x2 x3 x4 x5 x6 x7 x8 3 then
        checkC2 ds b2 b3 ((x0 + b2.v0) % 27) ((x1 + b2.v1) % 27) ((x2 + b2.v2) % 27)
                         ((x3 + b2.v3) % 27) ((x4 + b2.v4) % 27) ((x5 + b2.v5) % 27)
                         ((x6 + b2.v6) % 27) ((x7 + b2.v7) % 27) ((x8 + b2.v8) % 27) c
      else false

def checkC1 (ds : List Dual9) (b1 b2 b3 : Vec9) (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
      if checkC2 ds b2 b3 x0 x1 x2 x3 x4 x5 x6 x7 x8 27 then
        checkC1 ds b1 b2 b3 ((x0 + b1.v0) % 27) ((x1 + b1.v1) % 27) ((x2 + b1.v2) % 27)
                            ((x3 + b1.v3) % 27) ((x4 + b1.v4) % 27) ((x5 + b1.v5) % 27)
                            ((x6 + b1.v6) % 27) ((x7 + b1.v7) % 27) ((x8 + b1.v8) % 27) c
      else false

def checkC0Slice (ds : List Dual9) (b0 b1 b2 b3 base : Vec9) (start count : Nat) : Bool :=
  let rec go (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat) : Nat → Bool
    | 0 => true
    | c + 1 =>
        if checkC1 ds b1 b2 b3 x0 x1 x2 x3 x4 x5 x6 x7 x8 27 then
          go ((x0 + b0.v0) % 27) ((x1 + b0.v1) % 27) ((x2 + b0.v2) % 27)
             ((x3 + b0.v3) % 27) ((x4 + b0.v4) % 27) ((x5 + b0.v5) % 27)
             ((x6 + b0.v6) % 27) ((x7 + b0.v7) % 27) ((x8 + b0.v8) % 27) c
        else false
  go ((base.v0 + start * b0.v0) % 27) ((base.v1 + start * b0.v1) % 27) ((base.v2 + start * b0.v2) % 27)
     ((base.v3 + start * b0.v3) % 27) ((base.v4 + start * b0.v4) % 27) ((base.v5 + start * b0.v5) % 27)
     ((base.v6 + start * b0.v6) % 27) ((base.v7 + start * b0.v7) % 27) ((base.v8 + start * b0.v8) % 27) count

end CampaignV64.Tier4And5K26Common
