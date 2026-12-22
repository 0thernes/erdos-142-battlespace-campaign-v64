/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

SHARED ENGINE (`M39` — TIER-6 STAGE-2 LIFTS `k = 44, 48, 52, 56, 62`):
Packed 3-bit `Nat` word expansion, 56-bit `mask6` expansion, unboxed 56-bit (7-byte)
witness stream `WitStream`, balanced binary tree `BTree`, O(k) `convPoly`, and `sym7_bucket_identity`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

import CampaignV64.RatLog

namespace CampaignV64.Tier6Stage2Common

open QRat

/-- Balanced binary tree for O(log N) kernel witness lookup. -/
inductive BTree (α : Type) where
  | empty : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.ofListAux {α : Type} : Nat → List α → BTree α
  | _, [] => .empty
  | _, [x] => .leaf x
  | 0, x :: _ => .leaf x
  | fuel + 1, xs =>
      let half := xs.length / 2
      .node (BTree.ofListAux fuel (xs.take half)) (BTree.ofListAux fuel (xs.drop half))

def BTree.ofList {α : Type} (xs : List α) : BTree α := BTree.ofListAux 10 xs

def BTree.getOpt {α : Type} (n : Nat) : BTree α → Nat → Option α
  | .empty, _ => none
  | .leaf x, idx => if Nat.beq idx 0 then some x else none
  | .node l r, idx =>
      let half := n / 2
      if Nat.ble half idx then BTree.getOpt (n - half) r (idx - half)
      else BTree.getOpt half l idx

/-- Unboxed 56-bit (7-byte) chunked witness stream (`< 2^56 < 2^63`, zero GMP heap allocs). -/
structure WitStream where
  rem : Nat
  cur : Nat
  rest : List Nat

def WitStream.ofChunks (chunks : List Nat) : WitStream := ⟨0, 0, chunks⟩

def WitStream.next (s : WitStream) : Option (Nat × WitStream) :=
  match s.rem with
  | 0 =>
      match s.rest with
      | [] => none
      | c :: cs => some (c &&& 255, ⟨6, c >>> 8, cs⟩)
  | r + 1 => some (s.cur &&& 255, ⟨r, s.cur >>> 8, s.rest⟩)

theorem sym7_bucket_identity (uMax d : Nat) (hd : d ≤ uMax) (w : Int) (r : Nat) :
    (if 0 < w then w * Int.ofNat (if r == 6 then uMax - d else uMax)
     else w * Int.ofNat (if r == 6 then d else 0)) =
    (if 0 < w then w * Int.ofNat uMax else 0) -
    (if r == 6 then Int.ofNat (w.natAbs * d) else 0) := by
  by_cases hr : r == 6 <;> by_cases hw : 0 < w
  · simp only [hr, hw, ↓reduceIte, Int.ofNat_eq_natCast, Int.ofNat_sub hd, Int.mul_sub, Int.natCast_mul]
    have hwa : (w.natAbs : Int) = w := Int.natAbs_of_nonneg (Int.le_of_lt hw)
    rw [hwa]
  · simp only [hr, hw, ↓reduceIte, Int.ofNat_eq_natCast, Int.natCast_mul]
    have hwa : (w.natAbs : Int) = -w := by omega
    rw [hwa, Int.neg_mul, Int.zero_sub, Int.neg_neg]
  · simp [hr, hw]
  · simp [hr, hw]

def p7Cans : List (List Nat) := [[0, 2, 3, 3, 2, 0, 4], [0, 1, 4, 2, 2, 4, 1], [0, 0, 3, 2, 4, 2, 3]]
def p6Cans : List (List Nat) := [[0, 3, 4, 3, 0, 7]]

def expectedOrbits (pPer k : Nat) (cans : List (List Nat)) : List (List Nat) :=
  cans.flatMap fun can =>
    let sp := can.foldl Nat.max 0
    ([true, false]).flatMap fun posSgn =>
      (List.range pPer).map fun sh =>
        (List.range k).map fun i =>
          let v := can.getD ((i + sh) % pPer) 0
          if posSgn then v else sp - v

def checkOrbitList (pPer k : Nat) (cans : List (List Nat)) (oList : List (List Nat)) : Bool :=
  let exp := expectedOrbits pPer k cans
  let got := oList.map fun oPer => (List.range k).map fun i => oPer.getD (i % pPer) 0
  exp.all (fun s => got.contains s)

-- Sparse 4-point packed engine (k = 44, 48, 62)
structure Dual4Nat where
  i0 : Nat
  i1 : Nat
  i2 : Nat
  i3 : Nat
  p0 : Nat
  n0 : Nat
  p1 : Nat
  n1 : Nat
  p2 : Nat
  n2 : Nat
  p3 : Nat
  n3 : Nat
  rhs : Nat

def verifyDual4Nat (k pPer oDen scale : Nat) (oPer : List Nat) (d : Dual4Nat) : Bool :=
  (d.i0 < d.i1 && d.i1 < d.i2 && d.i2 < d.i3 && d.i3 < k) &&
  (d.p0 + d.p1 + d.p2 + d.p3 == d.n0 + d.n1 + d.n2 + d.n3) &&
  (d.p0 * d.i0 + d.p1 * d.i1 + d.p2 * d.i2 + d.p3 * d.i3 ==
   d.n0 * d.i0 + d.n1 * d.i1 + d.n2 * d.i2 + d.n3 * d.i3) &&
  (d.p0 * (d.i0 * d.i0) + d.p1 * (d.i1 * d.i1) + d.p2 * (d.i2 * d.i2) + d.p3 * (d.i3 * d.i3) ==
   d.n0 * (d.i0 * d.i0) + d.n1 * (d.i1 * d.i1) + d.n2 * (d.i2 * d.i2) + d.n3 * (d.i3 * d.i3)) &&
  (let o0 := oPer.getD (d.i0 % pPer) 0; let o1 := oPer.getD (d.i1 % pPer) 0
   let o2 := oPer.getD (d.i2 % pPer) 0; let o3 := oPer.getD (d.i3 % pPer) 0
   let posO := d.p0 * o0 + d.p1 * o1 + d.p2 * o2 + d.p3 * o3
   let negO := d.n0 * o0 + d.n1 * o1 + d.n2 * o2 + d.n3 * o3
   (negO < posO) && ((posO - negO) * (scale / oDen) == d.rhs))

def expandS2Packed (m c3Neg : Nat) (jumpsNeg : List Nat) (p0 p1 p2 : Nat) : Nat :=
  let init := p0 ||| (p1 <<< 3) ||| (p2 <<< 6)
  let rec go (sh a b c acc : Nat) : List Nat → Nat
    | [] => acc
    | jNeg :: rest =>
        let nxt := (3 * c + c3Neg * b + a + jNeg) % m
        go (sh + 3) b c nxt (acc ||| (nxt <<< sh)) rest
  go 9 p0 p1 p2 init jumpsNeg

def any4PtKillsPacked (getU getL : Nat → Nat) (word : Nat) : List Dual4Nat → Bool
  | [] => false
  | d :: rest =>
      let r0 := (word >>> (3 * d.i0)) &&& 7; let r1 := (word >>> (3 * d.i1)) &&& 7
      let r2 := (word >>> (3 * d.i2)) &&& 7; let r3 := (word >>> (3 * d.i3)) &&& 7
      let pos := d.p0 * getU r0 + d.p1 * getU r1 + d.p2 * getU r2 + d.p3 * getU r3
      let neg := d.n0 * getL r0 + d.n1 * getL r1 + d.n2 * getL r2 + d.n3 * getL r3
      if Nat.ble pos (d.rhs + neg) then true else any4PtKillsPacked getU getL word rest

def checkSeeds4PtPacked (m c3Neg : Nat) (getU getL : Nat → Nat) (jumpsNeg : List Nat)
    (duals : List Dual4Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
      let w := expandS2Packed m c3Neg jumpsNeg (n / (m * m)) ((n / m) % m) (n % m)
      if any4PtKillsPacked getU getL w duals then checkSeeds4PtPacked m c3Neg getU getL jumpsNeg duals n else false

def buildJumpsS2 (k m pPer oDen : Nat) (oPer : List Nat) : Option (List Nat) :=
  (List.range (k - 3)).foldl (fun acc i =>
    match acc with
    | none => none
    | some js =>
        let o0 := oPer.getD (i % pPer) 0; let o1 := oPer.getD ((i + 1) % pPer) 0
        let o2 := oPer.getD ((i + 2) % pPer) 0; let o3 := oPer.getD ((i + 3) % pPer) 0
        let posJ := o3 + 3 * o1; let negJ := 3 * o2 + o0
        if negJ ≤ posJ then
          if (posJ - negJ) % oDen == 0 then some (js ++ [(m - ((posJ - negJ) / oDen) % m) % m]) else none
        else
          if (negJ - posJ) % oDen == 0 then some (js ++ [((negJ - posJ) / oDen) % m]) else none) (some [])

def verifyS2Fam4Pt (k m pPer oDen scale : Nat) (getU getL : Nat → Nat)
    (fm : List Nat × List Dual4Nat) : Bool :=
  let oPer := fm.1
  let c3Neg := (m - 3 % m) % m
  match buildJumpsS2 k m pPer oDen oPer with
  | none => false
  | some jumpsNeg =>
      (scale % oDen == 0) &&
      fm.2.all (verifyDual4Nat k pPer oDen scale oPer) &&
      checkSeeds4PtPacked m c3Neg getU getL jumpsNeg fm.2 (m * m * m)

-- Dense symmetric m=7 mask6 + unboxed 56-bit WitStream + BTree engine (k = 52, 56)
def D3_pos : List Nat := [0, 3, 0, 1]
def D3_neg : List Nat := [1, 0, 3, 0]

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

def expandMod7Mask6 (jumpsNeg : List Nat) (p0 p1 p2 : Nat) : Nat :=
  let m0 := (if Nat.beq p0 6 then 1 else 0) |||
            (if Nat.beq p1 6 then 2 else 0) |||
            (if Nat.beq p2 6 then 4 else 0)
  let rec go (bit a b c mask : Nat) : List Nat → Nat
    | [] => mask
    | jNeg :: rest =>
        let nxt := (3 * c + 4 * b + a + jNeg) % 7
        let m' := if Nat.beq nxt 6 then mask ||| bit else mask
        go (bit <<< 1) b c nxt m' rest
  go 8 p0 p1 p2 m0 jumpsNeg

def maskSumAbs : Nat → List Nat → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | mask, a :: rest, acc =>
      let acc' := if Nat.beq (mask &&& 1) 1 then acc + a else acc
      maskSumAbs (mask >>> 1) rest acc'

def parseSym7Dual (k scaleDiv7 uMax : Nat) (oFull : List Nat) (hp : List Nat × List Nat) : Option (List Nat × Nat) :=
  if hp.1.length != k - 3 || hp.2.length != k - 3 then none
  else
    let (wP, wN) := convSignedNat hp.1 hp.2 D3_pos D3_neg
    let wPos := wP.foldl (· + ·) 0
    let dotP := (List.zipWith (· * ·) wP oFull).foldl (· + ·) 0
    let dotN := (List.zipWith (· * ·) wN oFull).foldl (· + ·) 0
    if 0 < wPos && dotN < dotP then
      let rhs := (dotP - dotN) * scaleDiv7
      let lhsBase := wPos * uMax
      let deficit := if Nat.ble lhsBase rhs then 0 else lhsBase - rhs
      some (List.zipWith (· + ·) wP wN, deficit)
    else none

def check343Mask6Wit (jumpsNeg : List Nat) (d nDuals : Nat) (tree : BTree (List Nat × Nat)) : Nat → WitStream → Bool
  | 0, _ => true
  | n + 1, ws =>
      match ws.next with
      | none => false
      | some (di, ws') =>
          match BTree.getOpt nDuals tree di with
          | none => false
          | some (absW, deficit) =>
              let mask := expandMod7Mask6 jumpsNeg (n / 49) ((n / 7) % 7) (n % 7)
              if Nat.ble deficit (d * maskSumAbs mask absW 0) then
                check343Mask6Wit jumpsNeg d nDuals tree n ws'
              else false

def verifySym7FamWit (k scale uMax d : Nat) (oPer : List Nat) (hList : List (List Nat × List Nat)) (chunks : List Nat) : Bool :=
  match buildJumpsS2 k 7 7 7 oPer with
  | none => false
  | some jumpsNeg =>
      (scale % 7 == 0) &&
      let oFull := (List.range k).map fun i => oPer.getD (i % 7) 0
      let dualsOpt : Option (List (List Nat × Nat)) :=
        hList.foldl (fun acc hp =>
          match acc, parseSym7Dual k (scale / 7) uMax oFull hp with
          | some ds, some d1 => some (ds ++ [d1])
          | _, _ => none) (some [])
      match dualsOpt with
      | none => false
      | some duals => check343Mask6Wit jumpsNeg d duals.length (BTree.ofList duals) 343 (WitStream.ofChunks chunks)

def verifySym7Header (k scale uMax d rhoNum rhoDen : Nat) (oList : List (List Nat)) : Bool :=
  (d < uMax) && (uMax * 12 == 7 * scale) &&
  ((7 * uMax - 2 * d) * rhoDen == rhoNum * 7 * scale) &&
  checkOrbitList 7 k p7Cans oList

end CampaignV64.Tier6Stage2Common
