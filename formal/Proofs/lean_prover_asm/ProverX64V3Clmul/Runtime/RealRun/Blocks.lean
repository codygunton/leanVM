module

public import ProverX64V3Clmul.Runtime.RealRun.CutState
public import Std.Data.HashSet

/-!
# Many regions at once

A late stop has a hundred thousand live blocks, so a check against all of them sorts or hashes: `sepB` and `sepSelfB` say that regions are apart (as `regionsApartB` and `disjointB`, but that an empty region meets
nothing), `holderOf` finds the live block that holds a region, `setOf` is a list of blocks to test membership in.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-! ## Regions, in the order of the addresses -/

/-- `sepB`'s walk: `e1` and `e2` are the ends of what it has passed of the first and of the second list. Each region of one starts after the end of what it has passed of the other. -/
def sepGo : List ((BitVec 64 × Nat) × Bool) → Nat → Nat → Bool
  | [], _, _ => true
  | (r, true) :: l, e1, e2 => if noWrapB r.1 r.2 && decide (e2 ≤ r.1.toNat) then sepGo l (max e1 (r.1.toNat + r.2)) e2 else false
  | (r, false) :: l, e1, e2 => if noWrapB r.1 r.2 && decide (e1 ≤ r.1.toNat) then sepGo l e1 (max e2 (r.1.toNat + r.2)) else false

/-- No region of `rs` meets one of `ts`: one walk of both, in the order of the addresses. -/
def sepB (rs ts : List (BitVec 64 × Nat)) : Bool :=
  sepGo (((rs.map (·, true) ++ ts.map (·, false)).filter fun x ↦ decide (0 < x.1.2)).mergeSort fun x y ↦ decide (x.1.1.toNat ≤ y.1.1.toNat)) 0 0

def sepSelfGo : List (BitVec 64 × Nat) → Nat → Bool
  | [], _ => true
  | r :: l, e => if noWrapB r.1 r.2 && decide (e ≤ r.1.toNat) then sepSelfGo l (r.1.toNat + r.2) else false

/-- No two regions of `rs` meet. -/
def sepSelfB (rs : List (BitVec 64 × Nat)) : Bool := sepSelfGo ((rs.filter fun x ↦ decide (0 < x.2)).mergeSort fun x y ↦ decide (x.1.toNat ≤ y.1.toNat)) 0

def keyOf (b : BitVec 64 × Nat) : Nat × Nat := (b.1.toNat, b.2)

def setOf (l : List (BitVec 64 × Nat)) : Std.HashSet (Nat × Nat) := Std.HashSet.ofList (l.map keyOf)

/-- The live block that holds the region, if one does. -/
def holderOf (live : Array (BitVec 64 × Nat)) (r : BitVec 64 × Nat) : Option (BitVec 64 × Nat) :=
  let rec go (lo hi fuel : Nat) : Nat := match fuel with
    | 0 => lo
    | fuel + 1 => if lo ≥ hi then lo else let m := (lo + hi) / 2; if (live[m]?.map fun b ↦ decide (b.1.toNat ≤ r.1.toNat)).getD false then go (m + 1) hi fuel else go lo m fuel
  let i := go 0 live.size 64
  match i with
  | 0 => none
  | i + 1 => live[i]?.bind fun b ↦ if b.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ b.1.toNat + b.2 then some b else none

def nubB (l : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  (l.foldl (fun (h, out) b ↦ if (h : Std.HashSet (Nat × Nat)).contains (keyOf b) then (h, out) else (h.insert (keyOf b), b :: out)) (∅, [])).2.reverse

/-- The live blocks in the order of the addresses, to search. -/
def Stop.liveArr (s : Stop) : Array (BitVec 64 × Nat) := ((s.liveBV.getD []).mergeSort fun a b ↦ decide (a.1.toNat ≤ b.1.toNat)).toArray

/-- Each region is inside a live block. -/
def heldAllB (s : Stop) (rs : List (BitVec 64 × Nat)) : Bool := let a := s.liveArr; rs.all fun r ↦ (holderOf a r).isSome

end

end ProverX64V3Clmul.Runtime.RealRun
