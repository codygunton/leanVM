module

public import ProverAsm.Bus.X64.Table.Prove.Bind.FewWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.FewWalks
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A fold of few rows: the vector that a turn of each loop leaves

`pair_terms`: lane `l` of the lower vector is `p + (p + q) · r`, with `q` the lane of the upper vector and `r` the challenge. `lane_terms`: the same inside one vector, `q` the lane `h` above, and the lanes from `h` on
as they were. The names: elements `0` to `7` are the (lower) vector's lanes, `8` to `15` the upper one's, `16` is the challenge; element `n` has the limbs `3 n`, `3 n + 1`, `3 n + 2`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

@[expose] public section

/-- A sum of names. -/
def nms (is : List Nat) : List Term := is.map fun i ↦ (0, .v i)

/-- The loads of a vector at region `r`, lane `l` the element `nm l`. -/
def vecE (r : Nat) (nm : Nat → Nat) : List (Sym × List Term) := (List.range 8).flatMap fun l ↦ (List.range 3).map fun c ↦ (.load r (vecO l c) 8, nms [3 * nm l + c])

/-- The loads of a word of the frame four times. -/
def splatE (o : Nat) (is : List Nat) : List (Sym × List Term) := (List.range 4).map fun j ↦ (.load 0 (o + 8 * j + 8) 8, nms is)

/-- The offsets in the frame where the challenge lies spread, and its limbs there. -/
def splats : List (Nat × List Nat) := [(192, [48]), (256, [49]), (1024, [50]), (1440, [48, 49]), (1088, [48, 50]), (1408, [49, 50])]

def pairE : List (Sym × List Term) := vecE 1 id ++ vecE 2 (8 + ·) ++ splats.flatMap fun p ↦ splatE p.1 p.2

def laneE : List (Sym × List Term) := vecE 1 id ++ [(.var 29, nms [48]), (.var 30, nms [49]), (.var 31, nms [50]), (.var 32, nms [48, 49]), (.var 33, nms [48, 50]), (.var 34, nms [49, 50])]

def pairOut (l c : Nat) : List Term := addT (nms [3 * l + c]) (redT [l, 8 + l] [16] c)

def laneOut (h l c : Nat) : List Term := if l < h then addT (nms [3 * l + c]) (redT [l, h + l] [16] c) else nms [3 * l + c]

/-- The challenge's limbs, as the head of the first loop has read them. -/
def chalE : List (Sym × List Term) := [(.var 26, nms [48]), (.var 27, nms [49]), (.var 28, nms [50])]

/-- A leaf has the vector `t` at region 1. -/
def vecOut (A : Cut2) (S : SState) (e : List (Sym × List Term)) (t : Nat → Nat → List Term) : Bool := (List.range 8).all fun l ↦ (List.range 3).all fun c ↦ hasTerms A S e 1 (vecO l c) (t l c)

end

public section

set_option maxRecDepth 20000

theorem pair_terms : vecOut pairT wPair.S0 pairE pairOut = true := by decide +kernel

theorem splat_terms : (splats.all fun p ↦ (List.range 4).all fun j ↦ hasTerms pairHeadT wPairHead.S1 chalE 0 (p.1 + 8 * j + 8) (nms p.2)) = true := by decide +kernel

theorem lane2_terms : vecOut (laneT 2) wLane2.S0 laneE (laneOut 2) = true := by decide +kernel

theorem lane4_terms : vecOut (laneT 4) wLane4.S0 laneE (laneOut 4) = true := by decide +kernel

end

#guard_axioms pair_terms
#guard_axioms splat_terms
#guard_axioms lane2_terms
#guard_axioms lane4_terms

end ProverAsm.Bus.X64.Table.Prove.Bind
