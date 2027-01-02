module

public import ProverX64V3Clmul.Whir.InducePacked.Cuts
public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Closure02
public import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public meta import ProverX64V3Clmul.Whir.InducePacked.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Closure02
public meta import Elf.X64.Sym.WalkCmd

/-!
# `induce_basis`' packed weights: what the walks of the code are

One check per cut runs the code from it (`run`) and looks at each leaf: the leaf's conditions contradict each other or what the claim knows, or the leaf
is an edge to the next cut (`edgeB`, `edgeW`) with the new ghosts of its list `σ…`.
-/

namespace ProverX64V3Clmul.Whir.InducePacked

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk
open ProverX64V3Clmul.Whir.Closure0Closure0Closure02

@[expose] public section

/-- The code from a cut. -/
def walkOf (A : Cut2) : Option (List Leaf) := run code (jumpTable code) cuts A.i A.S

def ad (a b : Sym) : Sym := .bin .add .W64 a b

/-! ## The edges' ghosts -/

def σE : List (Nat × Sym) := [(50, .var 4)]

/-- The bytes of `i` packs, the chunk's first pack, and its end. -/
def packsS (i : Sym) : Sym := .bin .shl .W64 (ad i (.bin .mul .W64 i (.lit 2))) (.lit 6)
def firstS : Sym := ad (.var 23) (packsS wtS)
def endS : Sym := ad firstS (packsS lenS)

def σC : List (Nat × Sym) := [(51, firstS), (53, endS), (54, .lit 7), (55, .lit 0)]

/-- The index of weight `q` of the pack. -/
def ixS (q : Nat) : Sym := if q = 7 then .var 54 else ad (.var 54) (.lit (18446744073709551609 + q))

/-- The ghosts of block `q`: the places of the weight and of its entry of `high`. -/
def placeS (q : Nat) : List (Nat × Sym) :=
  [(56, ad (ad (.var 28) (.var 55)) (.lit (24 * q))), (57, ad (.var 33) (.bin .mul .W64 (idxS (ixS q)) (.lit 8))), (59, ixS q)]

/-- Limb `l` of the weight at region `10` times the word at region `11`, as block `q` computes it. -/
def prodS (l : Nat) : Sym :=
  let lo := fun l ↦ Sym.bin .clmul .W64 (.load 10 (8 * l) 8) (.load 11 0 8)
  let hi := fun l ↦ Sym.bin .clmulhi .W64 (.load 10 (8 * l) 8) (.load 11 0 8)
  if l = 2 then redG (shN (hi 2)) (lo 2) (hi 2) else redV (sh2 [hi 0, hi 1] l) (lo l) (hi l)

def limbsS (q : Nat) : List (Nat × Sym) := (List.range 3).map fun l ↦ (70 + 3 * q + l, prodS l)

/-- From block `q` to the next, and to the store, where the later weights are zeros. -/
def σB (q : Nat) : List (Nat × Sym) := placeS (q + 1) ++ limbsS q
def zerosS (q : Nat) : List (Nat × Sym) := (List.range' (70 + 3 * (q + 1)) (24 - 3 * (q + 1))).map fun j ↦ (j, .lit 0)
def σS (q : Nat) : List (Nat × Sym) := (58, ad (.var 51) (.var 55)) :: (limbsS q ++ zerosS q)

/-! ## The leaves' conditions -/

/-- Weight `q` of the pack is a query's. -/
def liveS (q : Nat) : SBool := .cmp .ult .W64 (ixS q) (.var 29)

def isLive (cs : List (SBool × Bool)) (q : Nat) : Bool := cs.contains (.not (liveS q), false) || cs.contains (liveS q, true)
def isDead (cs : List (SBool × Bool)) (q : Nat) : Bool := cs.contains (.not (liveS q), true) || cs.contains (liveS q, false)

/-- A later weight is a query's and an earlier one is not. -/
def contra (cs : List (SBool × Bool)) : Bool := (List.range 8).any fun j ↦ isLive cs j && (List.range j).any (isDead cs)

/-- The bounds check of `high`. -/
def highS (q : Nat) : SBool := .cmp .ult .W64 (idxS (if q < 7 then .var 59 else .var 54)) (.var 34)

/-- The claim has a chunk. -/
def someS : SBool := .not (.cmp .ult .W64 (.var 4) (.var 3))
/-- The pack was the chunk's last, and the chunk the claim's last. -/
def lastP : SBool := .cmp .eq .W64 (ad (.lit 192) (ad (.var 51) (.var 55))) (.var 53)
def lastT : SBool := .cmp .eq .W64 (ad (.var 50) (.lit 1)) (.var 3)
def fullS : SBool := .not (.cmp .eq .W64 (.bin .and .W64 lenS lenS) (.lit 0))

def okE (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (someS, true) || (i == 22 && edgeB L σE cE cH lf.S)
  | _ => false
def okC (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (fullS, false) || (i == 114 && edgeB L σC cC cG lf.S)
  | _ => false
def okG (lf : Leaf) : Bool := match lf.stop with
  | .at i => isDead lf.conds 0 || (i == 119 && edgeB L (placeS 0) cG (bC 0) lf.S)
  | _ => false
def okB (q : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => contra lf.conds || lf.conds.contains (.not (highS q), true) ||
      (Nat.blt q 7 && isLive lf.conds (q + 1) && i == blockAt (q + 1) && edgeB L (σB q) (bC q) (bC (q + 1)) lf.S) ||
      ((q == 7 || isDead lf.conds (q + 1)) && i == 87 && edgeB L (σS q) (bC q) cS lf.S)
  | _ => false
/-- The weight and the limb at word `s` of a pack (`packBytes_get`). -/
def packS (s : Nat) : Sym := vS (if s < 8 then s / 2 * 2 else if s < 16 then s / 2 * 2 - 7 else s - 16) (if s < 16 then s % 2 else 2)
def okS (lf : Leaf) : Bool := storesOk 10 24 packS lf.S && match lf.stop with
  | .at i => (lf.conds.contains (lastP, false) && i == 114 && edgeW L [(54, ad (.lit 8) (.var 54)), (55, ad (.lit 192) (.var 55))] cS cG lf.S 10 192) ||
      (lf.conds.contains (lastP, true) && lf.conds.contains (lastT, false) && i == 22 && edgeW L [(50, ad (.var 50) (.lit 1))] cS cH lf.S 10 192) ||
      (lf.conds.contains (lastP, true) && lf.conds.contains (lastT, true) && i == 485 && edgeW L [] cS cX lf.S 10 192)
  | _ => false
def okX (lf : Leaf) : Bool := match lf.stop with
  | .ret a => leaveOk L cX lf.S a
  | _ => false

end

public section

/-! ## The checks hold -/

theorem wE : leafAt (walkOf cE) okE = true := by decide +kernel
theorem wC : leafAt (walkOf cC) okC = true := by decide +kernel
theorem wG : leafAt (walkOf cG) okG = true := by decide +kernel
theorem wB : ∀ q < 8, leafAt (walkOf (bC q)) (okB q) = true := by decide +kernel
theorem wS : leafAt (walkOf cS) okS = true := by decide +kernel
theorem wX : leafAt (walkOf cX) okX = true := by decide +kernel

/-- **The chunk's bounds** (`ChunkWalk.BoundsCode`). -/
theorem bounds_wH : leafAt (walkOf cH) (fun lf ↦ match lf.stop with
    | .at i => lf.conds.contains (wZero, true) || (lf.conds.contains (hZero, false) && i == cD64.i && edgeB L [] cH cD64 lf.S) ||
        (lf.conds.contains (hZero, true) && i == cD32.i && edgeB L [] cH cD32 lf.S)
    | _ => false) = true := by decide +kernel
theorem bounds_wQ : ∀ b : Bool, leafAt (walkOf (cQ (if b then 58 else 36))) (fun lf ↦ match lf.stop with
    | .at i => lf.conds.contains (.cmp .ult .W64 (.var 50) cntS, false) || lf.conds.contains (.not (.cmp .ult .W64 (.var 50) cntS), true) ||
        (i == cC.i && edgeB L [] (cQ (if b then 58 else 36)) cC lf.S)
    | _ => false) = true := by decide +kernel
theorem bounds_div : ∀ b : Bool, let D := if b then cD32 else cD64; (code : List Directive)[D.i]? = some (divDir (if b then .W32 else .W64) .r8) ∧
    edgeB L [] D (cQ (if b then 58 else 36)) (afterDiv 60 61 D.S) = true ∧ stFree (some 60) D.S = true ∧ stFree (some 61) D.S = true ∧
    D.S.reg .rdx = some (.lit 0) ∧ D.S.reg .rax = some (if b then .un .trunc .W32 (.var 25) else .var 25) ∧ D.S.reg .r8 = some (.var 24) := by heavy_decide

end

@[expose] public section

def boundsCode : BoundsCode L code where
  cuts := cuts
  H := cH
  D b := if b then cD32 else cD64
  Q b := cQ (if b then 58 else 36)
  C := cC
  r := .r8
  sH := Lay.cutL_shape ..
  sD b := by cases b <;> exact Lay.cutL_shape ..
  sQ b := Lay.cutL_shape ..
  sC := Lay.cutL_shape ..
  free b := by cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  freeC := ⟨rfl, rfl⟩
  wH := bounds_wH
  wQ := bounds_wQ
  div := bounds_div
  ro := by decide
  N := by decide

end

end ProverX64V3Clmul.Whir.InducePacked
