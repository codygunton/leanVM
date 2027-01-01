module

public import ProverX64V3Clmul.Whir.InduceBasis.Cuts
public import ProverX64V3Clmul.Whir.InduceBasis.Dot

/-!
# `induce_basis`' outputs: what the walks of the code are

One check per cut runs the code from it (`run`) and looks at each leaf: the leaf's conditions contradict what the claim knows, or the leaf is an edge to the
next cut (`edgeB`, `edgeW`) with the new ghosts of its list `σ…`.
-/

namespace ProverX64V3Clmul.Whir.InduceBasis

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk
open ProverX64V3Clmul.Whir.Closure1Closure0Closure02

@[expose] public section

/-- The code from a cut. -/
def walkOf (A : Cut2) : Option (List Leaf) := run code (jumpTable code) cuts A.i A.S

def ad (a b : Sym) : Sym := .bin .add .W64 a b
def xo (a b : Sym) : Sym := .bin .xor .W64 a b

/-! ## The edges' ghosts -/

def σE : List (Nat × Sym) := [(50, .var 4), (59, ad (.bin .shl .W64 (.var 4) (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 (.var 4) (.lit 6)) (.lit 2)))]

/-- The chunk's first output. -/
def firstS : Sym := ad (.var 23) (.bin .shl .W64 (ad wtS (.bin .mul .W64 wtS (.lit 2))) (.lit 3))
def σC : List (Nat × Sym) := [(51, firstS), (52, lenS)]

/-- The groups of a row, and the outputs: `min (padded / 8) groups`, `min (rows of low) (outputs)`. -/
def grpS : Sym := .ite (.not (.cmp .ult .W64 (.bin .shr .W64 (.var 34) (.lit 3)) (.var 37))) (.var 37) (.bin .shr .W64 (.var 34) (.lit 3))
def rowsS : Sym := .ite (.cmp .ult .W64 (.var 60) (.var 52)) (.var 60) (.var 52)
def σR : List (Nat × Sym) :=
  [(53, ad (.lit 32) (.var 32)), (54, .lit 0), (55, ad (.lit 160) (ad (.var 35) (.bin .mul .W64 (.var 37) (.var 59)))), (62, grpS), (63, rowsS)]

def zerosS : List (Nat × Sym) := (List.range' 70 12).map fun j ↦ (j, .lit 0)
def σO : List (Nat × Sym) :=
  [(56, .var 53), (57, .var 55), (58, outS (.var 54)), (64, .var 62), (65, .bin .sub .W64 (.var 55) (.lit 160)), (66, .bin .sub .W64 (.var 53) (.lit 32))] ++
    zerosS

/-- One half of the product of limb `l` of the pack's weight `q` with its entry of `low`. -/
def prS (op : BinOp) (q l : Nat) : Sym := .bin op .W64 (.load 11 (8 * wd q l) 8) (.load 12 (8 * q) 8)

/-- Lane `j` of accumulator `l` after a group, in the order of the code. -/
def accN (l j : Nat) : Sym :=
  let h := 2 * (j / 2)
  let op := if j % 2 = 0 then BinOp.clmul else BinOp.clmulhi
  if l = 2 then xo (xo (xo (prS op (0 + h) l) (aS l j)) (xo (prS op (4 + h) l) (prS op (1 + h) l))) (prS op (5 + h) l)
  else xo (prS op (5 + h) l) (xo (xo (prS op (1 + h) l) (prS op (4 + h) l)) (xo (prS op (0 + h) l) (aS l j)))

def σI : List (Nat × Sym) :=
  ((List.range 3).flatMap fun l ↦ (List.range 4).map fun j ↦ (70 + 4 * l + j, accN l j)) ++
    [(57, ad (.lit 192) (.var 57)), (56, ad (.lit 64) (.var 56)), (64, .bin .sub .W64 (.var 64) (.lit 1)), (65, ad (.var 65) (.lit 192)), (66, ad (.var 66) (.lit 64))]

/-- The low and the high word of limb `l`'s sum, the two halves of its accumulator together. -/
def sumS (l j : Nat) : Sym := xo (accN l (2 + j)) (accN l j)

/-- Limb `l` of the output. -/
def limbS (l : Nat) : Sym :=
  if l = 2 then redG (shN (sumS 2 1)) (sumS 2 0) (sumS 2 1) else redV (sh2 [sumS 0 1, sumS 1 1] l) (sumS l 0) (sumS l 1)

def σN : List (Nat × Sym) := [(54, ad (.var 54) (.lit 1)), (53, ad (.bin .shl .W64 (.var 34) (.lit 3)) (.var 53))]
def σT : List (Nat × Sym) := [(50, ad (.var 50) (.lit 1)), (59, ad (.lit 192) (.var 59))]

/-! ## The leaves' conditions -/

/-- The claim has a chunk. -/
def someS : SBool := .not (.cmp .ult .W64 (.var 4) (.var 3))

/-- The padded number is zero; the two numbers of the division are below `2^32`. -/
def noPadS : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 34) (.var 34)) (.lit 0)
def smallS : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 33) (.var 34)) (.lit 32)) (.lit 0)

/-- The chunk has no output; its row of `packed` starts past the end; it ends past the end; the two lengths differ; there is no group. -/
def noneS : SBool := .cmp .eq .W64 (.bin .and .W64 rowsS rowsS) (.lit 0)
def rowS : Sym := .bin .mul .W64 (.var 37) (.var 50)
def pastS : SBool := .cmp .ult .W64 (.var 36) rowS
def overS : SBool :=
  .and (.not (.cmp .ult .W64 (.var 37) (.bin .sub .W64 (.var 36) rowS))) (.not (.cmp .eq .W64 (.var 37) (.bin .sub .W64 (.var 36) rowS)))
def diffS : SBool := .not (.cmp .eq .W64 (.var 34) (.bin .mul .W64 (.var 37) (.lit 8)))
def noGrpS : SBool := .cmp .eq .W64 (.bin .and .W64 grpS grpS) (.lit 0)

/-- There is another group; another output; the chunk was the claim's last. -/
def moreG : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.var 64) (.lit 1)) (.lit 0))
def moreO : SBool := .cmp .ult .W64 (ad (.var 54) (.lit 1)) (.var 63)
def lastT : SBool := .cmp .eq .W64 (ad (.var 50) (.lit 1)) (.var 3)

def okE (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (someS, true) || (i == 24 && edgeB L σE cE cH lf.S)
  | _ => false
def okC (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (noPadS, true) || (i == 78 && edgeB L σC cC cE64 lf.S) ||
      (lf.conds.contains (smallS, true) && i == 87 && edgeB L σC cC cE32 lf.S)
  | _ => false
def okR (r : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (noneS, true) || lf.conds.contains (.not noneS, false) || lf.conds.contains (pastS, true) || lf.conds.contains (overS, true) ||
      lf.conds.contains (diffS, true) || lf.conds.contains (noGrpS, true) || (i == 121 && edgeB L σR (cR r) cO lf.S)
  | _ => false
def okO (lf : Leaf) : Bool := match lf.stop with
  | .at i => i == 129 && edgeB L σO cO cI lf.S
  | _ => false
def okI (lf : Leaf) : Bool := match lf.stop with
  | .at i => (lf.conds.contains (moreG, true) && i == 129 && edgeB L σI cI cI lf.S) ||
      (lf.conds.contains (moreG, false) && storesOk 13 3 limbS lf.S &&
        ((lf.conds.contains (moreO, true) && i == 121 && edgeW L σN cI cO lf.S 13 24) ||
          (lf.conds.contains (moreO, false) && lf.conds.contains (lastT, false) && i == 24 && edgeW L σT cI cH lf.S 13 24) ||
          (lf.conds.contains (moreO, false) && lf.conds.contains (lastT, true) && i == 252 && edgeW L [] cI cX lf.S 13 24)))
  | _ => false
def okX (lf : Leaf) : Bool := match lf.stop with
  | .ret a => leaveOk L cX lf.S a
  | _ => false

end

public section

/-! ## The checks hold -/

theorem wE : leafAt (walkOf cE) okE = true := by decide +kernel
theorem wC : leafAt (walkOf cC) okC = true := by decide +kernel
theorem wR : ∀ b : Bool, leafAt (walkOf (cR (if b then 88 else 79))) (okR (if b then 88 else 79)) = true := by decide +kernel
theorem wO : leafAt (walkOf cO) okO = true := by decide +kernel
theorem wI : leafAt (walkOf cI) okI = true := by decide +kernel
theorem wX : leafAt (walkOf cX) okX = true := by decide +kernel

/-- **The division of `low`'s length** (`ChunkWalk.divStep`). -/
theorem div_row : ∀ b : Bool, let D := if b then cE32 else cE64; (code : List Directive)[D.i]? = some (divDir (if b then .W32 else .W64) .r14) ∧
    edgeB L [] D (cR (if b then 88 else 79)) (afterDiv 60 61 D.S) = true ∧ stFree (some 60) D.S = true ∧ stFree (some 61) D.S = true ∧
    D.S.reg .rdx = some (.lit 0) ∧ D.S.reg .rax = some (if b then .un .trunc .W32 (.var 33) else .var 33) ∧ D.S.reg .r14 = some (.var 34) := by decide +kernel

/-- **The chunk's bounds** (`ChunkWalk.BoundsCode`). -/
theorem bounds_wH : leafAt (walkOf cH) (fun lf ↦ match lf.stop with
    | .at i => lf.conds.contains (wZero, true) || (lf.conds.contains (hZero, false) && i == cD64.i && edgeB L [] cH cD64 lf.S) ||
        (lf.conds.contains (hZero, true) && i == cD32.i && edgeB L [] cH cD32 lf.S)
    | _ => false) = true := by decide +kernel
theorem bounds_wQ : ∀ b : Bool, leafAt (walkOf (cQ (if b then 57 else 38))) (fun lf ↦ match lf.stop with
    | .at i => lf.conds.contains (.cmp .ult .W64 (.var 50) cntS, false) || lf.conds.contains (.not (.cmp .ult .W64 (.var 50) cntS), true) ||
        (i == cC.i && edgeB L [] (cQ (if b then 57 else 38)) cC lf.S)
    | _ => false) = true := by decide +kernel
theorem bounds_div : ∀ b : Bool, let D := if b then cD32 else cD64; (code : List Directive)[D.i]? = some (divDir (if b then .W32 else .W64) .rbx) ∧
    edgeB L [] D (cQ (if b then 57 else 38)) (afterDiv 60 61 D.S) = true ∧ stFree (some 60) D.S = true ∧ stFree (some 61) D.S = true ∧
    D.S.reg .rdx = some (.lit 0) ∧ D.S.reg .rax = some (if b then .un .trunc .W32 (.var 25) else .var 25) ∧ D.S.reg .rbx = some (.var 24) := by decide +kernel

end

@[expose] public section

def boundsCode : BoundsCode L code where
  cuts := cuts
  H := cH
  D b := if b then cD32 else cD64
  Q b := cQ (if b then 57 else 38)
  C := cC
  r := .rbx
  sH := Lay.cut_shape ..
  sD b := by cases b <;> exact Lay.cut_shape ..
  sQ b := Lay.cut_shape ..
  sC := Lay.cut_shape ..
  free b := by cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  freeC := ⟨rfl, rfl⟩
  wH := bounds_wH
  wQ := bounds_wQ
  div := bounds_div
  ro := by decide
  N := by decide

end

end ProverX64V3Clmul.Whir.InduceBasis
