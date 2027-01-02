module

public import ProverX64V3Clmul.Whir.RunReplica.Cuts
public import ProverX64V3Clmul.Whir.FnWalk.Div
public import ProverX64V3Clmul.Whir.FnWalk.Copy

/-!
# `run_replica`: what the walks' leaves pass

One check for each cut, and that it holds.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (leafAt)
open ProverAsm.Field.Lanes (tabV4)

public section

@[expose] section

abbrev code : List Directive := ProverX64V3Clmul.Whir.Closure3Closure0.code

/-- The frame's padding, `8` or `24` bytes. -/
abbrev pd (b : Bool) : Nat := if b then 24 else 8

def okE (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => i == 10 && edge (L p) [(48, rspS p)] (cE p) (cP0 p) lf.S
  | _ => false
/-- The tile's length and the strip's size fit in 32 bits. -/
def smallS : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 3) (.lit 16)) (.lit 32)) (.lit 0)
def okP (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => (i == 24 && edge (L p) [] (cP p) (cD false p) lf.S) || (lf.conds.contains (smallS, true) && i == 33 && edge (L p) [] (cP p) (cD true p) lf.S)
  | _ => false
/-- No whole strip in the tile's first `v3 - v61` elements. -/
def noRowS : SBool := .and (.not (.cmp .ult .W64 (.lit 16) (.bin .sub .W64 (.var 3) (.var 61)))) (.not (.cmp .eq .W64 (.lit 16) (.bin .sub .W64 (.var 3) (.var 61))))
def rowS : SBool := .or (.cmp .ult .W64 (.lit 16) (.bin .sub .W64 (.var 3) (.var 61))) (.cmp .eq .W64 (.lit 16) (.bin .sub .W64 (.var 3) (.var 61)))
def σQ : List (Nat × Sym) :=
  [(50, .lit 0), (51, .bin .sub .W64 (.var 3) (.var 61)), (52, .var 4), (57, .bin .add .W64 (.var 32) (.bin .mul .W64 (.var 38) (.var 2)))]
def okQ (b : Bool) (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => (lf.conds.contains (noRowS, true) || lf.conds.contains (rowS, false)) || (i == 556 && edge (L p) σQ (cQ b p) (cW p) lf.S)
  | _ => false

/-- The leaf is no call. -/
def noCall (lf : Leaf) : Bool := match lf.stop with
  | .call _ _ | .callAt _ _ => false
  | _ => true

/-- Words `o` to `o + n` of region `r` are `f`'s. -/
def storesAt (r o n : Nat) (f : Nat → Sym) (S : SState) : Bool :=
  (List.range n).all fun s ↦ (List.range 8).all fun b ↦ findWrite r (8 * (o + s) + b) S.mem == some (f s, b)

abbrev lo : Sym := .load 15 0 8
abbrev hi : Sym := .load 15 8 8

/-! ### The rows -/

/-- The window is past `occupied`; it holds no nonzero; its strip starts, or ends, past `stage`. -/
def noOccS : SBool := .not (.cmp .ult .W64 (.bin .add .W64 rowsW.firstW (.var 50)) (.var 41))
def zeroS : SBool := .cmp .eq .W8 (.load 15 0 1) (.lit 0)
def fromS : Sym := .bin .add .W64 (.bin .mul .W64 (.var 46) (.var 2)) (.bin .mul .W64 (.bin .add .W64 (.var 50) (.bin .mul .W64 (.var 40) (.var 38))) (.lit 16))
def pastS : SBool := .cmp .ult .W64 (.var 42) fromS
def shortS : SBool := .and (.not (.cmp .ult .W64 (.lit 16) (.bin .sub .W64 (.var 42) fromS))) (.not (.cmp .eq .W64 (.lit 16) (.bin .sub .W64 (.var 42) fromS)))
def okW (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (noOccS, true) || lf.conds.contains (pastS, true) || lf.conds.contains (shortS, true) ||
      (lf.conds.contains (zeroS, true) && i == 612 && edge (L p) [] (cW p) (cZ 0 p) lf.S)
  | .call l i => l == "memcpy" && i == 587 && lf.conds.contains (zeroS, false) && copyOk (L p) [(57, 1)] 0 384 (cW p) (cK p) lf.S &&
      lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.var 52) && lf.S.reg .rdx == some (.lit 384) &&
      lf.S.reg .rsi == some (.bin .add .W64 (.var 33) (.bin .shl .W64 (.bin .add .W64 fromS (.bin .mul .W64 fromS (.lit 2))) (.lit 3)))
  | _ => false
/-- The last row. -/
def lastS : SBool := .and (.not (.cmp .ult .W64 (.lit 16) (.bin .sub .W64 (.var 51) (.lit 16)))) (.not (.cmp .eq .W64 (.lit 16) (.bin .sub .W64 (.var 51) (.lit 16))))
def σW : List (Nat × Sym) := [(50, .bin .add .W64 (.var 50) (.lit 1)), (51, .bin .sub .W64 (.var 51) (.lit 16)), (52, .bin .add .W64 (.var 52) (.lit 384)),
  (57, .bin .add .W64 (.var 57) (.lit 1))]
def okK (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => (lf.conds.contains (lastS, true) && i == 38 && edge (L p) [] (cK p) (cS p) lf.S) ||
      (lf.conds.contains (lastS, false) && i == 556 && edge (L p) σW (cK p) (cW p) lf.S)
  | _ => false
/-- The row has more bytes to fill. -/
def moreZ (z : Nat) : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.var 52) (.lit (z + 192))) (.bin .add .W64 (.var 52) (.lit 384)))
def okZ0 (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (moreZ 0, false) || (i == 612 && storesAt 16 0 24 (fun _ ↦ .lit 0) lf.S && edge (L p) [] (cZ 0 p) (cZ 192 p) lf.S [(16, 0, 192)])
  | _ => false
def okZ1 (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => lf.conds.contains (moreZ 192, true) || (storesAt 16 24 24 (fun _ ↦ .lit 0) lf.S &&
      ((lf.conds.contains (lastS, true) && i == 38 && edge (L p) [] (cZ 192 p) (cS p) lf.S [(16, 192, 384)]) ||
      (lf.conds.contains (lastS, false) && i == 556 && edge (L p) σW (cZ 192 p) (cW p) lf.S [(16, 192, 384)])))
  | _ => false

/-! ### The steps -/

/-- The replica has no step. -/
def noStepS : SBool := .not (.cmp .ult .W64 (.bin .mul .W64 (.var 39) (.var 2)) (.bin .mul .W64 (.bin .add .W64 (.var 2) (.lit 1)) (.var 39)))
def σS : List (Nat × Sym) := [(50, .lit 0), (51, .bin .mul .W64 (.var 39) (.var 2)), (53, leftS),
  (57, .bin .add .W64 (.var 35) (.bin .mul .W64 (.bin .mul .W64 (.var 39) (.var 2)) (.lit 8)))]
def okS (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => (lf.conds.contains (noStepS, true) && i == 505 && edge (L p) [] (cS p) (cR p) lf.S) ||
      (lf.conds.contains (noStepS, false) && i == 85 && edge (L p) σS (cS p) (cJ p) lf.S)
  | _ => false
/-- The step is past `ends`; its range in `plan` is no range, or past `plan`. -/
def badStep (cs : List (SBool × Bool)) : Bool := cs.contains (.cmp .eq .W64 (.var 50) (.var 53), true) ||
  cs.contains (.not (.cmp .ult .W64 (.bin .add .W64 (.var 51) (.lit 1)) (.var 44)), true) || cs.contains (.cmp .ult .W64 hi lo, true) ||
  cs.contains (.and (.not (.cmp .ult .W64 hi (.var 43))) (.not (.cmp .eq .W64 hi (.var 43))), true)
def lastJ : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 39)
def emptyS : SBool := .cmp .eq .W64 lo hi
def σJ : List (Nat × Sym) := [(50, .bin .add .W64 (.var 50) (.lit 1)), (51, .bin .add .W64 (.var 51) (.lit 1)),
  (57, .bin .add .W64 (.var 35) (.bin .mul .W64 (.bin .add .W64 (.var 51) (.lit 1)) (.lit 8)))]
/-- A block's elements, half of them, and the words of a half. -/
def lenS : Sym := .bin .shr .W64 (.var 3) (.bin .add .W32 (.un (.bytes 0 4) .W64 (.var 39)) (.un .not .W32 (.var 50)))
def halfS : Sym := .bin .shr .W64 lenS (.lit 1)
def hwS : Sym := .bin .add .W64 halfS (.bin .mul .W64 halfS (.lit 2))
/-- Three times a word. -/
def w3 (q : Sym) : Sym := .bin .add .W64 q (.bin .mul .W64 q (.lit 2))
/-- The block's other half, and the shorter of the two. -/
def lowS : Sym := .bin .sub .W64 lenS halfS
def minS : Sym := .ite (.cmp .ult .W64 lowS halfS) lowS halfS
def σB : List (Nat × Sym) := [(54, .bin .add .W64 (.var 34) (.bin .shl .W64 lo (.lit 4))), (57, .bin .add .W64 (.var 34) (.bin .shl .W64 lo (.lit 4))),
  (55, .bin .add .W64 (.var 34) (.bin .shl .W64 hi (.lit 4))), (62, lenS), (63, halfS), (65, .bin .and .W64 (.bin .add .W64 (.lit 4) hwS) (.lit (2 ^ 64 - 4))),
  (66, .bin .shr .W64 (.bin .add .W64 (.lit 4) (w3 lowS)) (.lit 2)), (67, .bin .shr .W64 (w3 lowS) (.lit 2)), (68, .bin .shr .W64 hwS (.lit 2)),
  (69, .bin .and .W64 hwS (.lit (2 ^ 64 - 4))), (70, .bin .and .W32 (.un .trunc .W32 hwS) (.lit 3)), (71, minS), (72, w3 (.bin .mul .W64 halfS (.lit 8))),
  (73, w3 (.bin .mul .W64 lenS (.lit 8))), (74, w3 (.bin .and .W64 (.bin .mul .W64 minS (.lit 8)) (.lit (2 ^ 64 - 32)))),
  (75, .bin .and .W64 minS (.lit 288230376151711740))]
def okJ (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => badStep lf.conds || (lf.conds.contains (emptyS, true) && ((lf.conds.contains (lastJ, true) && i == 505 && edge (L p) [] (cJ p) (cR p) lf.S) ||
      (lf.conds.contains (lastJ, false) && i == 85 && edge (L p) σJ (cJ p) (cJ p) lf.S))) ||
      (lf.conds.contains (emptyS, false) && i == 199 && edge (L p) σB (cJ p) (cB p) lf.S)
  | _ => false

/-! ### The blocks -/

/-- The last block. -/
def lastB : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 16) (.var 54)) (.var 55)
def σT : List (Nat × Sym) := [(54, .bin .add .W64 (.var 54) (.lit 16))]
def okT (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => (lf.conds.contains (lastB, true) && ((lf.conds.contains (lastJ, true) && i == 505 && edge (L p) [] (cT p) (cR p) lf.S) ||
      (lf.conds.contains (lastJ, false) && i == 85 && edge (L p) σJ (cT p) (cJ p) lf.S))) ||
      (lf.conds.contains (lastB, false) && i == 199 && edge (L p) σT (cT p) (cB p) lf.S)
  | _ => false
/-- The block is past the tile. -/
def atS : Sym := .bin .mul .W64 lo (.var 62)
def toS : Sym := .bin .mul .W64 (.bin .add .W64 lo (.lit 1)) (.var 62)
def badB (cs : List (SBool × Bool)) : Bool := cs.contains (.cmp .ult .W64 toS atS, true) ||
  cs.contains (.and (.not (.cmp .ult .W64 toS (.var 3))) (.not (.cmp .eq .W64 toS (.var 3))), true)
def noMulS : SBool := .cmp .eq .W64 (.bin .and .W64 hi hi) (.lit 0)
def smallB : SBool := .not (.cmp .ult .W64 (.var 71) (.lit 20))
def zero71 : SBool := .cmp .eq .W64 (.var 71) (.lit 0)
def zero68 : SBool := .cmp .eq .W64 (.var 68) (.lit 0)
def topS : Sym := .bin .add .W64 (.var 4) (.bin .mul .W64 (.bin .add .W64 atS (.bin .mul .W64 atS (.lit 2))) (.lit 8))
def botS : Sym := .bin .add .W64 topS (.bin .mul .W64 hw3 (.lit 8))
def σM : List (Nat × Sym) := [(56, topS), (57, topS), (58, botS), (59, botS), (76, .lit 0), (77, .lit 0), (78, hi)]
def σO : List (Nat × Sym) := [(56, topS), (58, botS), (76, lo)]
def ptrX (i : Sym) : Sym := .bin .add .W64 (.bin .add .W64 (.var 4) (.lit 16)) i
def σX0 : List (Nat × Sym) := [(77, ptrX (.bin .mul .W64 lo (.var 73))), (76, .var 71), (57, topS), (59, botS)]
def okB (p : Nat) (lf : Leaf) : Bool := (lf.conds.contains (noMulS, false) && lf.conds.contains (zero68, true) && noCall lf) || match lf.stop with
  | .at i => badB lf.conds ||
      (lf.conds.contains (noMulS, true) && (lf.conds.contains (zero71, true) ||
        (lf.conds.contains (smallB, true) && i == 351 && edge (L p) σO (cB p) (cO p) lf.S) ||
        (i == 341 && edge (L p) σX0 (cB p) (cX p) lf.S))) ||
      (lf.conds.contains (noMulS, false) && i == 224 && edge (L p) σM (cB p) (cM p) lf.S)
  | _ => false
def σX1 : List (Nat × Sym) := [(77, ptrX (.bin .mul .W64 (.var 76) (.var 73))), (76, .var 71), (57, .var 56), (59, .var 58)]
def σV : List (Nat × Sym) := [(79, .var 76), (76, .lit 0), (57, .var 56), (59, .var 58)]
def okO (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => (i == 341 && edge (L p) σX1 (cO p) (cX p) lf.S) || (i == 467 && edge (L p) σV (cO p) (cV p) lf.S)
  | _ => false

/-! ### The loops of a block -/

/-- The bounds checks of the product's loop. -/
def badM (cs : List (SBool × Bool)) : Bool := cs.contains (.cmp .eq .W64 (.var 65) (.var 76), true) || cs.contains (.cmp .eq .W64 (.var 66) (.var 77), true) ||
  cs.contains (.cmp .eq .W64 (.var 67) (.var 77), true)
def moreM : SBool := .not (.cmp .eq .W64 (.var 69) (.bin .add .W64 (.lit 4) (.var 76)))
def tailM : SBool := .cmp .eq .W64 (.var 70) (.lit 0)
def sM (l : Nat) : Sym := .bin .xor .W64 (.load 16 (8 * l) 8) (.load 15 (8 * l) 8)
/-- The two halves of a word's product with the twiddle, the reduction's shuffle, and the lower half's new word. -/
def loM (l : Nat) : Sym := .bin .clmul .W64 (sM l) (.var 78)
def hiM (l : Nat) : Sym := .bin .clmulhi .W64 (sM l) (.var 78)
def shM (l : Nat) : Sym := shufLaneSym tabV4 ((List.range 4).map fun l ↦ ChunkWalk.shr60 (hiM l)) l
def pM (l : Nat) : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (loM l) (shM l)) (.bin .shl .W64 (ChunkWalk.zS (hiM l)) (.lit 3)))
  (.bin .xor .W64 (.load 16 (8 * l) 8) (ChunkWalk.zS (hiM l)))
def σM' : List (Nat × Sym) := [(76, .bin .add .W64 (.var 76) (.lit 4)), (77, .bin .add .W64 (.var 77) (.lit 1)), (57, .bin .add .W64 (.var 57) (.lit 32)),
  (59, .bin .add .W64 (.var 59) (.lit 32))]
def okM (p : Nat) (lf : Leaf) : Bool := (lf.conds.contains (moreM, false) && lf.conds.contains (tailM, false) && noCall lf) || match lf.stop with
  | .at i => badM lf.conds || (storesAt 15 0 4 sM lf.S && storesAt 16 0 4 pM lf.S &&
      ((lf.conds.contains (moreM, true) && i == 224 && edge (L p) σM' (cM p) (cM p) lf.S [(15, 0, 32), (16, 0, 32)]) ||
        (lf.conds.contains (moreM, false) && i == 195 && edge (L p) [] (cM p) (cT p) lf.S [(15, 0, 32), (16, 0, 32)])))
  | _ => false
def moreX : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.var 76) (.lit 1)) (.lit 0))
def sX (l : Nat) : Sym := .bin .xor .W64 (.load 15 (8 * l) 8) (.load 16 (8 * l) 8)
def σX' : List (Nat × Sym) := [(76, .bin .sub .W64 (.var 76) (.lit 1)), (77, .bin .add .W64 (.var 77) (.lit 24)), (57, .bin .add .W64 (.var 57) (.lit 24)),
  (59, .bin .add .W64 (.var 59) (.lit 24))]
def okX (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => storesAt 15 0 3 sX lf.S && ((lf.conds.contains (moreX, true) && i == 341 && edge (L p) σX' (cX p) (cX p) lf.S [(15, 0, 24)]) ||
      (lf.conds.contains (moreX, false) && i == 195 && edge (L p) [] (cX p) (cT p) lf.S [(15, 0, 24)]))
  | _ => false
def moreV : SBool := .not (.cmp .eq .W64 (.var 74) (.bin .add .W64 (.lit 96) (.var 76)))
def tailV : SBool := .cmp .eq .W64 (.var 71) (.var 75)
def σV' : List (Nat × Sym) := [(76, .bin .add .W64 (.var 76) (.lit 96)), (57, .bin .add .W64 (.var 57) (.lit 96)), (59, .bin .add .W64 (.var 59) (.lit 96))]
def okV (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .at i => (lf.conds.contains (moreV, false) && lf.conds.contains (tailV, false)) || (storesAt 15 0 12 sX lf.S &&
      ((lf.conds.contains (moreV, true) && i == 467 && edge (L p) σV' (cV p) (cV p) lf.S [(15, 0, 96)]) ||
        (lf.conds.contains (moreV, false) && i == 195 && edge (L p) [] (cV p) (cT p) lf.S [(15, 0, 96)])))
  | _ => false
def okR (p : Nat) (lf : Leaf) : Bool := match lf.stop with
  | .ret a => exitOk (L p).F (cR p).toCut lf.S a []
  | _ => false

end

theorem wE : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cE (pd b)).i (cE (pd b)).S) (okE (pd b)) = true := by decide +kernel
theorem wP : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cP (pd b)).i (cP (pd b)).S) (okP (pd b)) = true := by decide +kernel
theorem wQ : ∀ a b : Bool, leafAt (run code (jumpTable code) cuts (cQ a (pd b)).i (cQ a (pd b)).S) (okQ a (pd b)) = true := by decide +kernel

theorem wW : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cW (pd b)).i (cW (pd b)).S) (okW (pd b)) = true := by decide +kernel
theorem wK : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cK (pd b)).i (cK (pd b)).S) (okK (pd b)) = true := by decide +kernel
theorem wJ : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cJ (pd b)).i (cJ (pd b)).S) (okJ (pd b)) = true := by decide +kernel
theorem wS : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cS (pd b)).i (cS (pd b)).S) (okS (pd b)) = true := by decide +kernel
theorem wT : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cT (pd b)).i (cT (pd b)).S) (okT (pd b)) = true := by decide +kernel
theorem wB : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cB (pd b)).i (cB (pd b)).S) (okB (pd b)) = true := by decide +kernel
theorem wO : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cO (pd b)).i (cO (pd b)).S) (okO (pd b)) = true := by decide +kernel
theorem wM : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cM (pd b)).i (cM (pd b)).S) (okM (pd b)) = true := by decide +kernel
theorem wX : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cX (pd b)).i (cX (pd b)).S) (okX (pd b)) = true := by decide +kernel
theorem wV : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cV (pd b)).i (cV (pd b)).S) (okV (pd b)) = true := by decide +kernel
theorem wR : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cR (pd b)).i (cR (pd b)).S) (okR (pd b)) = true := by decide +kernel
theorem wZ0 : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cZ 0 (pd b)).i (cZ 0 (pd b)).S) (okZ0 (pd b)) = true := by decide +kernel
theorem wZ1 : ∀ b : Bool, leafAt (run code (jumpTable code) cuts (cZ 192 (pd b)).i (cZ 192 (pd b)).S) (okZ1 (pd b)) = true := by decide +kernel

theorem div_rows : ∀ a b : Bool, code[(cD a (pd b)).i]? = some (divDir (if a then .W32 else .W64) .r9) ∧
    edge (L (pd b)) [] (cD a (pd b)) (cQ a (pd b)) (afterDiv 60 61 (cD a (pd b)).S) = true ∧ stFree (some 60) (cD a (pd b)).S = true ∧
    stFree (some 61) (cD a (pd b)).S = true ∧ (cD a (pd b)).S.reg .rdx = some (.lit 0) ∧
    (cD a (pd b)).S.reg .rax = some (if a then .un .trunc .W32 (.var 3) else .var 3) ∧ (cD a (pd b)).S.reg .r9 = some (.lit 16) := by decide +kernel

end

end ProverX64V3Clmul.Whir.RunReplica
