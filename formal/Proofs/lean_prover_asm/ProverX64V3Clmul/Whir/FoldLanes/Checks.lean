module

public import ProverX64V3Clmul.Whir.FoldLanes.Cuts
public import ProverX64V3Clmul.Whir.ChunkWalk.Memset
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure1Closure0Closure0
public meta import ProverX64V3Clmul.Whir.FoldLanes.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.Closure1Closure0Closure0
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Whir.ChunkWalk.Memset

/-!
# `fold_lanes`' job: the code between the cuts

The walks (`w…`), the ghosts that each edge sets (`σ…`), and what the kernel checks of them: the edges, the words that eight words of a lane add to the
accumulators (`addB`), and that the eight elements are the accumulators' reductions (`outS`).
-/

namespace ProverX64V3Clmul.Whir.FoldLanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.Closure1Closure0Closure0

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts cE.i cE.S
sym_walk wR := run code (jumpTable code) cuts (cR 40).i (cR 40).S
sym_walk wC := run code (jumpTable code) cuts cC.i cC.S
sym_walk wK := run code (jumpTable code) cuts cK.i cK.S
sym_walk wM := run code (jumpTable code) cuts cM.i cM.S
sym_walk wL := run code (jumpTable code) cuts cL.i cL.S
sym_walk wI := run code (jumpTable code) cuts cI.i cI.S
sym_walk wT := run code (jumpTable code) cuts cT.i cT.S
sym_walk wN := run code (jumpTable code) cuts cN.i cN.S
sym_walk wX := run code (jumpTable code) cuts cX.i cX.S
sym_walk_shared wB := run code (jumpTable code) cuts cB.i cB.S
sym_walk_shared wS := run code (jumpTable code) cuts cS.i cS.S
sym_walk_shared wO := run code (jumpTable code) cuts cO.i cO.S

/-! ## The ghosts that the edges set -/

/-- The place of the locals: RSP aligned below the pushes, less the bytes that the code takes. -/
def σE : List (Nat × Sym) := [(49, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit (2 ^ 64 - 32))) (.lit 24680))]

def σR : List (Nat × Sym) :=
  [(50, .var 4), (54, .un .neg .W64 (shl (.var 4) 6)), (55, .bin .or .W64 (shl (.var 4) 12) (.lit 32))]

/-- The chunk's eights and its place. -/
def σC : List (Nat × Sym) := [(52, .bin .shr .W64 lenS (.lit 3)), (53, add (.var 23) (shl (x3 wtS) 3))]

/-- The entries' end, and the chunk's first eight. -/
def σM : List (Nat × Sym) := [(57, .var 29), (59, add (.var 29) (mul (add (.var 30) (mul (.var 30) 4)) 8)), (62, shl (.var 50) 6)]

/-- The number of blocks that the lane fills. -/
def fillS : Sym := .ite (.not (.cmp .ult .W64 (add (.var 54) (.load 9 32 8)) (.lit 64))) (.lit 64) (add (.var 54) (.load 9 32 8))
def σL : List (Nat × Sym) :=
  [(63, .bin .sub .W64 (add (.var 55) (.load 9 24 8)) (.lit 32)), (64, .var 41), (65, x3 (shl fillS 7)), (66, add (.var 55) (.load 9 24 8)), (67, .lit 0)]

def σB : List (Nat × Sym) :=
  [(63, add (.var 63) (.lit 64)), (64, add (.var 64) (.lit 384)), (66, add (.lit 64) (.var 66)), (67, add (.lit 384) (.var 67))]
def σI : List (Nat × Sym) := [(57, add (.lit 40) (.var 57))]

/-- The chunk's eights, at most `64`. -/
def eightS : Sym := .ite (.cmp .ult .W64 (.var 52) (.lit 64)) (.var 52) (.lit 64)
def σT : List (Nat × Sym) := [(64, .var 41), (68, .lit 0), (69, x3 (shl eightS 6)), (70, .var 53)]

/-- Lane `j` of a vector register. -/
def lane (S : SState) (r : RegMm) (j : Nat) : Sym := ((S.vreg r).getD []).getD j (.lit 0)
noncomputable def outAt (e l : Nat) : Sym :=
  lane wS.S0 (if e < 4 then [RegMm.mm0, .mm3, .mm5].getD l .mm0 else [RegMm.mm2, .mm6, .mm4].getD l .mm0) (e % 4)
noncomputable def σS : List (Nat × Sym) := (List.range 8).flatMap fun e ↦ (List.range 3).map fun l ↦ (100 + 3 * e + l, outAt e l)
def σO : List (Nat × Sym) := [(64, add (.var 64) (.lit 384)), (68, add (.lit 192) (.var 68)), (70, add (.var 70) (.lit 192))]
def σN : List (Nat × Sym) := [(50, add (.var 50) (.lit 1)), (54, add (.lit (2 ^ 64 - 64)) (.var 54)), (55, add (.lit 4096) (.var 55))]

def acc : List (Nat × Nat) := [(41, accN)]
def blk : List (Nat × Nat) := [(64, 384)]
def els : List (Nat × Nat) := [(70, 192)]

end

public section

/-! ## The edges -/

theorem eE : edgeS L [] [] σE cE (cR 49) wE.S0 = true := by heavy_decide
theorem eR : edgeS L [] [(40, 24680)] σR (cR 40) cH wR.S1 = true := by heavy_decide
theorem eC : edgeS L [] loc σC cC cK wC.S0 = true := by heavy_decide
theorem eK : memsetOk L [] 40 locN 41 accN cK cM wK.S0 = true := by heavy_decide
theorem eMT : edgeB L [] cM cT wM.S0 = true := by heavy_decide
theorem eML : edgeB L σM cM cL wM.S1 = true := by heavy_decide
theorem eLB : edgeS L [(57, 40)] loc σL cL cB wL.S1 = true := by heavy_decide
theorem eBB : edgeS L [(57, 40), (63, 64)] (loc ++ blk) σB cB cB wB.S0 = true := by decide +kernel
theorem eBI : edgeS L [(57, 40), (63, 64)] (loc ++ blk) σB cB cI wB.S0 = true := by decide +kernel
theorem eIT : edgeS L [] loc [] cI cT wI.S0 = true := by heavy_decide
theorem eIL : edgeS L [] loc σI cI cL wI.S0 = true := by heavy_decide
theorem eTN : edgeS L [] loc [] cT cN wT.S0 = true := by heavy_decide
theorem eTS : edgeS L [] loc σT cT cS wT.S1 = true := by heavy_decide
theorem eSO : edgeB L σS cS cO wS.S0 = true := by decide +kernel
theorem eOS : edgeS L [] (loc ++ els) σO cO cS wO.S0 = true := by decide +kernel
theorem eON : edgeS L [] (loc ++ els) σO cO cN wO.S0 = true := by decide +kernel
theorem eNX : edgeS L [] loc [] cN cX wN.S0 = true := by heavy_decide
theorem eNH : edgeS L [] loc σN cN cH wN.S0 = true := by heavy_decide

/-- **The return.** -/
theorem eX : leaveOk L cX wX.S0 (.var 16) = true := by heavy_decide

/-! ## The words -/

/-- Limb `l` of the weight, and word `j` of the lane's eight. -/
@[expose] def wW (l : Nat) : Sym := .load 9 (8 * l) 8
@[expose] def xW (j : Nat) : Sym := .load 10 (8 * j) 8

/-- **What eight words of a lane add to the accumulators**: to each word of the block the low or high half of a product. -/
theorem addB : ∀ h < 2, ∀ l < 3, ∀ v < 4, ∀ p < 2, ∀ o < 8, (findWrite 12 (8 * slot h l v p + o) wB.S0.mem ==
    some (xo ((if p = 0 then cl else ch) (wW l) (xW (4 * h + v))) (.load 12 (8 * slot h l v p) 8), o)) = true := by decide +kernel

/-- Limb `l` of four outputs of half `h`: the high halves. -/
@[expose] def hiS (h l : Nat) : List Sym := (List.range 4).map fun v ↦ .load 10 (8 * slot h l v 1) 8

/-- **The eight elements are the accumulators' reductions.** -/
theorem outS : ∀ h < 2, ∀ l < 3, ∀ v < 4, acEq 3 (xo (.var 99) (sv σS (100 + 3 * (4 * h + v) + l)))
    (outV (sh4 (hiS h l) v) (.load 10 (8 * slot h l v 0) 8) (.load 10 (8 * slot h l v 1) 8) (.var 99)) = true := by decide +kernel

theorem keepS : ∀ j < 100, sv σS j = .var j := by decide +kernel

/-- **What the store writes.** -/
theorem storeO : stored wO.S0 10 192 (fun j ↦ oS (j / 3) (j % 3)) = true := by decide +kernel

/-! ## The chunk's bounds -/

/-- The code of a chunk's bounds is the family's. -/
@[expose] def bcode : BoundsCode L code loc where
  cuts := [42, 55, 56, 61, 68, 82, 306]
  H := cH
  D := cD
  Q := cQ
  C := cC
  r := .rdi
  sH := Lay.cutL_shape ..
  sD _ := Lay.cutL_shape ..
  sQ _ := Lay.cutL_shape ..
  sC := Lay.cutL_shape ..
  free b := by cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  freeC := ⟨rfl, rfl⟩
  wH := by decide +kernel
  wQ b := by cases b <;> decide +kernel
  div b := by cases b <;> decide +kernel
  ro := by decide
  N := by decide
  wsN := by decide

end

end ProverX64V3Clmul.Whir.FoldLanes
