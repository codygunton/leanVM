module

public import ProverX64V3Clmul.Whir.FoldLsb.Cuts
public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import ProverX64V3Clmul.Whir.Kernels.Fold
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Closure0
public meta import ProverX64V3Clmul.Whir.FoldLsb.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Closure0

/-!
# `fold_lsb`'s job: the code between the cuts

The walks (`w…`), the ghosts that each edge sets (`σ…`), and what the kernel checks of them: the edges, and that the words of a block and of a pair are the
kernels' forms (`net`, `outV`, `outG`).
-/

namespace ProverX64V3Clmul.Whir.FoldLsb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.Closure0Closure0Closure0

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts cE.i cE.S
sym_walk wC := run code (jumpTable code) cuts cC.i cC.S
sym_walk wK := run code (jumpTable code) cuts cK.i cK.S
sym_walk wT := run code (jumpTable code) cuts cT.i cT.S
sym_walk wN := run code (jumpTable code) cuts cN.i cN.S
sym_walk wX := run code (jumpTable code) cuts cX.i cX.S
sym_walk_shared wV := run code (jumpTable code) cuts cV.i cV.S
sym_walk_shared wP := run code (jumpTable code) cuts cP.i cP.S
sym_walk_shared wO := run code (jumpTable code) cuts cO.i cO.S
sym_walk_shared wS := run code (jumpTable code) cuts cS.i cS.S
sym_walk_shared wM := run code (jumpTable code) cuts cM.i cM.S

/-! ## The ghosts that the edges set -/

def mul (a : Sym) (n : Nat) : Sym := .bin .mul .W64 a (.lit n)
def shl (a : Sym) (n : Nat) : Sym := .bin .shl .W64 a (.lit n)
/-- `3 a`, by `lea`. -/
def x3 (a : Sym) : Sym := add a (mul a 2)

def σE : List (Nat × Sym) := [(50, .var 4), (51, x3 (shl (.var 4) 15))]

/-- The elements before the chunk, and those from its start. -/
def loS : Sym := .bin .mul .W64 (.var 24) (.var 50)
def restS : Sym := .bin .sub .W64 (.var 25) loS
def σC : List (Nat × Sym) := [(52, .ite (.not (.cmp .ult .W64 restS (.var 24))) (.var 24) restS), (53, add (.var 23) (shl (x3 loS) 3))]

def blocksS : Sym := .bin .shr .W64 (.var 52) (.lit 3)
def σK : List (Nat × Sym) := [(54, blocksS), (55, .lit 184), (56, add (.var 28) (.var 51)), (57, .var 53)]

/-- Lane `j` of a vector register, and the word at `o` in the frame, at a walk's end. -/
def lane (S : SState) (r : RegMm) (j : Nat) : Sym := ((S.vreg r).getD []).getD j (.lit 0)
def word (S : SState) (o : Nat) : Sym := ((S.mem.find? fun w ↦ w.r == 0 && w.off == o).map (·.v)).getD (.lit 0)

/-- The inputs' limbs at region `9`, for the inputs `is`. -/
def loadsX (is : List Nat) : List (Nat × Sym) := is.flatMap fun i ↦ (List.range 3).map fun l ↦ (100 + 3 * i + l, .load 9 (24 * i + 8 * l) 8)

/-- Word `h` of coefficient `l` of the product at pair `e`, where the code has it. -/
noncomputable def prodAt (e l h : Nat) : Sym :=
  let j := 2 * (e % 4 / 2) + h
  let fr := fun o ↦ word wV.S0 (o + 8 * j)
  if e < 4 then fr (if e % 2 = 0 then [544, 576, 512].getD l 0 else [480, 448, 64].getD l 0)
  else if e % 2 = 0 then if l = 1 then lane wV.S0 .mm7 j else fr (if l = 0 then 32 else 96)
  else lane wV.S0 ([RegMm.mm6, .mm5, .mm11].getD l .mm0) j

noncomputable def σV : List (Nat × Sym) :=
  loadsX (List.range 16) ++
    (List.range 8).flatMap fun e ↦ (List.range 3).flatMap fun l ↦ (List.range 2).map fun h ↦ (150 + 6 * e + 2 * l + h, prodAt e l h)

noncomputable def outAt (e l : Nat) : Sym :=
  lane wP.S0 (if e < 4 then [RegMm.mm9, .mm8, .mm3].getD l .mm0 else [RegMm.mm0, .mm2, .mm1].getD l .mm0) (e % 4)

noncomputable def σP : List (Nat × Sym) := (List.range 8).flatMap fun e ↦ (List.range 3).map fun l ↦ (200 + 3 * e + l, outAt e l)

def σO : List (Nat × Sym) :=
  [(54, .bin .sub .W64 (.var 54) (.lit 1)), (55, add (.lit 192) (.var 55)), (56, add (.var 56) (.lit 384)), (57, add (.var 57) (.lit 192))]

/-- The low `b` bits of the count of blocks (`bzhi`), `b` in a byte register that held `v`. -/
def lowS (v : Sym) (b : Nat) : Sym := .bin .bzhi .W64 blocksS (.bin .merge .W8 v (.lit b))
/-- The bytes of the blocks' inputs, and the places of the limbs from `51 + o`. -/
def tailX (o : Nat) : Sym := add (.var 28) (add (add (.var 51) (.lit o)) (x3 (shl (lowS (.reg .rcx) 55) 7)))
def tailOut : Sym := add (.lit 16) (add (.var 53) (shl (x3 (lowS (.var 28) 56)) 6))

def restP : Sym := .bin .and .W64 (.var 52) (.lit 7)
def σT : List (Nat × Sym) :=
  [(56, .bin .sub .W64 (tailX 24) (.lit 24)), (57, .bin .sub .W64 tailOut (.lit 16)), (58, .lit 0), (62, tailX 40), (63, tailX 24), (64, tailOut),
    (65, x3 (.bin .shl .W32 restP (.lit 3)))]

noncomputable def σS : List (Nat × Sym) :=
  loadsX (List.range 2) ++ (List.range 3).flatMap fun l ↦ (List.range 2).map fun h ↦
    (150 + 2 * l + h, if l = 2 then lane wS.S0 .mm2 h else lane wS.S0 (if h = 0 then .mm5 else .mm1) l)

def σM : List (Nat × Sym) := [(56, add (.var 56) (.lit 48)), (57, add (.var 57) (.lit 24)), (58, add (.lit 24) (.var 58))]

def σN : List (Nat × Sym) := [(50, add (.var 50) (.lit 1)), (51, add (.lit 98304) (.var 51))]

end

public section

/-! ## The edges -/

theorem eE : edgeB L σE cE cH wE.S1 = true := by decide +kernel
theorem eC : edgeB L σC cC cK wC.S0 = true := by decide +kernel
theorem eKT : edgeB L [] cK cT wK.S2 = true := by decide +kernel
theorem eKV : edgeB L σK cK cV wK.S3 = true := by decide +kernel
theorem eV : edgeB L σV cV cP wV.S0 = true := by decide +kernel
theorem eP : edgeB L σP cP cO wP.S0 = true := by decide +kernel
theorem eOV : edgeW L σO cO cV wO.S0 9 192 = true := by decide +kernel
theorem eOT : edgeW L σO cO cT wO.S0 9 192 = true := by decide +kernel
theorem eTN : edgeB L [] cT cN wT.S0 = true := by decide +kernel
theorem eTS : edgeB L σT cT cS wT.S1 = true := by decide +kernel
theorem eS : edgeB L σS cS cM wS.S0 = true := by decide +kernel
theorem eMS : edgeW L σM cM cS wM.S0 9 24 = true := by decide +kernel
theorem eMN : edgeW L σM cM cN wM.S0 9 24 = true := by decide +kernel
theorem eNH : edgeB L σN cN cH wN.S0 = true := by decide +kernel
theorem eNX : edgeB L [] cN cX wN.S0 = true := by decide +kernel

/-- **The return.** -/
theorem eX : leaveOk L cX wX.S0 (.var 16) = true := by decide +kernel

/-! ## The words -/

/-- Limb `l` of `r`, and of the sum of the inputs `2 e` and `2 e + 1` at region `9`. -/
@[expose] def rS (l : Nat) : Sym := .var (31 + l)
@[expose] def dS (e l : Nat) : Sym := xo (.load 9 (48 * e + 8 * l) 8) (.load 9 (48 * e + 24 + 8 * l) 8)

/-- **The block's words are the products' coefficients.** -/
theorem netV : ∀ e < 8, ∀ l < 3, acEq 3 (sv σV (150 + 6 * e + 2 * l)) (net l cl rS (dS e)) = true ∧
    acEq 3 (sv σV (150 + 6 * e + 2 * l + 1)) (net l ch rS (dS e)) = true := by decide +kernel

/-- **The block's outputs are the reductions plus the first inputs.** -/
theorem outP : ∀ e < 8, ∀ l < 3, acEq 3 (sv σP (200 + 3 * e + l))
    (outV (sh4 [pS (4 * (e / 4)) l 1, pS (4 * (e / 4) + 1) l 1, pS (4 * (e / 4) + 2) l 1, pS (4 * (e / 4) + 3) l 1] (e % 4)) (pS e l 0) (pS e l 1)
      (xS (2 * e) l)) = true := by decide +kernel

/-- **The pair's words are the product's coefficients.** -/
theorem netS : ∀ e < 1, ∀ l < 3, acEq 3 (sv σS (150 + 6 * e + 2 * l)) (net l cl rS (dS e)) = true ∧
    acEq 3 (sv σS (150 + 6 * e + 2 * l + 1)) (net l ch rS (dS e)) = true := by decide +kernel

/-- **The inputs' limbs.** -/
theorem loadV : ∀ i < 16, ∀ l < 3, sv σV (100 + 3 * i + l) = .load 9 (24 * i + 8 * l) 8 := by decide +kernel
theorem loadS : ∀ i < 2, ∀ l < 3, sv σS (100 + 3 * i + l) = .load 9 (24 * i + 8 * l) 8 := by decide +kernel

/-- The ghosts that an edge keeps. -/
theorem keepV : ∀ j < 100, sv σV j = .var j := by decide +kernel
theorem keepP : ∀ j < 200, sv σP j = .var j := by decide +kernel
theorem keepS : ∀ j < 100, sv σS j = .var j := by decide +kernel

/-- **What a block writes.** -/
theorem storeO : stored wO.S0 9 192 (fun j ↦ oS (j / 3) (j % 3)) = true := by decide +kernel

/-- The pair's output. -/
@[expose] def outM (l : Nat) : Sym :=
  if l = 2 then outG (shN (qS 2 1)) (qS 2 0) (qS 2 1) (xS 0 2) else outV (sh2 [qS 0 1, qS 1 1] l) (qS l 0) (qS l 1) (xS 0 l)

/-- **What a pair writes.** -/
theorem storeM : ∀ i < 24, (match findWrite 9 i wM.S0.mem with | some (v, t) => acEq 4 v (outM (i / 8)) && t == i % 8 | none => false) = true := by
  decide +kernel

/-! ## The chunk's bounds -/

/-- The code of a chunk's bounds is the family's. -/
@[expose] def bcode : BoundsCode L code where
  cuts := cuts
  H := cH
  D := cD
  Q := cQ
  C := cC
  r := .r12
  sH := Lay.cut_shape ..
  sD _ := Lay.cut_shape ..
  sQ _ := Lay.cut_shape ..
  sC := Lay.cut_shape ..
  free b := by cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  freeC := ⟨rfl, rfl⟩
  wH := by decide +kernel
  wQ b := by cases b <;> decide +kernel
  div b := by cases b <;> decide +kernel
  ro := by decide
  N := by decide

end

end ProverX64V3Clmul.Whir.FoldLsb
