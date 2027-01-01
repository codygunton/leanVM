module

public import ProverX64V3Clmul.Whir.LiftPatterns.Cuts
public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure03
public meta import ProverX64V3Clmul.Whir.LiftPatterns.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure03

/-!
# `Terms::lift`'s pattern weights: the code between the cuts

The walks (`w…`), the ghosts that each edge sets (`σ…`), and what the kernel checks of them: the edges, and that the words of a claim's product and of the sum
are the kernels' forms (`net`, `outV`, `outA`).
-/

namespace ProverX64V3Clmul.Whir.LiftPatterns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.BasisTermsClosure03

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts cE.i cE.S
sym_walk wC := run code (jumpTable code) cuts cC.i cC.S
sym_walk wK := run code (jumpTable code) cuts cK.i cK.S
sym_walk wP := run code (jumpTable code) cuts cP.i cP.S
sym_walk wB := run code (jumpTable code) cuts cB.i cB.S
sym_walk wL := run code (jumpTable code) cuts cL.i cL.S
sym_walk wW := run code (jumpTable code) cuts cW.i cW.S
sym_walk wN := run code (jumpTable code) cuts cN.i cN.S
sym_walk wX := run code (jumpTable code) cuts cX.i cX.S
sym_walk_shared wC1 := run code (jumpTable code) cuts cC1.i cC1.S
sym_walk_shared wM1 := run code (jumpTable code) cuts cM1.i cM1.S
sym_walk_shared wC2 := run code (jumpTable code) cuts cC2.i cC2.S
sym_walk_shared wM2 := run code (jumpTable code) cuts cM2.i cM2.S

/-! ## The ghosts that the edges set -/

def σE : List (Nat × Sym) := [(50, .var 4)]

/-- The elements before the chunk, and those from its start. -/
def loS : Sym := .bin .mul .W64 (.var 24) (.var 50)
def restS : Sym := .bin .sub .W64 (.var 25) loS
def σC : List (Nat × Sym) := [(52, .ite (.not (.cmp .ult .W64 restS (.var 24))) (.var 24) restS), (53, add (.var 23) (shl (x3 loS) 3))]

/-- The number of patterns, as the code takes it. -/
def cntS : Sym := .ite (.cmp .ult .W64 (.var 34) (.var 52)) (.var 34) (.var 52)

/-- The place of pattern `p`'s two words. -/
def patS (p : Sym) : Sym := add (.lit 32) (add (.var 33) (.bin .mul .W64 p (.lit 120)))
/-- The place of the chunk's element `p`. -/
def elS (p : Sym) : Sym := add (.var 53) (mul (x3 p) 8)

def σK : List (Nat × Sym) := [(54, .lit 0), (55, patS (.lit 0)), (56, cntS)]
def σP : List (Nat × Sym) := [(58, .load 8 8 8), (59, .load 8 0 8), (60, .load 8 0 8)]
def σPW : List (Nat × Sym) := [(57, elS (.var 54)), (70, .lit 0), (71, .lit 0), (72, .lit 0)]

/-- The place of the claim's entry of `a`. -/
def aS (c : Sym) : Sym := add (.var 35) (mul (x3 c) 8)
def σB : List (Nat × Sym) :=
  [(61, .load 8 0 8), (62, aS (.load 8 0 8)), (63, add (add (.var 31) (mul (x3 (.bin .shl .W64 (.load 8 0 8) kS)) 8)) (mul (x3 (.var 50)) 8))]
def σL : List (Nat × Sym) :=
  [(61, .load 8 0 8), (62, aS (.load 8 0 8)), (63, add (.var 67) (mul (x3 (.bin .shl .W64 (.load 8 0 8) (.var 65))) 8))]

/-- Lane `j` of a vector register. -/
def lane (S : SState) (r : RegMm) (j : Nat) : Sym := ((S.vreg r).getD []).getD j (.lit 0)

/-- The product's coefficients, in the registers `r`. -/
def prods (S : SState) (r : List RegMm) : List (Nat × Sym) :=
  (List.range 3).flatMap fun l ↦ (List.range 2).map fun h ↦ (150 + 2 * l + h, lane S (r.getD l .mm0) h)

noncomputable def σC1 : List (Nat × Sym) := [(65, kS), (66, nS), (73, x3 (.var 50))] ++ prods wC1.S4 [.mm4, .mm3, .mm2]
noncomputable def σC2 : List (Nat × Sym) := prods wC2.S3 [.mm5, .mm4, .mm2]

/-- The sum's limbs. -/
def accs (S : SState) (r : Reg64) : List (Nat × Sym) := [(70, lane S .mm1 0), (71, lane S .mm1 1), (72, (S.reg r).getD (.lit 0))]

/-- The place of claim `q`. -/
def clS (q : Sym) : Sym := add (.var 59) (.bin .mul .W64 q (.lit 8))
noncomputable def σM1L : List (Nat × Sym) := [(60, clS (.lit 1)), (67, add (.var 31) (mul (.var 73) 8)), (68, .lit 1)] ++ accs wM1.S0 .r9
noncomputable def σM1W : List (Nat × Sym) := [(57, elS (.var 54))] ++ accs wM1.S1 .rdi
noncomputable def σM2L : List (Nat × Sym) := [(60, clS (add (.var 68) (.lit 1))), (68, add (.var 68) (.lit 1))] ++ accs wM2.S0 .r9
noncomputable def σM2W : List (Nat × Sym) := [(57, elS (.var 54))] ++ accs wM2.S0 .rdi

def nextP : Sym := add (.var 54) (.lit 1)
def σW : List (Nat × Sym) := [(54, nextP), (55, patS nextP)]
def σN : List (Nat × Sym) := [(50, add (.var 50) (.lit 1))]

end

public section

/-! ## The edges -/

theorem eE : edgeB L σE cE cH wE.S1 = true := by decide +kernel
theorem eC : edgeB L σC cC cK wC.S0 = true := by decide +kernel
theorem eK : edgeB L σK cK cP wK.S1 = true := by decide +kernel
theorem ePW : edgeB L σPW cP cW wP.S0 = true := by decide +kernel
theorem ePB : edgeB L σP cP cB wP.S1 = true := by decide +kernel
theorem eB : edgeB L σB cB cC1 wB.S0 = true := by decide +kernel
theorem eC1 : edgeB L σC1 cC1 cM1 wC1.S4 = true := by decide +kernel
theorem eM1L : edgeB L σM1L cM1 cL wM1.S0 = true := by decide +kernel
theorem eM1W : edgeB L σM1W cM1 cW wM1.S1 = true := by decide +kernel
theorem eL : edgeB L σL cL cC2 wL.S0 = true := by decide +kernel
theorem eC2 : edgeB L σC2 cC2 cM2 wC2.S3 = true := by decide +kernel
theorem eM2L : edgeB L σM2L cM2 cL wM2.S0 = true := by decide +kernel
theorem eM2W : edgeB L σM2W cM2 cW wM2.S0 = true := by decide +kernel
theorem eWP : edgeW L σW cW cP wW.S0 8 24 = true := by decide +kernel
theorem eWN : edgeW L [] cW cN wW.S0 8 24 = true := by decide +kernel
theorem eNX : edgeB L [] cN cX wN.S0 = true := by decide +kernel
theorem eNH : edgeB L σN cN cH wN.S0 = true := by decide +kernel

/-- **The return.** -/
theorem eX : leaveOk L cX wX.S0 (.var 16) = true := by decide +kernel

/-! ## The words -/

/-- Limb `l` of the claim's entry of `a`, and of its entry of `gamma`. -/
@[expose] def aW (l : Nat) : Sym := .load 8 (8 * l) 8
@[expose] def gW (l : Nat) : Sym := .load 9 (8 * l) 8

/-- **The words of the product are its coefficients.** -/
theorem netC1 : ∀ l < 3, acEq 3 (unjD (sv σC1 (150 + 2 * l))) (net l cl aW gW) = true ∧
    acEq 3 (unjD (sv σC1 (150 + 2 * l + 1))) (net l ch aW gW) = true := by decide +kernel
theorem netC2 : ∀ l < 3, acEq 3 (unjD (sv σC2 (150 + 2 * l))) (net l cl aW gW) = true ∧
    acEq 3 (unjD (sv σC2 (150 + 2 * l + 1))) (net l ch aW gW) = true := by decide +kernel

/-- The product, reduced, plus `x`. -/
@[expose] def outM (l : Nat) (x : Sym) : Sym :=
  if l = 2 then outA (shN (qS 2 1)) (qS 2 0) (qS 2 1) x else outV (sh2 [qS 0 1, qS 1 1] l) (qS l 0) (qS l 1) x

theorem outM1L : ∀ l < 3, acEq 4 (xo (.var 99) (sv σM1L (70 + l))) (outM l (.var 99)) = true := by decide +kernel
theorem outM1W : ∀ l < 3, acEq 4 (xo (.var 99) (sv σM1W (70 + l))) (outM l (.var 99)) = true := by decide +kernel
theorem outM2L : ∀ l < 3, acEq 4 (sv σM2L (70 + l)) (outM l (.var (70 + l))) = true := by decide +kernel
theorem outM2W : ∀ l < 3, acEq 4 (sv σM2W (70 + l)) (outM l (.var (70 + l))) = true := by decide +kernel

/-- **What the store writes.** -/
theorem storeW : stored wW.S0 8 24 (fun j ↦ .var (70 + j)) = true := by decide +kernel

/-! ## The chunk's bounds -/

/-- The code of a chunk's bounds is the family's. -/
@[expose] def bcode : BoundsCode L code where
  cuts := [22, 35, 36, 41, 48, 63, 282]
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

end

end ProverX64V3Clmul.Whir.LiftPatterns
