module

public import ProverX64V3Clmul.Whir.Glue.Cuts
public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirGlueClosure0
public meta import ProverX64V3Clmul.Whir.Glue.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirGlueClosure0
import ProverAsm.Heavy

/-!
# `glue`'s job: the code between the cuts

The walks (`w…`), the ghosts that each edge sets (`σ…`), and what the kernel checks of them: the edges, and that the words of a block and of an entry are the
kernels' forms (`net`, `outV`, `outA`). A pass has the same code for `τ = 0` and `τ = 1`: each walk is run for both, and `run…` and the checks hold for `τ < 2`.
-/

namespace ProverX64V3Clmul.Whir.Glue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.WhirGlueClosure0

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts cE.i cE.S
sym_walk wC := run code (jumpTable code) cuts cC.i cC.S
sym_walk wK := run code (jumpTable code) cuts cK.i cK.S
sym_walk wN := run code (jumpTable code) cuts cN.i cN.S
sym_walk wX := run code (jumpTable code) cuts cX.i cX.S
sym_walk wA0 := run code (jumpTable code) cuts (cA 0).i (cA 0).S
sym_walk wA1 := run code (jumpTable code) cuts (cA 1).i (cA 1).S
sym_walk wT0 := run code (jumpTable code) cuts (cT 0).i (cT 0).S
sym_walk wT1 := run code (jumpTable code) cuts (cT 1).i (cT 1).S
sym_walk wZ0 := run code (jumpTable code) cuts (cZ 0).i (cZ 0).S
sym_walk wZ1 := run code (jumpTable code) cuts (cZ 1).i (cZ 1).S
sym_walk_shared wV0 := run code (jumpTable code) cuts (cV 0).i (cV 0).S
sym_walk_shared wV1 := run code (jumpTable code) cuts (cV 1).i (cV 1).S
sym_walk_shared wP0 := run code (jumpTable code) cuts (cP 0).i (cP 0).S
sym_walk_shared wP1 := run code (jumpTable code) cuts (cP 1).i (cP 1).S
sym_walk_shared wO0 := run code (jumpTable code) cuts (cO 0).i (cO 0).S
sym_walk_shared wO1 := run code (jumpTable code) cuts (cO 1).i (cO 1).S
sym_walk_shared wS0 := run code (jumpTable code) cuts (cS 0).i (cS 0).S
sym_walk_shared wS1 := run code (jumpTable code) cuts (cS 1).i (cS 1).S
sym_walk_shared wM0 := run code (jumpTable code) cuts (cM 0).i (cM 0).S
sym_walk_shared wM1 := run code (jumpTable code) cuts (cM 1).i (cM 1).S

/-! ## The states at the walks' ends, for both passes -/

noncomputable def sAT (τ : Nat) : SState := if τ = 0 then wA0.S1 else wA1.S1
noncomputable def sAV (τ : Nat) : SState := if τ = 0 then wA0.S2 else wA1.S2
noncomputable def sTZ (τ : Nat) : SState := if τ = 0 then wT0.S0 else wT1.S0
noncomputable def sTS (τ : Nat) : SState := if τ = 0 then wT0.S1 else wT1.S1
noncomputable def sV (τ : Nat) : SState := if τ = 0 then wV0.S0 else wV1.S0
noncomputable def sP (τ : Nat) : SState := if τ = 0 then wP0.S0 else wP1.S0
noncomputable def sO (τ : Nat) : SState := if τ = 0 then wO0.S0 else wO1.S0
noncomputable def sSM (τ : Nat) : SState := if τ = 0 then wS0.S0 else wS1.S0
noncomputable def sM (τ : Nat) : SState := if τ = 0 then wM0.S0 else wM1.S0

/-! ## The ghosts that the edges set -/

def σE : List (Nat × Sym) := [(50, .var 4), (51, x3 (mul (.var 4) 8))]

/-- The elements before the chunk, and those from its start. -/
def loS : Sym := .bin .mul .W64 (.var 24) (.var 50)
def restS : Sym := .bin .sub .W64 (.var 25) loS
def σC : List (Nat × Sym) := [(52, .ite (.not (.cmp .ult .W64 restS (.var 24))) (.var 24) restS), (53, add (.var 23) (shl (x3 loS) 3))]

/-- The number of last entries, and `24` times it. -/
def restE : Sym := .bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 7)
def restO : Sym := x3 (.un .trunc .W32 (mul restE 8))
/-- The bytes of the blocks, by `bzhi`; the chunk's offset. -/
def blocksO : Sym := x3 (shl (.bin .bzhi .W64 blocksS (.bin .merge .W8 loS (.lit 56))) 6)
def chunkO : Sym := .bin .mul .W64 (.var 24) (.var 51)
def σK : List (Nat × Sym) :=
  [(59, restO), (62, restE), (63, add (.lit 16) (add (.var 53) blocksO)), (64, add loS (.var 52)), (65, add chunkO blocksO), (66, chunkO)]

def σA (τ : Nat) : List (Nat × Sym) :=
  [(54, blocksS), (55, .lit 0), (56, add (.var (32 + τ)) (.var 66)), (57, .var 53), (67, add (.lit 160) (add (.var (32 + τ)) (.var 66)))]

/-- Lane `j` of a vector register, and the word at `o` in the frame, at a walk's end. -/
def lane (S : SState) (r : RegMm) (j : Nat) : Sym := ((S.vreg r).getD []).getD j (.lit 0)
def word (S : SState) (o : Nat) : Sym := ((S.mem.find? fun w ↦ w.r == 0 && w.off == o).map (·.v)).getD (.lit 0)

/-- Word `h` of coefficient `l` of the product at entry `e`, where the code has it. -/
noncomputable def prodAt (τ e l h : Nat) : Sym :=
  let j := 2 * (e % 4 / 2) + h
  let fr := fun o ↦ word (sV τ) (o + 8 * j)
  if e < 4 then fr (if e % 2 = 0 then [528, 592, 624].getD l 0 else [336, 464, 560].getD l 0)
  else if e % 2 = 0 then if l = 0 then fr 80 else lane (sV τ) (if l = 1 then .mm12 else .mm2) j
  else lane (sV τ) ([RegMm.mm9, .mm8, .mm1].getD l .mm0) j

/-- Limb `l` of entry `e`, where the code has it. -/
noncomputable def oldAt (τ e l : Nat) : Sym := word (sV τ) ((if e < 4 then 656 else 752) + 32 * l + 8 * (e % 4))

noncomputable def σV (τ : Nat) : List (Nat × Sym) :=
  ((List.range 8).flatMap fun e ↦ (List.range 3).map fun l ↦ (100 + 3 * e + l, oldAt τ e l)) ++
    (List.range 8).flatMap fun e ↦ (List.range 3).flatMap fun l ↦ (List.range 2).map fun h ↦ (150 + 6 * e + 2 * l + h, prodAt τ e l h)

noncomputable def outAt (τ e l : Nat) : Sym :=
  lane (sP τ) (if e < 4 then [RegMm.mm3, .mm4, .mm7].getD l .mm0 else [RegMm.mm1, .mm2, .mm0].getD l .mm0) (e % 4)

noncomputable def σP (τ : Nat) : List (Nat × Sym) := (List.range 8).flatMap fun e ↦ (List.range 3).map fun l ↦ (200 + 3 * e + l, outAt τ e l)

def σO : List (Nat × Sym) :=
  [(54, .bin .sub .W64 (.var 54) (.lit 1)), (55, add (.lit 192) (.var 55)), (56, add (.var 56) (.lit 192)), (57, add (.var 57) (.lit 192))]

/-- The place of the weight's limb `2` at the first of the last entries. -/
def tailB (τ : Nat) : Sym := add (.lit 16) (add (.var 65) (.var (32 + τ)))
def σT (τ : Nat) : List (Nat × Sym) :=
  [(56, .bin .sub .W64 (tailB τ) (.lit 16)), (57, .bin .sub .W64 (.var 63) (.lit 16)), (58, .lit 0), (68, tailB τ)]

noncomputable def σS (τ : Nat) : List (Nat × Sym) :=
  (List.range 3).flatMap fun l ↦ (List.range 2).map fun h ↦
    (150 + 2 * l + h, if l = 2 then lane (sSM τ) .mm2 h else lane (sSM τ) (if h = 0 then .mm5 else .mm3) l)

def σM : List (Nat × Sym) := [(56, add (.var 56) (.lit 24)), (57, add (.var 57) (.lit 24)), (58, add (.lit 24) (.var 58))]

def σN : List (Nat × Sym) := [(50, add (.var 50) (.lit 1)), (51, add (.lit 24) (.var 51))]

/-! ## The conditions -/

/-- The chunk's end is past the weight's length. -/
def longS (τ : Nat) : SBool := .and (.not (.cmp .ult .W64 (.var 64) (.var (34 + τ)))) (.not (.cmp .eq .W64 (.var 64) (.var (34 + τ))))
def noBlock : SBool := .cmp .eq .W64 (.bin .and .W64 blocksS blocksS) (.lit 0)
def noRest : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 62) (.var 62)) (.lit 0)
def lastB : SBool := .cmp .eq .W64 (.bin .sub .W64 (.var 54) (.lit 1)) (.lit 0)
def lastE : SBool := .cmp .eq .W64 (.var 59) (add (.lit 24) (.var 58))

end

public section

/-! ## The walks of both passes -/

theorem runA {τ : Nat} (h : τ < 2) : ∃ S0, run code (jumpTable code) cuts (cA τ).i (cA τ).S = some [⟨[(longS τ, true)], S0, .at 477⟩,
    ⟨[(noBlock, true), (longS τ, false)], sAT τ, .at 398⟩, ⟨[(noBlock, false), (longS τ, false)], sAV τ, .at 144⟩] := by
  rcases (by omega : τ = 0 ∨ τ = 1) with rfl | rfl
  · exact ⟨_, wA0⟩
  · exact ⟨_, wA1⟩

theorem runT {τ : Nat} (h : τ < 2) : run code (jumpTable code) cuts (cT τ).i (cT τ).S =
    some [⟨[(noRest, true)], sTZ τ, .at 103⟩, ⟨[(noRest, false)], sTS τ, .at 414⟩] := by
  rcases (by omega : τ = 0 ∨ τ = 1) with rfl | rfl
  · exact wT0
  · exact wT1

theorem runV {τ : Nat} (h : τ < 2) : run code (jumpTable code) cuts (cV τ).i (cV τ).S = some [⟨[], sV τ, .at 288⟩] := by
  rcases (by omega : τ = 0 ∨ τ = 1) with rfl | rfl
  · exact wV0
  · exact wV1

theorem runP {τ : Nat} (h : τ < 2) : run code (jumpTable code) cuts (cP τ).i (cP τ).S = some [⟨[], sP τ, .at 363⟩] := by
  rcases (by omega : τ = 0 ∨ τ = 1) with rfl | rfl
  · exact wP0
  · exact wP1

theorem runO {τ : Nat} (h : τ < 2) : run code (jumpTable code) cuts (cO τ).i (cO τ).S =
    some [⟨[(.not lastB, true)], sO τ, .at 144⟩, ⟨[(.not lastB, false)], sO τ, .at 398⟩] := by
  rcases (by omega : τ = 0 ∨ τ = 1) with rfl | rfl
  · exact wO0
  · exact wO1

theorem runS {τ : Nat} (h : τ < 2) : run code (jumpTable code) cuts (cS τ).i (cS τ).S = some [⟨[], sSM τ, .at 437⟩] := by
  rcases (by omega : τ = 0 ∨ τ = 1) with rfl | rfl
  · exact wS0
  · exact wS1

theorem runM {τ : Nat} (h : τ < 2) : run code (jumpTable code) cuts (cM τ).i (cM τ).S =
    some [⟨[(.not lastE, true)], sM τ, .at 414⟩, ⟨[(.not lastE, false)], sM τ, .at 103⟩] := by
  rcases (by omega : τ = 0 ∨ τ = 1) with rfl | rfl
  · exact wM0
  · exact wM1

/-! ## The edges -/

theorem eE : edgeB L σE cE cH wE.S1 = true := by heavy_decide
theorem eC : edgeB L σC cC cK wC.S0 = true := by heavy_decide
theorem eK : edgeB L σK cK (cA 0) wK.S1 = true := by heavy_decide
theorem eAT : ∀ τ < 2, edgeB L [] (cA τ) (cT τ) (sAT τ) = true := by decide +kernel
theorem eAV : ∀ τ < 2, edgeB L (σA τ) (cA τ) (cV τ) (sAV τ) = true := by decide +kernel
theorem eV : ∀ τ < 2, edgeB L (σV τ) (cV τ) (cP τ) (sV τ) = true := by decide +kernel
theorem eP : ∀ τ < 2, edgeB L (σP τ) (cP τ) (cO τ) (sP τ) = true := by decide +kernel
theorem eOV : ∀ τ < 2, edgeW L σO (cO τ) (cV τ) (sO τ) 13 192 = true := by decide +kernel
theorem eOT : ∀ τ < 2, edgeW L σO (cO τ) (cT τ) (sO τ) 13 192 = true := by decide +kernel
theorem eTZ : ∀ τ < 2, edgeB L [] (cT τ) (cZ τ) (sTZ τ) = true := by decide +kernel
theorem eTS : ∀ τ < 2, edgeB L (σT τ) (cT τ) (cS τ) (sTS τ) = true := by decide +kernel
theorem eS : ∀ τ < 2, edgeB L (σS τ) (cS τ) (cM τ) (sSM τ) = true := by decide +kernel
theorem eMS : ∀ τ < 2, edgeW L σM (cM τ) (cS τ) (sM τ) 13 24 = true := by decide +kernel
theorem eMZ : ∀ τ < 2, edgeW L σM (cM τ) (cZ τ) (sM τ) 13 24 = true := by decide +kernel
theorem eZA : edgeB L [] (cZ 0) (cA 1) wZ0.S0 = true := by heavy_decide
theorem eZN : edgeB L [] (cZ 1) cN wZ1.S0 = true := by heavy_decide
theorem eNX : edgeB L [] cN cX wN.S0 = true := by heavy_decide
theorem eNH : edgeB L σN cN cH wN.S0 = true := by heavy_decide

/-- **The return.** -/
theorem eX : leaveOk L cX wX.S0 (.var 16) = true := by heavy_decide

/-! ## The words -/

/-- Limb `l` of the weight's entry `e` at region `13`. -/
@[expose] def dS (e l : Nat) : Sym := .load 13 (24 * e + 8 * l) 8

/-- **The block's words are the products' coefficients.** -/
theorem netV : ∀ τ < 2, ∀ e < 8, ∀ l < 3, acEq 3 (unjD (sv (σV τ) (150 + 6 * e + 2 * l))) (net l cl (sS τ) (dS e)) = true ∧
    acEq 3 (unjD (sv (σV τ) (150 + 6 * e + 2 * l + 1))) (net l ch (sS τ) (dS e)) = true := by decide +kernel

/-- **The entries' limbs.** -/
theorem oldV : ∀ τ < 2, ∀ e < 8, ∀ l < 3, unjD (sv (σV τ) (100 + 3 * e + l)) = .load 14 (24 * e + 8 * l) 8 := by decide +kernel

/-- **The block's outputs are the reductions plus the entries.** -/
theorem outP : ∀ τ < 2, ∀ e < 8, ∀ l < 3, acEq 3 (sv (σP τ) (200 + 3 * e + l))
    (outV (sh4 [pS (4 * (e / 4)) l 1, pS (4 * (e / 4) + 1) l 1, pS (4 * (e / 4) + 2) l 1, pS (4 * (e / 4) + 3) l 1] (e % 4)) (pS e l 0) (pS e l 1)
      (xS e l)) = true := by decide +kernel

/-- **The entry's words are the product's coefficients.** -/
theorem netS : ∀ τ < 2, ∀ e < 1, ∀ l < 3, acEq 3 (unjD (sv (σS τ) (150 + 6 * e + 2 * l))) (net l cl (sS τ) (dS e)) = true ∧
    acEq 3 (unjD (sv (σS τ) (150 + 6 * e + 2 * l + 1))) (net l ch (sS τ) (dS e)) = true := by decide +kernel

/-- The ghosts that an edge keeps. -/
theorem keepV : ∀ τ < 2, ∀ j < 100, sv (σV τ) j = .var j := by decide +kernel
theorem keepP : ∀ τ < 2, ∀ j < 200, sv (σP τ) j = .var j := by decide +kernel
theorem keepS : ∀ τ < 2, ∀ j < 150, sv (σS τ) j = .var j := by decide +kernel

/-- **What a block writes.** -/
theorem storeO : ∀ τ < 2, stored (sO τ) 13 192 (fun j ↦ oS (j / 3) (j % 3)) = true := by decide +kernel

/-- The entry after the pass. -/
@[expose] def outM (l : Nat) : Sym :=
  if l = 2 then outA (shN (qS 2 1)) (qS 2 0) (qS 2 1) (.load 13 16 8) else outV (sh2 [qS 0 1, qS 1 1] l) (qS l 0) (qS l 1) (.load 13 (8 * l) 8)

/-- **What an entry's turn writes.** -/
theorem storeM : ∀ τ < 2, ∀ i < 24, (match findWrite 13 i (sM τ).mem with | some (v, t) => acEq 4 v (outM (i / 8)) && t == i % 8 | none => false) = true := by
  decide +kernel

/-! ## The chunk's bounds -/

/-- The code of a chunk's bounds is the family's: after a division of 64 bits the code jumps to the place after the other. -/
@[expose] def bcode : BoundsCode L code where
  cuts := [26, 39, 40, 45, 52, 65, 483]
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

end ProverX64V3Clmul.Whir.Glue
