module

public import ProverX64V3Clmul.Whir.BasisTerms.Checks
import all ProverX64V3Clmul.Whir.BasisTerms.Checks
public import ProverX64V3Clmul.Whir.Kernels.Deep
public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds

/-!
# `Terms::lift`'s blocks: the bounds of a block, and the values of the rings' part

- `bcode`: the code of a chunk's bounds (`ChunkWalk.BoundsCode`).
- `divS`: the division of a segment's place by the low factor's length, as `ChunkWalk.divStepG` asks for it.
- The values of `64` elements of a segment: the products of four entries of the low factor and the high factor's entry (`outG5`), their store (`storeG5`), a row's `24` bytes split into
  `16` and `8` (`storeSplit`), the XOR of a row's `24` table entries (`storeRow`), and eight values added to the block (`storeXor`).
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.BasisTermsClosure02

set_option Elab.async false

@[expose] public section

/-- The code of a chunk's bounds is the family's. -/
def bcode : BoundsCode L code loc false where
  cuts := [34, 39, 46, 461, 1552]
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

/-- **The division of a segment's place.** -/
theorem divS (b : Bool) : BasisTermsClosure02.code[(cSD b).i]? = some (divDir (if b then .W32 else .W64) .r11) ∧ edgeB L [] (cSD b) (cSQ b) (afterDiv 60 61 (cSD b).S) = true ∧
    stFree (some 60) (cSD b).S = true ∧ stFree (some 61) (cSD b).S = true ∧ (cSD b).S.reg .rdx = some (.lit 0) ∧
    ((cSD b).S.reg .rax = some (if b then .un .trunc .W32 (.var 47) else .var 47) ∨ (cSD b).S.reg .rax = some (.var 47)) ∧
    (cSD b).S.reg .r11 = some (.var 71) := by
  cases b <;> decide +kernel

/-- The epilogue's first instruction writes no memory. -/
theorem noWriteX : writesWithin wX.S0 [] = true := by decide +kernel

/-- **The arguments of the calls of `memset`.** -/
theorem argsC : (wC0.S0.reg .rdi = some (.ptr 13 1968) ∧ wC0.S0.reg .rdx = some (.lit 1536)) ∧ (wC1.S0.reg .rdi = some (.ptr 13 3504) ∧ wC1.S0.reg .rdx = some (.lit 1536)) ∧
    (wC2.S0.reg .rdi = some (.ptr 13 5040) ∧ wC2.S0.reg .rdx = some (.lit 1024)) ∧ wc72.S0.reg .rdi = some (.var 116) ∧ wc72.S0.reg .rdx = some (.var 117) := by decide +kernel

/-! ## The products -/

/-- Limb `l` of entry `e` of the four of the low factor, and of the high factor's entry. -/
def loW (e l : Nat) : Sym := .load 13 (24 * e + 8 * l) 8
def hiW (l : Nat) : Sym := .var (87 + l)

/-- The high words of the four lanes that limb `l` of product `e` is reduced with, and the limb's lane. -/
def hiL (e l : Nat) : List Sym :=
  let f e l := net l ch (loW e) hiW
  if l = 2 then [f (e / 2 * 2) 2, f (e / 2 * 2) 2, f (e / 2 * 2 + 1) 2, f (e / 2 * 2 + 1) 2] else [f (e / 2 * 2) 0, f (e / 2 * 2) 1, f (e / 2 * 2 + 1) 0, f (e / 2 * 2 + 1) 1]
def laneL (e l : Nat) : Nat := 2 * (e % 2) + l % 2

/-- **The four products are reduced.** -/
theorem outG5 : ∀ e < 4, ∀ l < 3, deepEq 40 (xo (.var 99) (sv σG45 (200 + 3 * e + l)))
    (outV (sh4 (hiL e l) (laneL e l)) (net l cl (loW e) hiW) (net l ch (loW e) hiW) (.var 99)) = true := by decide +kernel

theorem storeG5 : stored wG5.S0 15 96 (fun j ↦ oS (j / 3) (j % 3)) = true := by decide +kernel

/-! ## The rows' bytes -/

/-- Two rows of three words each: the first two words of each to the head, the third to the tail. -/
def splitOk (S : SState) : Bool := stored S 15 32 (fun j ↦ .load 14 (24 * (j / 2) + 8 * (j % 2)) 8) && stored S 16 16 fun j ↦ .load 14 (24 * j + 16) 8
theorem storeSplit : splitOk wc63.S0 = true ∧ splitOk wc63.S3 = true := by decide +kernel

/-- **Limb `l` of a row's value**: the XOR of an entry of each of the `24` tables, by the row's bytes. -/
def rowS (l : Nat) : Sym :=
  ((List.range 16).map fun j ↦ Sym.loadx 13 (6216 * j + 8 * l) (mul (idxS 16 j) 8) 8).foldr xo
    (((List.range 7).map fun j ↦ Sym.loadx 14 (6216 * j + 8 * l) (mul (idxS 17 j) 8) 8).foldr xo (.loadx 14 (6216 * 7 + 8 * l) (mul (idxS 17 7) 8) 8))
theorem storeRow : storedD 3 wc69.S0 18 24 rowS = true := by decide +kernel
theorem storeRow1 : storedD 3 wc69.S1 18 24 rowS = true := by decide +kernel
theorem storeRow2 : storedD 3 wc69.S2 18 24 rowS = true := by decide +kernel

/-- **Eight values are added.** -/
theorem storeXor : stored wc74.S0 15 192 (fun j ↦ xo (.load 15 (8 * j) 8) (.load 14 (8 * j) 8)) = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.BasisTerms
