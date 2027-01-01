module

public import ProverX64V3Clmul.Whir.BasisTerms.Checks
public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds

/-!
# `Terms::lift`'s blocks: the bounds of a block, and the values of the rings' part

- `bcode`: the code of a chunk's bounds (`ChunkWalk.BoundsCode`).
- `divS`: the division of a segment's place by the low factor's length, as `ChunkWalk.divStepG` asks for it.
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

end

end ProverX64V3Clmul.Whir.BasisTerms
