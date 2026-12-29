module

public import ProverX64V3Clmul.Shim.Start.Callees.PushMutGrow
public meta import ProverX64V3Clmul.Shim.Start.Callees.PushMutGrow
public import ProverX64V3Clmul.Shim.Start.Callees.PushMutCopies
public meta import ProverX64V3Clmul.Shim.Start.Callees.PushMutCopies
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowPushMut
public meta import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowPushMut

/-!
# `Vec<Vec<Krow>>::push_mut` meets `KrowPushMutE`

The copy's walks (`sym_walk`) and their checks (`Copy.Ok`, `Copy.GrowOk`), then `push_grow_gen`
(`PushMutGrow.lean`). Its code is `push_mut::<Vec<F192>>`'s (24-byte elements, `off24`); its
`grow_one` is `RawVec<Vec<Drow>>::grow_one` (`RowKit.drowChunksSym`, the copy rustc emits for every
`Vec<Vec<T>>` of `lean_vm_core`).
-/

namespace ProverX64V3Clmul.Shim.Start.PushMut

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees.PushGrow (krowPushMutSym)
open ProverX64V3Clmul.Execute.SegWalk (GrowOneE)
open ProverX64V3Clmul.Execute.SegWalk.Keccak (KrowPushMutE)

set_option Elab.async false

sym_walk wEK := run ProverX64V3Clmul.Execute.TraceKrowPushMut.code
  (jumpTable ProverX64V3Clmul.Execute.TraceKrowPushMut.code) [11] (entry 24).i (entry 24).S
sym_walk wSK := run ProverX64V3Clmul.Execute.TraceKrowPushMut.code
  (jumpTable ProverX64V3Clmul.Execute.TraceKrowPushMut.code) [] (slot 24 off24).i (slot 24 off24).S

@[expose] public section

/-- `RawVec<Vec<Drow>>::grow_one`, `Vec<Vec<Krow>>::push_mut`'s (`RowKit.drowChunksSym`). -/
def krowChunksGrowSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowEE8grow_oneB18_"

/-- `Vec<Vec<Krow>>::push_mut`. -/
def krowC : Copy where
  code := ProverX64V3Clmul.Execute.TraceKrowPushMut.code
  sym := krowPushMutSym
  size := 24
  off := off24
  grow := krowChunksGrowSym
  SE0 := wEK.S0
  SE1 := wEK.S1
  SS := wSK.S0

theorem krowC_ok : krowC.Ok where
  sym := by decide +kernel
  wE := wEK
  wE0 := by decide +kernel
  edge := by decide +kernel
  cov := by decide +kernel
  e1 := by decide +kernel
  e2 := by decide +kernel
  wS := wSK
  exit := by decide +kernel
  x1 := by decide +kernel
  xl := by decide +kernel
  xs := by decide +kernel
  off := off24_eval
  pos := by decide
  mul8 := by decide

theorem krowC_grow : krowC.GrowOk where
  rsp1 := by decide +kernel
  rdi1 := by decide +kernel
  w1 := by decide +kernel
  v1 := by decide +kernel
  call := by decide +kernel
  cov1 := by decide +kernel
  slot := ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

variable [Host] {k : Nat} {E : RunCfg} {S Sg : Nat}

/-- **`Vec<Vec<Krow>>::push_mut` meets `KrowPushMutE`** on a run that loses no byte, given its `grow_one`'s contract with `Sg` bytes of stack, `32` below its
own. -/
theorem krowPushMut_E (hE : E.Ok) (hF : E.Full) (hp : Placed ProverX64V3Clmul.Execute.TraceKrowPushMut.code k)
    (hgrow : GrowOneE E krowChunksGrowSym 24 8 E.rt Sg) (hS : Sg + 32 ≤ S) : KrowPushMutE E E.rt S :=
  push_grow_gen (c := krowC) hE hF krowC_ok krowC_grow hp hgrow hS

end

#guard_axioms krowPushMut_E

end ProverX64V3Clmul.Shim.Start.PushMut
