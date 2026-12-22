module

public import ProverAsm.Runtime.X64.GrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
import ProverAsm.Heavy

/-!
# `RawVec<Vec<Drow>>::grow_one` (x86-64)

`lean_vm_core`'s `RawVec<Vec<trace::Drow>>::grow_one`, which `Rows::push` calls on a table's
chunks' `Vec` when it is full (`walk::<Mem>`'s handlers, `WalkMem/RowChunk.lean`; also
`Vec<Vec<Krow>>::push_mut`'s), meets `GrowOneSpecFor` for 24-byte elements aligned to `8`
(`drowVec_spec`): `GrowOne.grow_one_gen` from its two walks and lane A's contract of
`lean_vm_core`'s `finish_grow` (`FinishGrow.FgSpec`, alignment `8` in R8, the size in R9).
`drowVec_spec_alloc` takes `finish_grow`'s contract from the allocator's (`FinishGrow.fg_spec`).
-/

namespace ProverAsm.Runtime.X64.GrowOneDrowVec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute

set_option Elab.async false

public section

@[expose] public section

/-- `RawVec<Vec<trace::Drow>>` (`lean_vm_core`; also `Vec<Vec<Krow>>::push_mut`'s)'s `grow_one`. -/
def drowVecGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowEE8grow_oneB18_"

end

sym_walk drowVecWE := run TraceDrowGrowOne.code
    (jumpTable TraceDrowGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk drowVecWP := run TraceDrowGrowOne.code
    (jumpTable TraceDrowGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<Vec<trace::Drow>>::grow_one` meets `GrowOneSpecFor`** (24-byte elements aligned to
`8`), given the contract of `lean_vm_core`'s `finish_grow` with 48 bytes less of stack. -/
theorem drowVec_spec [Host] {k : Nat} (hp : Placed TraceDrowGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec rt Sf 24) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor drowVecGrowOneSym 24 8 rt S := by
  refine grow_one_gen (Pre := fun σ ↦ FgPre rt Sf 24 σ) hp rfl
    (drowVecWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 24) 16])) (drowVecWP.trans rfl) hfg
    ?_ hS (by decide) (by decide)
  intro σ h m hc h8 h9
  have hr8 : (reg m .r8).toNat = 8 := by rw [h8]; rfl
  have hr9 : (reg m .r9).toNat = 24 := by rw [h9 24 rfl]; rfl
  exact ⟨hc.1, hc.2.1, hr8, hr9, hc.2.2.2⟩

/-- **`RawVec<Vec<trace::Drow>>::grow_one`, from the allocator's contracts**: `finish_grow` takes
80 bytes of stack and the allocator `Sr`, `grow_one` 48 more. -/
theorem drowVec_spec_alloc [Host] {k kf : Nat} (hp : Placed TraceDrowGrowOne.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) :
    GrowOneSpecFor drowVecGrowOneSym 24 8 rt S :=
  drowVec_spec hp (fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) (by omega)

end

#guard_axioms drowVec_spec_alloc

end ProverAsm.Runtime.X64.GrowOneDrowVec
