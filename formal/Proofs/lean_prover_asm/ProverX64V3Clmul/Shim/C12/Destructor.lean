module

public import ProverX64V3Clmul.Shim.C12.GotJmp
public import ProverX64V3Clmul.Shim.C12.Other17Statement

/-!
# C12.17: the destructor arm's tail jump

The jump through the slot is one step to the callee's entry in the same state; `CxaThreadAtexitSpec` is applied there.
`CxaThreadAtexitLinked` is not used.
-/

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.Got

public section

theorem destructorTailReturn_holds [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) :
    destructorTailReturn rt S k σ m := fun h _ hd hsl hP hdf hdso =>
  Eventually.step _ (fun st ↦ st = ⟨m, Kraken.label! "__cxa_thread_atexit_impl"⟩)
    (NativeRustcX64.Sym.StepRel.lift (NativeRustcX64.Sym.instr_off hd) ((got_jmp hd hsl _).2 rfl)) fun st hst => by
    subst hst
    exact (h σ m hP hdf hdso).mono fun _ ↦ .imp_left fun ⟨h1, h2, ⟨σ', h3⟩, h4, h5⟩ ↦ ⟨h1, h2, h5, h4, σ', h3⟩

end

end ProverFVDraft.Runtime
