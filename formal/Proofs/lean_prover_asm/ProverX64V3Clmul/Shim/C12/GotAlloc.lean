module

public import ProverX64V3Clmul.Shim.C12.GotCall
public import ProverX64V3Clmul.Shim.C12.GotAllocStatement

/-!
# C12.02: the call adapters of `malloc`, `calloc`, `posix_memalign`

Each adapter is `got_call`: the call through the slot is one step to the callee's entry, and the callee's contract is
applied at that state. Nothing beyond the target's hypotheses is used.
-/

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.Got

public section

theorem mallocGotReturn_holds [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) :
    mallocGotReturn rt S k σ m := fun h hd hsl hst =>
    got_call (h σ) hd hsl hst

theorem callocGotReturn_holds [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) :
    callocGotReturn rt S k σ m := fun h hd hsl hst =>
    got_call (h σ) hd hsl hst

theorem posix_memalignGotReturn_holds [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) :
    posix_memalignGotReturn rt S k σ m := fun h hd hsl hst =>
    got_call (h σ) hd hsl hst


end

end ProverFVDraft.Runtime
