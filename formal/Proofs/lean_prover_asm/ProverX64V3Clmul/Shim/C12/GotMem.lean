module

public import ProverX64V3Clmul.Shim.C12.GotCall
public import ProverX64V3Clmul.Shim.C12.GotMemStatement

/-!
# C12.01: the call adapters of `memcpy`, `memset`, `memmove`, `bcmp`

Each adapter is `got_call`: the call through the slot is one step to the callee's entry, and the callee's contract is
applied at that state. Nothing beyond the target's hypotheses is used.
-/

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.Got

public section

theorem memcpyGotReturn_holds [Host] {rt : Runtime} (S k : Nat) (m : MachineData) :
    memcpyGotReturn rt S k m := fun h hd hsl hst =>
    got_call h hd hsl hst

theorem memsetGotReturn_holds [Host] {rt : Runtime} (S k : Nat) (m : MachineData) :
    memsetGotReturn rt S k m := fun h hd hsl hst =>
    got_call h hd hsl hst

theorem memmoveGotReturn_holds [Host] {rt : Runtime} (S k : Nat) (m : MachineData) :
    memmoveGotReturn rt S k m := fun h hd hsl hst =>
    got_call h hd hsl hst

theorem bcmpGotReturn_holds [Host] (S k : Nat) (m : MachineData) :
    bcmpGotReturn S k m := fun h hd hsl hst =>
    got_call h hd hsl hst


end

end ProverFVDraft.Runtime
