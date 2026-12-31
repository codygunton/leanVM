module

public import ProverX64V3Clmul.Shim.C12.GotCall
public import ProverX64V3Clmul.Shim.C12.Other17Statement

/-!
# C12.17: the call adapter of `log10`

Each adapter is `got_call`: the call through the slot is one step to the callee's entry, and the callee's contract is
applied at that state. Nothing beyond the target's hypotheses is used.
-/

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.Got

public section

theorem log10GotReturn_holds [Host] (rt : Runtime) (S k : Nat) (m : MachineData) :
    log10GotReturn rt S k m := fun h hd hsl hst =>
    got_call h hd hsl hst

end

end ProverFVDraft.Runtime
