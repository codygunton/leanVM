module

public import ProverX64V3Clmul.Shim.C12.GotCall
public import ProverX64V3Clmul.Shim.C12.GotFreeStatement

/-!
# C12.03: the call adapters of `free` and `realloc`

Each adapter is `got_call`: the call through the slot is one step to the callee's entry, and the callee's contract is
applied at that state. Nothing beyond the target's hypotheses is used.
-/

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.Got

public section

theorem freeGotReturn_holds [Host] (rt : Runtime) (S k n : Nat) (σ : RtState) (m : MachineData) :
    freeGotReturn rt S k n σ m := fun h hd hsl hst =>
    got_call (h σ n) hd hsl hst

/-- The target states `DF`, `HoleKept` and the disjunction in another order than `ReallocSpec`. -/
theorem reallocGotReturn_holds [Host] (rt : Runtime) (S k n : Nat) (σ : RtState) (m : MachineData) :
    reallocGotReturn rt S k n σ m := fun h hd hsl hst =>
  have h' := got_call (h σ n) hd hsl hst
  ⟨h'.1, fun a ha hP => (h'.2 a ha hP).mono fun _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, by
      obtain ⟨⟨σ', D, HK⟩, df⟩ := h3
      exact ⟨df, HK, σ', D⟩⟩⟩

end

end ProverFVDraft.Runtime
