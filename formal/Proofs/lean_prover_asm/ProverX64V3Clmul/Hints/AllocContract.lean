module

public import ProverX64V3Clmul.Hints.Contract

/-!
# `GPow::extend` that stops only on an allocation failure

`ExtendSpec` (`Contract.lean`) lets the run stop at any stop entry. Below `MAX_INDEX` its assertion
`upto < MAX_INDEX` holds, so what is left is an allocation that fails: `ExtendAllocSpec`. It takes
`RawVec<F64>::grow_one` in the same form (`F64GrowAllocSpec`).
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Hints
open ProverX64V3Clmul.Shim (SpecOrAlloc)

@[expose] public section

/-- **`RawVec<F64>::grow_one` below `2 ^ 58` elements stops only on an allocation failure**: the doubled block
passes `Layout::array`'s test. Producer: `GrowOneSpecForAlloc growOneLabel 8 8` (`Statement/RawVecAlloc.lean`,
held). -/
def F64GrowAllocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAlloc (Kraken.label! growOneLabel)
    (fun m ↦ GrowOnePreFor 8 rt S σ h m ∧ h.cap.toNat < 2 ^ 58) (GrowOnePostFor 8 8 rt S σ h)

/-- **`GPow::extend(self, upto)` with `upto < MAX_INDEX`** (RDI, RSI) stops only on an allocation failure. -/
def ExtendAllocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h t, SpecOrAlloc (Kraken.label! gpowExtendLabel)
    (fun m ↦ GPowPre rt (S + extendFrame) σ h t m ∧ (reg m .rsi).toNat < maxIndex)
    (fun m m' ↦ ∃ σ' h', GPowPost rt (S + extendFrame) σ σ' (reg m .rdi) h h' t
      (t.extend (reg m .rsi).toNat) (fun _ ↦ False) none none m m')

end

end ProverX64V3Clmul.Hints
