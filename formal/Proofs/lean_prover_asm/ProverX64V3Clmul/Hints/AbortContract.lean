module

public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# `GPow::extend` and `GPow::new` whose only stop is a failed allocation

`ExtendAbort`, `GPowNewAbort`: `GPow::extend` and `GPow::new` below `MAX_INDEX` with the narrow stop (`AllocAbort`): no capacity overflow.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints
open ProverX64V3Clmul.Runtime (SpecOrAbort)

@[expose] public section

/-- **`GPow::extend(self, upto)`** (RDI, RSI) with `upto < MAX_INDEX`. -/
def ExtendAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h t, SpecOrAbort (Kraken.label! gpowExtendLabel)
    (fun m ↦ GPowPre rt (S + extendFrame) σ h t m ∧ (reg m .rsi).toNat < maxIndex)
    (fun m m' ↦ ∃ σ' h', GPowPost rt (S + extendFrame) σ σ' (reg m .rdi) h h' t
      (t.extend (reg m .rsi).toNat) (fun _ ↦ False) none none m m')

/-- **`GPow::new(out, upto)`** (RDI, RSI) with `upto < MAX_INDEX`. -/
def GPowNewAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrAbort (Kraken.label! gpowNewLabel) (fun m ↦ GPowNewPre rt S σ m ∧ (reg m .rsi).toNat < maxIndex) (GPowNewPost rt S σ)

end

end ProverX64V3Clmul.Hints
