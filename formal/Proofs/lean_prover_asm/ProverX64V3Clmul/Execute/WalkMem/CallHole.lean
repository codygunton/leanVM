module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Shim.Spec
public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.Mono
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn

/-!
# A call on the `Mem` leaves the hole alone (x86-64)

`segments::run`'s merge calls `Mem::grow` and `Mem::link` and carries the hole itself (`HoleKept`). A
callee's contract at every runtime `rt.holed H` that also owns bytes `H` of the hole
(`ProverAsm/Runtime/Holed.lean`) gives it, as `WalkMemSpecIn.of_holed` does for the walk.

- `MemCallPre.holed`, `LinkPoolsOk.holed`: a call's precondition at `rt.holed H`, `H` unmapped;
- `MemCallPost.unholed`: its return there is one at `rt`, `H` unmapped still;
- `MemGrowHoleSpec`, `MemLinkHoleSpec`: the two contracts with the hole left alone, `memGrowHole_of_holed`
  and `memLinkHole_of_holed` from the contracts at those runtimes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Runtime (SpecOrAbort)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Hints

@[expose] public section

/-- **`Mem::grow`** (`MemGrowSpec`), the hole left alone. -/
def MemGrowHoleSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb, SpecOrAbort (Kraken.label! memGrowLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rdi) hm x tb m ∧ (reg m .rsi).toNat < 2 ^ 32 ∧
      x.used ≤ (reg m .rsi).toNat)
    (fun m m' ↦ MemCallPost rt S σ (reg m .rdi) hm x tb (x.grow (reg m .rsi).toNat)
      (fun _ ↦ False) [] (fun _ _ ↦ True) m m' ∧ HoleKept m m')

end

public section

section

variable [Kraken.Labels] {rt : Runtime} {H : BitVec 64 → Prop} {S : Nat} {σ : RtState}
  {ma : BitVec 64} {hm : MemHdrs} {x x' : Mem GPow} {tb : Option GPowHdr} {d : DataMem}
  {m m' : MachineData}

end

section

variable [Host] {rt : Runtime} {S : Nat}

end

end

end ProverX64V3Clmul.Execute.WalkMem
