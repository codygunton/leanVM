module

public import ProverX64V3Clmul.Execute.SegWalk.ErrCallees
public import ProverX64V3Clmul.Execute.WalkMem.CalleesPart

/-!
# Part of `Callees` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Callees`:
`MemGrowSpec`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Runtime (SpecOrAbort)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints

@[expose] public section

/-- **`Mem::grow(self, idx)`** (RDI, RSI, `execute.rs:565`), `Machine::ensure`'s cold path: the
model's `grow`, `idx` a cell (`u32`) at or past `used`. -/
def MemGrowSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb, SpecOrAbort (Kraken.label! memGrowLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rdi) hm x tb m ∧ (reg m .rsi).toNat < 2 ^ 32 ∧
      x.used ≤ (reg m .rsi).toNat)
    (fun m m' ↦ MemCallPost rt S σ (reg m .rdi) hm x tb (x.grow (reg m .rsi).toNat)
      (fun _ ↦ False) [] (fun _ _ ↦ True) m m')

end

end ProverX64V3Clmul.Execute.WalkMem
