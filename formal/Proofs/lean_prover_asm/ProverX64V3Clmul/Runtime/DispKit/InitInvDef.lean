module

public import ProverX64V3Clmul.Runtime.DispKit.InitCall
public import ProverAsm.Contract.Runtime.PoolSetup
import Elf.X64.Sym.Cfg.RtPost

/-!
# `POOL`'s setup with the direction flag (x86-64)

`PoolInitIn Stp`: `PoolInitSpec` with its stops in `Stp`, the flag clear at the return; `PoolInitIn.of_spec`: from `PoolInitSpec`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- **`POOL`'s setup, its stops in `Stp`, the direction flag clear before and after**: `PoolInitSpec`, whose entry has the flag clear, with
`m'.df = false` at the return. A local hypothesis (`PoolInitSpec`, trusted, does not state the flag at the return);
producer: `PoolInitIn.of_spec`. -/
def PoolInitIn [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T, CallOrStop Stp (Kraken.label! poolInitLabel) (PoolInitPre rt S σ T tb off)
    (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) ∧ m'.df = false)

end

public section

/-- **The setup with the direction flag**, from `PoolInitSpec` in a host that keeps the flag. -/
theorem PoolInitIn.of_spec [Host] (hdk : DfKept) {rt : Runtime} {S off : Nat} {tb : BitVec 64}
    (h : PoolInitSpec rt S tb off) : PoolInitIn AtStop rt S tb off := fun σ T m hm ↦
  (Eventually.dfKept hdk (poolInitSpec_iff.mp h σ T m hm)).mono fun _ h' ↦
    h'.1.imp_left fun h1 ↦ ⟨h1.1, h1.2.1, h1.2.2, h'.2.trans hm.df⟩

end

end ProverX64V3Clmul.DispKit
