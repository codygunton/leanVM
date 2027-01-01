module

public import ProverX64V3Clmul.Runtime.DispKit.TopoInit
public import Elf.X64.Sym.Cfg.Step1
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Runtime.SetupStopDef
import ProverAsm.Heavy

/-!
# The stops of the two setups

The trusted contracts of `TOPOLOGY`'s and `POOL`'s setups (`TopologyInitSpec`, `PoolInitSpec`) permit named ends, a stop at any entry
of `stopEntries` and so a panic among them (`TopologyInitEnd`, `PoolInitEnd`). The end statement permits allocation failures only. So a run that calls a setup can
end in one more way, and this file names it:

- `SetupStop`: the machine is at an end of one of the two setups that a run of it reaches;
- `ColdStop`: an allocation failure, or a `SetupStop`. It is the stop set of a dispatch in a process with no pool. With
  the two statics initialized, the stop set is `AtAllocFailure`;
- `topoInit_cold`, `poolInit_cold`: the two setups' contracts with the stop set `ColdStop`.

**The one place.** Each walk takes the setups as `TopoInitIn Stp` and `PoolInitIn Stp`, for each `Stp`. If the trusted
contracts get a named stop set, only `topoInit_cold` and `poolInit_cold` change.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)

public section

section
variable [Host]

/-- **`TOPOLOGY`'s setup, its stops in `ColdStop`**, from `TopologyInitSpec`. -/
theorem topoInit_cold (hdk : DfKept) {rt : Runtime} {S : Nat} {tb : BitVec 64} (h : TopologyInitSpec rt S tb)
    {Rd : RtState → MachineData → Prop} {G : BitVec 64 → Prop} (hRd : ∀ σ m, Rd σ m → TopoSetupIn S σ tb m)
    (hG : ∀ q, InStatics (topoStatics tb) q → G q) : TopoInitIn (ColdStop rt) rt S Rd G := fun σ ↦
  callOrStop_cold (TopoInitIn.of_spec hdk h hRd hG σ)

end

end

#guard_axioms topoInit_cold
#guard_axioms poolInit_cold

end ProverX64V3Clmul.DispKit
