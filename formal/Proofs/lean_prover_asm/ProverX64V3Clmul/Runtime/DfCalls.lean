module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverX64V3Clmul.Runtime.DispKit.TopoInit
public import ProverX64V3Clmul.Runtime.DispKit.InitInv
import ProverAsm.Heavy

/-!
# The three callees whose contracts do not give the direction flag

The trusted `BcmpSpec`, `TopologyInitSpec` and `PoolInitSpec` do not say that the direction flag is clear at the return,
and the prover's next call asks for it. `DfCalls` states it for these three calls only. It is an OPEN ITEM of the
statement, not a trusted fact: the endpoints still take `DfKept`, and `DfCalls.of_kept` uses it once, there.

- `DfCalls`: the three calls return with the flag clear.
- `DfCalls.of_kept`: from the three contracts, on a host where every step keeps the flag.
- `TopoReturns`: the topology's setup with the flag; `TopoSpecDf`, `PoolSpecDf`: with the trusted contract, for the callers.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- **`TOPOLOGY`'s setup returns with the direction flag clear**: `TopologyInitSpec`'s contract, entered and left with it
clear. -/
def TopoReturns [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  TopoInitIn AtStop rt S (fun σ ↦ TopoSetupIn S σ tb) (InStatics (topoStatics tb))

/-- **`TOPOLOGY`'s setup, with the flag**: its trusted contract, which names a run's stop inside it (`SetupStopIn`), and `TopoReturns`. -/
def TopoSpecDf [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop := TopologyInitSpec rt S tb ∧ TopoReturns rt S tb

/-- **`POOL`'s setup, with the flag**: its trusted contract and `PoolInitIn`. -/
def PoolSpecDf [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop := PoolInitSpec rt S tb off ∧ PoolInitIn AtStop rt S tb off

/-- **`bcmp` (stack `S`), `TOPOLOGY`'s setup (stack `St`) and `POOL`'s (stack `Sp`) return with the direction flag clear**,
entered with it clear. -/
structure DfCalls [Host] (rt : Runtime) (S St Sp : Nat) (tb : BitVec 64) (off : Nat) : Prop where
  bcmp : BcmpSpecDf S
  topo : TopoReturns rt St tb
  pool : PoolInitIn AtStop rt Sp tb off

end

public section

variable [Host] {rt : Runtime} {S St Sp off : Nat} {tb : BitVec 64}

/-- **From the contracts, where every step of the host keeps the flag.** -/
theorem DfCalls.of_kept (hdk : DfKept) (hb : BcmpSpec S) (ht : TopologyInitSpec rt St tb)
    (hp : PoolInitSpec rt Sp tb off) : DfCalls rt S St Sp tb off :=
  ⟨.of_kept hdk hb, .of_spec hdk ht (fun _ _ h ↦ h) fun _ h ↦ h, .of_spec hdk hp⟩

end

#guard_axioms DfCalls.of_kept

end ProverX64V3Clmul.DispKit
