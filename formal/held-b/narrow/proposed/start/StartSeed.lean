import ProverX64V3Clmul.Shim.P04.StartRandom

/-!
# PROPOSED form of `executionSeed`'s first conjunct, and its proof (x86-64)

`start` with the frozen postcondition `StartPostTables`. Against the frozen text (`Execution.lean`, sha256 `bf20649f8ba4…`): the stack (S2), the entry's facts `StaticsPre` (E24), the placed code
`StartPlaced` (E25), and the entropy leaf's return `EntropyReturns` in place of `StartEntropy` (E37). `EntropyReturns`, the contract of `hashmap_random_keys`, is itself a held proposal; it is the
one contract here that neither the runtime's contracts nor the pinned code gives.
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverX64V3Clmul
open ProverX64V3Clmul.Shim.Start (StartPlaced StaticsPre)

/-- **P.06, the execution seed: `start`** (proposed). -/
def StartSeedProposed [Host] (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off → DfKept →
  ∀ (k kr S Sh : Nat), Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k → Kraken.label! Shim.startLabel = Host.addrOf k →
    Placed ProverX64V3Clmul.Isa.RandomRandomState.code kr → StartPlaced → addrOf gPowTablesLabel ≠ 0 →
    libcStack + 10608 ≤ S → Sh + 16 ≤ S → Shim.Start.RandomState.EntropyReturns rt Sh →
    ∀ σ x R buf cap, σ.tls 0 = tls → Shim.SpecOrAlloc (Host.addrOf k)
      (fun m ↦ Shim.StartPre rt (S + Shim.Start.fsz) (StartWrites tls) σ x R buf cap m ∧ StaticsPre (StartWrites tls) tls σ m (S + Shim.Start.fsz))
      (StartPostTables rt (S + Shim.Start.fsz) σ x)

/-- **It holds**, from its own premises only. -/
theorem startSeed_proposed [Host] {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64} : StartSeedProposed rt libcStack workerStack tls cell off :=
  fun hRC hdk _ _ _ _ hp hl hpr hc hT0 hS hSh he σ x R buf cap ht ↦ Shim.P04.start_tables_of_entropy hp hl hpr hc hdk hRC hT0 hS he hSh σ x R buf cap ht

end Wave0.Execution

#guard_axioms Wave0.Execution.startSeed_proposed
