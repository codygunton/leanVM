import ProverX64V3Clmul.Shim.Start.Callees.RandomState
import ProverX64V3Clmul.Shim.P04.StartTables
import ProverAsm.Heavy

/-!
# `start` from the entropy leaf

`RandomStateSpec` from the runtime's contracts and `hashmap_random_keys` (`EntropyReturns`), and `start_tables` with it.
-/

namespace ProverX64V3Clmul.Shim.P04

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Shim.Start
open Wave0.Execution

/-- **`RandomState::new`'s contract** from its code, the runtime's contracts and the entropy leaf's return. -/
theorem randomState_of_contracts [Host] {rt : Runtime} {S0 Sw S Sh off k : Nat} {tb cell : BitVec 64}
    {SM : BitVec 64 → Prop} (hp : Placed ProverX64V3Clmul.Isa.RandomRandomState.code k)
    (h : RuntimeContracts rt S0 Sw tb cell off) (he : RandomState.EntropyReturns rt Sh) (hS : S0 + 16 ≤ S)
    (hSh : Sh + 16 ≤ S) : RandomStateSpec rt S SM tb :=
  let ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, htls, hplt, _⟩, _⟩ := h
  RandomState.randomState_spec hp htls hplt he hS hSh

/-- **`start` with the target's postcondition**, from the entropy leaf's return. -/
theorem start_tables_of_entropy [Host] {rt : Runtime} {S0 Sw S Sh off k kr : Nat} {tb cell : BitVec 64}
    (hps : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hl : Kraken.label! startLabel = Host.addrOf k)
    (hpr : Placed ProverX64V3Clmul.Isa.RandomRandomState.code kr) (hp : StartPlaced) (hdk : DfKept)
    (h : RuntimeContracts rt S0 Sw tb cell off)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10608 ≤ S)
    (he : RandomState.EntropyReturns rt Sh) (hSh : Sh + 16 ≤ S) (σ : RtState) (x : Input) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (htb : σ.tls 0 = tb) :
    Shim.SpecOrAlloc (Host.addrOf k)
      (fun m => Shim.StartPre rt (S + fsz) (StartWrites tb) σ x R buf cap m ∧
        StaticsPre (StartWrites tb) tb σ m (S + fsz))
      (StartPostTables rt (S + fsz) σ x) :=
  start_tables hps hl hp hdk h hT0 hS (randomState_of_contracts hpr h he (by omega) hSh) σ x R buf cap htb

#guard_axioms randomState_of_contracts
#guard_axioms start_tables_of_entropy

end ProverX64V3Clmul.Shim.P04
