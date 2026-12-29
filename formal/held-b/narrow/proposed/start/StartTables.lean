import ProverX64V3Clmul.Execute.Wave0.Execution
import ProverX64V3Clmul.Shim.Start.OfContracts
import ProverAsm.Heavy

/-!
# `start` returns with `g_pow`'s `TABLES` built

`StartPostTables` from `start`'s contract (`StartSpecK`), at the exact statics that `start` writes.
-/

namespace ProverX64V3Clmul.Shim.P04

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.Start
open Wave0.Execution

/-- **`start`'s postcondition gives the target**: after a success the `Once` word of `TABLES` is `0`, and its two
buffers are live. -/
theorem startPostTables_of [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {x : Input} {m m' : MachineData}
    (h : StartPostK shimRepr rt S (StartWrites (σ.tls 0)) (σ.tls 0) σ x m m') : StartPostTables rt S σ x m m' :=
  let ⟨σ', h1, h2, h3, h4, h5⟩ := h
  ⟨σ', h1, h2, h3, h4, fun hne => ⟨h5.2.2.1.1, (h5.2.2.2.1 hne).1⟩⟩

/-- **`start` with the target's postcondition**, from the runtime's contracts, on the statics' premise `StaticsPre`. -/
theorem start_tables [Host] {rt : Runtime} {S0 Sw S off k : Nat} {tb cell : BitVec 64}
    (hps : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hl : Kraken.label! startLabel = Host.addrOf k)
    (hp : StartPlaced) (hdk : DfKept) (h : RuntimeContracts rt S0 Sw tb cell off)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10608 ≤ S)
    (hrk : RandomStateSpec rt S (StartWrites tb) tb) (σ : RtState) (x : Input) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (htb : σ.tls 0 = tb) :
    Shim.SpecOrAlloc (Host.addrOf k)
      (fun m => Shim.StartPre rt (S + fsz) (StartWrites tb) σ x R buf cap m ∧
        StaticsPre (StartWrites tb) tb σ m (S + fsz))
      (StartPostTables rt (S + fsz) σ x) := by
  subst htb
  intro m hm
  have hc := start_spec_of_contracts hps hl hp hdk h hT0 hS hrk σ x R buf cap m hm
  rw [hl] at hc
  exact hc.mono fun st h => h.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, startPostTables_of h3⟩) id

#guard_axioms startPostTables_of
#guard_axioms start_tables

end ProverX64V3Clmul.Shim.P04
