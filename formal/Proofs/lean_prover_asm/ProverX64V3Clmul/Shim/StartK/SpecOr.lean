module

public import ProverX64V3Clmul.Shim.StartK.CalleesDef
public import ProverX64V3Clmul.Shim.StartK.OrCont
public import ProverX64V3Clmul.Shim.StartK.Placed
import ProverX64V3Clmul.Shim.StartK.Main
import ProverX64V3Clmul.Shim.StartK.EntryAll
import ProverX64V3Clmul.Shim.StartK.OfContracts
import ProverX64V3Clmul.Shim.StartK.Spec
import ProverAsm.Heavy

/-!
# `start`'s contract with the stops of `RandomState::new`

- `start_callOr`: one call of `start` from a state with `StartPreK` returns as `StartSpecK` says, or it is at a failed allocation or at a stop in `E`, where `E` has the stops of
  `RandomState::new` (`RandomStateFrom E`). `start_callOr_of_contracts`: the same from the placed code and the runtime's contracts.
- `startSpecOr`, `startSpecOr_of_contracts`: `StartSpecOr E`, for every such state.

- `start_callOr_cont`, `start_callOr_cont_of_contracts`: the same where the call of `RandomState::new` is used with its continuation (`RandomStateCont`), for one given execution.

**Open**: the contract of `RandomState::new` with the stops `E`, and the premises of `start_spec_of_contracts` but `RandomStateSpec`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End.Repr (shimRepr)

public section

variable [Host] {E : MachineState → Prop} {rt : Runtime} {S0 Sw S : Nat} {tb cell : BitVec 64} {off k : Nat} {SM : BitVec 64 → Prop}
  {σ : RtState} {x : Input} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m : MachineData}

/-- **One call of `start`, where `RandomState::new` is used with its continuation**, from its callees' contracts, with the stops `E` of `RandomState::new`. -/
theorem start_callOr_cont {H : Hasher} (hps : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hl : Kraken.label! startLabel = Host.addrOf k)
    (C : StartCalleesCore rt S H) (hks : RandomStateCont (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ StartPostK shimRepr rt (S + fsz) SM tb σ x m st.data) ∨ ProverX64V3Clmul.Runtime.AllocAbort st ∨ E st) rt S SM tb m.dmem) (hS : 88 ≤ S)
    (hpre : StartPreK rt (S + fsz) SM tb σ x R buf cap m) : StartCallOr E shimRepr rt (S + fsz) SM tb σ x m := by
  refine start_call_at (H := H) hps hl ?_ hpre
  rintro c - rfl rfl rfl rfl rfl rfl rfl rfl h hp hl
  exact ⟨entryWalk_cont h hp hl C (hks.congr fun _ ↦ or_assoc.symm) hS, walks_after h hp C⟩

/-- **One call of `start`**, from its callees' contracts, with the stops `E` of `RandomState::new`. -/
theorem start_callOr {H : Hasher} (hps : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hl : Kraken.label! startLabel = Host.addrOf k)
    (C : StartCalleesCore rt S H) (hks : RandomStateFrom E rt S SM tb m.dmem) (hS : 88 ≤ S)
    (hpre : StartPreK rt (S + fsz) SM tb σ x R buf cap m) : StartCallOr E shimRepr rt (S + fsz) SM tb σ x m :=
  start_callOr_cont hps hl C (hks.cont fun _ h ↦ .inr (.inr h)) hS hpre

/-- **`start`'s contract with the stops `E`** of `RandomState::new`, from its callees' contracts. -/
theorem startSpecOr {H : Hasher} (hps : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hl : Kraken.label! startLabel = Host.addrOf k)
    (C : StartCalleesCore rt S H) (hks : RandomStateSpecOr E rt S SM tb) (hS : 88 ≤ S) : StartSpecOr E shimRepr rt (S + fsz) SM tb :=
  fun _ _ _ _ _ _ hm ↦ start_callOr hps hl C hks.at hS hm

/-- **One call of `start`, where `RandomState::new` is used with its continuation**, from the placed code and the runtime's contracts. -/
theorem start_callOr_cont_of_contracts (hps : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hl : Kraken.label! startLabel = Host.addrOf k) (hp : StartPlaced)
    (hdk : DfKept) (h : RuntimeContracts rt S0 Sw tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10608 ≤ S)
    (hks : RandomStateCont (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ StartPostK shimRepr rt (S + fsz) SM tb σ x m st.data) ∨ ProverX64V3Clmul.Runtime.AllocAbort st ∨ E st) rt S SM tb m.dmem) (hpre : StartPreK rt (S + fsz) SM tb σ x R buf cap m) : StartCallOr E shimRepr rt (S + fsz) SM tb σ x m :=
  start_callOr_cont hps hl (startCalleesCore_of_contracts hp hdk h hT0 hS) hks (by omega) hpre

/-- **One call of `start`**, from the placed code and the runtime's contracts. -/
theorem start_callOr_of_contracts (hps : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hl : Kraken.label! startLabel = Host.addrOf k) (hp : StartPlaced)
    (hdk : DfKept) (h : RuntimeContracts rt S0 Sw tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10608 ≤ S)
    (hks : RandomStateFrom E rt S SM tb m.dmem) (hpre : StartPreK rt (S + fsz) SM tb σ x R buf cap m) : StartCallOr E shimRepr rt (S + fsz) SM tb σ x m :=
  start_callOr_cont_of_contracts hps hl hp hdk h hT0 hS (hks.cont fun _ h ↦ .inr (.inr h)) hpre

/-- **`start`'s contract with the stops `E`**, from the placed code and the runtime's contracts. -/
theorem startSpecOr_of_contracts (hps : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hl : Kraken.label! startLabel = Host.addrOf k) (hp : StartPlaced)
    (hdk : DfKept) (h : RuntimeContracts rt S0 Sw tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10608 ≤ S)
    (hks : RandomStateSpecOr E rt S SM tb) : StartSpecOr E shimRepr rt (S + fsz) SM tb :=
  startSpecOr hps hl (startCalleesCore_of_contracts hp hdk h hT0 hS) hks (by omega)

end

#guard_axioms start_callOr_cont
#guard_axioms start_callOr
#guard_axioms startSpecOr
#guard_axioms start_callOr_cont_of_contracts
#guard_axioms start_callOr_of_contracts
#guard_axioms startSpecOr_of_contracts

end ProverX64V3Clmul.Shim.StartK
