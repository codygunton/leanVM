module

public import ProverX64V3Clmul.Shim.StartK.RandomStateOr
public import ProverAsm.Runtime.X64.Hrk.EntropyCall
import ProverX64V3Clmul.Shim.StartK.PathMask
import ProverAsm.Heavy

/-!
# `RandomState::new` and `start` with a failed request on a run to the stop

- `randomState_failed`: one call of `RandomState::new` returns, with the keys drawn, or it is at a stop of an invocation of `hashmap_random_keys` to which a run from this call can come, with a failed request on a run from there to the stop (`EntropyStopIn`).
- `randomStateFrom_failed`: `RandomStateFrom` for a call inside the run from any `s0`: its stops are such ones for the runs from `s0`, or states that no run from `s0` reaches.
- `startCall_tied`: at the end of one call of `start` the second kind is gone. So where `start`'s walk takes its stop set from `RandomStateFrom`, `StartCallOr` has `EntropyStopIn` for the run from `start`'s own entry.

**Which run.** `Runs` says that a run of the machine can go this way: from the entry to the request, and from its return to the stop. A given execution that is at the stop may have come another way. `EntropyAt` (`Hrk/EntropyAt.lean`) speaks of one
given execution.

**Open**: the premises of `randomState_call`, first `HrkLibc` with `Retries`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.DispKit (Runs eventually_tied)
open ProverX64V3Clmul.Shim.StartK.RandomNew (randomState_specTo KeysSet)

public section

variable [Host] {V : Seen} {rt : Runtime} {Q : Retries rt} {S Sh St : Nat} {e tb : BitVec 64} {SM : BitVec 64 → Prop} {s0 : MachineState}

/-- The call inside the run from `s0`. -/
theorem randomState_failed_in (hr : RandomPlaced) (hL : HrkLibc Q Sh e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (hSh : Sh + 848 ≤ S) (hSt : St + 16 ≤ S)
    {σ : RtState} {m : MachineData} (hpre : RandomPre rt S SM tb σ m) (hmask : PathMaskAt m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ RandomPost rt S SM tb σ m st.data ∧ KeysSet tb m.dmem st.data.dmem) ∨
      EntropyStopIn s0 V e st ∨ ¬ Runs Host.exe s0 st) ⟨m, Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel⟩ := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩⟩ := hr
  exact randomState_specTo (Pm := True) (Sh := 832 + Sh) h1 htls hplt (fun σ m hm ↦ entropy_leaf (Nat.le_refl _) h2 h3 h4 h5 h6 h7 hL σ m ⟨⟨hm.1.1, hm.1.2.1.df, hm.1.2.2⟩, hm.2 trivial⟩) hSt (by omega) σ m
    ⟨hpre, fun _ ↦ hmask⟩

/-- **One call of `RandomState::new`**: it returns with the keys drawn, or it is at a stop to which a run from this call can come through a failed request. -/
theorem randomState_failed (hr : RandomPlaced) (hL : HrkLibc Q Sh e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (hSh : Sh + 848 ≤ S) (hSt : St + 16 ≤ S)
    {σ : RtState} {m : MachineData} (hpre : RandomPre rt S SM tb σ m) (hmask : PathMaskAt m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ RandomPost rt S SM tb σ m st.data ∧ KeysSet tb m.dmem st.data.dmem) ∨
      EntropyStopIn ⟨m, Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel⟩ V e st) ⟨m, Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel⟩ :=
  eventually_tied (randomState_failed_in hr hL htls hplt hSh hSt hpre hmask)

/-- **`RandomStateFrom` with a failed request on a run from `s0`.** -/
theorem randomStateFrom_failed {d0 : DataMem} (hr : RandomPlaced) (hL : HrkLibc Q Sh e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr")
    (hSh : Sh + 848 ≤ S) (hSt : St + 16 ≤ S) (hmask : PathMaskAt d0) : RandomStateFrom (fun st ↦ EntropyStopIn s0 V e st ∨ ¬ Runs Host.exe s0 st) rt S SM tb d0 :=
  fun _ _ ⟨hm, hag⟩ ↦ (randomState_failed_in hr hL htls hplt hSh hSt hm (hmask.of_agree hag)).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

/-- **One call of `start`, with the states that its runs can reach**: a state that no run from its entry reaches is no end. -/
theorem startCall_tied {E : MachineState → Prop} {PR : ProverAsm.Model.End.ProgramRepr} {σ : RtState} {x : ProverAsm.Statement.Input} {m : MachineData}
    (h : StartCallOr (fun st ↦ E st ∨ ¬ Runs Host.exe ⟨m, Kraken.label! startLabel⟩ st) PR rt S SM tb σ x m) : StartCallOr E PR rt S SM tb σ x m :=
  (eventually_tied (G := fun st ↦ ProverX64V3Clmul.Runtime.AllocAbort st ∨ E st) (h.mono fun _ h ↦ h.imp_right or_assoc.2)).mono fun _ h ↦ h

end

#guard_axioms randomState_failed
#guard_axioms randomStateFrom_failed
#guard_axioms startCall_tied

end ProverX64V3Clmul.Shim.StartK
