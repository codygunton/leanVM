module

public import ProverAsm.Runtime.X64.Hrk.Entropy
import ProverAsm.Heavy

/-!
# The failed request behind each stop of `hashmap_random_keys`

`AtEntropyCause V` has a failure that the relations `V` admit. **`AtEntropyCall s0 V e st`** has a call: a run from `s0` can make it, from a place in the pinned code (`LeafSite`), it returns to that place with the failure, and from this
return a run goes to the stop `st` (`Seen.before`). At `panic_fmt` it is a `getrandom`, by the C library's function or the system call, that gave `-1` with an error for which std has no fallback (`Refused`). At `unwrap_failed` it is an `open64` of the
device that gave `-1`, not with `EINTR`, or a `read` that gave `-1`, not with `EINTR`, or `0`. The error is the word at `e`, `__errno_location`'s answer, in the memory at the call's return.

`entropy_call`: from an entry of the function with the image's bytes of the path's constant, it returns or it is at a stop with such a call, of a run from this entry. `entropy_call_in`: the same for the run from any `s0`.

**Which run.** `Runs` says that a run of the machine can go this way: from the entry to the request, and from its return to the stop. A given execution that is at the stop may have come another way. `EntropyAt` (`Hrk/EntropyAt.lean`) speaks of one
given execution.

**Not said**: that no other request comes between the failed one and the stop. After its return the pinned code calls `__errno_location`, whose contract does not name what that function does inside.

**Open**: the premises of `entropy_cause`, first `HrkLibc` with `Retries`.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Runs eventually_tied)

@[expose] public section

/-- **The stop `st` with a call of a run from `s0` that fails before it.** -/
def AtEntropyCall [Host] (s0 : MachineState) (V : Seen) (e : BitVec 64) (st : MachineState) : Prop :=
  ∃ k ko, NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k ∧ NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko ∧
    ((st.pc = Kraken.label! panicFmtLabel ∧ retOf st.data = Host.addrOf (k + 182) ∧ Refused (V.before (Runs Host.exe s0) (LeafSite k ko) st) e) ∨
      (st.pc = Kraken.label! unwrapFailedLabel ∧ retOf st.data = Host.addrOf (k + 202) ∧
        (OpenFailed (V.before (Runs Host.exe s0) (LeafSite k ko) st) e ∨ ReadFailed (V.before (Runs Host.exe s0) (LeafSite k ko) st) e)))

/-- **An invocation of `hashmap_random_keys` to which a run from `s0` can come, and a stop `st` to which a run of it can come through a failed call.** -/
def EntropyStopIn [Host] (s0 : MachineState) (V : Seen) (e : BitVec 64) (st : MachineState) : Prop :=
  ∃ m, Runs Host.exe s0 ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ ∧ AtEntropyCall ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ V e st

end

public section

variable [Host] {s0 st : MachineState} {V : Seen} {rt : Runtime} {R : Retries rt} {S S0 : Nat} {e : BitVec 64} {k kn kd ko ki kc : Nat}

/-- It gives the stop with a failure of a call that the run made. -/
theorem AtEntropyCall.inRun (h : AtEntropyCall s0 V e st) : AtEntropyCause (V.inRun s0) e st :=
  let ⟨k, _, hp, _, h⟩ := h
  ⟨k, hp, h.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.mono before_inRun⟩) fun h ↦ ⟨h.1, h.2.1, h.2.2.imp (.mono before_inRun) (.mono before_inRun)⟩⟩

/-- It gives the landed form. -/
theorem AtEntropyCall.cause (h : AtEntropyCall s0 V e st) : AtEntropyCause V e st :=
  let ⟨k, hp, h⟩ := h.inRun
  ⟨k, hp, h.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.mono inRun_le⟩) fun h ↦ ⟨h.1, h.2.1, h.2.2.imp (.mono inRun_le) (.mono inRun_le)⟩⟩

theorem EntropyStopIn.cause (h : EntropyStopIn s0 V e st) : AtEntropyCause V e st := let ⟨_, _, h⟩ := h; h.cause

/-- The stop is one of the two sites. -/
theorem EntropyStopIn.site (h : EntropyStopIn s0 V e st) : AtEntropyFailure st := h.cause.site

/-- **The contract inside the run from `s0`**: the function returns; or it is at a stop with the call that failed before it; or the run from `s0` does not reach the end. -/
theorem entropy_call_in (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) (σ : RtState) :
    SpecOr (fun st ↦ AtEntropyCall s0 V e st ∨ ¬ Runs Host.exe s0 st) (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel)
      (fun m ↦ LeafPre rt S σ m ∧ PathMaskAt m.dmem) (LeafPost rt S σ) := fun m ⟨hm, hpm⟩ ↦
  (hashmap_random_keys_before (On := Runs Host.exe s0) hS hp hpn hpd hpo hpi hpc hL σ m hm).mono fun _ h ↦
    h.imp id fun h ↦ h.imp_left fun h ↦ ⟨k, ko, hp, hpo, h.imp id fun h ↦ ⟨h.1, h.2.1, (h.2.2 hpm).2⟩⟩

/-- **One invocation, from its entry**: it returns, or it is at a stop to which a run from this entry can come through a failed call. -/
theorem entropy_call (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) {σ : RtState} {m : MachineData} (hm : LeafPre rt S σ m) (hpm : PathMaskAt m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LeafPost rt S σ m st.data) ∨ AtEntropyCall ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ V e st)
      ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ :=
  eventually_tied (entropy_call_in hS hp hpn hpd hpo hpi hpc hL σ m ⟨hm, hpm⟩)

/-- **The leaf as a callee in the run from `s0`**: each stop is one of an invocation to which a run from `s0` can come (`EntropyStopIn`), or a state to which none can. -/
theorem entropy_leaf (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) (σ : RtState) :
    SpecOr (fun st ↦ EntropyStopIn s0 V e st ∨ ¬ Runs Host.exe s0 st) (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel)
      (fun m ↦ LeafPre rt S σ m ∧ PathMaskAt m.dmem) (LeafPost rt S σ) := fun m ⟨hm, hpm⟩ ↦ by
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! hashmapRandomKeysLabel⟩
  · exact (entropy_call hS hp hpn hpd hpo hpi hpc hL hm hpm).mono fun _ h ↦ h.imp_right fun h ↦ .inl ⟨m, hr, h⟩
  · exact .done _ (.inr (.inr hr))

end

#guard_axioms entropy_call_in
#guard_axioms entropy_call
#guard_axioms entropy_leaf

end ProverAsm.Runtime.Hrk
