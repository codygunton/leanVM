module

public import ProverAsm.Runtime.X64.Hrk.EntropyCall
import ProverAsm.Heavy

/-!
# The two stops of `hashmap_random_keys`, each with its own failed requests

`EntropyArm V e m st`: the invocation of `hashmap_random_keys` from `m` is at one of its two stops. They have different causes, so each is a case of its own:

- **`fatal`**, the call of `panic_fmt` that returns to `k + 182`: a `getrandom` of this invocation, by the C library's function or by the system call, gave `-1` with an error for which std has no fallback (`Refused`). The device was not
  asked for bytes because of this error; nothing is said of the device;
- **`device`**, the call of `unwrap_failed` that returns to `k + 202`: std went to the device, and an `open64` of it gave `-1`, not with `EINTR`, or a `read` gave `-1`, not with `EINTR`, or `0` (`NoDevice`). Why it went there is one of two:
  a `getrandom` of this invocation gave `-1` with an error that std answers by the device (`FellBack`), or `GETRANDOM_AVAILABLE` was clear at `m`. In the second case nothing is said of a failed `getrandom`: the
  flag alone does not show why it was clear.

Each failed request is a call that a run from `m` can make from a place in the pinned code (`LeafSite`); it returns to that place with the failure, and from this return a run goes to `st` (`Seen.before`).

- **`entropy_arms_on`**: for ANY set `On` of states, one invocation returns, or it is at such a stop with the entry and the return of each failed request in `On` (`EntropyArmOn`), or at a state that is not in `On`;
- **`entropy_arms`**: one invocation returns, or it is at such a stop. `entropy_arms_in`: the same for an invocation inside the run from any `s0`.

**Which run.** `Runs` says that a run of the machine can go this way: from the entry to the request, and from its return to the stop. A given execution that is at the stop may have come another way. `EntropyAt` (`Hrk/EntropyAt.lean`) speaks of one
given execution.

**Not said**: that no other request comes between a failed one and the stop, and in `device` which of the two requests came first.

**Open**: `HrkLibc` with `Retries`, and the image's bytes of the path's constant at the entry (`PathMaskAt`).
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Runs eventually_tied)

@[expose] public section

/-- **The stop `st` of the invocation of `hashmap_random_keys` from `m`, with the requests that failed before it**, each with its entry and its return in the set `On` of states. -/
inductive EntropyArmOn [Host] (On : MachineState → Prop) (V : Seen) (e : BitVec 64) (m : MachineData) (st : MachineState) : Prop
  /-- `getrandom` failed with an error for which std has no fallback. -/
  | fatal {k ko : Nat} (code : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k) (openC : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
      (pc : st.pc = Kraken.label! panicFmtLabel) (ret : retOf st.data = Host.addrOf (k + 182)) (cause : Refused (V.before On (LeafSite k ko) st) e)
  /-- `getrandom` was not available, and the device gave no bytes. -/
  | device {k ko : Nat} (code : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k) (openC : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
      (pc : st.pc = Kraken.label! unwrapFailedLabel) (ret : retOf st.data = Host.addrOf (k + 202)) (cause : NoDevice (V.before On (LeafSite k ko) st) e m)

/-- **The stop with the requests of this invocation**: those that the run from its entry `m` reaches. -/
abbrev EntropyArm [Host] (V : Seen) (e : BitVec 64) (m : MachineData) (st : MachineState) : Prop := EntropyArmOn (Runs Host.exe ⟨m, Kraken.label! hashmapRandomKeysLabel⟩) V e m st

/-- **An invocation of `hashmap_random_keys` to which a run from `s0` can come is at one of its two stops.** -/
def EntropyArmIn [Host] (s0 : MachineState) (V : Seen) (e : BitVec 64) (st : MachineState) : Prop :=
  ∃ m, Runs Host.exe s0 ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ ∧ EntropyArm V e m st

end

public section

variable [Host] {On On' : MachineState → Prop} {s0 st : MachineState} {V : Seen} {rt : Runtime} {R : Retries rt} {S S0 : Nat} {e : BitVec 64} {k kn kd ko ki kc : Nat}

/-- A larger set has more. -/
theorem EntropyArmOn.mono {m : MachineData} (hs : ∀ s, On s → On' s) (h : EntropyArmOn On V e m st) : EntropyArmOn On' V e m st :=
  match h with
  | .fatal h1 h2 h3 h4 h5 => .fatal h1 h2 h3 h4 (h5.mono (before_sub hs))
  | .device h1 h2 h3 h4 h5 => .device h1 h2 h3 h4 (h5.mono (before_sub hs))

/-- It gives the form with no fact on why the device was asked. -/
theorem EntropyArmOn.call {m : MachineData} (h : EntropyArm V e m st) : AtEntropyCall ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ V e st :=
  match h with
  | .fatal h1 h2 h3 h4 h5 => ⟨_, _, h1, h2, .inl ⟨h3, h4, h5⟩⟩
  | .device h1 h2 h3 h4 h5 => ⟨_, _, h1, h2, .inr ⟨h3, h4, h5.2⟩⟩

theorem EntropyArmIn.stop (h : EntropyArmIn s0 V e st) : EntropyStopIn s0 V e st := h.imp fun _ h ↦ h.imp_right (·.call)

/-- **One invocation, for any set `On` of states**: it returns; or it is at one of its two stops, where each failed request has its entry and its return in `On`; or it is at a state that is not in `On`. -/
theorem entropy_arms_on (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) {σ : RtState} {m : MachineData} (hm : LeafPre rt S σ m) (hpm : PathMaskAt m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LeafPost rt S σ m st.data) ∨ EntropyArmOn On V e m st ∨ ¬ On st) ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ :=
  (hashmap_random_keys_before (On := On) hS hp hpn hpd hpo hpi hpc hL σ m hm).mono fun _ h ↦
    h.imp id fun h ↦ h.imp_left fun h ↦ h.elim (fun h ↦ .fatal hp hpo h.1 h.2.1 h.2.2) fun h ↦ .device hp hpo h.1 h.2.1 (h.2.2 hpm)

/-- **One invocation, from its entry**: it returns, or it is at one of its two stops with the requests of this invocation that failed before it. -/
theorem entropy_arms (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) {σ : RtState} {m : MachineData} (hm : LeafPre rt S σ m) (hpm : PathMaskAt m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LeafPost rt S σ m st.data) ∨ EntropyArm V e m st) ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ :=
  eventually_tied (entropy_arms_on hS hp hpn hpd hpo hpi hpc hL hm hpm)

/-- **The same for an invocation inside the run from `s0`**, or a state that this run does not reach. -/
theorem entropy_arms_in (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) (σ : RtState) :
    SpecOr (fun st ↦ EntropyArmIn s0 V e st ∨ ¬ Runs Host.exe s0 st) (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel)
      (fun m ↦ LeafPre rt S σ m ∧ PathMaskAt m.dmem) (LeafPost rt S σ) := fun m ⟨hm, hpm⟩ ↦ by
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! hashmapRandomKeysLabel⟩
  · exact (entropy_arms hS hp hpn hpd hpo hpi hpc hL hm hpm).mono fun _ h ↦ h.imp_right fun h ↦ .inl ⟨m, hr, h⟩
  · exact .done _ (.inr (.inr hr))

end

#guard_axioms entropy_arms_on
#guard_axioms entropy_arms
#guard_axioms entropy_arms_in

end ProverAsm.Runtime.Hrk
