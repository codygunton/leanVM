module

public import ProverAsm.Runtime.X64.Hrk.Main
import ProverAsm.Heavy

/-!
# The entropy leaf's contract: it returns, or it stops at one of two sites

`AtEntropyFailure` names the two sites, `EntropyReturnsOrFails` the contract with them.
`entropy_returnsOrFails` proves the contract from the pinned code and the library's contracts (`HrkLibc`).
`AtEntropyCause` is `AtEntropyFailure` with a failure that the calls' relations (`Seen`) admit; `entropy_cause` proves
the contract with it, from an entry with the image's bytes of the path's constant. It does not say that the failure is
that of an actual call of the run: its use is that a library whose relations admit no failure gives no stop.
`entropy_cause_in` does: there the failed call is one that a run from a given state makes (`Seen.inRun`).
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **The two stops of `hashmap_random_keys` when the operating system gives no random bytes**: the entry of a
stop function, reached by the one call of it in the pinned code of `hashmap_random_keys` (its return address).
- `core::panicking::panic_fmt`, called by directive 181: `getrandom` failed with an error that std neither
  retries nor answers with `/dev/urandom`.
- `core::result::unwrap_failed`, called by directive 201: `/dev/urandom` did not open, or a read of it failed or
  was at its end.
The predicate observes the program counter and the return address only. It does not say that a call failed. -/
def AtEntropyFailure [Host] (st : MachineState) : Prop :=
  ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k ∧
    ((st.pc = Kraken.label! "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt" ∧
        retOf st.data = Host.addrOf (k + 182)) ∨
      (st.pc = Kraken.label! "_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed" ∧
        retOf st.data = Host.addrOf (k + 202)))

/-- **`hashmap_random_keys`**: from its entry state it returns any two words in RAX and RDX, or it stops at
`AtEntropyFailure`. It has no other end. At the return: memory changed only in the runtime's memory, the scratch
stack and `hrkWrites`; the runtime given nothing, its live blocks and the hole as before; the statics valid for the
next call; `OS_FUNCTIONS` as it was or the address of std's table (`OsStep`). Nothing is said of the two words. -/
def EntropyReturnsOrFails [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStopIn AtEntropyFailure (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ RandomInit S σ m ∧ ∀ r ∈ hrkWrites, Mapped m.dmem r.1 r.2)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (InRegions hrkWrites) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
      HoleKept m m' ∧ RandomStatics m'.dmem) ∧ m'.df = false ∧ OsStep m.dmem m'.dmem)

/-- **The two stops with their causes**: at `panic_fmt`, a failure of `getrandom` for which std has no fallback
(`Refused`); at `unwrap_failed`, an `open64` of `/dev/urandom` that failed, or a `read` that failed or gave nothing. -/
def AtEntropyCause [Host] (V : Seen) (e : BitVec 64) (st : MachineState) : Prop :=
  ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k ∧
    ((st.pc = Kraken.label! panicFmtLabel ∧ retOf st.data = Host.addrOf (k + 182) ∧ Refused V e) ∨
      (st.pc = Kraken.label! unwrapFailedLabel ∧ retOf st.data = Host.addrOf (k + 202) ∧
        (OpenFailed V e ∨ ReadFailed V e)))

end

public section

variable [Host] {V : Seen} {rt : Runtime} {R : Retries rt} {S S0 : Nat} {e : BitVec 64} {k kn kd ko ki kc : Nat}

theorem AtEntropyCause.site {st : MachineState} (h : AtEntropyCause V e st) : AtEntropyFailure st :=
  let ⟨k, hp, h⟩ := h
  ⟨k, hp, h.imp (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ ⟨h.1, h.2.1⟩⟩

/-- Without a failed call no stop has a cause. -/
theorem no_cause (h1 : ¬ Refused V e) (h2 : ¬ OpenFailed V e) (h3 : ¬ ReadFailed V e) {st : MachineState} :
    ¬ AtEntropyCause V e st := fun ⟨_, _, h⟩ ↦ h.elim (fun h ↦ h1 h.2.2) fun h ↦ h.2.2.elim h2 h3

theorem stopped_atStop {m : MachineData} {st : MachineState} (h : Stopped V e m k st) : AtStop st :=
  h.elim (fun h ↦ ⟨panicFmtLabel, by simp [stopEntries, panicFmtLabel], h.1⟩)
    fun h ↦ ⟨unwrapFailedLabel, by simp [stopEntries, unwrapFailedLabel], h.1⟩

/-- **`EntropyReturnsOrFails`**, from the pinned code of the function and its callees and the library's contracts. The
leaf's own 832 bytes of stack are apart from the library's budget `S0`. -/
theorem entropy_returnsOrFails (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) :
    EntropyReturnsOrFails rt S := fun σ m hm ↦
  (hashmap_random_keys_spec hS hp hpn hpd hpo hpi hpc hL σ m hm).mono fun _ h ↦
    h.imp id fun h ↦ ⟨stopped_atStop h, k, hp, h.imp (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ ⟨h.1, h.2.1⟩⟩

/-- **The contract with the causes of the stops**, from an entry that has the image's bytes of the path's constant. -/
theorem entropy_cause (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) (σ : RtState) :
    SpecOrStopIn (AtEntropyCause V e) (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel)
      (fun m ↦ LeafPre rt S σ m ∧ PathMaskAt m.dmem) (LeafPost rt S σ) := fun m ⟨hm, hpm⟩ ↦
  (hashmap_random_keys_spec hS hp hpn hpd hpo hpi hpc hL σ m hm).mono fun _ h ↦
    h.imp id fun h ↦ ⟨stopped_atStop h, k, hp, h.imp id fun h ↦ ⟨h.1, h.2.1, (h.2.2 hpm).2⟩⟩

/-- **The contract inside the runs from `s0`**: the function returns; or it is at one of the two stops, and a call that a run from `s0` makes failed so (`Seen.inRun`); or no run from `s0`
reaches the end. -/
theorem entropy_cause_in {s0 : MachineState} (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) (σ : RtState) :
    SpecOr (fun st ↦ AtEntropyCause (V.inRun s0) e st ∨ ¬ ProverX64V3Clmul.DispKit.Runs Host.exe s0 st)
      (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel)
      (fun m ↦ LeafPre rt S σ m ∧ PathMaskAt m.dmem) (LeafPost rt S σ) := fun m ⟨hm, hpm⟩ ↦
  (hashmap_random_keys_in hS hp hpn hpd hpo hpi hpc hL σ m hm).mono fun _ h ↦
    h.imp id fun h ↦ h.imp_left fun h ↦ ⟨k, hp, h.imp id fun h ↦ ⟨h.1, h.2.1, (h.2.2 hpm).2⟩⟩

/-- **The stop at `panic_fmt` needs a library whose `getrandom` can fail so that std has no fallback**: without that the
function returns, or it is at the call of `unwrap_failed`. -/
theorem panic_needs_refusal (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V)
    (hr : ¬ Refused V e) (σ : RtState) : SpecOrStopIn
      (fun st ↦ st.pc = Kraken.label! unwrapFailedLabel ∧ retOf st.data = Host.addrOf (k + 202))
      (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel) (LeafPre rt S σ) (LeafPost rt S σ) :=
  fun m hm ↦ (hashmap_random_keys_spec hS hp hpn hpd hpo hpi hpc hL σ m hm).mono fun _ h ↦
    h.imp id fun h ↦ ⟨stopped_atStop h, h.elim (fun h ↦ absurd h.2.2 hr) fun h ↦ ⟨h.1, h.2.1⟩⟩

/-- **The stop at `unwrap_failed` needs a fallback device that may not supply the bytes** (`NoDevice`). Without that the function returns, or it is at the call
of `panic_fmt`. The entry has the image's bytes of the path's constant: so the error of a path with a zero byte, which
ends at the same call, is excluded. -/
theorem unwrap_needs_device (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) (σ : RtState) :
    SpecOrStopIn (fun st ↦ st.pc = Kraken.label! panicFmtLabel ∧ retOf st.data = Host.addrOf (k + 182))
      (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel)
      (fun m ↦ LeafPre rt S σ m ∧ PathMaskAt m.dmem ∧ ¬ NoDevice V e m) (LeafPost rt S σ) :=
  fun m ⟨hm, hpm, hd⟩ ↦ (hashmap_random_keys_spec hS hp hpn hpd hpo hpi hpc hL σ m hm).mono fun _ h ↦
    h.imp id fun h ↦ ⟨stopped_atStop h, h.elim (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ absurd (h.2.2 hpm) hd⟩

#guard_axioms panic_needs_refusal
#guard_axioms unwrap_needs_device
#guard_axioms entropy_returnsOrFails
#guard_axioms entropy_cause
#guard_axioms entropy_cause_in

end

end ProverAsm.Runtime.Hrk
