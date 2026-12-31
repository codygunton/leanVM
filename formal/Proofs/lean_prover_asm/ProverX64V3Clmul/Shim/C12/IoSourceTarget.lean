import ProverAsm.Runtime.X64.Hrk.IoSource
import ProverAsm.Runtime.X64.Eprint.MainEnds
import ProverAsm.Heavy

/-!
# C12.18: why random bytes or a message on `stderr` failed

`ioStopSource` is the corrected text, from `ioStopSourceBy` and `eprint_message`.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Eprint
open ProverX64V3Clmul.DispKit (Runs BackFrom)
open ProverX64V3Clmul.Runtime.StdioEprint (code entryLabel)

/-- **No example of a state at the entry of either call (`LeafPre` with `PathMaskAt`, `EprintPre`) is shown.** `Runtime.Witness.C12.ioStopSource_outer` shows the premises on the host and the library together.

**C12.18: a stop of the call for random bytes, or of the call that writes to `stderr`, comes after a failed request.** In both cases the run from the entry returns, or it is at a stop with its cause (`IoStopSource`):

- `hashmap_random_keys`: the stop is that of a call to which a run from `s0` comes, and a failed `getrandom`, `open64` or `read` comes before the stop on such a run (`EntropyStopIn`); or no run from `s0` comes to the stop;
- `__eprint`: a run from its entry to the stop has a `write` to the descriptor `2` that failed, with an error other than `EINTR` and `EBADF`, or that wrote `0` bytes (`AtStderrCause`).

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** The first text concludes that the trace of steps has a call of the C library with its return. The library is outside the program, so such a trace stays at the entry of the call (`not_observedGotReturn`). The text would say that no run comes to these stops.

**Weaker**: the placed code and the contracts of the C library and the kernel are premises, those of C12.17. The cause is a call on a possible run to the stop. The entry of the first call has the bytes of the path's constant (`PathMaskAt`). A `write` of `0` bytes is a second cause, which the
first text did not have; std does stop after it.

**Stronger**: from the entry each run ends at the return or at such a stop. -/
def ioStopSource : Prop :=
  (∀ [Host] {s0 : MachineState} {V : Seen} {rt : Runtime} {R : Retries rt} {S S0 : Nat} {e : BitVec 64} {k kn kd ko ki kc : Nat}, 832 + S0 ≤ S →
    NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k →
    NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn →
    NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd →
    NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko →
    NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki →
    NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc → HrkLibc R S0 e V → ∀ σ : RtState,
    SpecOr (fun st ↦ IoStopSource s0 V e (AtStderrCause e s0) st ∨ ¬ Runs Host.exe s0 st)
      (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel)
      (fun m ↦ LeafPre rt S σ m ∧ PathMaskAt m.dmem) (LeafPost rt S σ)) ∧
  ∀ [Host] {rt : Runtime} {S S0 S1 Sa k kf ks ka ki : Nat} {σ : RtState} {tb e T A : BitVec 64} {ps : List ProverAsm.Runtime.FmtPiece} {xs : List Arg} {m : MachineData} {R : Retries rt} (V : Seen),
    112 + S0 ≤ S → 112 + Sa ≤ S0 → 112 + S1 ≤ Sa → NativeRustcX64.Placed code k → WriterCode kf ks ka ki →
    TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" → WriteCalls rt Comes R.Lowers S1 e →
    Shape A ps xs → (∀ x ∈ xs, ArgOk rt Comes R.Lowers R.Left Sa e x) → EprintPre rt S σ tb (message T A ps xs) m →
    Eventually (step1 Host.exe) (fun st ↦ (BackFrom m st ∧ EprintPost rt S σ tb m st.data) ∨
      IoStopSource ⟨m, Kraken.label! entryLabel⟩ V e (AtStderrCause e ⟨m, Kraken.label! entryLabel⟩) st) ⟨m, Kraken.label! entryLabel⟩

theorem ioStopSource_holds : Deployment.C12.Target.ioStopSource :=
  ⟨fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _} hS hp hpn hpd hpo hpi hpc hL σ ↦ ioStopSourceBy hS hp hpn hpd hpo hpi hpc hL σ,
    fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ hS hS0 hSa hp hC htls hplt W hM hxs E ↦
      (eprint_message hS hS0 hSa hp hC htls hplt W hM hxs E).mono fun _ h ↦ h.imp_right .inr⟩

end

#guard_axioms ioStopSource_holds

end Deployment.C12.Target
