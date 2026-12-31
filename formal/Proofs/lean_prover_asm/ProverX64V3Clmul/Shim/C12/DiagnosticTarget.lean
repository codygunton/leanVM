import ProverAsm.Runtime.X64.Eprint.MainEnds
import ProverAsm.Heavy

/-!
# C12.17: a message on `stderr`

`diagnosticReturnFrame` is the corrected text; `eprint_message` proves it.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Eprint
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Runtime.StdioEprint (code entryLabel)

/-- **No example of a state at the entry of `__eprint` (`EprintPre`) is shown.** `Runtime.Witness.C12.diagnosticReturnFrame_outer` shows the premises on the host and the library together.

**C12.17: `__eprint` returns, or it stops because a call of `write` to `stderr` failed.** At its return the callee-saved registers are kept; memory changed only in the runtime's memory, on the stack below, in `OS_FUNCTIONS` and, for a thread that had no id, in its
id and the counter of the ids; the live blocks and the hole are as before, and `stderr` is free again (`EprintPost`). At the stop a run from the entry to it has the failed call: an error other than `EINTR` and `EBADF`, or `0` bytes written (`AtStderrCause`).

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** The first text places no code, names no stop, and gives one fixed final state for every run. So it can not be proved.

**Weaker**: the code of `__eprint` and of the functions that write (`WriterCode`) is placed; the contracts of `write`, of `__errno_location` (`WriteCalls`) and of `__tls_get_addr` are premises, and so are those of the functions that print the message's arguments
(`ArgOk`); the entry has the message and the free lock (`EprintPre`); and the function may stop. The contract of `write` has that the call returns: a write that never returns is not covered here (`eprint_ends` names it).

**Stronger**: from the entry each run ends at the return or at the stop, the stop has its cause, and a thread with no id is covered too. -/
def diagnosticReturnFrame : Prop :=
  ∀ [Host] {rt : Runtime} {S S0 S1 Sa k kf ks ka ki : Nat} {σ : RtState} {tb e T A : BitVec 64} {ps : List FmtPiece} {xs : List Arg} {m : MachineData} {R : Retries rt},
    112 + S0 ≤ S → 112 + Sa ≤ S0 → 112 + S1 ≤ Sa → NativeRustcX64.Placed code k → WriterCode kf ks ka ki →
    TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" → WriteCalls rt Comes R.Lowers S1 e →
    Shape A ps xs → (∀ x ∈ xs, ArgOk rt Comes R.Lowers R.Left Sa e x) → EprintPre rt S σ tb (message T A ps xs) m →
    Eventually (step1 Host.exe) (fun st ↦ (BackFrom m st ∧ EprintPost rt S σ tb m st.data) ∨
      AtStderrCause e ⟨m, Kraken.label! entryLabel⟩ st) ⟨m, Kraken.label! entryLabel⟩

theorem diagnosticReturnFrame_holds : Deployment.C12.Target.diagnosticReturnFrame := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS hS0 hSa hp hC htls hplt W hM hxs E
  exact eprint_message hS hS0 hSa hp hC htls hplt W hM hxs E

end

#guard_axioms diagnosticReturnFrame_holds

end Deployment.C12.Target
