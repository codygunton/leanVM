import ProverAsm.Runtime.X64.Eprint.MainEnds
import ProverAsm.Heavy

/-!
# C12.17: a message on `stderr`

`diagnosticReturnFrame` is the corrected text; `eprint_ends` proves it.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Eprint
open ProverX64V3Clmul.DispKit (BackFrom CallThen Trace)
open ProverX64V3Clmul.Runtime.StdioEprint (code entryLabel)

/-- **No example of a state at the entry of `__eprint` (`EprintPre`) is shown.** `Runtime.Witness.C12.diagnosticReturnFrame_outer` shows the premises on the host and the library together.

**C12.17: `__eprint` in a given execution `r` returns, or it stops because a call of `write` to `stderr` failed, or it stays in such a call.** At its return the callee-saved registers are kept; memory changed only in the runtime's memory, on the stack below, in
`OS_FUNCTIONS` and, for a thread that had no id, in its id and the counter of the ids; the live blocks and the hole are as before, and `stderr` is free again (`EprintPost`). At the stop the execution has made the failed call: an error other than `EINTR` and `EBADF`, or
`0` bytes written (`StderrAt`). In the last end a `write` has no return, or `EINTR` comes for ever (`EprintStuck`).

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** The first text places no code, names no stop, and gives one fixed final state for every run. So it can not be proved. The second one took a bound on the `EINTR` results (`Retries`), which a library that gives two in a row does not have
(`no_retries_of_repeat`), and that each `write` returns.

**Weaker**: the code of `__eprint` and of the functions that write (`WriterCode`) is placed; the contracts of `write`, of `__errno_location` (`WriteCalls`) and of `__tls_get_addr` are premises, and so are those of the functions that print the message's arguments
(`ArgOk`); the entry has the message and the free lock (`EprintPre`); and the function may stop, or stay in a `write`.

**Stronger**: each execution from the entry has one of the three ends, the stop has its cause, and a thread with no id is covered too. -/
def diagnosticReturnFrame : Prop :=
  ∀ [Host] {rt : Runtime} {S S0 S1 Sa k kf ks ka ki : Nat} {σ : RtState} {tb e T A : BitVec 64} {ps : List FmtPiece} {xs : List Arg} {m : MachineData} {r : Nat → MachineState} {p : Nat},
    112 + S0 ≤ S → 112 + Sa ≤ S0 → 112 + S1 ≤ Sa → NativeRustcX64.Placed code k → WriterCode kf ks ka ki →
    TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" → Trace r → WriteCalls rt (CallThen r) (fun _ _ _ _ ↦ True) S1 e →
    Shape A ps xs → (∀ x ∈ xs, ArgOk rt (CallThen r) (fun _ _ _ _ ↦ True) (fun _ _ _ ↦ True) Sa e x) → EprintPre rt S σ tb (message T A ps xs) m →
    r p = ⟨m, Kraken.label! entryLabel⟩ →
    (∃ j, p < j ∧ BackFrom m (r j) ∧ EprintPost rt S σ tb m (r j).data) ∨ (∃ j, StderrAt r p e j) ∨ ∃ i, p ≤ i ∧ EprintStuck r e i

theorem diagnosticReturnFrame_holds : Deployment.C12.Target.diagnosticReturnFrame := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS hS0 hSa hp hC htls hplt ht W hM hxs E h0
  exact eprint_ends ht hS hS0 hSa hp hC htls hplt W hM hxs E h0

end

#guard_axioms diagnosticReturnFrame_holds

end Deployment.C12.Target
