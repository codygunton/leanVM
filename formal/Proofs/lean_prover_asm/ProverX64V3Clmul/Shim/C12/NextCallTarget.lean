import ProverAsm.Witness.ThreeThreads
import ProverX64V3Clmul.Execute.ExecOnce.KeptLate
import ProverAsm.Heavy

/-!
# C12.19: the state that a call of Prove leaves, and the next call

The state between two calls is `KeptState` (`Execute/ExecOnce/LaterCall.lean`): the ready state with its memory `M`, `bounded_dlog`'s `TABLE`, the image, and the executor's read-only objects.

- `readyAfterReturnLate`: the pool's threads keep it (`KeptState.late_names`);
- `nextWarmEntryAfterLate`: after steps of the caller and of the pool's threads, in any order, the next call is legal (`KeptState.laterCalls_between`);
- `joinedAndPending`: a state with three threads that has the premises, one worker started and one not (`Witness/ThreeThreads.lean`).

**Where a return has the state.** `prove_return_kept` (`ExecOnce/PublicationEnds.lean`): from any return of `cpu::prove`, with a proof or with an error, Prove returns with it (`LateKept`). **Open**: that
`cpu::prove` itself returns with a proof and with its part (`CpuSharedRet`). `RetainedFromOf.kept` (`ExecOnce/KeptAt.lean`) has the state up to directive 2658 of `prove_execution`; what follows is the commitment
and the proof.

**Not covered**: a call from another thread, and a call of Execute before or after.
-/

namespace Deployment.C12.Target

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions Scratches)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

/-- **What the pool's threads write between two calls keeps the state**, with the same dispatcher, pool, scratches, memory `M` and bytes of `TABLE`. Two threads or more: with
one thread there is no such writer.

The text was corrected on 1 January 2027. The old text spoke of the ready state for any image and any memory `M`. It was false: `M` could hold a byte that is not data memory, and a late worker's
runtime memory can grow by that byte. `KeptState` has `M` in data memory (`map`). It also has the clauses that the old text took beside it. It is for Prove's image only. -/
def readyAfterReturnLate [Host] (rt : Runtime) (σ σ' : RtState) (tb pool wp : BitVec 64) (off T : Nat) (sc : Scratches)
    (M : BitVec 64 → Prop) (t : Option GPowHdr) (mr m : MachineData) : Prop :=
  KeptState σ tb off M t mr → RtAt rt σ mr.dmem → LinkOk proveImageAll →
  (∀ r ∈ execOnly.readOnly, ∀ w ∈ proveImage.writable ++ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q) →
  2 ≤ T → PoolNames σ tb (tb + addrOf workerIdDtpoffLabel) off M mr.dmem T pool wp sc →
  Late rt T wp sc.tbs σ mr.dmem σ' m.dmem →
  ∃ t', KeptState σ' tb off M t' m ∧ RtAt rt σ' m.dmem ∧ (∀ q, TableMem t' q ↔ TableMem t q) ∧
    PoolNames σ' tb (tb + addrOf workerIdDtpoffLabel) off M m.dmem T pool wp sc

theorem readyAfterReturnLate_holds [Host] (rt : Runtime) (σ σ' : RtState) (tb pool wp : BitVec 64) (off T : Nat) (sc : Scratches) (M : BitVec 64 → Prop) (t : Option GPowHdr)
    (mr m : MachineData) : readyAfterReturnLate rt σ σ' tb pool wp off T sc M t mr m :=
  fun h hr hlk hx h2 N hl ↦ h.late_names hr hlk hx h2 N hl

/-- **The next call of Prove is legal** after steps of the caller and of the pool's threads in any order (`Between`), from the return `mr` of the call `b` to the entry of the call `b'`.
The caller may allocate, free and build its objects while a worker starts. `I`, `hxo`: the premises of `b`, for the linked file's facts. The new objects are off the bytes that the process keeps at
the new entry.

The text was corrected on 1 January 2027. The old text had the ready state AFTER the workers' writes as a premise, and then equal bytes up to the entry, the runtime's own included. So no worker
could start while the caller built its objects, and the caller could not call `malloc`. The conclusion is now the premises of Prove's own theorem (`LegalCall`, `ExecOnlyAt`). -/
def nextWarmEntryAfterLate [Host] (b b' : ProverX64V3Clmul.Shim.Ctx) (x x' : ProverAsm.Statement.Input) (σ : RtState)
    (tb : BitVec 64) (off : Nat) (M0 M R R' : BitVec 64 → Prop) (t0 t : Option GPowHdr) (mr : MachineData) : Prop :=
  LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M0 t0 →
  ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 →
  KeptState σ tb off M t mr → RtAt b.rt σ mr.dmem →
  Between b.rt tb off M σ mr b'.σ₀ b'.m0 → b'.rt = b.rt →
  Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b'.k → CallerInput b' x' R' →
  (∀ t', KeptState b'.σ₀ tb off M t' b'.m0 → ∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 R' b'.buf b'.cap b'.m0 q →
    ¬ KeptByte b'.σ₀ tb M t' q ∧ ¬ InRegions execOnly.readOnly q) →
  ∃ t', LegalCall b' x' (InMem R' b'.m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off M t' ∧
    ExecOnlyAt b'.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 (InMem R' b'.m0.dmem) b'.buf b'.cap b'.m0 ∧
    ∀ q, M q → ¬ InRegions execOnly.readOnly q

theorem nextWarmEntryAfterLate_holds [Host] (b b' : ProverX64V3Clmul.Shim.Ctx) (x x' : ProverAsm.Statement.Input) (σ : RtState) (tb : BitVec 64) (off : Nat)
    (M0 M R R' : BitVec 64 → Prop) (t0 t : Option GPowHdr) (mr : MachineData) : nextWarmEntryAfterLate b b' x x' σ tb off M0 M R R' t0 t mr := by
  intro I hxo h hr B hrt hp C hobj
  obtain ⟨t', K, L⟩ := h.laterCalls_between hr I hxo B
  obtain ⟨t'', -, r⟩ := h.between hr I.image.link hxo.off B
  exact L b' x' R' hrt (K.here r) hp C (hobj t' K)

/-- **Three threads: worker 1 has started, worker 2 has not, and it starts between the calls.** A state with the premises of `readyAfterReturnLate` and a late step that changes worker
2's `Once` word from INCOMPLETE to COMPLETE. It shows only that the premises hold together. It says nothing of a real run. -/
def joinedAndPending : Prop :=
  ∃ (_ : Host) (rt : Runtime) (σ σ' : RtState) (tb pool wp : BitVec 64) (off : Nat) (sc : Scratches)
    (M : BitVec 64 → Prop) (t : Option GPowHdr) (mr m : MachineData),
    KeptState σ tb off M t mr ∧ RtAt rt σ mr.dmem ∧ LinkOk proveImageAll ∧
    (∀ r ∈ execOnly.readOnly, ∀ w ∈ proveImage.writable ++ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q) ∧
    PoolNames σ tb (tb + addrOf workerIdDtpoffLabel) off M mr.dmem 3 pool wp sc ∧
    WordAt mr.dmem (onceAddr wp 1) 4 0 ∧ WordAt mr.dmem (onceAddr wp 2) 4 3 ∧
    Late rt 3 wp sc.tbs σ mr.dmem σ' m.dmem ∧ WordAt m.dmem (onceAddr wp 2) 4 0

theorem joinedAndPending_holds : joinedAndPending := by
  obtain ⟨h, rt, σ, σ', tb, pool, wp, off, sc, M, mr, m, K⟩ := ProverAsm.Witness.ThreeThreads.three_witness
  exact ⟨h, rt, σ, σ', tb, pool, wp, off, sc, M, none, mr, m, K⟩

#guard_axioms readyAfterReturnLate_holds
#guard_axioms nextWarmEntryAfterLate_holds
#guard_axioms joinedAndPending_holds

end Deployment.C12.Target
