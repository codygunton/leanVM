module

public import ProverX64V3Clmul.Execute.ExecOnce.AfterError
import all ProverAsm.Contract.Prove.FirstCall
import ProverAsm.Heavy

/-!
# On what conditions a later call is legal, from a state that the process keeps (x86-64)

**`LaterCalls`**: what a return of Prove owes to the calls after it. **`KeptState.laterCalls`**: `KeptState` gives it, with the runtime's facts at that state and the premises of the call before (for the linked
file's facts only).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **A later call of Prove is legal on these conditions**, from a return at `m` with the runtime at `σ`, the memory `M` that the process keeps and `TABLE`'s blocks `t`. After the caller's own steps (`CallerKeeps`) each new
call `b'` of this thread has the premises `LegalCall`, `ExecOnlyAt` and `hMx` of `prove_run`, if the caller gives its own part: Prove's code at `b'.k`, `CallerInput`, and its objects off the
bytes that the process keeps and off the executor's read-only objects. -/
def LaterCalls [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (σ : RtState) (M : BitVec 64 → Prop) (t : Option Hints.GPowHdr) (m : MachineData) : Prop :=
  ∀ (b' : ProverX64V3Clmul.Shim.Ctx) (x' : ProverAsm.Statement.Input) (R' : BitVec 64 → Prop), b'.rt = b.rt → CallerKeeps b.rt σ tb M t m b'.σ₀ b'.m0 →
    Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b'.k → CallerInput b' x' R' →
    (∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 R' b'.buf b'.cap b'.m0 q → ¬ KeptByte σ tb M t q ∧ ¬ InRegions execOnly.readOnly q) →
    ∃ t', LegalCall b' x' (InMem R' b'.m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off M t' ∧
      ExecOnlyAt b'.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 (InMem R' b'.m0.dmem) b'.buf b'.cap b'.m0 ∧ ∀ q, M q → ¬ InRegions execOnly.readOnly q

end

public section

/-- **After a return with `KeptState` a later call is legal on the conditions of `LaterCalls`.** `I`, `hxo`: the premises of the call that returned. -/
theorem KeptState.laterCalls [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M M' : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} {t t' : Option Hints.GPowHdr} {σ : RtState} {m : MachineData}
    (h : KeptState σ tb off M' t' m) (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hla : LiveApart σ m.dmem) (hg : GotSlots σ m.dmem) : LaterCalls b tb off σ M' t' m := fun b' x' R' hrt k hp C hobj ↦ by
  obtain ⟨t'', hK, hs⟩ := h.keep hla hg k
  exact ⟨t'', I.later hK hp (C.toProve (hrt ▸ k.rt) k.hole) fun q hq hx ↦ (hobj q hq).1 (hs q hx), hK.execOnlyAt hxo fun q hq ↦ (hobj q (hq.imp_left And.left)).2, hK.mem_off⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.laterCalls
