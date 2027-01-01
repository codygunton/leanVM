import ProverX64V3Clmul.KeccakGkr.Prove.Segment
import ProverAsm.Transcript.X64Tier.Callees
import ProverAsm.Heavy

/-!
# C3.03: the Keccak prover's draw of the segment's challenges

`KeccakSegmentDraws` from `to_segCall` (the call is reached with no stop) and `sampleVec_spec_of_runtime` (the callee on the placed code).
-/

namespace Deployment.C9.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Transcript.X64Tier
open ProverX64V3Clmul

/-- **C3.03, the Keccak prover's draw.** In one sentence: from its entry, `Witness::prove` reaches its call of
`sample_vec` in a state that meets the call's landed precondition, and the call returns at 64 with the
segment's challenges and the transcript after them, or stops at a failed allocation.

- **Premises:** the placed code of `Witness::prove`, of `sample_vec` and of `duplex`, the runtime's
  contracts, two stack bounds, and `Witness::prove`'s entry state `Entry`, which is `ProvePre`. There is no
  premise on `sample_vec` itself.
- **Can it hold:** the number of draws is at most `5`. An instance of `ProvePre` is not shown.
- **Who gives `Entry` at the real call** is open: C9.12 takes it as a premise too. -/
def KeccakSegmentDraws [Host] : Prop :=
  ∀ (k kv kd : Nat) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) (c : KeccakGkr.Prove.Call),
    Placed KeccakGkr.WitnessProve.code k → Placed Transcript.ProverStateSampleVec.code kv →
    Placed Transcript.FiatShamirStateDuplex.code kd → RuntimeContracts c.rt S0 Sw tb cell off →
    S0 + SampleVec.frameSize ≤ c.S → duplexStack + SampleVec.frameSize ≤ c.S → KeccakGkr.Prove.Entry c →
    Eventually (step1 Host.exe) (fun call ↦
      call.pc = Kraken.label! ProverAsm.Statement.TranscriptTier.sampleVecSym ∧
      retOf call.data = Host.addrOf (k + 64) ∧ reg call.data .rsi = reg c.m0 .rdx ∧
      (reg call.data .rdx).toNat = KeccakGkr.Prove.segN c ∧
      SampleVec.CallPre c.rt c.S c.σ c.sp c.pf c.os c.h call.data ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 64) ∧ rspOf st.data = rspOf call.data + 8#64 ∧
          SampleVec.CallPost c.rt c.S c.σ c.sp c.pf c.os c.h call.data st.data) ∨ AllocStop st) call)
      ⟨c.m0, Host.addrOf k⟩

theorem KeccakSegmentDraws_holds [Host] : KeccakSegmentDraws := by
  intro k kv kd S0 Sw tb cell off c hp hpv hpd hC hS0 hSd he
  have hsv := Callees.sampleVec_spec_of_runtime hpv hpd hC hS0 hSd
  refine (KeccakGkr.Prove.to_segCall hp he).mono fun call h ↦ ⟨h.pc, h.ret, h.rsi, h.rdx, h.pre, ?_⟩
  have hrun := hsv _ _ _ _ _ _ h.pre
  rw [show (⟨call.data, Kraken.label! sampleVecSym⟩ : MachineState) = call by rw [← h.pc]] at hrun
  exact hrun.mono fun st hst ↦ hst.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1.trans h.ret, h2, h3⟩

end Deployment.C9.Target

#guard_axioms Deployment.C9.Target.KeccakSegmentDraws_holds
