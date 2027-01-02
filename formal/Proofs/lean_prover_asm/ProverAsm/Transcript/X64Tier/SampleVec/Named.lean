module

public import ProverAsm.Transcript.X64Tier.SampleVec.Run
public import ProverAsm.Runtime.X64.CommitStage
import ProverAsm.Contract.Commit.RoomNamed
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# `sample_vec`, its stop with the allocation that failed

`sampleVec_named`: `sample_vec` at a call site returns, or the run is at `raw_vec::handle_error` after its `malloc`, for the `Vec` of the challenges, answered null
(`sampleStage`).
-/

namespace ProverAsm.Transcript.X64Tier.SampleVec

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Contract.Commit.Room (Weaker mallocVia_from)
open ProverX64V3Clmul.Transcript.ProverStateSampleVec

public section

/-- **The stage of `sample_vec`** at the placement `kv`: its `malloc`, before a `raw_vec::handle_error`. -/
@[expose] def sampleStage [Host] (kv : Nat) : Stage := allocStage kv [("malloc", 21)]

/-- **`sample_vec` at a call site**: it returns as `CallPost`, or its `malloc` answered null in the run from the call, and the run is at `raw_vec::handle_error`. -/
theorem sampleVec_named [Host] {kv : Nat} (hp : Placed code kv) {rt : Runtime} {Sm N : Nat} (hmal : MallocSpec rt Sm) (hD : DuplexSpec) (hSm : Sm + frameSize ≤ N)
    (hND : duplexStack + frameSize ≤ N) {σ : RtState} {sp : Sponge} {pf : List UInt8} {os : List (List UInt8)} {ph : PsHeap} (m : MachineData)
    (h : CallPre rt N σ sp pf os ph m) : Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ CallPost rt N σ sp pf os ph m st.data) ∨
        StageStop (sampleStage kv) ⟨m, Kraken.label! sampleVecSym⟩ st) ⟨m, Kraken.label! sampleVecSym⟩ :=
  (eventually_reaches (sampleVec_runVia .rfl hp (fun hn ↦ mallocVia_from ⟨m, Kraken.label! sampleVecSym⟩ hmal (by omega)) hD hSm hND h)).mono
    fun s ⟨hs, hr⟩ ↦ hs.imp_right fun hs ↦ by
      rcases hs with ⟨r, hpc, hN, hrs, hf⟩ | hs
      · refine hN.stop ?_ hrs hf
        rw [hpc]
        exact List.mem_singleton_self _
      · exact absurd hr hs

end

#guard_axioms sampleVec_named

end ProverAsm.Transcript.X64Tier.SampleVec
