import ProverAsm.Whir.Open.Ring.Spec
import ProverAsm.Heavy

/-!
# C10.03: the ring switch of `open_batch_mixed_whir_stacked`, entry to directive 1627

`RingSwitchToBatch` is the run from the opening's entry to the cut before the batching challenge; `Ring.to_batch` proves it. Its premise `OpenImage` (what the callees ask of the loaded image and the threads, and `OpenPre` does not
say) is the one open premise that all rows of the opening share: it is given at the call from `pcs::open`, not here.
-/

namespace Deployment.C10.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (duplexStack DuplexSpec)
open LeanVM.Protocol.Verifier (maxStackedClaims)

/-- C10.03, the ring switch: from the entry of the opening (`OpenPre`, and `OpenImage` of the loaded image), with the library's contracts and the stack for its callees, the run comes to directive `1627`, where the sixteen
challenges are drawn, the coordinate weights are at frame word `5248`, and the claim's one state (its point and slices) is in the `Vec` at frame word `232` (`AtBatch`); or it stops at a refused allocation of the opening's stage
(`openStage`, for the calls `calls` of the recursive prover's jobs). The transcript has the sponge after the sixteen challenges and the proof has no new byte. -/
def RingSwitchToBatch [Host] : Prop :=
  ∀ {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {k off : Nat},
    Placed ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code k → OpenPre rt S σ T pool wp tb cell sc a m0 → OpenImage S σ T pool wp tb cell sc a m0 → sc.tbs 0 = tb →
    a.rest.length + 1 ≤ maxStackedClaims → Contracts rt Sr tb cell off → Sr + 8 + openFrame ≤ S → duplexStack + 8 + openFrame ≤ S → DuplexSpec → ∀ calls : List LibSite,
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 1627) ∧ ∃ σ' sb pt cb ct, AtBatch rt S σ T pool wp tb cell sc a m0 σ' st.data sb pt cb ct) ∨
      StageStop (openStage k calls) ⟨m0, Host.addrOf k⟩ st) ⟨m0, Host.addrOf k⟩

theorem RingSwitchToBatch_holds [Host] : RingSwitchToBatch := fun hp hE hI htb hn hc hSr hDS hDup calls =>
  ProverAsm.Whir.Open.Ring.to_batch hp hE hI htb hn hc hSr hDS hDup calls

#guard_axioms RingSwitchToBatch_holds

end Deployment.C10.Target
