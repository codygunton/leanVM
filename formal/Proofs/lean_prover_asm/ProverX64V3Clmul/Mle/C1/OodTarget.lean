import ProverAsm.Commit.X64.Ood.Entry.Producer
import ProverAsm.Commit.X64.Ood.Named
import ProverAsm.Heavy

/-!
# C1.07: the statements of `ood_entry`, `ood_named_libc` and `entry_ood`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.C1.Target

section

open ProverAsm ProverAsm.Commit ProverAsm.Commit.X64 ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Ood.Entry
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement.TranscriptTier (VecHdr AddRootSpec AddRootPost AddRootPre addRootStack rootObserved duplexStack DuplexSpec)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack)
open LeanVM.Protocol (Digest256)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

/-- **C1.07, the entry: 3673 to 3677.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Derives OodPre from the commitment return and the assumed AddRootSpec. The code and inputs are premises."

The statement covers this. At 3677 the word at RSP+120, which `ood_sample` reads as its number of variables (`proveOodLoc.logN`), is the
commitment's `log_n` (`proveCommitLoc.logN m0`): a run that reaches 3677 with another count there, and so draws and evaluates a point of another
length, does not meet the end. The run can also end where `add_root` stops. `q` is any condition. If `add_root` stops under `q` only at a failed
allocation (C3.05 proves this for a proof shorter than `2^61` bytes), so does this run (`AllocStopIf`). At `q = False` the premise is part of
`AddRootSpec` and the end is any stop entry. -/
def ood_entry : Prop :=
  ∀ [Host] {rt : Runtime} {S Sx : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {sponge : Sponge}
    {proof : List UInt8} {pv : VecHdr} {p : BitVec 64} {m0 m1 : MachineData} {k : Nat} {q : Prop}, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    (∀ σ, SpecOrAllocIf q (Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.addRootSym)
      (AddRootPre rt Sx σ sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg))
      (AddRootPost rt Sx σ sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg))) →
    addRootStack Sx + 8 ≤ S → CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 →
    OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0 → CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1 → m1.df = false →
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3677) ∧
      AtOod rt S T pool wp cell sc msg sponge proof m0 s.data ∧ frameWord s.data 120 = proveCommitLoc.logN m0) ∨ AllocStopIf q s)
      ⟨m1, Host.addrOf (k + 3673)⟩

theorem ood_entry_eq : Deployment.C1.Target.ood_entry = type_of% @ProverAsm.Commit.X64.Ood.Entry.ood_entry_allocIf := rfl

theorem ood_entry_holds : Deployment.C1.Target.ood_entry := @ProverAsm.Commit.X64.Ood.Entry.ood_entry_allocIf

end

section

open ProverAsm ProverAsm.Commit ProverAsm.Commit.X64 ProverAsm.Commit.X64.Ood
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (duplexStack)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack evalParCalls)
open ProverAsm.Contract.Commit.MleEvalPar (ParFits)

/-- **C1.07, the sampling: 3677 to 3748.**

The row says: "From OodPre, the loaded instructions sample the point, derive the MLE arguments and append the result, or reach a stop entry."

The statement covers this, and says where a stop is (`StopIf`, `oodStage`): for a proof shorter than `2 ^ 61` bytes, few threads and sizes that
`mle_eval_par`'s assertions take (`ParFits`), in `mle_eval_par` after an allocation of `evalParCalls` failed, or at a failed allocation inside
`sample_vec` or the transcript's reserve. For these two the call that failed is not named. -/
def ood_spec_libc : Prop :=
  ∀ [Host] {k kv kx kg kh km kt kr ke kp kl kf kd kj : Nat}, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv → Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx →
    Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg → Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh →
    Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km → Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt →
    Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr → Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke →
    Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp → Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf → Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd →
    Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → ∀ {rt : Runtime} {S0 S Sr : Nat} {tb cell : BitVec 64} {off : Nat}, rt.budget ≤ S0 →
    MallocSpec rt S0 → ReallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 → TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" →
    DrainSpec rt (claimStack S0) cell off → closedStack S0 ≤ Sr → duplexStack + frameSize ≤ Sr → Sr + 8 ≤ S →
    ∀ σ T pool wp (sc : Scratches) sponge proof buf cap0 stack, sc.tbs 0 = tb → sc.off = off →
      ∀ m, OodPre rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m →
        Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
          OodPost rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m st.data) ∨
          StopIf (oodStage (failStage (evalParCalls km ke kp kf)))
            (proof.length < 2 ^ 61 ∧ FewThreads T ∧ ParFits stack.length (proveOodLoc.logN m))
            ⟨m, Host.addrOf (k + 3677)⟩ st) ⟨m, Host.addrOf (k + 3677)⟩

theorem ood_spec_libc_eq : Deployment.C1.Target.ood_spec_libc = type_of% @ProverAsm.Commit.X64.Ood.ood_named_libc := rfl

theorem ood_spec_libc_holds : Deployment.C1.Target.ood_spec_libc := @ProverAsm.Commit.X64.Ood.ood_named_libc

end

section

open ProverAsm ProverAsm.Commit ProverAsm.Commit.X64 ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Ood.Entry
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement.TranscriptTier (VecHdr AddRootSpec AddRootPost AddRootPre addRootStack rootObserved duplexStack DuplexSpec)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack evalParCalls)
open LeanVM.Protocol (Digest256)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

/-- **C1.07: 3673 to 3748.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Joins the root and sampling code to the MLE call from the assumed commitment boundary. The same committed table and the sampled point
reach the evaluator. This does not establish the boundary in a real run."

The statement covers this. The state `m` at 3677 from which `OodPost` is taken has the commitment's `log_n` as its number of variables
(`proveOodLoc.logN m = proveCommitLoc.logN m0`), so the point drawn and the value appended are those of the committed table's own length: a
run that draws a point of another length does not meet the end. The run can also stop, as `StopIf` says: for a short proof, few threads and sizes that `mle_eval_par`'s assertions take
(`ParFits`), at a named stop of `rootStage`. That is after an allocation of `evalParCalls` failed in `mle_eval_par`, or at a failed allocation inside
`add_root`, `sample_vec` or the transcript's reserve; for these three the call that failed is not named. The premise on `add_root` is C3.05's
(`add_root_stop_placed`). The contract C1.07 asks more, which is not here: the state after the commitment in a real run.

**Who gives the condition** at the real call: `ParFits` follows from `parFits_of` with `CommitSizes.logGe` (the layout's stack has at least `2 ^ 16`
words; `commitSizes_of_build` gives `CommitSizes` from the build). `FewThreads` is a fact about the machine: the system reports fewer than
`2 ^ 56` processors (`ProcessorsFew`, a premise), and `POOL`'s setup takes `T` from `TOPOLOGY`. The length of the proof is a premise here: no
theorem gives it. -/
def entry_ood : Prop :=
  ∀ [Host] {rt : Runtime} {S Sx : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {sponge : Sponge}
    {proof : List UInt8} {pv : VecHdr} {p : BitVec 64} {m0 m1 : MachineData} {k : Nat} {kv kx kg kh km kt kr ke kp kl kf kd kj : Nat},
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k → Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv →
    Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx → Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg →
    Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh → Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km →
    Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt → Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr →
    Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke → Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp →
    Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl → Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd → Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → ∀ {S0 Sr : Nat}
    {tb : BitVec 64} {off : Nat}, rt.budget ≤ S0 → MallocSpec rt S0 → ReallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 →
    TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" → DrainSpec rt (claimStack S0) cell off → closedStack S0 ≤ Sr → duplexStack + frameSize ≤ Sr →
    Sr + 8 ≤ S → sc.tbs 0 = tb → sc.off = off →
    (∀ σ, SpecOrAllocIf (proof.length < 2 ^ 61) (Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.addRootSym)
      (AddRootPre rt Sx σ sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg))
      (AddRootPost rt Sx σ sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg))) → addRootStack Sx + 8 ≤ S →
    CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 → OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0 →
    CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1 → m1.df = false →
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧ ∃ σ' lines buf cap m,
      OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m ∧
      proveOodLoc.logN m = proveCommitLoc.logN m0 ∧
      OodPost rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m s.data) ∨
      StopIf (rootStage (failStage (evalParCalls km ke kp kf)))
        (proof.length + 32 < 2 ^ 61 ∧ FewThreads T ∧ ProverAsm.Contract.Commit.MleEvalPar.ParFits msg.length (proveCommitLoc.logN m0))
        ⟨m1, Host.addrOf (k + 3673)⟩ s) ⟨m1, Host.addrOf (k + 3673)⟩

theorem entry_ood_eq : Deployment.C1.Target.entry_ood = type_of% @ProverAsm.Commit.X64.Ood.Entry.entry_ood := rfl

theorem entry_ood_holds : Deployment.C1.Target.entry_ood := @ProverAsm.Commit.X64.Ood.Entry.entry_ood

end

#guard_axioms ood_entry_eq
#guard_axioms ood_entry_holds
#guard_axioms ood_spec_libc_eq
#guard_axioms ood_spec_libc_holds
#guard_axioms entry_ood_eq
#guard_axioms entry_ood_holds

end Deployment.C1.Target
