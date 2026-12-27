module

public import ProverAsm.Commit.X64.Keep.PubStart
public import ProverAsm.Commit.X64.Keep.FinishPlaced
public import ProverAsm.Commit.X64.Ood.Entry.Placed
import ProverAsm.Heavy

/-!
# From `commit_keeping`'s start to `ood_sample`'s stop

`commit_ood`: the run of `commit_keeping` (3267 to 3673, `keep_start`) and then `entry_ood_placed` (3673 to 3748). What
the second needs of the state at 3673, `CommitPost` and the clear direction flag, is the first's end: `finish` returns
with the flag clear (`finishSpecF_placed`) and nothing after it changes it. All premises on memory speak of 3267:
`CommitPre`, `OodEntry`, a message not at the null address, and what the commitment's proof leaves open there
(`KeepOpen`).

Of the commitment's callees `finish` and its drop come from their placed code. `MerkleBuilder::new` (`NewSpec`),
`AdditiveNttF64::standard` (`StandardSpec`) and `transform` (`TransformSpecOnce InHole`) stay premises by contract.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle (NewSpec)
open ProverAsm.Contract.Commit (TransformSpecOnce)
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement.TranscriptTier (VecHdr rootObserved duplexStack)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack closed_budget)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
  {m0 : MachineData} {k : Nat}

/-- **`prove_execution` from the commitment's start to `ood_sample`'s stop** (3267 to 3748), or a stop entry, at the
batch width `4`. `malloc`, `realloc` and `free` have `S0` bytes everywhere; `finish`'s call takes `S0 + 72`, which
`closedStack S0 + 8` covers. -/
theorem commit_ood {kF kD ka kv kx kg kh km kt kr ke kp kl kf kd kj : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpF : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kF)
    (hpD : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code kD)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code ka)
    (hpv : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpx : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg)
    (hph : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    (hpm : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    {S0 Sr Sn Sd Sm St Ss : Nat} {tb : BitVec 64} {off : Nat}
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : DrainSpec rt (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hmsg : proveCommitLoc.msg m0 ≠ 0)
    (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn 4) (hSD : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hSt : St + 8 ≤ S) (htr : TransformSpecOnce InHole rt St Ss cell tb off)
    (hopen : Keep.KeepOpen rt S Ss 4 σ0 T pool wp cell sc msg m0) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧ ∃ σ' lines buf cap m,
      OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg))
        (proof ++ LeanVM.Protocol.KeccakHash.digestBytes (commitRoot m0 msg)) buf cap msg m ∧
      OodPost rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg))
        (proof ++ LeanVM.Protocol.KeccakHash.digestBytes (commitRoot m0 msg)) buf cap msg m s.data) ∨
      AtStop s) ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hb : closedStack S0 = max S0 24 + 2024 := (closed_budget S0).2.2.2.2.2.2.2
  refine (Keep.keep_start hp hSn hnew hSD hstd (by omega) hmal (by omega) hfree hSm hmc (by omega)
    (Keep.finishSpecF_placed hpF hpD hrea hfree) hSt htr (by decide) (by decide) htb hoff h
    (.of_ood h (by omega) e hmsg) hopen).bind fun s hs => ?_
  rcases hs with ⟨hpc, hq, hdf⟩ | hs
  swap
  · exact .done _ (.inr hs)
  obtain ⟨m1, pc⟩ := s
  simp only at hpc
  subst hpc
  exact entry_ood_placed hp hpa hpv hpx hpg hph hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit hmal hrea hpma hfree htls hplt
    hdr hS0 hSd hSr htb hoff h e hq hdf

end

end

#guard_axioms commit_ood

end ProverAsm.Commit.X64.Ood.Entry
