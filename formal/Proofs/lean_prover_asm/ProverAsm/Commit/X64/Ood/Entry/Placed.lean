module

public import ProverAsm.Commit.X64.Ood.Entry.Producer
public import ProverAsm.Transcript.X64Tier.AddRoot.Placed
import ProverAsm.Heavy

/-!
# From `commit_keeping`'s stop to `ood_sample`'s, `add_root` from its placed code

`entry_ood` takes `add_root`'s contract as a premise. `entry_ood_placed` proves it from the pinned code of `add_root`,
placed in the program, and what `entry_ood` already takes for `ood_sample`: the placements of `duplex`,
`do_reserve_and_handle` and `finish_grow`, and the contracts of `malloc` and `realloc`. The stack that `ood_sample`'s
callees have is enough for `add_root`'s call, so no bound is added.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement.TranscriptTier (VecHdr rootObserved duplexStack)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack closed_budget)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
  {m0 m1 : MachineData} {k : Nat}

/-- **`entry_ood` with `add_root` placed** (at `ka`) in place of its contract: `add_root` gets `S0 + 80` bytes for its
reserve (48 and `finish_grow`'s 32 above the allocator's `S0`), and its call, 80 bytes of its own and the return
address above that or `duplex`'s stack, fits in the `closedStack S0 + 8` bytes that `ood_sample`'s callees have. -/
theorem entry_ood_placed {ka kv kx kg kh km kt kr ke kp kl kf kd kj : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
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
    {S0 Sr : Nat} {tb : BitVec 64} {off : Nat}
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : DrainSpec rt (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1) (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧ ∃ σ' lines buf cap m,
      OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m ∧
      OodPost rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m s.data) ∨
      AtStop s) ⟨m1, Host.addrOf (k + 3673)⟩ := by
  have hb : closedStack S0 = max S0 24 + 2024 := (closed_budget S0).2.2.2.2.2.2.2
  exact entry_ood (Sx := S0 + 80) hp hpv hpx hpg hph hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit hmal hrea hpma hfree htls
    hplt hdr hS0 hSd hSr htb hoff
    (ProverAsm.Transcript.X64Tier.AddRoot.add_root_spec_placed hpa hpx hpg hph hmal hrea le_rfl)
    (by simp only [ProverAsm.Statement.TranscriptTier.addRootStack, duplexStack]; omega) h e hq hdf

end

end

#guard_axioms entry_ood_placed

end ProverAsm.Commit.X64.Ood.Entry
