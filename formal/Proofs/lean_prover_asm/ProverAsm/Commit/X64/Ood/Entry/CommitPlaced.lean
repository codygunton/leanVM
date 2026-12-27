module

public import ProverAsm.Commit.X64.Ood.Entry.FromCommit
public import ProverAsm.Commit.X64.Merkle.Spec
public import ProverAsm.Commit.X64.StandardSpec
public import ProverAsm.Keccak.X64.Scalar
public import ProverX64V3Clmul.Field.Inv
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# From `commit_keeping`'s start to `ood_sample`'s stop, `new` and `standard` from their placed code

`commit_ood` takes the contracts of `MerkleBuilder::new` and `AdditiveNttF64::standard` as premises.
`commit_ood_placed` proves both: `new` (`Merkle.new_spec`) from its pinned code and `keccak_f`'s, `standard`
(`Standard.standard_spec`) from its own, `F64::inv`'s and `frobenius`'s, placed in the program, and the C
library's contracts. Of the commitment's callees only `transform` (`TransformSpecOnce InHole`) stays a premise by
contract, with what its sink
leaves open (`KeepOpen`).
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Field.Inv (invStack)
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

/-- **`commit_ood` with `new` and `standard` placed.** The C library has `S0` bytes everywhere. `new`'s call takes its
frame's 608 bytes above the larger of `S0` and `keccak_f`'s stack, which `closedStack S0` covers. `standard`'s call
takes 6648 above the larger of `S0` and `F64::inv`'s stack, and 8 for its return address: the bound `hSD`. -/
theorem commit_ood_placed {kN kK kS kI kG kF kD ka kv kx kg kh km kt kr ke kp kl kf kd kj : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpN : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kN)
    (hpK : NativeRustcX64.Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kK)
    (hpS : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code kS)
    (hpI : NativeRustcX64.Placed ProverX64V3Clmul.Field.F64Inv.code kI)
    (hpG : NativeRustcX64.Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kG)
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
    {S0 Sr St Ss : Nat} {tb : BitVec 64} {off : Nat}
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : DrainSpec rt (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hmsg : proveCommitLoc.msg m0 ≠ 0)
    (hcal : CallocSpec rt S0) (hmc : MemcpySpec S0) (hms : MemsetSpec S0) (hSD : max S0 invStack + 6656 ≤ S)
    (hSt : St + 8 ≤ S) (htr : TransformSpecOnce InHole rt St Ss cell tb off)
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
  have hi : S0 ≤ max S0 invStack := Nat.le_max_left _ _
  have hnew : ProverAsm.Contract.Commit.Merkle.NewSpec rt (608 + Merkle.Sc S0) 4 :=
    Merkle.new_spec hpN (hpN.label (j := 0) rfl) le_rfl hmal hcal (ProverAsm.Keccak.X64.Scalar.keccakF_correct hpK)
  have hstd : StandardSpec rt (6648 + max S0 invStack) :=
    Standard.standard_spec hpS le_rfl (Nat.le_max_right _ _) (hmal.up hi) (hmc.up hi) (hms.up hi)
      (ProverX64V3Clmul.Field.Inv.inv_spec hpI hpG) (hfree.up (by omega))
  exact commit_ood hp hpF hpD hpa hpv hpx hpg hph hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit hmal hrea hpma hfree htls
    hplt hdr hS0 hSd hSr htb hoff h e hmsg
    (by simp only [Merkle.Sc, ProverAsm.Statement.Keccak.keccakFStack]; omega) hnew (by omega) hstd (by omega) hmc hSt
    htr hopen

end

end

#guard_axioms commit_ood_placed

end ProverAsm.Commit.X64.Ood.Entry
