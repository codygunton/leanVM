module

public import ProverAsm.Contract.Prove.Handoff.PacketLate
public import ProverAsm.Commit.X64.Ood.Entry.FromReturn
import ProverAsm.Heavy

/-!
# The commitment from the packet at 2658

- `PacketAt.commitPre`: `CommitPre` at 2658, from the packet, the ready state there and the linked file's part (`CommitLink`);
- **`PacketAt.toCommit`**: from 2658 to 3267, where `commit_keeping` starts, with its whole precondition (`CommitPre … proveCommitLoc`) and `ood_sample`'s.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Transcript (sizesOf announced announcedBytes)
open ProverAsm.Commit.X64.Ood.Entry (OodEntry Still Lent startLoc return_commit)

public section

/-- **`CommitPre` at 2658.** `hc`, `hw`: facts of the linked file. -/
theorem PacketAt.commitPre [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat}
    {img : MemoryImage κ} {steps : Array Step} {hold freed : List (BitVec 64 × Nat)} {a : BuildArgs} {m cut m' : MachineData} {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    {w : ProverAsm.Model.Witness.Columns.StackWitness} (P : PacketAt rt S σ' tb tlsOff x pi a hold freed m cut T pool wp sc w m')
    (K : ReadyOff σ' tb (tb + addrOf workerIdDtpoffLabel) tlsOff (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem) m')
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (W : WideImage S σ tb tlsOff m) (h8 : 8 ≤ S)
    (hb : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w)
    (hfix : ∀ q, FixedByte q → m'.dmem.get? q = m.dmem.get? q) (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    CommitPre rt S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc startLoc w.q.toList m' :=
  (P.lateState K F W h8 hb hfix).commitPre (W.callImage F.runtime.1 h8 F.frame.top) hc hw

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat}
  {img : MemoryImage κ} {steps : Array Step} {hold freed : List (BitVec 64 × Nat)} {a : BuildArgs} {m cut m' : MachineData} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {k : Nat}

/-- **From 2658 to the call of `commit_keeping`** (3267), with its precondition there, or the stop of a failed allocation. -/
theorem PacketAt.toCommit (P : PacketAt rt S σ' tb tlsOff x pi a hold freed m cut T pool wp sc w m')
    (K : ReadyOff σ' tb (tb + addrOf workerIdDtpoffLabel) tlsOff (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem) m')
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (W : WideImage S σ tb tlsOff m)
    (hb : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w)
    (hfix : ∀ q, FixedByte q → m'.dmem.get? q = m.dmem.get? q) (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {Sr kd kr kf : Nat} (hd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr) (hf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hSx : ProverAsm.Statement.TranscriptTier.duplexStack + 16 ≤ S) (hSr : Sr + 96 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3267) ∧ ∃ σ3 pv,
      rspOf st.data = rspOf m' ∧ proveCommitLoc.msg st.data = proveCommitLoc.msg m' ∧
      (Still S σ' m' [] σ3 st.data ∧ ∀ q, InRegions (pv.block 1) q → Lent σ' m' [] q) ∧
      CommitPre rt S σ3 T pool wp (tb + addrOf workerIdDtpoffLabel) sc proveCommitLoc w.q.toList st.data ∧
      OodEntry S σ3 T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList
        (announced (ProverAsm.Statement.Transcript.seeded (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input)) (sizesOf m')) (announcedBytes (sizesOf m')) pv 8
        st.data) ∨ AllocStop st) ⟨m', Host.addrOf (k + 2658)⟩ := by
  have h8 : 8 ≤ S := by omega
  have h := P.commitPre K F W h8 hb hfix hc hw
  have e := P.oodStart K F W h8 hb hfix
  unfold PacketAt at P
  exact return_commit hp hd hr hf hmal hre hSx hSr h e
    P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

#guard_axioms PacketAt.commitPre
#guard_axioms PacketAt.toCommit

end ProverAsm.Contract.Prove.Handoff
