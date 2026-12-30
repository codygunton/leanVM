module

public import ProverAsm.Contract.Prove.Handoff.PacketCommit
public import ProverAsm.Commit.X64.Ood.Entry.ReturnChain
import ProverAsm.Heavy

/-!
# From the packet at 2658 to the end of `ood_sample`

**`PacketAt.toOod`**: from 2658 to 3748, or a stop.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Transcript (sizesOf announced announcedBytes)
open ProverAsm.Commit.X64.Ood.Entry (OodEntry OodStop Still Lent return_ood)
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Commit.X64.Keep (commitCode jobStack)

public section

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat}
  {img : MemoryImage κ} {steps : Array Step} {hold freed : List (BitVec 64 × Nat)} {a : BuildArgs} {m cut m' : MachineData} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {k : Nat}

/-- **From 2658 to the end of `ood_sample`** (3748), or a stop. -/
theorem PacketAt.toOod (P : PacketAt rt S σ' tb tlsOff x pi a hold freed m cut T pool wp sc w m')
    (K : ReadyOff σ' tb (tb + addrOf workerIdDtpoffLabel) tlsOff (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem) m')
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (W : WideImage S σ tb tlsOff m) (h8 : 8 ≤ S)
    (hb : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w)
    (hfix : ∀ q, FixedByte q → m'.dmem.get? q = m.dmem.get? q) (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hP : CodePlaced commitCode) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {S0 Sw : Nat}
    (hR : RuntimeContracts rt S0 Sw tb (tb + addrOf workerIdDtpoffLabel) tlsOff) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw) (hS : ProverAsm.Commit.X64.Keep.commitStack S0 ≤ S) :
    let sponge := announced (ProverAsm.Statement.Transcript.seeded (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input)) (sizesOf m')
    let proof := announcedBytes (sizesOf m')
    Eventually (step1 Host.exe) (fun s ↦ (s.pc = Host.addrOf (k + 3748) ∧ ∃ σ3 m3 pv,
      (Still S σ' m' [] σ3 m3 ∧ ∀ q, InRegions (pv.block 1) q → Lent σ' m' [] q) ∧ rspOf m3 = rspOf m' ∧ proveCommitLoc.msg m3 = proveCommitLoc.msg m' ∧
      CommitPre rt S σ3 T pool wp (tb + addrOf workerIdDtpoffLabel) sc proveCommitLoc w.q.toList m3 ∧
      OodEntry S σ3 T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList sponge proof pv 8 m3 ∧
      OodStop rt S σ3 T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList sponge proof m3 s.data) ∨ AtStop s) ⟨m', Host.addrOf (k + 2658)⟩ := by
  have h := P.commitPre K F W h8 hb hfix hc hw
  have e := P.oodStart K F W h8 hb hfix
  have hI := P.imageSource K F W h8 hb hfix
  unfold PacketAt at P
  dsimp only at P
  obtain ⟨-, -, -, -, htb, hoff, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, h0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl⟩ := P
  exact return_ood hP hp hR hbc hSw hS htb hoff h e hl hI (by rw [hmsg]; exact h0)

end

#guard_axioms PacketAt.toOod

end ProverAsm.Contract.Prove.Handoff
