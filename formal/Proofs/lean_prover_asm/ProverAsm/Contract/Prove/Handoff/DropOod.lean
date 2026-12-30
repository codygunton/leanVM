module

public import ProverAsm.Contract.Prove.Handoff.PastDrop
public import ProverAsm.Commit.X64.Ood.Entry.ReturnChain
import ProverAsm.Heavy

/-!
# From the state at 2658 of the actual run to the end of `ood_sample`

- `OodAt`: the end at 3748, with the commitment's state at 3267, or a stop;
- **`DropAt.toOod`**: a run from a state with `DropAt` reaches it.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Transcript (sizesOf announced announcedBytes)
open ProverAsm.Commit.X64.Ood.Entry (OodEntry OodStop Still Lent startLoc return_ood)
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Commit.X64.Keep (commitCode jobStack)

@[expose] public section

/-- **The end of `ood_sample`** (3748) of the run from the state `d` at 2658, or a stop: the commitment starts at `m3` (3267), with its precondition for the message `w.q`, and the
transcript is the one of the input `x`. -/
def OodAt [Host] (rt : Runtime) (S k : Nat) (tb : BitVec 64) (x : ProverAsm.Statement.Input) (σd : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (w : ProverAsm.Model.Witness.Columns.StackWitness) (d : MachineData) (st : MachineState) : Prop :=
  let sponge := announced (ProverAsm.Statement.Transcript.seeded (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input)) (sizesOf d)
  let proof := announcedBytes (sizesOf d)
  let cell := tb + addrOf workerIdDtpoffLabel
  (st.pc = Host.addrOf (k + 3748) ∧ ∃ σ3 m3 pv,
    (Still S σd d [] σ3 m3 ∧ ∀ q, InRegions (pv.block 1) q → Lent σd d [] q) ∧ rspOf m3 = rspOf d ∧ proveCommitLoc.msg m3 = proveCommitLoc.msg d ∧
    CommitPre rt S σ3 T pool wp cell sc proveCommitLoc w.q.toList m3 ∧ OodEntry S σ3 T pool wp cell sc w.q.toList sponge proof pv 8 m3 ∧
    OodStop rt S σ3 T pool wp cell sc w.q.toList sponge proof m3 st.data) ∨ AtStop st

end

public section

/-- **From 2658 to the end of `ood_sample`** (3748), or a stop. No premise is on the state `d` but `DropAt`. -/
theorem DropAt.toOod [Host] {rt : Runtime} {S k : Nat} {σ σd : RtState} {M : BitVec 64 → Prop} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m cut d : MachineData} {T : Nat} {pool wp : BitVec 64}
    {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} (D : DropAt rt S σ M tb tlsOff x pi hold a m cut σd T pool wp sc w d)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (R : BuildRest S σ tb tlsOff a m) (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hP : CodePlaced commitCode) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {S0 Sw : Nat}
    (hR : RuntimeContracts rt S0 Sw tb (tb + addrOf workerIdDtpoffLabel) tlsOff) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw) (hS : ProverAsm.Commit.X64.Keep.commitStack S0 ≤ S) :
    Eventually (step1 Host.exe) (OodAt rt S k tb x σd T pool wp sc w d) ⟨d, Host.addrOf (k + 2658)⟩ := by
  have h := D.late.state.commitPre (R.image.callImage F.runtime.1 D.late.state.eight F.frame.top) hc hw
  have P := D.packet
  unfold PacketAt at P
  dsimp only at P
  obtain ⟨-, -, -, -, htb, hoff, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, h0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl⟩ := P
  exact return_ood hP hp hR hbc hSw hS htb hoff h D.late.start hl D.late.image (by rw [hmsg]; exact h0)

end

#guard_axioms DropAt.toOod

end ProverAsm.Contract.Prove.Handoff
