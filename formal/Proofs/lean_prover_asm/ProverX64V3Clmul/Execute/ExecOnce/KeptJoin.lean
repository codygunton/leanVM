module

public import ProverX64V3Clmul.Execute.ExecOnce.KeptAt
public import ProverX64V3Clmul.Execute.ExecOnce.KeptDrop
import ProverAsm.Heavy

/-!
# `KeptState` and `StepBase` at the trace's drop (2658), from the run (x86-64)

- **`DropAt.exec_off_code`**: the stack and the frame are off the executor's read-only objects;
- **`DropAt.kept`**: `KeptState` at 2658 with `StepBase`, so that a later piece of the run can go on with `KeptState.step`.

The premises are clauses of `PastEnd.build`: `ExecLoaded`, the image at `cpu::prove`'s entry, and `ReadyFrom` and `BuildFrom` of `PastFrom`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {rt : Runtime} {S : Nat} {σ σd : RtState} {M : BitVec 64 → Prop} {tb : BitVec 64} {tlsOff : Nat}
  {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m cut d : MachineData}
  {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {t : Option GPowHdr}

/-- **The stack and the frame are off the executor's read-only objects** at 2658: they are bytes that the run from `cpu::prove`'s entry `m0` may write. -/
theorem DropAt.exec_off_code (D : DropAt rt S σ M tb tlsOff x pi hold a m cut σd T pool wp sc w d) (hb : BuildFrom Z σ0 m0 S σ tb M t a m) (hl : ExecLoaded Z σ0 m0 tb tlsOff) :
    ∀ q, CodeByte S d q → ¬ InRegions execOnly.readOnly q := fun q hq hx ↦ by
  have P := D.packet
  unfold PacketAt at P
  dsimp only at P
  obtain ⟨hrsp, -, hrt, -, -, -, -, -, -, -, hF, -⟩ := P
  have h1 := code_region hrt.1 D.late.state.eight hF.2.1 hq
  rw [hrsp] at h1
  exact hl.objects_off q hx (hb.code q h1)

/-- **`KeptState` at 2658**, for the memory that the process keeps there, with what the next piece needs. `hl`, `hI`: `cpu::prove`'s entry `m0`. `hr`, `hb`: the build's start `m`. -/
theorem DropAt.kept {n unit cap : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} (D : DropAt rt S σ M tb tlsOff x pi hold a m cut σd T pool wp sc w d)
    (F : Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m) (B : BuildRest S σ tb tlsOff a m) (hr : ReadyFrom Z σ0 m0 σ tb tlsOff M m) (hb : BuildFrom Z σ0 m0 S σ tb M t a m)
    (hl : ExecLoaded Z σ0 m0 tb tlsOff) (hI : CallImage proveImageAll σ0 tb tlsOff n unit R buf cap m0) :
    ∃ t', KeptState σd tb tlsOff (WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) d.dmem) t' d ∧ StepBase S tb t' σd d := by
  have P := D.packet
  unfold PacketAt at P
  dsimp only at P
  obtain ⟨-, -, -, -, htb, hoff, -, hP, hpl, -⟩ := P
  obtain ⟨t', K⟩ := KeptState.at_cut hl hI hr hb B.image D.retained D.stays D.fixed htb hoff hP hpl
  exact ⟨t', K, DropAt.base D F B K (DropAt.exec_off_code D hb hl)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.DropAt.exec_off_code
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.DropAt.kept
