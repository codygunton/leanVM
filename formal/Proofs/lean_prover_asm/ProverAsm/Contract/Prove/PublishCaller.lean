module

public import ProverAsm.Contract.Prove.PublishCut
public import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# What Prove's own call of `cpu::prove` gives the published run

`publish_premises`: `prove_to_cpu_prove` ends at the call of `cpu::prove` with `SharedCall` and `ProgramApart`. They give the premises of `publish_run` on the shared memory and on
the program's 216 bytes, for the shared memory's state since that call.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Model.End (HeapBlock ProgramRepr)
open ProverX64V3Clmul.Shim (ProgramApart CpuProvePre)

public section

variable [Kraken.Labels] {tb cell : BitVec 64} {off S : Nat} {σs σ : RtState} {ms m : MachineData} {H : BitVec 64 → Prop} {PR : ProgramRepr} {rt : Runtime}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}

/-- **The ready state counts the threads' steps from any later state of the same run.** -/
theorem vocab_restart (h : (readyVocab tb cell off σs ms).Sh.At σ m.dmem H) : (readyVocab tb cell off σ m).Sh.At σ m.dmem H := by
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 h
  exact vocab_iff.2 ⟨M, t, { hv with thr := ThreadsStep.refl }, hH⟩

/-- **The premises of the published run that no clause of `CpuProvePre` says**, at Prove's call of `cpu::prove`: the shared memory's state since the call, off the image's fixed
bytes and off the inputs' blocks; the program's bytes in no live block and off the result's slot. -/
theorem publish_premises (hpre : CpuProvePre PR rt S σ x program bl ρ m) (h : SharedCall PR tb cell off σs ms H S σ program bl m) (ha : ProgramApart bl m)
    (hl : ∀ q, InRange (reg m .rsi) 216 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) :
    SharedAt (readyVocab tb cell off σ m) S σ H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)] m ∧ InputsOff PR H (fun _ ↦ False) S σ program bl m ∧
      (∀ q, HeldMem σ H q → ¬ InRegions proveImage.fixed q) ∧ (∀ q, InRange (reg m .rsi) 216 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧
      ∀ q, InRange (reg m .rsi) 216 q → ¬ InRange (reg m .rdi) 296 q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hobj, -⟩ := hpre
  exact ⟨⟨vocab_restart h.shared.1, h.shared.2⟩, h.inputs, fun q hq ↦ h.off q (.inr hq), hl, fun q hq hx ↦
    Fragment.not_apart (hobj (reg m .rsi, 216) (by simp)).2.1 (hobj (reg m .rdi, 296) (by simp)).2.1 hq hx ha.res⟩

end

#guard_axioms vocab_restart
#guard_axioms publish_premises

end ProverAsm.Contract.Prove.EntryImage
