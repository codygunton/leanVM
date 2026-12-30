module

public import ProverX64V3Clmul.Execute.ExecOnce.Handover
public import ProverAsm.Contract.Prove.LateStartRo
import ProverAsm.Heavy

/-!
# The commitment's precondition at 2658, for a linked file whose equal tables share an address (x86-64)

`AtCommit.commitPre`, `CommitReady.commitPre` and `RunOut.commitPre` take `CommitLink`, which is false where the linker gave two equal read-only tables one address. Here are the three with `CommitLinkRo` and `CommitPreRo`:
two tables may share bytes, and all else is as there. Each of the old ones gives the new one's conclusion (`commitPre_iff`), and `CommitLink` gives `CommitLinkRo` (`CommitLink.ro`).

**Not said**: that the commitment runs from `CommitPreRo`. Its contract `CommitSpec` has `CommitPre`. The commitment starts later, at 3267, and the way between is not here.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (OodStart itR startLoc)
open ProverAsm.Commit.X64.Keep (ImageSource)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Orch (Callees)

public section

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {H : BitVec 64 → Prop} {S k : Nat} {tb : BitVec 64} {off : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs}
  {m cut : MachineData} {σ σ1 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {st : MachineState} {κ : Nat} {img : MemoryImage κ}
  {steps : Array Step}

/-- **`CommitPreRo` at 2658**, for the stack that the model builds. `hc`, `hw`: the linked file. -/
theorem AtCommit.commitPreRo (h : AtCommit b H S k tb off x pi hold a m cut σ T pool wp sc w st) (F : ProverAsm.Contract.Prove.Handoff.Entry b.rt S σ1 tb off x pi img steps hold a m) (h8 : 8 ≤ S)
    (hc : CommitLinkRo) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    CommitPreRo b.rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc startLoc w.q.toList st.data :=
  (h.lateState F h8).commitPreRo (h.callImage h8) hc hw

end

section
variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {H : BitVec 64 → Prop} {tb : BitVec 64} {off cd S k ks ke : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {y : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
  {es : List ProverAsm.Model.Trace.Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {f : MachineState}

/-- **`CommitPreRo` at the state `f` at 2658 that `prove_run` gives**, with `ood_sample`'s start and the image there, for one runtime, pool and witness `w`, and `w` is the model's for the arguments `a`. -/
theorem CommitReady.commitPreRo [CallShape] (h : CommitReady Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 f) (hc : CommitLinkRo) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    f.pc = Host.addrOf (cd + 2658) ∧ ∃ σ T pool wp sc w, (∃ (a : BuildArgs) (chunk : Nat), RunRows x.prog ex.memory Rp.steps a ∧ 0 < chunk ∧
        ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w) ∧
      CommitPreRo b.rt (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc startLoc w.q.toList f.data ∧
      OodStart (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList f.data ∧ ImageSource (execStack b + 8) σ T (tb + addrOf workerIdDtpoffLabel) sc f.data := by
  obtain ⟨_, _, _, _, _, a, _, _, -, -, -, F, σ, T, pool, wp, sc, w, h⟩ := h
  have h8 := Nat.le_add_left 8 (execStack b)
  obtain ⟨chunk, h0, hb⟩ := h.built
  exact ⟨h.pc, σ, T, pool, wp, sc, w, ⟨a, chunk, F.rows, h0, hb⟩, h.commitPreRo F h8 hc hw, h.oodStart F h8, h.imageSource F h8⟩

/-- **A path of `prove_run` with no stop and no return with an error of the input comes to the commitment's precondition** at 2658, for some stack `msg`. That it is the one that the model builds is in
`CommitReady.commitPreRo`, not here. -/
theorem RunOut.commitPreRo [CallShape] {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop} {Lc : LayoutEnds} {C₀ : Callees (EntryTypes RunTrace Block)} {M : BitVec 64 → Prop} {t : Option Hints.GPowHdr} {L : List MachineState}
    (h : RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp L) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc (ProverX64V3Clmul.DispKit.Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q)
    (hr : ∀ q ∈ L, q.pc ≠ retOf b.m0) (hc : CommitLinkRo) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    ∃ f ∈ L, f.pc = Host.addrOf (cd + 2658) ∧ ∃ σ T pool wp sc msg, CommitPreRo b.rt (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc startLoc msg f.data := by
  cases h with
  | refused path _ back => exact absurd back.ret.1 (hr _ (path.subset (by simp)))
  | late path _ _ _ _ back => exact absurd back.ret.1 (hr _ (path.subset (by simp)))
  | stopped mem stop => exact absurd stop (hn _ mem)
  | built _ _ _ _ _ _ _ _ _ ready =>
    obtain ⟨f, hf, h⟩ := ready
    obtain ⟨hpc, σ, T, pool, wp, sc, w, -, h, -⟩ := h.commitPreRo hc hw
    exact ⟨f, hf, hpc, σ, T, pool, wp, sc, _, h⟩

end

end
end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.AtCommit.commitPreRo
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CommitReady.commitPreRo
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunOut.commitPreRo
