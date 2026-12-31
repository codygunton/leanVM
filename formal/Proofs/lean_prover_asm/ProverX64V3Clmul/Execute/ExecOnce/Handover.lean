module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
public import ProverAsm.Contract.Prove.Handoff.PacketLate
import ProverAsm.Contract.Prove.LeftBuild
import ProverAsm.Heavy

/-!
# From the end of the trace's drop to the commitment: the state at 2658 has its precondition (x86-64)

`AtCommit` is what a run of Prove has at 2658. Here are, from it and from the build's start (`Handoff.Entry`), the facts that the commitment and `ood_sample` take:

- `AtCommit.lateState`: `LateState`, all that the state gives, with no premise on the linked file;
- `AtCommit.oodStart`, `AtCommit.imageSource`: `ood_sample`'s start and the image as the commitment's callees read it;
- **`AtCommit.commitPre`**: `CommitPre`, with the linked file's part as premises (`CommitLink` and the end of a vtable);
- **`CommitReady.commitPre`**, `RunOut.commitPre`: so a path of `prove_run` that is not at a stop and has no error of the input has a state at 2658 with `CommitPre`.
  `CommitReady.commitPre` has it for the stack that the model builds; `RunOut.commitPre` only for some stack `msg`;

**The premise `CommitLink` is false for a file whose linker gave two equal tables one address** (`commitLink_not`), and `CommitPre` is false there for every state (`commitPre_not`). Then the theorems with
`CommitLink` say nothing. `lateState`, `oodStart` and `imageSource` do not have it.

The commitment starts later, at 3267 (`proveCommitLoc`). `startLoc` is its place of the arguments at 2658. The way between is not here.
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

/-- The image at 2658, as the lemmas on the commitment take it. -/
theorem AtCommit.callImage (h : AtCommit b H S k tb off x pi hold a m cut σ T pool wp sc w st) (h8 : 8 ≤ S) :
    CallImage proveImageAll σ tb off 0 0 (fun _ ↦ False) 0 0 (imageM st.data) := by
  have P := h.packet
  unfold PacketAt at P
  exact h.image.callImage P.2.2.1.1 h8 P.2.2.2.2.2.2.2.2.2.2.1.2.1

/-- **What the commitment and `ood_sample` need of the state at 2658.** `F`: the build's start, for the rate and the sizes. -/
theorem AtCommit.lateState (h : AtCommit b H S k tb off x pi hold a m cut σ T pool wp sc w st) (F : ProverAsm.Contract.Prove.Handoff.Entry b.rt S σ1 tb off x pi img steps hold a m) (h8 : 8 ≤ S) :
    LateState b.rt (imageM st.data) S σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList w.q.toList.length st.data := by
  have P := h.packet
  have K := h.ready
  have W := h.image
  unfold PacketAt at P
  dsimp only at P
  obtain ⟨hrsp, hdf, hrt, -, htb, hoff, -, hP, hpl, -, hF, hit, -, -, -, hhole, -, -, -, -, -, hmsg, -, hblk, -, hstk, -, hlate, hlen, hcap, hks, -, hmu, hlanes, hlive, -,
    hslots, -, -, -⟩ := P
  -- the image and the thread's variables are off the stack and the frame
  have hcode : ∀ q, InRegions (imageList tb) q → ¬ scratchRet st.data S q ∧ ¬ Fragment.InFrag st.data 2888 q := fun q hq ↦ by
    have key : ¬ (scratchRet st.data S q ∨ Fragment.InFrag st.data 2888 q) := fun hx ↦
      W.imageOffFrame q hq ⟨_, List.mem_singleton_self _, code_region hrt.1 h8 hF.2.1 hx⟩
    exact ⟨fun hx ↦ key (.inl hx), fun hx ↦ key (.inr hx)⟩
  have hT : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h⟩ := hP.1.1
    exact h
  have h136 : frameWord st.data 136 = x.rho := by
    show wordOf st.data.dmem (rspOf st.data + BitVec.ofNat 64 136) 8 = _
    rw [hrsp, ← F.rate.1]
    exact (hslots (frameAt m 136, 8, (reg m .r13).toNat) (by simp [proveBuildLoc])).2
  have hblk' : (proveCommitLoc.msg st.data, 8 * w.q.toList.length) ∈ σ.live := by rw [hmsg, hcap]; exact hblk
  exact {
    rt := hrt
    eight := h8
    df := hdf
    align := by rw [hrsp]; exact F.align
    ready := hP
    frame := hF
    image := {
      same := fun _ _ ↦ rfl
      heap := fun q ⟨r, hr, hq⟩ ↦ (K.image r (List.mem_append_left _ (List.mem_append_left _ hr))).2 q hq
      stack := fun q ⟨r, hr, hq⟩ ↦
        have h := hcode q ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩
        ⟨fun hx ↦ h.1 (inRange_le hx (Nat.le_add_right _ _)), h.2⟩
      workers := fun i hi q ht ⟨r, hr, hq⟩ ↦ (K.safe q (.inl (ht.elim (fun h ↦ .inr (.inl (cell_regions hi h))) fun h ↦ .inr (.inr (.inl ⟨i, hi, h⟩))))).2.2
        ⟨r, List.mem_append_left _ hr, hq⟩ }
    hole := hhole
    inTask := by rw [htb]; exact hit
    itOk := inTask_regOk K W.link W.loader.scratch hP hpl htb hoff fun q hq ↦
      hcode q ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, proveImageAll_statics.inTask, rfl⟩), hq⟩
    live := hlive
    rate := by rw [h136]; exact F.rate.2
    sizes := commitSizes_of_packet F h.built hlen hmu hlanes
    ks := by rw [hmsg]; exact hks
    capLe := Nat.le_refl _
    block := hblk'
    off := fun q hq ↦ by
      have hq' := hq
      rw [hmsg, hcap] at hq'
      refine ⟨Fragment.not_scratchRet_of_offStack hrt.1 hstk hq', not_shared_of hP (hlate q hq').1 (fun hx ↦ ?_) (fun ⟨l, hl, hx⟩ ↦ ?_),
        fun ⟨r, hr, hx⟩ ↦ (hlate q hq').2 ⟨r, List.mem_append_left _ hr, hx⟩⟩
      · rw [← htb] at hx
        exact tls_not_live hP hT (.inr (.inl hx)) hblk hq'
      · exact ((K.image _ (static_image (proveImageAll_statics.statics l hl))).2 q hx).2 _ hblk hq' }

/-- **`ood_sample`'s start at 2658.** -/
theorem AtCommit.oodStart (h : AtCommit b H S k tb off x pi hold a m cut σ T pool wp sc w st) (F : ProverAsm.Contract.Prove.Handoff.Entry b.rt S σ1 tb off x pi img steps hold a m) (h8 : 8 ≤ S) :
    OodStart S σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList st.data := by
  have P := h.packet
  unfold PacketAt at P
  exact (h.lateState F h8).oodStart (h.callImage h8) P.2.2.2.2.1

/-- **The image at 2658 as the commitment's callees read it.** -/
theorem AtCommit.imageSource (h : AtCommit b H S k tb off x pi hold a m cut σ T pool wp sc w st) (F : ProverAsm.Contract.Prove.Handoff.Entry b.rt S σ1 tb off x pi img steps hold a m) (h8 : 8 ≤ S) :
    ImageSource S σ T (tb + addrOf workerIdDtpoffLabel) sc st.data := by
  have P := h.packet
  unfold PacketAt at P
  exact imageSource_of_held (h.callImage h8) (h.lateState F h8).image P.2.2.2.2.1 P.2.2.2.2.2.1 rfl

/-- **`CommitPre` at 2658**, for the stack that the model builds. `hc`, `hw`: the linked file. -/
theorem AtCommit.commitPre (h : AtCommit b H S k tb off x pi hold a m cut σ T pool wp sc w st) (F : ProverAsm.Contract.Prove.Handoff.Entry b.rt S σ1 tb off x pi img steps hold a m) (h8 : 8 ≤ S)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    CommitPre b.rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc startLoc w.q.toList st.data :=
  (h.lateState F h8).commitPre (h.callImage h8) hc hw

end

section
variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {H : BitVec 64 → Prop} {tb : BitVec 64} {off cd S k ks ke : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {y : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
  {es : List ProverAsm.Model.Trace.Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {f : MachineState}

/-- **`CommitPre` at the state `f` at 2658 that `prove_run` gives**, with `ood_sample`'s start and the image there, for one runtime, pool and witness `w`, and `w` is the model's for the arguments `a`. -/
theorem CommitReady.commitPre_on [CallShape] (h : CommitReady Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 f) (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    f.pc = Host.addrOf (cd + 2658) ∧ ∃ σ T pool wp sc w, (∃ (a : BuildArgs) (chunk : Nat), RunRows x.prog ex.memory Rp.steps a ∧ 0 < chunk ∧
        ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w) ∧
      CommitPre b.rt (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc startLoc w.q.toList f.data ∧
      OodStart (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList f.data ∧ ImageSource (execStack b + 8) σ T (tb + addrOf workerIdDtpoffLabel) sc f.data := by
  obtain ⟨_, _, _, _, _, a, _, _, -, -, -, F, σ, T, pool, wp, sc, w, h⟩ := h
  have h8 := Nat.le_add_left 8 (execStack b)
  obtain ⟨chunk, h0, hb⟩ := h.built
  exact ⟨h.pc, σ, T, pool, wp, sc, w, ⟨a, chunk, F.rows, h0, hb⟩, h.commitPre F h8 hc hw, h.oodStart F h8, h.imageSource F h8⟩

/-- **`commitPre_on` for the C entry's program** (`shimRepr`). -/
theorem CommitReady.commitPre (h : CommitReady Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 f) (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    f.pc = Host.addrOf (cd + 2658) ∧ ∃ σ T pool wp sc w, (∃ (a : BuildArgs) (chunk : Nat), RunRows x.prog ex.memory Rp.steps a ∧ 0 < chunk ∧
        ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w) ∧
      CommitPre b.rt (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc startLoc w.q.toList f.data ∧
      OodStart (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList f.data ∧ ImageSource (execStack b + 8) σ T (tb + addrOf workerIdDtpoffLabel) sc f.data :=
  CommitReady.commitPre_on h hc hw

/-- **A path of `prove_run` with no stop and no return with an error of the input comes to the commitment's precondition** at 2658, for some stack `msg`. That it is the one that the model builds is in
`CommitReady.commitPre_on`, not here. -/
theorem RunOut.commitPre_on [CallShape] {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop} {Lc : LayoutEnds} {C₀ : Callees (EntryTypes RunTrace Block)} {M : BitVec 64 → Prop} {t : Option Hints.GPowHdr} {L : List MachineState}
    (h : RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp L) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc (ProverX64V3Clmul.DispKit.Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q)
    (hr : ∀ q ∈ L, q.pc ≠ retOf b.m0) (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    ∃ f ∈ L, f.pc = Host.addrOf (cd + 2658) ∧ ∃ σ T pool wp sc msg, CommitPre b.rt (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc startLoc msg f.data := by
  cases h with
  | refused path _ back => exact absurd back.ret.1 (hr _ (path.subset (by simp)))
  | late path _ _ _ _ back => exact absurd back.ret.1 (hr _ (path.subset (by simp)))
  | stopped mem stop => exact absurd stop (hn _ mem)
  | built _ _ _ _ _ _ _ _ _ ready =>
    obtain ⟨f, hf, h⟩ := ready
    obtain ⟨hpc, σ, T, pool, wp, sc, w, -, h, -⟩ := h.commitPre_on hc hw
    exact ⟨f, hf, hpc, σ, T, pool, wp, sc, _, h⟩

/-- **`commitPre_on` for the C entry's program** (`shimRepr`). -/
theorem RunOut.commitPre {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop} {Lc : LayoutEnds} {C₀ : Callees (EntryTypes RunTrace Block)} {M : BitVec 64 → Prop} {t : Option Hints.GPowHdr} {L : List MachineState}
    (h : RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp L) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc (ProverX64V3Clmul.DispKit.Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q)
    (hr : ∀ q ∈ L, q.pc ≠ retOf b.m0) (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    ∃ f ∈ L, f.pc = Host.addrOf (cd + 2658) ∧ ∃ σ T pool wp sc msg, CommitPre b.rt (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc startLoc msg f.data :=
  RunOut.commitPre_on h hn hr hc hw

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.AtCommit.lateState
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.AtCommit.oodStart
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.AtCommit.imageSource
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CommitReady.commitPre
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunOut.commitPre
