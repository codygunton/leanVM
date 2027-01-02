module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.OutLay
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk
public import ProverX64V3Clmul.Pool.FinishCall.OutDrops
public import ProverX64V3Clmul.Trace.Append.Body.XDrop
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The drop of a segment worker's output, at the worker's kit (x86-64)

`outDropSpec`: the contract of `drop_glue::<(Run, Segment, Vec<Lanes>)>` in the form that the merge calls
(`OutDropSpec`, the output's blocks by `Heap`), from the drop's own (`RunVec2DropSpecH`, the blocks by the addresses it
frees); `outDrop_pre` and `outDrop_post` are the passage, for every run. `outLay_of_heap` puts the blocks in the order of the drop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Statement (AtAllocFailure)

open ProverAsm.Model.Segments (SegOut)

open ProverX64V3Clmul.DropGlue (GluePre GluePost)

open ProverX64V3Clmul.DropGlue.RunVec2 (RunVec2DropSpecH RunVec2Ok runVec2Free runVec2Reads)

open ProverX64V3Clmul.KeccakGkr (InBlocks)

open ProverX64V3Clmul.Hints (inRange_off0)

public section

/-- **The drop's precondition**: the output's blocks `bl` in the order of the drop, `bl'`. -/
theorem outDrop_pre [Kraken.Labels] {rt : Runtime} {S : Nat} {reads : BitVec 64 → Prop}
    {entries : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop} {σ : RtState} {g : SegOut} {bl : List Region}
    {m : MachineData} (h : RtPre rt S σ m ∧ CallRule m ∧ (∃ x, OutAt m.dmem (reg m .rdi) x g) ∧
      (SegWalk.Kit.workerKit reads entries).Heap m.dmem (reg m .rdi) (reg m .rdi + 288#64) (reg m .rdi + 560#64) g.1 g.2.1 g.2.2 bl ∧
      BlocksLive σ m.dmem bl ∧ Disjoint bl ∧ OutPlace σ m S bl) :
    ∃ bl', bl'.Perm bl ∧ InBlocks bl' = InRegions bl ∧ RunVec2Ok m.dmem (reg m .rdi) ∧
      GluePre rt S σ [(reg m .rdi, 584)] (runVec2Free m.dmem (reg m .rdi)) (runVec2Reads m.dmem (reg m .rdi)) bl' m := by
  obtain ⟨hrt, hdf, -, hH, hbl, hdj, hm, hw, hga, hoff, hstk⟩ := h
  have la : LiveApart σ m.dmem := hrt.2.2.1
  obtain ⟨bl', hc, hl, X, N, pcs, hd', hp, hL⟩ := outLay_of_heap (show SegWalk.Kit.HeapAt _ _ _ _ _ _ _ _ _ from hH)
  have hlv : ∀ b ∈ bl', b ∈ σ.live := fun b hb ↦ (hbl b (hp.mem_iff.1 hb)).1
  have hin : InBlocks bl' = InRegions bl := funext fun p ↦ propext
    ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hp.mem_iff.1 hb, h⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hp.mem_iff.2 hb, h⟩⟩
  have hbd : ∀ b ∈ bl', ∀ i < b.2, InRegions bl (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    ⟨b, hp.mem_iff.1 hb, inRange_off0 hi⟩
  have hnd : bl'.Nodup := hp.nodup_iff.2 (ProverX64V3Clmul.Trace.Append.Body.live_nodup (σ := { σ with live := bl }) (d := m.dmem)
    ⟨fun b hb ↦ la.1 b (hbl b hb).1, hdj.2, fun b hb ↦ la.2.2 b (hbl b hb).1⟩)
  refine ⟨bl', hp, hin, hL.ok fun b hb ↦ Nat.lt_trans (la.2.2 b (hlv b hb)).2.2.2.1 (by decide), hrt, hdf, ?_, ?_, hL.free, hnd,
    fun b hb ↦ ⟨hlv b hb, (la.2.2 b (hlv b hb)).2.2.2.2.1⟩, ?_, ?_⟩
  · rintro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨hm, hw, fun i hi ↦ have h := hoff _ (inRange_off0 hi); ⟨h.1, h.2.1⟩⟩
  · rintro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact hga
  · refine fun b hb i hi ↦ ⟨fun q hq h ↦ ?_, hstk _ (hbd b hb i hi)⟩
    rw [List.mem_singleton] at hq
    subst hq
    exact (hoff _ h).2.2 (hbd b hb i hi)
  · intro r hr
    obtain ⟨b, hb, h⟩ := hL.reads r hr
    obtain ⟨z, hz⟩ := hL.split
    exact ⟨b, hz.mem_iff.2 (by simp only [List.mem_append]; exact .inr (.inr (.inr (.inl hb)))), h⟩

/-- **The drop's postcondition**, by the output's blocks. -/
theorem outDrop_post [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {bl bl' : List Region} {m m' : MachineData} (hrt : RtPre rt S σ m)
    (hp : bl'.Perm bl) (hin : InBlocks bl' = InRegions bl) (h : GluePost rt S σ bl' m m' ∧ HoleKept m m') :
    ∃ σ', RtPostRel rt S σ σ' (InRegions bl) (InRegions bl) m m' ∧ LiveSwap σ σ' bl [] ∧ m'.df = false ∧ HoleKept m m' := by
  obtain ⟨⟨σ', hpost, hlive, hdf'⟩, hhole⟩ := h
  refine ⟨σ', hin ▸ hpost, fun b ↦ ?_, hdf', hhole⟩
  rw [hlive, ProverX64V3Clmul.Pool.FinishCall.mem_eraseAll_iff (ProverX64V3Clmul.Trace.Append.Body.live_nodup hrt.2.2.1), hp.mem_iff]
  simp

/-- **The output's drop as the merge calls it.** -/
theorem outDropSpec [Host] {rt : Runtime} {S : Nat} (hd : RunVec2DropSpecH rt S) (reads : BitVec 64 → Prop)
    (entries : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    OutDropSpec (SegWalk.Kit.workerKit reads entries) rt S := fun σ _ _ m h ↦
  let ⟨bl', hp, hin, hok, hpre⟩ := outDrop_pre h
  (hd σ bl' m ⟨hok, hpre⟩).mono fun _ ⟨hpc, hsp, hQ⟩ ↦ .inl ⟨hpc, hsp, outDrop_post h.1 hp hin hQ⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Merge.outDropSpec
