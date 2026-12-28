module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.OutLay
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk
public import ProverX64V3Clmul.Pool.FinishCall.OutDrops
public import ProverX64V3Clmul.Trace.Append.Body.XDrop

/-!
# The drop of a segment worker's output, at the worker's kit (x86-64)

`outDropSpec`: the contract of `drop_glue::<(Run, Segment, Vec<Lanes>)>` in the form that the merge calls
(`OutDropSpec`, the output's blocks by `Heap`), from the drop's own (`RunVec2DropSpecH`, the blocks by the addresses it
frees). `outLay_of_heap` puts the blocks in the order of the drop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.DropGlue.RunVec2 (RunVec2DropSpecH)

open ProverX64V3Clmul.KeccakGkr (InBlocks)

open ProverX64V3Clmul.Hints (inRange_off0)

public section

/-- **The output's drop as the merge calls it.** -/
theorem outDropSpec [Host] {rt : Runtime} {S : Nat} (hd : RunVec2DropSpecH rt S) (reads : BitVec 64 → Prop)
    (entries : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    OutDropSpec (SegWalk.Kit.workerKit reads entries) rt S := by
  rintro σ g bl m ⟨hrt, hdf, -, hH, hbl, hdj, hm, hw, hga, hoff, hstk⟩
  have la : LiveApart σ m.dmem := hrt.2.2.1
  have hn := ProverX64V3Clmul.Trace.Append.Body.live_nodup la
  obtain ⟨bl', hc, hl, X, N, pcs, hd', hp, hL⟩ := outLay_of_heap (show SegWalk.Kit.HeapAt _ _ _ _ _ _ _ _ _ from hH)
  have hlv : ∀ b ∈ bl', b ∈ σ.live := fun b hb ↦ (hbl b (hp.mem_iff.1 hb)).1
  have hin : InBlocks bl' = InRegions bl := funext fun p ↦ propext
    ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hp.mem_iff.1 hb, h⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hp.mem_iff.2 hb, h⟩⟩
  have hbd : ∀ b ∈ bl', ∀ i < b.2, InRegions bl (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    ⟨b, hp.mem_iff.1 hb, inRange_off0 hi⟩
  have hnd : bl'.Nodup := hp.nodup_iff.2 (ProverX64V3Clmul.Trace.Append.Body.live_nodup (σ := { σ with live := bl }) (d := m.dmem)
    ⟨fun b hb ↦ la.1 b (hbl b hb).1, hdj.2, fun b hb ↦ la.2.2 b (hbl b hb).1⟩)
  refine (hd σ bl' m ⟨hL.ok fun b hb ↦ (la.2.2 b (hlv b hb)).2.2.2.1, hrt, hdf, ?_, ?_, hL.free, hnd,
    fun b hb ↦ ⟨hlv b hb, (la.2.2 b (hlv b hb)).2.2.2.2.1⟩, ?_, ?_⟩).mono ?_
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
  · rintro st ⟨hpc, hsp, ⟨σ', hpost, hlive, hdf'⟩, hhole⟩
    refine .inl ⟨hpc, hsp, σ', hin ▸ hpost, fun b ↦ ?_, hdf', hhole⟩
    rw [hlive, ProverX64V3Clmul.Pool.FinishCall.mem_eraseAll_iff hn, hp.mem_iff]
    simp

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Merge.outDropSpec
