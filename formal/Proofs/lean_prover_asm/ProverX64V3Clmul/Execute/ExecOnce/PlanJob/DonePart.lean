module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.LockJob
public import ProverAsm.Contract.Prove.HoldSharedPart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.FactsPart
public import ProverAsm.Heavy

/-!
# Part of `Done` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Done`:
`own_obj`, `stat_off_live`, `line_live`, `lateFree_held`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.DispSite
open ProverAsm.Contract.Prove (RtMove Source)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady DispatchRt)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverAsm.Model.Execute (RHint numberTask)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (initKr eoVt)

open ProverX64V3Clmul.DispKit (isNone_of_kept)

public section

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb cell : BitVec 64} {off T : Nat} {σs : RtState} {ms : MachineData}
    {r1 : RtState}
  {H1 M : BitVec 64 → Prop} {d1 : MachineData} {t : Option GPowHdr} {p wp : BitVec 64} {sc : Scratches} {q : BitVec 64}
      {Sh : Shared}

/-- The dispatcher's thread-locals are objects of the setups. -/
theorem own_obj (hv : VocabSt tb cell off σs ms r1 d1.dmem M t) (hoff : ScratchDtpoff off) (hq : OwnThread tb cell off
    q) :
    ∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q := by
  rcases hq with hq | hq | hq | hq
  · exact ⟨_, scratch_obj, by rw [scratchCell_obj hoff] at hq; exact hq⟩
  · exact ⟨_, worker_obj, show InRange (tb + addrOf workerIdDtpoffLabel) 8 q from hv.cellEq ▸ hq⟩
  · exact ⟨_, inTask_obj, hq⟩
  · exact ⟨.cell (spawnHooksDtpoffLabel, 16), by decide +kernel, hq⟩

/-- **The statics and the dispatcher's thread-locals are in no live block.** -/
theorem stat_off_live (R : RealAt rt c tb off Sh r1 H1 d1.dmem) (hv : VocabSt tb cell off σs ms r1 d1.dmem M t)
    (hq : StatByte tb q ∨ OwnThread tb cell off q) :
    ∀ b ∈ r1.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨g, hg, hin⟩ : ∃ g ∈ imageRegions proveImage tb, InRange g.1 g.2 q := by
    rcases hq with hq | hq
    · obtain ⟨g, hg, hin⟩ := stat_image hq
      refine ⟨g, ?_, hin⟩
      rcases List.mem_append.1 hg with hg | hg
      · exact List.mem_append_left _ (List.mem_append_right _ hg)
      · exact List.mem_append_right _ hg
    · obtain ⟨o, ho, hin⟩ := own_obj hv R.img.loader.scratch hq
      exact ⟨_, Obj.region (setupObj_in R.img.sub ho), hin⟩
  exact ((R.img.image g hg).2 q hin).2

/-- The names' lines are live. -/
theorem line_live (hn : PoolNames r1 tb cell off M d1.dmem T p wp sc) {i : Nat} (hi : i < T)
    (hq : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) :
    lineBlock (sc.lines i) ∈ r1.live := (hn.2.2.1.1.2.2.2.1 i hi).2.1 (line_ne hq)

/-- What the threads and the publication may write is of the shared memory. -/
theorem lateFree_held (hm : ∀ q, H1 q ↔ vocabMem tb M t q)
    (hn : PoolNames r1 tb cell off M d1.dmem T p wp sc) (hT : 2 ≤ T) (hq : LateFree r1 wp T sc.tbs q) :
    (PoolHeld r1 T p wp sc d1.dmem q ∨ StartStatic q) ∧ H1 q := by
  have key : PoolHeld r1 T p wp sc d1.dmem q ∨ StartStatic q := by
    rcases hq with hq | ⟨i, h0, hi, hq⟩
    · exact (lateMem_iff.1 hq).imp (fun hq ↦ .inr (.inr (.inr ⟨hT, hq⟩))) id
    · refine .inl (.inl ⟨hT, .inr (.inl ?_)⟩)
      have hle : workerBytes * (i + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ hi
      rw [Nat.mul_succ] at hle
      have hnw : NoWrap wp (workerBytes * T) := (hn.2.2.1.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
      have hw : wp.toNat + workerBytes * T ≤ 2 ^ 64 := hnw
      have := wp.isLt
      exact Next.inRange_sub hq hle (by omega)
  exact ⟨key, key.elim (names_held hm hn) fun hq ↦ (hm q).2 (.inl (.inr (.inr (.inl hq))))⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
