module

public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry

/-!
# `segments::run` (x86-64): `Sofar` at the entry

`Sofar.entry`: `Sofar` at the entry of the call, nothing done yet.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr TableMem tableNew DlogTableAt OffTable dlog_unique inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunFrame segRunImageRegions)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (St image_static reads_static)
open ProverAsm.Commit.X64 (InRange.exists)

public section

variable [Host] {c : Ctx} {p : BitVec 64}

/-- The read-only bytes are static at the entry. -/
theorem roByte_static0 (hpre : StartPre c) (hp : RoByte c p) : Static c p := by
  rcases hp with hp | hp | hp
  · exact image_static0 hpre.entry hp
  · exact reads_static0 hpre.entry hp
  · obtain ⟨h1, -, h3, h4⟩ := hpre.planHead p hp
    exact ⟨⟨h1, h3⟩, h4, (hpre.planOff p hp).2, (hpre.planOff p hp).1⟩

/-- **`DispOff` at the entry.** -/
theorem dispOff_entry (hpre : StartPre c) : DispOff c c.m0.dmem := by
  refine ⟨fun q ⟨r, hr, hin⟩ ↦ ?_, fun q ⟨r, hr, hin⟩ ↦ ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact (hpre.runRo.2.2 q ⟨r, hr, hin⟩).2.2
    · rcases List.mem_append.mp hr with hr | hr
      · exact (ProverX64V3Clmul.Execute.ExecOnce.RoPlaced.byte hpre.segRo.2.1 ⟨r, hr, hin⟩).2.2.2.2.2.1
      · exact (ProverX64V3Clmul.Execute.ExecOnce.RoPlaced.byte hpre.segPools.2 ⟨r, hr, hin⟩).2.2.2.2.2.1
  · rcases List.mem_append.mp hr with hr | hr
    · exact (ProverX64V3Clmul.Execute.ExecOnce.RoPlaced.byte hpre.segRo.2.1 ⟨r, hr, hin⟩).2.2.2.2.2.2.1
    · exact (ProverX64V3Clmul.Execute.ExecOnce.RoPlaced.byte hpre.segPools.2 ⟨r, hr, hin⟩).2.2.2.2.2.2.1

/-- **`Sofar` at the entry.** -/
theorem Sofar.entry (hpre : StartPre c) : Sofar c c.σ0 c.bl0 c.tb0 c.m0.dmem := by
  have ht := hpre.table.1
  have hla := hpre.rt.2.2.1
  have hlv : ∀ b ∈ c.bl0, b ∈ c.σ0.live := fun b hb ↦ (hpre.live b hb).1
  have hmap : ∀ r ∈ objRegions c, Mapped c.m0.dmem r.1 r.2 := fun r hr ↦ by
    simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hpre.res
    · exact hpre.objsMapped.1
    · exact hpre.objsMapped.2.1
    · exact hpre.objsMapped.2.2
  have hpos : ∀ r ∈ objRegions c, 0 < r.2 := fun r hr ↦ by
    simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
  have hstk : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) :=
    noWrap_below hpre.rt.1.1 hpre.rt.1.2.1
  have hsm : ∀ q, scratchRet c.m0 (c.S + segRunFrame) q → (c.m0.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := InRange.exists hq
    exact hpre.rt.1.2.2 i hi
  have htab : ∀ q, TableMem c.tb0 q → ¬ scratchRet c.m0 (c.S + segRunFrame) q := fun q hq hs ↦ by
    rcases hq with hq | ⟨g, hg, x, hx, hq⟩
    · exact not_inRange_both hpre.table.2.1 ht.2.1 hstk hq hs
    · exact not_inRange_both (hpre.table.2.2 g hg x hx) (hla.2.2 x (table_live ht hg hx)).2.1 hstk
        hq hs
  have hn : tableNew c.tb0 c.tb0 = [] := by cases c.tb0 <;> rfl
  refine
    { inv := hpre.rt.2.1
      apart := hla
      same := fun _ _ ↦ rfl
      kept := fun _ _ h ↦ h
      threads := ⟨rfl, rfl⟩
      own := fun _ h ↦ .inl h
      got := hpre.rt.2.2.2.2.1
      swap := ⟨fun _ h _ ↦ h, fun b hb ↦ hlv b (by rwa [hn, List.append_nil] at hb), fun _ h ↦ .inl h⟩
      handed := fun _ hb ↦ .inl hb
      table := fun t h ↦ ?_
      hole := HoleKept.refl _
      pool := hpre.pool
      stackLive := hpre.stackLive
      rtPre := hpre.rt
      fresh := fun b hb ↦ ⟨fun h ↦ absurd hb h, hpre.poolNeeds b hb, ?_, fun q hq hin ↦
        (hpre.poolReads q hq).1 ⟨b, List.mem_append_right _ hb, hin⟩⟩
      objsOff := fun r hr ↦ ?_
      objsLive := fun r hr x hx ↦ ?_
      reads := fun q hq ↦ ⟨(c.E.reads_own _ _ _ q hpre.pool hq).1, (hpre.poolReads q hq).2,
        (c.E.reads_own _ _ _ q hpre.pool hq).2⟩
      wOk := fun q hq ↦ ?_
      tabReads := hpre.tabReads
      tabSrc := fun b hb ↦ by rw [hn] at hb; cases hb
      image := fun q hq ↦ have hs := roByte_static0 hpre hq
        ⟨⟨hs.1.1, hs.1.2, hs.2.1, hs.2.2.1⟩, hs.2.2.2, rfl⟩
      dispOff := dispOff_entry hpre }
  · obtain rfl : t = c.tb0 := dlog_unique h ht fun _ _ ↦ rfl
    exact ⟨ht, fun _ ↦ rfl, fun g hg b hb ↦ (hla.2.2 b (table_live ht hg hb)).2.2.2.2.1⟩
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    have hn := fun q (hin : InRange r.1 r.2 q) ↦
      (hpre.wOk q ⟨r, List.mem_append_right _ hb, hin⟩).2.2.2.2.1
    have hp := (hla.2.2 r (hlv r hb)).2.2.2.2.1
    exact ⟨apart_of_inRange hp (by decide) fun q h1 h2 ↦ hn q h1 (.inl h2), fun g hg x hx ↦
      apart_of_inRange hp (hla.2.2 x (table_live ht hg hx)).2.2.2.2.1 fun q h1 h2 ↦
        hn q h1 (.inr ⟨g, hg, x, hx, h2⟩)⟩
  · exact apart_of_inRange (hpos r hr) (Nat.succ_pos _) fun q h1 h2 ↦
      (hpre.wOk q ⟨r, List.mem_append_left _ hr, h1⟩).2.1 h2
  · by_cases hb : x ∈ c.bl0
    · exact (List.pairwise_append.mp hpre.disj.2).2.2 r hr x hb
    · exact apart_of_inRange (hpos r hr) (hla.2.2 x hx).2.2.2.2.1 fun q h1 h2 ↦
        (hpre.wOk q ⟨r, List.mem_append_left _ hr, h1⟩).2.2.2.1 x hx hb h2
  · rcases hq with hq | hq
    · have hs := scratchRet_of_scratch hq
      exact ⟨hpre.rt.2.2.2.1 q hs, fun h ↦ htab q h hs, fun h ↦ (hpre.poolReads q h).2 hs,
        fun l hl i hi e ↦ hpre.rt.2.2.2.2.2 l hl i hi (e ▸ hs), hsm q hs⟩
    · obtain ⟨h1, -, -, -, h5, -⟩ := hpre.wOk q hq
      refine ⟨h1, h5, fun h ↦ (hpre.poolReads q h).1 hq, fun l hl i hi e ↦
        hpre.wGot l hl i hi (e ▸ hq), ?_⟩
      obtain ⟨r, hr, hin⟩ := hq
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      rcases List.mem_append.mp hr with hr | hr
      · exact hmap r hr i hi
      · exact (hpre.live r hr).2.1 i hi

end

end ProverX64V3Clmul.Execute.SegRun.Top.Leave

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Leave.Sofar.entry
