module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemBack

/-!
# `segments::run`'s serial part (x86-64): the callees' environments

`SegRunPre.env`: `segments::run`'s precondition at a cut gives `RunEnv` and `ArgsEnv` there. The workers' kit is not a
part of the precondition: its reads are the call's (`KitImage`). `hal`: the image has the call's constant pools at multiples of 16.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts)

public section

variable [Host] {c : Ctx} {σ : RtState} {bl own : List Region} {tb : Option GPowHdr} {d : DataMem} {x : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit}

/-- **The callees' environments at a cut.** -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.env (hK : Merge.KitImage c) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hso : Sofar c σ (bl ++ own) tb d) (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    RunEnv c σ tb d ∧ ArgsEnv c σ d := by
  have hsw := hso.stack_noWrap
  -- a read-only region is an area
  have area : ∀ {r : Region}, r ∈ segRunImageRegions → NoWrap r.1 r.2 → Area c σ d r.1 r.2 := fun {r} hr hn ↦ by
    have st := fun i (hi : i < r.2) ↦ image_static h ⟨r, hr, inRange_off0 hi⟩
    exact ⟨fun i hi ↦ (st i hi).1.2, hn, fun i hi ↦ (st i hi).2.1, fun i hi ↦ (st i hi).1.1⟩
  have seg : ∀ {r : Region}, r ∈ segRunRoRegions → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_right _ (List.mem_append_left _ hr)
  have args : ∀ q ∈ argsConsts, (addrOf q.1, 16) ∈ segRunRoRegions := fun q hq ↦
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
  have len : ∀ q ∈ runRoData, q.2.length = 16 := by decide
  refine ⟨{
    shared := h.shared
    readsOk := h.readsOk
    jt := h.jt
    wconsts := h.wconsts
    roTable := h.roTable
    constsTable := h.constsTable
    ro := fun r hr ↦ area (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr)))) (h.ro r hr).2.1
    consts := h.consts
    table := h.table
    errConsts := ⟨h.errConsts.1, h.errConsts.2.1⟩
    runRo := fun q hq ↦ ?_
    kitSafe := fun p hp ↦ ?_ }, {
    table := area (seg (List.mem_cons_of_mem _ List.mem_cons_self))
      (h.segRo.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
    tableWords := h.segRo.1.2.1
    consts := fun q hq ↦ ⟨area (seg (args q hq)) (h.segRo.2.1 _ (args q hq)).2.1, h.segRo.1.2.2.1 q hq⟩
    groupPool := h.segRo.2.2 }⟩
  · obtain ⟨⟨h1, -⟩, -, h3, -⟩ := h.runRo.1 q hq
    refine ⟨area (r := (addrOf q.1, 16)) (List.mem_append_left _ (List.mem_append_right _ ?_)) ?_, h1, hal q hq⟩
    · exact List.mem_map.mpr ⟨q, hq, by rw [len q hq]; rfl⟩
    · rw [len q hq] at h3
      exact h3
  · have st : St c σ bl tb d p := by
      rcases hK p hp with hq | hq | hq
      · exact image_static h hq
      · exact reads_static h hq
      · obtain ⟨h1, h2, h3, h4⟩ := h.planHead _ hq
        have hs := hso.image _ (.inr (.inr hq))
        exact ⟨⟨h1, h3⟩, h4, fun ⟨r, hr, hin⟩ ↦ (List.mem_append.mp hr).elim
          (fun hr ↦ hs.1.2.2.2 ⟨r, List.mem_append_left _ hr, hin⟩) fun hr ↦ h2 ⟨r, hr, hin⟩, hs.2.1⟩
    exact ⟨st.1.2, st.1.1, st.2.1⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
