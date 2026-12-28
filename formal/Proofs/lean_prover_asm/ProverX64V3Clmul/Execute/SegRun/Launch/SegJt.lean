module

public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Execute.ExecOnce.ContractTail
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free

/-!
# `TABLE` is apart from `walk::<Segment>`'s jump tables, at a cut of `segments::run` (x86-64)

`segJtTable_of_pre`: from `segments::run`'s precondition at the cut (`Ready.pre`), whose read-only objects (`segRunRoRegions`) hold the tables.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (segJtRegions segJtTargets)
open ProverX64V3Clmul.Execute.SegRun.Top (Ctx)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunRoRegions_of_segJt)
open ProverX64V3Clmul.Hints (GPowHdr OffTable)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)

public section

private theorem segJt_pos [Kraken.Labels] {r : Region} (hr : r ∈ segJtRegions) : 0 < r.2 := by
  simp only [segJtRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · show 0 < 4 * (segJtTargets 0).length; decide
  · show 0 < 4 * (segJtTargets 1).length; decide

variable [Host] {c : Ctx} {σ : RtState} {tb : Option GPowHdr} {d : DataMem}

/-- **`TABLE` apart from the jump tables** at a cut that holds `segments::run`'s precondition on
the current memory (`Ready.pre`): no byte of a region of `segRunRoRegions` is `TABLE`'s or its
blocks' (`SegRunPre.segRo`). -/
theorem segJtTable_of_pre {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region}
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    OffTable tb segJtRegions := by
  intro r hr
  obtain ⟨-, hn, -, hx⟩ := h.segRo.2.1 r (segRunRoRegions_of_segJt hr)
  have hT := h.table.1
  refine ⟨Ends.apart_of_forall hn hT.2.1 (segJt_pos hr) (by decide) fun i hi hin ↦
    (hx i hi).2.2.2.1 (.inl hin), fun g e b hb ↦ ?_⟩
  subst e
  have hbm := h.rt.2.2.1.2.2 b (hT.2.2.2.2.2.2.2.1 b hb).1
  exact Ends.apart_of_forall hn hbm.2.1 (segJt_pos hr) hbm.2.2.2.2.1 fun i hi hin ↦
    (hx i hi).2.2.2.1 (.inr ⟨g, rfl, b, hb, hin⟩)

end

#guard_axioms segJtTable_of_pre

end ProverX64V3Clmul.Execute.SegRun.Launch
