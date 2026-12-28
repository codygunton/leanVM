module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PreBack
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall

/-!
# The streams' block bounds their count (x86-64)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt tableNew)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverAsm.Commit.X64 (InRange.exists)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own own' : List Region} {tb : Option GPowHdr}
  {d d' : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

omit [Host] in
/-- `40` bytes each in a block below `2 ^ 64`. -/
theorem forty_le {p k n : Nat} (h1 : n ≤ k) (h2 : p + 40 * k ≤ 2 ^ 64) : 40 * n ≤ 2 ^ 64 := by
  omega

/-- **The streams' block bounds their count.** -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.streams_le
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    40 * x.2.1.streams.size ≤ 2 ^ 64 := by
  obtain ⟨_, hs, _, _, _, _, _, -, hR, -, -, -, -, -, rfl, -⟩ := h.objs
  have hle : x.2.1.streams.size ≤ hs.cap.toNat := hR.streams.2.2.2
  by_cases h0 : hs.cap = 0
  · rw [h0] at hle
    exact forty_le (p := 0) hle (by decide)
  · have hmem : (hs.ptr, 40 * hs.cap.toNat) ∈ hs.block 40 := by
      unfold VecHdr.block
      rw [ite_eq_right h0]
      exact List.mem_singleton_self _
    exact forty_le hle (h.live _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hmem))))).2.2

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
