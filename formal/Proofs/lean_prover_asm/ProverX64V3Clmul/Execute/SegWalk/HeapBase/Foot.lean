module

public import ProverX64V3Clmul.Execute.SegWalk.OnStep

/-!
# What a call on a segment writes is in its machine's regions (x86-64)
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

public section

variable [Kraken.Labels]

/-- **What a call on the segment writes is in the machine's regions**, so none of the runtime's. -/
theorem SegHeld.segW_notOwned {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
    {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
    {tb : Option GPowHdr} (H : SegHeld σ d sa h s pg pgt ga n gh tb) {p : BitVec 64}
    (hp : SegW sa h s.seg pg n p) :
    ∃ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, InRange r.1 r.2 p := by
  rcases hp with hin | ⟨b, hb, hin⟩ | hin
  · exact ⟨_, List.mem_cons_self, hin⟩
  · exact ⟨b, mem_segRegions hb, hin⟩
  · exact ownCells_page H hin

end

end ProverX64V3Clmul.Execute.SegWalk
