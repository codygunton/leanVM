module

public import ProverX64V3Clmul.Execute.SegWalk.EventsFit
public import ProverAsm.Model.Segments.EventCount
import ProverAsm.Heavy

/-!
# Each growth of a segment's events asks for a valid layout (x86-64)

`grow_one` is called where the list is full. `Fits.growFits`: a full list of events in a state with room for one more event has fewer than `2 ^ 57` elements, so the layout of
the growth is valid, whether the block is new or moved.
-/

namespace ProverAsm.Model.Segments

open ProverX64V3Clmul.Runtime (GrowFits)

public section

/-- **The growth of a full list of events fits.** -/
theorem Fits.growFits {T : Type} {s : SegMem T} {n : Nat} (h : Fits s (n + 1)) {hd : ProverAsm.Statement.TranscriptTier.VecHdr} (hf : hd.cap.toNat = s.seg.events.size) :
    GrowFits 32 hd :=
  ProverX64V3Clmul.Execute.SegWalk.growFits_events.mpr (hf ▸ h.size_lt)

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.Fits.growFits
