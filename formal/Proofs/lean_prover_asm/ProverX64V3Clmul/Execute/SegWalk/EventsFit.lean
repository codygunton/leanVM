module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverAsm.Runtime.X64.GrowOneCopies
import all ProverAsm.Runtime.X64.GrowOneCopies
import ProverAsm.Heavy

/-!
# When the growth of a segment's events stops only at a failed allocation (x86-64)

`growFits_events`: the layout that `grow_one` asks for on the events' `Vec` (32 bytes each) is valid exactly below `2 ^ 57` elements of capacity.
`event_abort`: for such a list the one stop is a failed allocation (`AllocAbort`: RDI is not `0` at `raw_vec::handle_error`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime (GrowFits GrowOneAbortFor grow_one_abort)

public section

/-- **A list of events fits exactly below `2 ^ 57` elements.** -/
theorem growFits_events {h : VecHdr} : GrowFits 32 h ↔ h.cap.toNat < 2 ^ 57 := by
  unfold GrowFits
  omega

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

/-- **`grow_one` of the events' `Vec`**: below that capacity it stops only at a failed allocation. -/
theorem event_abort (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code k) (hfg : FgSpec fgSym rt Sf 32) (hS : Sf + 48 ≤ S) :
    GrowOneAbortFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 rt S :=
  grow_one_abort hp rfl (GrowOneCopies.eventWE.trans (rfl : _ = some [GrowOne.callLeaf fgSym 8 (some 32) 16])) (GrowOneCopies.eventWP.trans rfl)
    hfg hS (by decide) (by decide) (by decide) (by decide)

end

end ProverX64V3Clmul.Execute.SegWalk

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.growFits_events
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.event_abort
