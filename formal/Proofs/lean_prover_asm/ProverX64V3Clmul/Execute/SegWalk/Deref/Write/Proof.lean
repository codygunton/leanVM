module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.CellPre
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.TailRun
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Link
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64): the write's contract, proved

`write_spec_proof`: `WriteSpec` (`Deref/Pieces.lean`) from the runtime's contracts alone: `Cell`'s
prologue (`cellPre_spec`), its puts (`putA3_spec`, `putA2_spec`) and its link (`link_tail`) into
`write_spec_of`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)

public section

variable [Host] {k : Nat} {c : OpCtx}

/-- **The write's contract** from the runtime's: the cache's insert, `Segment::over`, the events'
`grow_one`, `Segment::spread` and `Segment::link`. -/
theorem write_spec_proof (hp : Placed code k) (hI : CacheInsertSpec c.rt c.S)
    (hO : OverSpec c.rt c.S)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadSpec c.rt c.S) (hL : LinkSpec c.rt c.S) : WriteSpec k c :=
  write_spec_of hp hI hO hG hSp (cellPre_spec hp hO hG) (putA3_spec hp hO hG hSp)
    (putA2_spec hp hO hG hSp) (link_tail hp hL)

end

#guard_axioms write_spec_proof

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
