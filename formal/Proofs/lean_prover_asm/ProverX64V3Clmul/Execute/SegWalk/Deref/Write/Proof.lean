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

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx}

/-- **The write's contract** from the runtime's: the cache's insert, `Segment::over`, the events'
`grow_one`, `Segment::spread` and `Segment::link`. -/
theorem write_spec_proof (hR : E.Ok) (hF : E.Full) (hp : Placed code k) (hI : HIn E c.toHCtx) (hop : OpPre c) (hCi : CacheInsertE E c.rt c.S)
    (hO : OverE E c.rt c.S)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE E c.rt c.S) (hL : LinkE E c.rt c.S) : WriteSpec E k c :=
  write_spec_of hR hF hp hI hop hCi hO hG hSp (cellPre_spec hR hF hp hI hop hO hG) (putA3_spec hR hF hp hI hop hO hG hSp)
    (putA2_spec hR hF hp hI hop hO hG hSp) (link_tail hR hF hp hI hop hL)

end

#guard_axioms write_spec_proof

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
