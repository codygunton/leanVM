module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Tail.Taken.After
public import ProverX64V3Clmul.Execute.SegWalk.GLog.JumpD.Spec
public import ProverX64V3Clmul.Execute.SegWalk.GLog.JumpF.Spec
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `tail`: the logarithms' contracts

`dlog`, `flog`: `DLog`, `FLog` (`Taken/After.lean`) at `After`'s machines, from the copies' proofs
(`GLog.JumpD.spec`, `GLog.JumpF.spec`), the callees' contracts (`GPow::find`, the cache's insert)
given.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Plan Run maxCells)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (pctx)
open ProverX64V3Clmul.Execute.SegWalk.GLog (Copy GLogEnd)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx}

/-- **`jumpD`'s contract at `After`'s machines**, from its proof. -/
theorem dlog (hp : Placed code k) (hlen : Reads E (InRange (lenAddr c) 8)) (hR : E.Ok) (hF : E.Full) (hFd : FindE E c.rt c.S) (hC : CacheInsertE E c.rt c.S) : DLog E k c :=
  fun _ _ _ _ _ _ _ hI hcs H hw hx hpw hb hnw hap hbm ↦
    GLog.JumpD.spec hp hR hF hI hFd hC hcs hlen H hw hpw hb hnw hap hbm hx

/-- **`jumpF`'s contract at `After`'s machines**, from its proof. -/
theorem flog (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hFd : FindE E c.rt c.S) (hC : CacheInsertE E c.rt c.S) : FLog E k c :=
  fun _ _ _ _ _ _ hI hcs H hw hx ↦ GLog.JumpF.spec hp hR hF hI hFd hC hcs H hw hx

end

#guard_axioms dlog
#guard_axioms flog

end ProverX64V3Clmul.Execute.SegWalk.Jump
