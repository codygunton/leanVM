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

variable [Host] {k : Nat} {c : OpCtx}

/-- **`jumpD`'s contract at `After`'s machines**, from its proof. -/
theorem dlog (hp : Placed code k) {T : Nat} (hF : FindSpec c.rt T) (hT : T + findFrame = c.S)
    (hI : CacheInsertSpec c.rt c.S) : DLog k c :=
  fun _ _ _ _ _ _ _ H hw hx hpw hb hnw hap hbm ↦
    GLog.JumpD.spec hp H hw hF hT hI hpw hb hnw hap hbm hx

/-- **`jumpF`'s contract at `After`'s machines**, from its proof. -/
theorem flog (hp : Placed code k) {T : Nat} (hF : FindSpec c.rt T) (hT : T + findFrame = c.S)
    (hI : CacheInsertSpec c.rt c.S) : FLog k c :=
  fun _ _ _ _ _ _ H hw hx ↦ GLog.JumpF.spec hp H hw hF hT hI hx

end

#guard_axioms dlog
#guard_axioms flog

end ProverX64V3Clmul.Execute.SegWalk.Jump
