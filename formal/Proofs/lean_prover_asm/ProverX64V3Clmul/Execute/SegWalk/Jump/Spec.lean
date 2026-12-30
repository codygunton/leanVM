module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Assemble
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Row.End
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Tail.Miss
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Tail.Taken.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Tail.Taken.Logs
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64): its contract

`jump_spec`: the handler's `Spec` (`Contract.lean`), from the pieces' proofs: `cells_spec`
(`CellsKit`), `reads_spec`, `row_spec` (`RowKit`), and `tail_spec` with `taken_spec`. Besides the
callees' contracts (`ExecError::new`, `{closure#17}`, the row's, and for the two inlined copies of
`g_log_below`, `GPow::find`'s and the cache's insert: `dlog`, `flog`), it takes, for the copies'
misses' paths to the error exit 9580 (`missD_spec`, `missF_spec`), what `ExecError::new` reads off
the rows' blocks (`ReadsOff`; the loop's `SitesOk` and `errConsts`, off its regions).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan)

public section

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx} {plan : Plan} {ks : Array KeccakState} {r : Run}
  {oc od of : Nat}

/-- **`Jump`'s contract**, its code placed at `k`, under the run `E`; the segment's cache is sound, and the run may read the program's length. -/
theorem jump_spec (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hcs : CacheSound c.s) (hlen : Reads E (InRange (lenAddr c) 8))
    (hE : ExecErrorNewE E c.rt c.S)
    (hK : ReadKE E c.rt c.S) (hC : RowKit.Callees E Row.jumpT c.rt c.S)
    (hFd : FindE E c.rt c.S) (hCi : CacheInsertE E c.rt c.S)
    (hRd : ReadsOff c.toHCtx (rowBlocks c.rs)) (H : OpPre c) (hroom : Room E c.s 1 4)
    (hJ : JumpAt c oc od of) (hfr : JumpFrame c) (hplan : PlanLen c plan)
    (hpcLt : c.pc + 1 < 2 ^ 32) (hrows : c.s.seg.rows 4 < 2 ^ 32) (hfit : CountsFit 3 c.s)
    (hcnt : c.cnt < 2 ^ 32)
    (hRo : ∀ p, RoByte p → ¬ InRegions (rowBlocks c.rs) p) (hpc : r.pc = c.pc)
    (hfp : r.fp = c.fp) :
    Spec E k c plan ks r oc od of :=
  jump_of_pieces hcs (Cells.cells_spec hp hR hF hI hE H hJ) (reads_spec hp hR hF hI hK hE)
    (fun _ _ _ _ _ H' hr hroom hro hrl hcn M ↦ Row.row_spec hp hR hF hI hC H' hr hroom hro hrl hcn M)
    (tail_spec hp hR hI hRd (taken_spec hI hRd (dlog hp hlen hR hF hFd hCi) (flog hp hR hF hFd hCi)
      (missD_spec hp hR hF hI hE hRd) (missF_spec hp hR hF hI hE hRd))) hJ hcnt H hroom hfr hplan
    hpcLt hrows hfit hRo hpc hfp

end

#guard_axioms jump_spec

end ProverX64V3Clmul.Execute.SegWalk.Jump
