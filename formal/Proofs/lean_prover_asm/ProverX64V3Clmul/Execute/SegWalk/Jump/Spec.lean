module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Assemble
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Row.End
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Tail.Taken
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64): its contract

`jump_spec`: the handler's `Spec` (`Contract.lean`), from the pieces' proofs: `cells_spec`
(`CellsKit`), `reads_spec`, `row_spec` (`RowKit`), and `tail_spec` with `taken_spec`. Besides the
callees' contracts (`ExecError::new`, `{closure#17}`, the row's), it takes the two inlined copies
of `g_log_below` (`DLog`, `FLog`: `GLog.Spec` for `GLog.jumpD` and `GLog.jumpF`) and their misses'
paths to the error exit 9580 (`MissSpec` from 10066 and 10111).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan)

public section

variable [Host] {k : Nat} {c : OpCtx} {plan : Plan} {ks : Array KeccakState} {r : Run}
  {oc od of : Nat}

/-- **`Jump`'s contract**, its code placed at `k`. -/
theorem jump_spec (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S)
    (hK : ReadKSpec c.rt c.S) (hC : RowKit.Callees Row.jumpT c.rt c.S) (hD : DLog k c)
    (hF : FLog k c) (hMD : MissSpec k c 10066) (hMF : MissSpec k c 10111) (H : OpPre c)
    (hJ : JumpAt c oc od of) (hfr : JumpFrame c) (hplan : PlanLen c plan)
    (hpcLt : c.pc + 1 < 2 ^ 32) (hrows : c.s.seg.rows 4 < 2 ^ 32) (hfit : CountsFit 3 c.s)
    (hRo : ∀ p, RoByte p → ¬ InRegions (rowBlocks c.rs) p) (hpc : r.pc = c.pc)
    (hfp : r.fp = c.fp) :
    Spec k c plan ks r oc od of :=
  jump_of_pieces (Cells.cells_spec hp hE H hJ) (reads_spec hp hK hE)
    (fun _ _ _ _ _ H' hR hrl M ↦ Row.row_spec hp hC H' hR hrl M)
    (tail_spec hp (taken_spec hD hF hMD hMF)) H hfr hplan hpcLt hrows hfit hRo hpc hfp

end

#guard_axioms jump_spec

end ProverX64V3Clmul.Execute.SegWalk.Jump
