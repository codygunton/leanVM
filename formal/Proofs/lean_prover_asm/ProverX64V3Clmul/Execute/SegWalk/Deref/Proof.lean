module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Assemble
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Deref.A2.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Deref.A3.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps.Proof
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64): the contract

`deref_spec`: the handler's `Spec` (`Deref/Contract.lean`), its code placed at `k`, from the
callees' contracts and the pieces' proofs (`deref_of_pieces`): `read_spec`, `a2_spec_of`,
`a3_spec`, `write_spec_of`, `bumps_spec`. `Cell`'s write still takes its prologue's and tails'
contracts (`CellPreSpec`, `PutA3Spec`, `PutA2Spec`, `LinkTailSpec`, `Write/Spec.lean`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan)

public section

variable [Host] {k : Nat} {c : OpCtx} {plan : Plan} {ks : Array KeccakState} {r : Run}
  {o1 o2 o3 : Nat} {mode : DerefMode}

/-- **`Deref`'s contract**, its code placed at `k`. -/
theorem deref_spec (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S)
    (hC : Bumps.BumpsCallees c.rt c.S) {T : Nat} (hF : FindSpec c.rt T)
    (hT : T + findFrame = c.S) (hI : CacheInsertSpec c.rt c.S)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadSpec c.rt c.S) (hCP : Write.CellPreSpec k c)
    (h3 : Write.PutA3Spec k c) (h2 : Write.PutA2Spec k c) (hL : Write.LinkTailSpec k c)
    (hpre : OpPre c) (hfr : DerefFrame c) (hat : DerefAt c o1 o2 o3 mode)
    (hfit : CountsFit 3 c.s) (hpc2 : c.pc + 2 < 2 ^ 32) (hrows : c.s.seg.rows 3 < 2 ^ 32)
    (hpc : r.pc = c.pc) (hfp : r.fp = c.fp) :
    Spec k c plan ks r o1 o2 o3 mode :=
  deref_of_pieces (Read.read_spec hp hE hC.over hC.pend) (A2.a2_spec_of hp hE hpre hF hT hI)
    (A3.a3_spec hp hE hpre) (Write.write_spec_of hp hI hC.over hG hSp hCP h3 h2 hL)
    (Bumps.bumps_spec hp hC) hpre hfr hat hfit hpc2 hrows hpc hfp

end

#guard_axioms deref_spec

end ProverX64V3Clmul.Execute.SegWalk.Deref
