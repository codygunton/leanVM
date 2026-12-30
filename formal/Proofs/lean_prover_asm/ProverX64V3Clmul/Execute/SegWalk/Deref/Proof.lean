module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Assemble
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Deref.A2.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Deref.A3.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps.Proof
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64): the contract

`deref_spec`: the handler's `Spec` (`Deref/Contract.lean`), its code placed at `k`, from the
callees' contracts and the pieces' proofs (`deref_of_pieces`): `read_spec`, `a2_spec_of`,
`a3_spec`, `write_spec_proof`, `bumps_spec`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan)

public section

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx} {plan : Plan} {ks : Array KeccakState} {r : Run}
  {o1 o2 o3 : Nat} {mode : DerefMode}

/-- **`Deref`'s contract** under the run `E`, its code placed at `k`. -/
theorem deref_spec (hR : E.Ok) (hF : E.Full) (hp : Placed code k) (hI : HIn E c.toHCtx) (hcs : CacheSound c.s) (hE : ExecErrorNewE E c.rt c.S)
    (hC : Bumps.BumpsCallees E c.rt c.S) (hFd : FindE E c.rt c.S) (hCi : CacheInsertE E c.rt c.S)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S) (hSp : SpreadE E c.rt c.S) (hL : LinkE E c.rt c.S)
    (hpre : OpPre c) (hfr : DerefFrame c) (hat : DerefAt c o1 o2 o3 mode)
    (hfit : CountsFit 3 c.s) (hpc2 : c.pc + 2 < 2 ^ 32) (hrows : c.s.seg.rows 3 < 2 ^ 32)
    (hcnt : c.cnt < 2 ^ 32)
    (hpc : r.pc = c.pc) (hfp : r.fp = c.fp) (hroom : Room E c.s 6 64) :
    Spec E k c plan ks r o1 o2 o3 mode :=
  deref_of_pieces (Read.read_spec hR hF hp hI (hroom.mono (by decide) (by decide)) hcs hE hC.over hC.pend) (A2.a2_spec_of hR hF hp hI hE hpre hFd hCi)
    (A3.a3_spec hR hF hp hI hE hpre) (Write.write_spec_proof hR hF hp hI hpre hCi hC.over hG hSp hL)
    (Bumps.bumps_spec hR hF hp hI hC) hpre hfr hat hfit hpc2 hrows hcnt hpc hfp hroom

end

#guard_axioms deref_spec

end ProverX64V3Clmul.Execute.SegWalk.Deref
