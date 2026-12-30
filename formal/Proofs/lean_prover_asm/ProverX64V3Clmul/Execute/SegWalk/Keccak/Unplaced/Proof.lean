module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Iter
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.OfFrame
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: `UnplacedSpec`

`unplaced_spec`: the entry to the loop's head (`entry_head`), then `written` iterations
(`iter_ok`), by `unplaced_of`; `MidL` across the handler's own frame writes (`OfFrame`) from the
handler's precondition (`ofFrame_of`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-- **The unplaced write** (6768 to the row, 8143, or the error exit 10166). -/
theorem unplaced_spec (hp : KOn ρ k c la) (Cl : SegKeccakCallees ρ c.rt c.S) :
    UnplacedSpec ρ k c la hk ks := by
  intro mo tail b8 cap out x flags lanes w s base m hpl P sd B hrm
  have hOF := ofFrame_of P
  exact unplaced_of (entry_head hp hOF) (iter_ok hp Cl hOF) mo tail b8 cap out x flags lanes w s
    base m hpl P sd B hrm

end

#guard_axioms unplaced_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
