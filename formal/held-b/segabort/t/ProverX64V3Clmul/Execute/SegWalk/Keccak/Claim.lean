module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Err
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Base.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Proof
import ProverAsm.Heavy

/-!
# The pieces of `walk::<Segment>`'s `KECCAK` handler (x86-64)

`pieces`: the handler's pieces, from its callees' contracts on the run.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (runOpS Run Plan)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **The pieces' obligations at an entry**, from the callees' contracts (the rounds' needs none). -/
theorem pieces [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} (hp : KOn ρ k c la) (C : SegKeccakCallees ρ c.rt c.S) (hk : VecHdr)
    (ks : Array KeccakState) : Pieces ρ k c la hk ks where
  cells := Cells.cells_spec hp C.errNew
  reads := Reads.reads_spec hp C.over C.pend C.errNew
  input := Input.input_spec hp C.keccakInput C.keccakFault C.lanesGrowOne
  rounds := Rounds.rounds_spec hp
  base := Base.base_spec hp C.errNew
  unplaced := Unplaced.unplaced_spec hp C
  placed := Placed.placed_spec hp C
  row := Row.row_spec hp C

end

#guard_axioms pieces

end ProverX64V3Clmul.Execute.SegWalk.Keccak
