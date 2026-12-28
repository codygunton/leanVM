module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Evals
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Seg
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: the lanes in the ghosts

`LanesAt`: the word read is in the ghosts 25, 26, 28.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.ReadK (afterOver readOwn readOver)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC anyE OverAt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (Cell maxCells cellAt)
open ProverAsm.Model.Hints (GPow)
open LeanVM LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The ghosts `25`, `26`, `28` hold `v`'s lanes. -/
def LanesAt (g : Nat → BitVec 64) (v : LeanVM.Parameters.E) : Prop :=
  g 25 = v.c0.lane.toBitVec ∧ g 26 = v.c1.lane.toBitVec ∧ g 28 = v.c2.lane.toBitVec

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
