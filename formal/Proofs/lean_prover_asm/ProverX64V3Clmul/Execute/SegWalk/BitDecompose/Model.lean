module

public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Loop

/-!
# `walk::<Segment>`'s `BitDecompose` handler: the model's step

`runHintS` of `RHint.bitDecompose value bits nbits` on a segment's machine (`bitDecompose_step`):
the value's cell `fp + value` (`OutOfMemory` past `MAX_CELLS`), its word read by `observe`, the
bits' base (`bitsBaseS`, through `heap_base` for a heap destination), then the loop's writes of
the word's bits `putEachSeg` (`PutEach/Loop.lean`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Fault Run cellAt bitsBaseS runHintS wordBit wordOf)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach

@[expose] public section

/-- **`BitDecompose` on a segment's machine**, at frame `fp`: the machine after it, or its fault. -/
def bitDecomposeM (fp value : Nat) (bits : Exec.BitsDest) (nbits : Nat) (s : SegMem GPow) :
    Except Fault (SegMem GPow) := do
  let c ← cellAt fp value
  let x := s.observe c
  let (bb, s1) ← bitsBaseS (M := SegMem GPow) fp bits nbits x.2
  pure (putEachSeg s1 bb (fun j ↦ wordOf (wordBit x.1.word j)) nbits)

end

public section

/-- **The model's `BitDecompose`** on a segment's machine is `bitDecomposeM`, the run unchanged. -/
theorem bitDecompose_step (r : Run) (value : Nat) (bits : Exec.BitsDest) (nbits sid : Nat)
    (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.bitDecompose value bits nbits) sid s =
      (bitDecomposeM r.fp value bits nbits s).map (r, ·) := by
  unfold bitDecomposeM
  cases hc : cellAt r.fp value with
  | error e => simp [runHintS, hc, Except.map]
  | ok c =>
    cases hb : bitsBaseS (M := SegMem GPow) r.fp bits nbits (s.observe c).2 with
    | error e => simp [runHintS, hc, hb, getS_seg, Except.map]
    | ok p => simp [runHintS, hc, hb, getS_seg, putEachS_eq, Except.map]

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose
