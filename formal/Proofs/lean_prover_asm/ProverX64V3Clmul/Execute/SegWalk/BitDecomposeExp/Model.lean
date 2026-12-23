module

public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Loop

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler: the model's step

`runHintS` of `RHint.bitDecomposeExp value bits nbits` on a segment's machine
(`bitDecomposeExp_step`): the value's cell (`OutOfMemory` past `MAX_CELLS`), its word read by
`observe`, in `K` (`NotInK`), its discrete logarithm below `2^nbits` (`bounded_dlog`, else
`NotAGPower`), the bits' base, then the loop's writes of the logarithm's bits (`putEachSeg`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Fault Run cellAt runAt bitsBaseS runHintS wordBit wordOf inK window
  log2CeilWordS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach

@[expose] public section

/-- **`BitDecomposeExp` on a segment's machine**, at frame `fp`. -/
def bitDecomposeExpM (fp value : Nat) (bits : Exec.BitsDest) (nbits : Nat) (s : SegMem GPow) :
    Except Fault (SegMem GPow) := do
  let c ← cellAt fp value
  let x := s.observe c
  let k ← inK x.1.word
  let some n := Exec.boundedDlog k nbits | throw (.notAGPower k)
  let (bb, s1) ← bitsBaseS (M := SegMem GPow) fp bits nbits x.2
  pure (putEachSeg s1 bb (fun j ↦ wordOf (n >>> j &&& 1)) nbits)

end

public section

/-- **The model's `BitDecomposeExp`** on a segment's machine is `bitDecomposeExpM`. -/
theorem bitDecomposeExp_step (r : Run) (value : Nat) (bits : Exec.BitsDest) (nbits sid : Nat)
    (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.bitDecomposeExp value bits nbits) sid s =
      (bitDecomposeExpM r.fp value bits nbits s).map (r, ·) := by
  unfold bitDecomposeExpM
  cases hc : cellAt r.fp value with
  | error e => simp [runHintS, hc, Except.map]
  | ok c =>
    cases hk : inK (s.observe c).1.word with
    | error e => simp [runHintS, hc, hk, getS_seg, Except.map]
    | ok k =>
      cases hn : Exec.boundedDlog k nbits with
      | none => simp [runHintS, hc, hk, hn, getS_seg, Except.map]
      | some n =>
        cases hb : bitsBaseS (M := SegMem GPow) r.fp bits nbits (s.observe c).2 with
        | error e => simp [runHintS, hc, hk, hn, hb, getS_seg, Except.map]
        | ok p => simp [runHintS, hc, hk, hn, hb, getS_seg, putEachS_eq, Except.map]

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp
