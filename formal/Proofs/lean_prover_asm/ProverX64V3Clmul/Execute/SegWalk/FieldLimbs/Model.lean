module

public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Loop

/-!
# `walk::<Segment>`'s `FieldLimbs` handler: the model's step

`runHintS` of `RHint.fieldLimbs value base len` on a segment's machine (`fieldLimbs_step`):
the value's cell (`OutOfMemory` past `MAX_CELLS`), its word read by `observe`, the run of `len`
cells from `fp + base` (`OutOfMemory` past `MAX_CELLS`), then the loop's writes of the word's
three limbs, `0` past them (`putEachSeg`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Fault Run cellAt runAt bitsBaseS runHintS wordBit wordOf inK window
  log2CeilWordS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach

@[expose] public section

/-- **`FieldLimbs` on a segment's machine**, at frame `fp`. -/
def fieldLimbsM (fp value base len : Nat) (s : SegMem GPow) : Except Fault (SegMem GPow) := do
  let c ← cellAt fp value
  let x := s.observe c
  let b ← runAt fp base len
  pure (putEachSeg x.2 b (fun j ↦ ofK ([x.1.word.c0, x.1.word.c1, x.1.word.c2].getD j 0)) len)

end

public section

/-- **The model's `FieldLimbs`** on a segment's machine is `fieldLimbsM`. -/
theorem fieldLimbs_step (r : Run) (value base len sid : Nat) (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.fieldLimbs value base len) sid s =
      (fieldLimbsM r.fp value base len s).map (r, ·) := by
  unfold fieldLimbsM
  cases hc : cellAt r.fp value with
  | error e => simp [runHintS, hc, Except.map]
  | ok c =>
    cases hb : runAt r.fp base len with
    | error e => simp [runHintS, hc, hb, getS_seg, Except.map]
    | ok b => simp [runHintS, hc, hb, getS_seg, putEachS_eq, Except.map]

end

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs
