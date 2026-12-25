module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverAsm.FieldE.F64
public import ProverAsm.FieldE.Equiv

/-!
# `walk::<Segment>`'s `FrameAddress` handler: the model's step

`runHintS` of `RHint.frameAddress o` on a segment's machine (`frameAddress_step`): the cell
`k = fp + o`, an `OutOfMemory` fault from `k ≥ MAX_CELLS`, else `SegMem.gNote k`, which inserts
`g^k` into the cache if the shared table covers `k` and gives up otherwise. The code's product of
the stride and the first power (`mul64`, `Field/Inv/Ops.lean`'s `eval_mulT`) is the table's `pow`
(`pow_of_words`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Machine runHintS cellAt runAt maxCells Fault Run RHint)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)
open ProverAsm.Model.Hints (GPow stride)

public section

/-- **The model's `FrameAddress`** on a segment's machine: `g_note` of `fp + o`, or `OutOfMemory`
past `MAX_CELLS`. -/
theorem frameAddress_step (r : Run) (o sid : Nat) (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.frameAddress o) sid s =
      if r.fp + o < maxCells then .ok (r, s.gNote (r.fp + o)) else .error .outOfMemory := by
  simp only [runHintS, cellAt, runAt]
  by_cases h : r.fp + o < maxCells
  · simp only [show r.fp + o + 1 ≤ maxCells from h, h, ↓reduceIte]
    rfl
  · simp only [show ¬ r.fp + o + 1 ≤ maxCells by omega, h, ↓reduceIte]
    rfl

/-- `g_note` where the shared table covers `k`: `g^k` (the table's `pow`) into the cache. -/
theorem gNote_covered {s : SegMem GPow} {k : Nat} (h : s.mem.g.covers k = true) :
    s.gNote k = { s with seg.cache := fun y ↦ if y = s.mem.g.pow k then some k else s.seg.cache y } := by
  simp only [SegMem.gNote, show SharedGPowTable.covers s.mem.g k = true from h, ↓reduceIte]
  rfl

/-- `g_note` where it does not: the segment gives up. -/
theorem gNote_uncovered {s : SegMem GPow} {k : Nat} (h : s.mem.g.covers k = false) :
    s.gNote k = s.abandon := by
  simp only [SegMem.gNote]
  simp only [show SharedGPowTable.covers s.mem.g k = false from h, Bool.false_eq_true, ↓reduceIte]

/-- The table covers `k` iff the stride `k / 64` is in it: the code's test. -/
theorem covers_iff (t : GPow) (k : Nat) : t.covers k = true ↔ k / 64 < t.strides.size :=
  ProverAsm.Model.Hints.GPow.covers_iff t k

/-- **The code's product is the table's power**: the stride `k / 64` and the first power `k % 64`,
as the words `a` and `b`, multiplied by `mul64`, are `pow k`. -/
theorem pow_of_words {t : GPow} {k : Nat} {a b : BitVec 64}
    (ha : t.strides[k / 64]!.lane.toNat = a.toNat) (hb : t.first[k % 64]!.lane.toNat = b.toNat) :
    ProverAsm.FieldE.kOf (ProverAsm.FieldE.mul64 a b) = t.pow k := by
  rw [ProverAsm.FieldE.kOf_mul64, GPow.pow, ProverAsm.Model.Hints.stride_eq]
  congr 1
  · cases hs : t.strides[k / 64]! with
    | ofLane l =>
      rw [hs] at ha
      simp only [ProverAsm.FieldE.kOf]
      congr
      exact BitVec.eq_of_toNat_eq (by simpa using ha.symm)
  · cases hs : t.first[k % 64]! with
    | ofLane l =>
      rw [hs] at hb
      simp only [ProverAsm.FieldE.kOf]
      congr
      exact BitVec.eq_of_toNat_eq (by simpa using hb.symm)

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
