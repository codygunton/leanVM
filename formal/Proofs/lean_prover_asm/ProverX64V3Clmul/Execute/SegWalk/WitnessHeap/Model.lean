module

public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Model
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.Preserve

/-!
# `walk::<Segment>`'s `WitnessHeap` handler: `heap_base` keeps the own ranges

`heapBaseS_own`: the model's `heap_base` on a segment's machine keeps its own ranges (every
segment operation does, `own_preserves`), so the values' loop after it puts into the cells the
entry's machine owns.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessHeap

open ProverAsm.Model.Execute (Preserves heapBaseS heapBaseS_pres)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Segments.SegMem (ensure_tr observe_tr read_tr put_tr bump_tr row_tr gNote_tr
  gGrow_tr gPow_tr gLogBelow_tr derefCell_frozen)
open ProverAsm.Model.Hints (GPow)

public section

/-- **Every segment operation keeps the own ranges.** -/
theorem own_preserves (s0 : SegMem GPow) :
    Preserves (M := SegMem GPow) fun s ↦ s.seg.own = s0.seg.own where
  ensure s c h := (ensure_tr s c).own.trans h
  written s c h := by
    show (match s.observe c with
      | (x, s) => (x.state == ProverAsm.Model.Execute.CellState.written, s)).2.seg.own = _
    have := (observe_tr s c).own.trans h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show (match s.observe c with | (x, s) => (x.word, s)).2.seg.own = _
    have := (observe_tr s c).own.trans h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := (read_tr s c).own.trans h
  put s c v m' h e := by cases e; exact (put_tr s c v).own.trans h
  bump s c h := (bump_tr s c).own.trans h
  derefCell s a b m' h e := by cases e; exact (derefCell_frozen s a b).1.trans h
  row s t h := (row_tr s t).own.trans h
  gNote s k h := (gNote_tr s k).own.trans h
  gGrow s k h := (gGrow_tr s k).own.trans h
  gPow s k h := (gPow_tr s k).own.trans h
  gLogBelow s x b h := (gLogBelow_tr s x b).own.trans h

/-- **The model's `heap_base` keeps the own ranges.** -/
theorem heapBaseS_own {a hb : Nat} {s s1 : SegMem GPow}
    (h : heapBaseS (M := SegMem GPow) a s = .ok (hb, s1)) : s1.seg.own = s.seg.own :=
  heapBaseS_pres (own_preserves s) a s hb s1 rfl h

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessHeap
