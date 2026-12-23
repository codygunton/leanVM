module

public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Loop

/-!
# `walk::<Segment>`'s `WindowsExp` handler: the model's step

`runHintS` of `RHint.windowsExp value dest pos start width count` on a segment's machine
(`windowsExp_step`): the value's cell (`OutOfMemory` past `MAX_CELLS`), its word read by
`observe`, the destination's base for `min (pos + count) (2^32 - 1)` cells, then the loop's writes
of `g^window` from `pos` (`putEachSeg`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Fault Run cellAt runAt bitsBaseS runHintS wordBit wordOf inK window
  log2CeilWordS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach

@[expose] public section

/-- **`WindowsExp` on a segment's machine**, at frame `fp`. -/
def windowsExpM (fp value : Nat) (dest : Exec.BitsDest) (pos start width count : Nat)
    (s : SegMem GPow) : Except Fault (SegMem GPow) := do
  let c ← cellAt fp value
  let x := s.observe c
  let (bb, s1) ← bitsBaseS (M := SegMem GPow) fp dest (min (pos + count) (2 ^ 32 - 1)) x.2
  pure (putEachSeg s1 (bb + pos) (fun i ↦ ofK (g ^ window x.1.word start width i)) count)

end

public section

/-- **The model's `WindowsExp`** on a segment's machine is `windowsExpM`. -/
theorem windowsExp_step (r : Run) (value : Nat) (dest : Exec.BitsDest) (pos start width count sid : Nat)
    (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.windowsExp value dest pos start width count) sid s =
      (windowsExpM r.fp value dest pos start width count s).map (r, ·) := by
  unfold windowsExpM
  cases hc : cellAt r.fp value with
  | error e => simp [runHintS, hc, Except.map]
  | ok c =>
    cases hb : bitsBaseS (M := SegMem GPow) r.fp dest (min (pos + count) 4294967295)
        (s.observe c).2 with
    | error e => simp [runHintS, hc, hb, getS_seg, Except.map]
    | ok p => simp [runHintS, hc, hb, getS_seg, putEachS_eq, Except.map]

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp
