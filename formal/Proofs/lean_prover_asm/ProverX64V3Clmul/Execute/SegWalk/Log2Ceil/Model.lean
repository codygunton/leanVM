module

public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Loop

/-!
# `walk::<Segment>`'s `Log2Ceil` handler: the model's step

`runHintS` of `RHint.log2Ceil bits dst nbits floor` on a segment's machine (`log2Ceil_step`):
the bits' base, the word of their nonzero cells read in order by `observe` (`log2Word`, the code's
read loop), then the write of `g^max(⌈log2 word⌉, floor)` to the destination cell.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Fault Run cellAt runAt bitsBaseS runHintS wordBit wordOf inK window
  log2CeilWordS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach

@[expose] public section

/-- **The read loop**: from `(0, s)`, for `j < nbits`, cell `b + j` read by `observe`, bit `j` set
where its word is nonzero. -/
def log2Word (s : SegMem GPow) (b nbits : Nat) : Nat × SegMem GPow :=
  (List.range nbits).foldl (fun (p : Nat × SegMem GPow) j ↦
    let x := p.2.observe (b + j)
    (if x.1.word = 0 then p.1 else p.1 ||| 1 <<< j, x.2)) (0, s)

/-- `u128::BITS - (word - 1).leading_zeros()`: `⌈log2 word⌉`, `0` for `0` and `1`. -/
def ceilLog (w : Nat) : Nat := if w ≤ 1 then 0 else Nat.log2 (w - 1) + 1

/-- **`Log2Ceil` on a segment's machine**, at frame `fp`. -/
def log2CeilM (fp : Nat) (bits : Exec.BitsDest) (dst nbits floor : Nat) (s : SegMem GPow) :
    Except Fault (SegMem GPow) := do
  let (b, s1) ← bitsBaseS (M := SegMem GPow) fp bits nbits s
  let w := log2Word s1 b nbits
  let c ← cellAt fp dst
  pure (w.2.put c (ofK (g ^ max (ceilLog w.1) floor)))

end

public section

/-- One more read. -/
theorem log2Word_succ (s : SegMem GPow) (b j : Nat) :
    log2Word s b (j + 1) =
      (if ((log2Word s b j).2.observe (b + j)).1.word = 0 then (log2Word s b j).1
        else (log2Word s b j).1 ||| 1 <<< j, ((log2Word s b j).2.observe (b + j)).2) := by
  simp only [log2Word, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- **The model's read loop** on a segment's machine is `log2Word`. -/
theorem log2CeilWordS_eq (s : SegMem GPow) (b nbits : Nat) :
    log2CeilWordS (M := SegMem GPow) b nbits s = .ok (log2Word s b nbits) := by
  unfold log2CeilWordS log2Word
  generalize List.range nbits = l
  suffices ∀ (w : Nat) (s : SegMem GPow), l.foldlM (m := ProverAsm.Model.Execute.MachineM (SegMem GPow))
      (fun w j ↦ do
        let v ← ProverAsm.Model.Execute.Machine.getS (b + j)
        pure (if v = 0 then w else w ||| 1 <<< j)) w s =
      .ok (l.foldl (fun (p : Nat × SegMem GPow) j ↦
        let x := p.2.observe (b + j)
        (if x.1.word = 0 then p.1 else p.1 ||| 1 <<< j, x.2)) (w, s)) from this 0 s
  induction l with
  | nil => intro w s; rfl
  | cons j l ih =>
    intro w s
    simp only [List.foldlM_cons, ProverAsm.Model.Execute.MachineM.bind_apply, getS_seg,
      ProverAsm.Model.Execute.MachineM.pure_apply, List.foldl_cons]
    exact ih _ _

/-- **The model's `Log2Ceil`** on a segment's machine is `log2CeilM`. -/
theorem log2Ceil_step (r : Run) (bits : Exec.BitsDest) (dst nbits floor sid : Nat)
    (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.log2Ceil bits dst nbits floor) sid s =
      (log2CeilM r.fp bits dst nbits floor s).map (r, ·) := by
  unfold log2CeilM
  cases hb : bitsBaseS (M := SegMem GPow) r.fp bits nbits s with
  | error e => simp [runHintS, hb, Except.map]
  | ok p =>
    cases hc : cellAt r.fp dst with
    | error e => simp [runHintS, hb, hc, log2CeilWordS_eq, Except.map]
    | ok c => simp [runHintS, hb, hc, log2CeilWordS_eq, putS_seg, ceilLog, Except.map]

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil
