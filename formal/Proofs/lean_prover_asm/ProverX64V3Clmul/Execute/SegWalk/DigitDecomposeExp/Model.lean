module

public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Loop

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler: the model's step

`runHintS` of `RHint.digitDecomposeExp value dst nbits ndigits digitBits start startCell` on a
segment's machine (`digitDecomposeExp_step`): the value's cell, its word by `observe`, in `K`
(`NotInK`), its logarithm below `2^nbits` (else `NotAGPower`); the start, `start` or the
logarithm below `2^7` of the start cell's word (`startOf`); the digits' base, then the loop's
writes of `g^digit` (`putEachSeg`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Fault Run cellAt runAt bitsBaseS runHintS wordBit wordOf inK window
  log2CeilWordS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach

@[expose] public section

/-- The first digit's bit: `start`, or the logarithm below `2^7` of the word at `startCell`. -/
def startOf (fp start : Nat) (startCell : Option Nat) (s : SegMem GPow) :
    Except Fault (Nat × SegMem GPow) :=
  match startCell with
  | none => pure (start, s)
  | some cs => do
    let c ← cellAt fp cs
    let y := s.observe c
    let k ← inK y.1.word
    let some st := Exec.boundedDlog k 7 | throw (.notAGPower k)
    pure (st, y.2)

/-- Digit `j` of `n` from bit `st`, `digitBits` wide, as a power of `g`. -/
def digit (n st digitBits j : Nat) : E :=
  let fr := st + digitBits * j
  ofK (g ^ if 128 ≤ fr then 0 else n >>> fr &&& (2 ^ digitBits - 1))

/-- **`DigitDecomposeExp` on a segment's machine**, at frame `fp`. -/
def digitDecomposeExpM (fp value : Nat) (dst : Exec.BitsDest) (nbits ndigits digitBits start : Nat)
    (startCell : Option Nat) (s : SegMem GPow) : Except Fault (SegMem GPow) := do
  let c ← cellAt fp value
  let x := s.observe c
  let k ← inK x.1.word
  let some n := Exec.boundedDlog k nbits | throw (.notAGPower k)
  let (st, s1) ← startOf fp start startCell x.2
  let (bb, s2) ← bitsBaseS (M := SegMem GPow) fp dst ndigits s1
  pure (putEachSeg s2 bb (fun j ↦ digit n st digitBits j) ndigits)

end

public section

/-- **The model's `DigitDecomposeExp`** on a segment's machine is `digitDecomposeExpM`. -/
theorem digitDecomposeExp_step (r : Run) (value : Nat) (dst : Exec.BitsDest)
    (nbits ndigits digitBits start : Nat) (startCell : Option Nat) (sid : Nat) (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r
        (.digitDecomposeExp value dst nbits ndigits digitBits start startCell) sid s =
      (digitDecomposeExpM r.fp value dst nbits ndigits digitBits start startCell s).map (r, ·) := by
  unfold digitDecomposeExpM
  cases hc : cellAt r.fp value with
  | error e => simp [runHintS, hc, Except.map]
  | ok c =>
    cases hk : inK (s.observe c).1.word with
    | error e => simp [runHintS, hc, hk, getS_seg, Except.map]
    | ok k =>
      cases hn : Exec.boundedDlog k nbits with
      | none => simp [runHintS, hc, hk, hn, getS_seg, Except.map]
      | some n =>
        cases startCell with
        | none =>
          cases hb : bitsBaseS (M := SegMem GPow) r.fp dst ndigits (s.observe c).2 with
          | error e => simp [runHintS, startOf, hc, hk, hn, hb, getS_seg, Except.map]
          | ok p => simp [runHintS, startOf, digit, hc, hk, hn, hb, getS_seg, putEachS_eq, Except.map]
        | some cs =>
          cases hc2 : cellAt r.fp cs with
          | error e => simp [runHintS, startOf, hc, hk, hn, hc2, getS_seg, Except.map]
          | ok c2 =>
            cases hk2 : inK ((s.observe c).2.observe c2).1.word with
            | error e => simp [runHintS, startOf, hc, hk, hn, hc2, hk2, getS_seg, Except.map]
            | ok k2 =>
              cases hn2 : Exec.boundedDlog k2 7 with
              | none => simp [runHintS, startOf, hc, hk, hn, hc2, hk2, hn2, getS_seg, Except.map]
              | some st =>
                cases hb : bitsBaseS (M := SegMem GPow) r.fp dst ndigits
                    ((s.observe c).2.observe c2).2 with
                | error e =>
                  simp [runHintS, startOf, hc, hk, hn, hc2, hk2, hn2, hb, getS_seg, Except.map]
                | ok p =>
                  simp [runHintS, startOf, digit, hc, hk, hn, hc2, hk2, hn2, hb, getS_seg,
                    putEachS_eq, Except.map]

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp
