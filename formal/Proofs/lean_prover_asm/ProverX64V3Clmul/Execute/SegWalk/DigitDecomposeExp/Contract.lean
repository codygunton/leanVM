module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Model
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Contract

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64): its contract

`RHint::DigitDecomposeExp { value, dst, nbits, ndigits, digit_bits, start, start_cell }` at `q` (`HintAt`, tag `11` at `0`; `value` at `4`, `dst` at `24`, `nbits` at `8`, `ndigits` at `12`, `digitBits` at `16`, `start` at `20`, `startCell` at `32`, read off the handler's
code), from the handler's entry `.LBB520_45` (directive 347) under `HandlerPre`:
`PutEach.HSpec` of the model's `digitDecomposeExpM` (`DigitDecomposeExp/Model.lean`): the next hint with
its machine, an error exit with its fault, or a stop entry.

`fw` is what the handler's code and its callees write in the frame: a callee's return slot, the
error or `heap_base`'s result at `192`, the fault at `528`, `bounded_dlog`'s result at `848`, and
the handler's own locals (the stores of the directives it reaches).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Prover
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutEach (BitsAt frameW HSpec)

@[expose] public section

/-- **The hint at `q` is `RHint::DigitDecomposeExp`**: its fields' words. -/
def HintAt (d : DataMem) (q : BitVec 64) (value : Nat) (dst : Exec.BitsDest) (nbits : Nat) (ndigits : Nat) (digitBits : Nat) (start : Nat) (startCell : Option Nat) : Prop :=
    WordAt d (q + 4#64) 4 value ∧
    BitsAt d (q + 24#64) dst ∧
    WordAt d (q + 8#64) 4 nbits ∧
    WordAt d (q + 12#64) 4 ndigits ∧
    WordAt d (q + 16#64) 4 digitBits ∧
    WordAt d (q + 20#64) 4 start ∧
    (match startCell with | none => WordAt d (q + 32#64) 1 0 | some x => WordAt d (q + 32#64) 1 1 ∧ WordAt d (q + 36#64) 4 x)

/-- **The segment's own cells lie in its pages**: an own cell's page index is below the page
table's length. The handler's inlined `observe`s index the page table by an own cell's page (the
bounds panic, 9665, when not). -/
def OwnPaged (c : HCtx) : Prop := ∀ t, c.s.own t = true → t / pageCells < c.n

/-- What the handler writes in its frame, offsets from `R`. -/
def fwRs : List (Nat × Nat) := [(24, 8), (48, 8), (144, 8), (160, 8), (504, 8), (784, 8), (808, 4), (192, 104), (528, 88), (848, 64)]

/-- What the handler writes in its frame. -/
def fw (c : HCtx) : BitVec 64 → Prop := frameW c fwRs

/-- **`DigitDecomposeExp`'s contract**, its code placed at `k`, from its entry (directive 347). -/
def Spec [Host] (k : Nat) (c : HCtx) (value : Nat) (dst : Exec.BitsDest) (nbits : Nat) (ndigits : Nat) (digitBits : Nat) (start : Nat) (startCell : Option Nat) : Prop :=
  HSpec k 347 c (fw c) (digitDecomposeExpM c.fp value dst nbits ndigits digitBits start startCell c.s)

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp
