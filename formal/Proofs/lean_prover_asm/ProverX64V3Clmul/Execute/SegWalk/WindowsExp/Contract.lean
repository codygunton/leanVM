module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Model
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Contract

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64): its contract

`RHint::WindowsExp { value, dest, at, start, width, count }` at `q` (`HintAt`, tag `12` at `0`; `value` at `4`, `dest` at `24`, `pos` at `8`, `start` at `12`, `width` at `16`, `count` at `20`, read off the handler's
code), from the handler's entry `.LBB520_60` (directive 423) under `HandlerPre`:
`PutEach.HSpec` of the model's `windowsExpM` (`WindowsExp/Model.lean`): the next hint with
its machine, an error exit with its fault, or a stop entry.

`fw` is what the handler's code and its callees write in the frame: a callee's return slot, the
error or `heap_base`'s result at `192`, the fault at `528`, `bounded_dlog`'s result at `848`, and
the handler's own locals (the stores of the directives it reaches).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Prover
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutEach (BitsAt HSpec)

@[expose] public section

/-- **The hint at `q` is `RHint::WindowsExp`**: its fields' words. -/
def HintAt (d : DataMem) (q : BitVec 64) (value : Nat) (dest : Exec.BitsDest) (pos : Nat) (start : Nat) (width : Nat) (count : Nat) : Prop :=
    WordAt d (q + 4#64) 4 value ∧
    BitsAt d (q + 24#64) dest ∧
    WordAt d (q + 8#64) 4 pos ∧
    WordAt d (q + 12#64) 4 start ∧
    WordAt d (q + 16#64) 4 width ∧
    WordAt d (q + 20#64) 4 count

/-- **The windows lie in the word**: `start + width · count < 193`, the bound the handler's
`assert!(start + width * count <= 192)` checks (its panic at `.LBB520_1685`, 10592, is then dead).
The hint's well-formedness, a hypothesis of `spec`. -/
def WinBound (start width count : Nat) : Prop := start + width * count < 193

/-- What the handler writes in its frame, offsets from `R`. -/
def fwRs : List (Nat × Nat) := [(24, 8), (48, 16), (144, 8), (160, 4), (812, 4), (192, 104), (528, 88), (848, 64)]

/-- What the handler writes in its frame. -/
def fw (c : HCtx) : BitVec 64 → Prop := PutEach.frameW c fwRs

/-- **`WindowsExp`'s contract**, its code placed at `k`, from its entry (directive 423). -/
def Spec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (value : Nat) (dest : Exec.BitsDest) (pos : Nat) (start : Nat) (width : Nat) (count : Nat) : Prop :=
  HSpec ρ k 423 c (fw c) (windowsExpM c.fp value dest pos start width count c.s)

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp
