module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Model
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Contract

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64): its contract

`RHint::Log2Ceil { bits, dst, nbits, floor }` at `q` (`HintAt`, tag `8` at `0`; `bits` at `16`, `dst` at `4`, `nbits` at `8`, `floor` at `12`, read off the handler's
code), from the handler's entry `.LBB520_180` (directive 1076) under `HandlerPre`:
`PutEach.HSpec` of the model's `log2CeilM` (`Log2Ceil/Model.lean`): the next hint with
its machine, an error exit with its fault, or a stop entry.

`fw` is what the handler's code and its callees write in the frame: a callee's return slot, the
error or `heap_base`'s result at `192`, the fault at `528`, `bounded_dlog`'s result at `848`, and
the handler's own locals (the stores of the directives it reaches).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Prover
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutEach (BitsAt HSpec)

@[expose] public section

/-- **The hint at `q` is `RHint::Log2Ceil`**: its fields' words. -/
def HintAt (d : DataMem) (q : BitVec 64) (bits : Exec.BitsDest) (dst : Nat) (nbits : Nat) (floor : Nat) : Prop :=
    BitsAt d (q + 16#64) bits ∧
    WordAt d (q + 4#64) 4 dst ∧
    WordAt d (q + 8#64) 4 nbits ∧
    WordAt d (q + 12#64) 4 floor

/-- What the handler writes in its frame, offsets from `R`. -/
def fwRs : List (Nat × Nat) := [(24, 8), (48, 8), (144, 8), (160, 8), (504, 8), (1084, 4), (192, 104), (528, 88), (848, 64)]

/-- What the handler writes in its frame. -/
def fw (c : HCtx) : BitVec 64 → Prop := PutEach.frameW c fwRs

/-- **`Log2Ceil`'s contract**, its code placed at `k`, from its entry (directive 1076). -/
def Spec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (bits : Exec.BitsDest) (dst : Nat) (nbits : Nat) (floor : Nat) : Prop :=
  HSpec ρ k 1076 c (fw c) (log2CeilM c.fp bits dst nbits floor c.s)

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil
