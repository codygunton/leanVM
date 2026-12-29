module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Model
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Contract

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64): its contract

`RHint::BitDecompose { value, bits, nbits }` at `q` (`HintAt`, tag `9` at `0`; `value` at `4`, `bits` at `12`, `nbits` at `8`, read off the handler's
code), from the handler's entry `.LBB520_68` (directive 467) under `HandlerPre`:
`PutEach.HSpec` of the model's `bitDecomposeM` (`BitDecompose/Model.lean`): the next hint with
its machine, an error exit with its fault, or a stop entry.

`fw` is what the handler's code and its callees write in the frame: a callee's return slot, the
error or `heap_base`'s result at `192`, the fault at `528`, `bounded_dlog`'s result at `848`, and
the handler's own locals (the stores of the directives it reaches).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Prover
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutEach (BitsAt HSpec)

@[expose] public section

/-- **The hint at `q` is `RHint::BitDecompose`**: its fields' words. -/
def HintAt (d : DataMem) (q : BitVec 64) (value : Nat) (bits : Exec.BitsDest) (nbits : Nat) : Prop :=
    WordAt d (q + 4#64) 4 value ∧
    BitsAt d (q + 12#64) bits ∧
    WordAt d (q + 8#64) 4 nbits

/-- What the handler writes in its frame, offsets from `R`. -/
def fwRs : List (Nat × Nat) := [(24, 16), (48, 16), (1144, 8), (192, 104), (528, 88), (848, 64)]

/-- What the handler writes in its frame. -/
def fw (c : HCtx) : BitVec 64 → Prop := PutEach.frameW c fwRs

/-- **`BitDecompose`'s contract**, its code placed at `k`, from its entry (directive 467). -/
def Spec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (value : Nat) (bits : Exec.BitsDest) (nbits : Nat) : Prop :=
  HSpec ρ k 467 c (fw c) (bitDecomposeM c.fp value bits nbits c.s)

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose
