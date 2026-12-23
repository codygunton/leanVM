module

public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Model
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Contract

/-!
# `walk::<Segment>`'s `FieldLimbs` handler (x86-64): its contract

`RHint::FieldLimbs { value, base, len }` at `q` (`HintAt`, tag `13` at `0`; `value` at `4`, `base` at `8`, `len` at `12`, read off the handler's
code), from the handler's entry `.LBB520_138` (directive 843) under `HandlerPre`:
`PutEach.HSpec` of the model's `fieldLimbsM` (`FieldLimbs/Model.lean`): the next hint with
its machine, an error exit with its fault, or a stop entry.

`fw` is what the handler's code and its callees write in the frame: a callee's return slot, the
error or `heap_base`'s result at `192`, the fault at `528`, `bounded_dlog`'s result at `848`, and
the handler's own locals (the stores of the directives it reaches).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Prover
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutEach (BitsAt frameW HSpec)

@[expose] public section

/-- **The hint at `q` is `RHint::FieldLimbs`**: its fields' words. -/
def HintAt (d : DataMem) (q : BitVec 64) (value : Nat) (base : Nat) (len : Nat) : Prop :=
    WordAt d (q + 4#64) 4 value ∧
    WordAt d (q + 8#64) 4 base ∧
    WordAt d (q + 12#64) 4 len

/-- What the handler writes in its frame, offsets from `R`. -/
def fwRs : List (Nat × Nat) := [(24, 8), (48, 8), (184, 8), (480, 8), (776, 8), (192, 104), (528, 88), (848, 64)]

/-- What the handler writes in its frame. -/
def fw (c : HCtx) : BitVec 64 → Prop := frameW c fwRs

/-- **`FieldLimbs`'s contract**, its code placed at `k`, from its entry (directive 843). -/
def Spec [Host] (k : Nat) (c : HCtx) (value : Nat) (base : Nat) (len : Nat) : Prop :=
  HSpec k 843 c (fw c) (fieldLimbsM c.fp value base len c.s)

end

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs
