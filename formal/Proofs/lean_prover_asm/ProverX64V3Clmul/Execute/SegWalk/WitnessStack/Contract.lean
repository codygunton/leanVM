module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Streams
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Model

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): its contract

`RHint::WitnessStack { base, len, .. }` at `q` (`HintAt`: `base`'s `u32` at `4`, `len`'s at `8`),
from the handler's entry `.LBB520_146` (directive 886) under `WitnessPre` (the run `r`'s streams at
`sp` in memory, their entries on the reads `rd`), `c.sid` the hint's stream; `b = fp + base`:

- `b + len ≤ MAX_CELLS`, the stream's next entry `vs` of `len` values (`popStream r.streams c.sid
  len = .ok (vs, st)`): at the next hint (directive 250), the values put from `b` on
  (`putRunSeg`), the streams `st` (`WitnessNext`), the model's `runHintS`
  (`Witness.witnessStack_step`);
- `b + len ≤ MAX_CELLS`, the pop failing with `f`: at `.LBB520_1580` (directive 9849), the machine
  as at the entry, the error of `f` at `192(%rsp)` (`Stream::pop`'s failing call is `PopFailE`'s,
  `Streams.lean`);
- `b + len > MAX_CELLS`: at the error exit `.LBB520_1550` (directive 9593), the machine as at the
  entry, `OutOfMemory`, the error's first 12 bytes in RAX and EBX;
- or a stop (a stream id past the streams' count is a bounds panic, which the proof excludes).

The handler writes in its frame what `FrameAddress` does, and `Stream::pop`'s result (72 bytes) at
`2312(%rsp)` and its copies at `24`, `32`, `48` and `144(%rsp)` (`fw`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (maxCells Run Stream popStream)
open FrameAddress (outOfMemoryTag)
open Witness (putRunSeg)

@[expose] public section

/-- **The hint at `q` is `WitnessStack { base, len, .. }`**: `base`'s `u32` at `4`, `len`'s at
`8`. -/
def HintAt (d : DataMem) (q : BitVec 64) (base len : Nat) : Prop :=
  WordAt d (q + 4#64) 4 base ∧ WordAt d (q + 8#64) 4 len

/-- What the handler writes in its frame: `FrameAddress.fw`, the loop's scratch words at `24`,
`32`, `48` and `144`, and `Stream::pop`'s 72-byte result at `2312`. -/
def fw (c : HCtx) (p : BitVec 64) : Prop :=
  FrameAddress.fw c p ∨ InRange (c.R + 24#64) 16 p ∨ InRange (c.R + 48#64) 8 p ∨
    InRange (c.R + 144#64) 8 p ∨ InRange (c.R + 2312#64) 72 p

/-- The registers `WitnessStack` keeps: R15. -/
def kept : List Reg64 := [.r15]

/-- **`WitnessStack`'s ends**, its code placed at `k`, the run `r`'s streams at `sp`: the next hint, the error exit 9849 of a failed pop,
the error exit 9593 of a run past `MAX_CELLS`, or a stop. -/
abbrev SpecPost [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (r : Run) (sp : BitVec 64) (es : Nat → BitVec 64 × Nat)
    (base len : Nat) (m : MachineState) : Prop :=
  (m.pc = Host.addrOf (k + 250) ∧ c.fp + base + len ≤ maxCells ∧
    ∃ vs st, popStream r.streams c.sid len = .ok (vs, st) ∧
      WitnessNext c (fw c) kept (putRunSeg c.s (c.fp + base) vs) sp st es m.data) ∨
  (m.pc = Host.addrOf (k + 9849) ∧ c.fp + base + len ≤ maxCells ∧
    ∃ f, popStream r.streams c.sid len = .error f ∧
      ErrOut c (fw c) kept c.s (ErrStored c (faultTag f)) m.data) ∨
  (m.pc = Host.addrOf (k + 9593) ∧ maxCells < c.fp + base + len ∧
    ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) m.data) ∨
  ρ.Stp m

/-- **`WitnessStack`'s contract**: from its entry, one of its ends. -/
def Spec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (r : Run) (sp : BitVec 64) (es : Nat → BitVec 64 × Nat)
    (base len : Nat) : Prop :=
  Eventually ρ.tr (SpecPost ρ k c r sp es base len) ⟨c.m0, Host.addrOf (k + 886)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
