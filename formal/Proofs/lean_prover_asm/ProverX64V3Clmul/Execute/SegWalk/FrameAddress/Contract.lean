module

public import ProverX64V3Clmul.Execute.SegWalk.Handler
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Model
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): its contract

`RHint::FrameAddress { offset }` at `q` (`HintAt`: the offset's `u32` at `4`), from the handler's
entry `.LBB520_32` (directive 269) under `HandlerPre`:

- `k = fp + offset < MAX_CELLS`: at the next hint (directive 250), the machine stepped to
  `SegMem.gNote k` (`HandlerNext`), which `frameAddress_step` (`FrameAddress/Model.lean`) says is
  the model's `runHintS`;
- `k ≥ MAX_CELLS`: at the error exit `.LBB520_1567` (directive 9716) with the `ExecError` of
  `OutOfMemory` at `192(%rsp)` (`ErrOut`), the model's `.error .outOfMemory`;
- or a stop entry, in a callee.

The handler writes in its frame only a callee's return slot, the error's 104 bytes and the fault's
tag at `528(%rsp)` (`fw`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **The hint at `q` is `FrameAddress { offset := o }`**: the offset's `u32` at `4`. -/
def HintAt (d : DataMem) (q : BitVec 64) (o : Nat) : Prop := WordAt d (q + 4#64) 4 o

/-- What the handler writes in its frame: a callee's return slot (`R - 8`), the error at
`192(%rsp)`, the fault's tag at `528(%rsp)`. -/
def fw (c : HCtx) (p : BitVec 64) : Prop :=
  InRange (c.R - 8#64) 8 p ∨ InRange (c.R + 192#64) errBytes p ∨ InRange (c.R + 528#64) 4 p

/-- `Fault::OutOfMemory`'s tag. -/
abbrev outOfMemoryTag : Nat := 6

/-- **At the error exit**: the handler's end; the runtime from `c.σ` to `σ'`, memory changed only
in the runtime's memory, the callees' stack and the frame; the machine `c.s` held in the runtime's
`σ'`; the error at `192(%rsp)` (`ErrAt`), its fault `OutOfMemory`, owning the new blocks `eb`,
handed out and live. -/
structure ErrOut [Kraken.Labels] (c : HCtx) (m : MachineData) : Prop extends HandlerEnd c (fw c) m where
  err : ∃ σ' eb, ProverX64V3Clmul.KeccakGkr.Frame c.rt c.σ σ' c.W (fun _ ↦ False) c.m0 m ∧
    SegHeld σ' m.dmem c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb ∧ LiveSwap c.σ σ' [] eb ∧
    HandedAll (c.S + 8) c.σ σ' c.m0 m eb ∧ ErrAt m.dmem (c.R + 192#64) eb ∧
    WordAt m.dmem (c.R + 216#64) 4 outOfMemoryTag

/-- **`FrameAddress`'s contract**, its code placed at `k`: from the entry (directive 269), the
next hint with `g_note(fp + o)`, the error exit with `OutOfMemory`, or a stop entry. -/
def Spec [Host] (k : Nat) (c : HCtx) (o : Nat) : Prop :=
  Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = Host.addrOf (k + 250) ∧ c.fp + o < maxCells ∧
        HandlerNext c (fw c) (c.s.gNote (c.fp + o)) st.data) ∨
      (st.pc = Host.addrOf (k + 9716) ∧ maxCells ≤ c.fp + o ∧ ErrOut c st.data) ∨ AtStop st)
    ⟨c.m0, Host.addrOf (k + 269)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
