module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Contract

/-!
# `walk::<Segment>`'s `WitnessHeap` handler (x86-64): its contract

`RHint::WitnessHeap { ptr, lo, len, .. }` at `q` (`HintAt`: `ptr`'s `u32` at `4`, `lo`'s at `8`,
`len`'s at `12`), from the handler's entry `.LBB520_92` (directive 582) under `WitnessPre` (the run
`r`'s streams at `sp`), `c.sid` the hint's stream; `a = fp + ptr`; `heap_base` of `a`
(`heapBaseS`, `HeapBaseE ρ`) the heap's base `hb` and the machine `s1`, or a fault:

- `a < MAX_CELLS`, the heap base `hb`, `hb + lo + len ≤ MAX_CELLS`, the stream's next entry `vs`
  (`popStream r.streams c.sid len = .ok (vs, st)`): at the next hint (directive 250), the values
  put from `hb + lo` on `s1` (`putRunSeg`), the streams `st` (`WitnessNext`), the model's
  `runHintS` (`Witness.witnessHeap_step`);
- as above but the pop failing with `f`: at `.LBB520_1580` (directive 9849), the machine `s1`,
  the error of `f` at `192(%rsp)` (`PopFailE`);
- `a ≥ MAX_CELLS`: at the error exit `.LBB520_1602` (directive 10079), the machine as at the entry,
  `OutOfMemory`, the error's first 12 bytes in RAX and EDX;
- `heap_base` faults (`NotInK`, `NotAGPower`): at the error exit `.LBB520_1586` (directive 9580),
  some machine with the entry's rows, the error at `192(%rsp)` with the fault's tag `2` or `3`;
- `hb + lo + len > MAX_CELLS`: at the error exit `.LBB520_1550` (directive 9593), the machine `s1`,
  `OutOfMemory`, the error's first 12 bytes in RAX and EBX;
- or a stop (an allocation failure).

It writes in its frame what `WitnessStack` does, `Stream::pop`'s result (72 bytes) at
`2384(%rsp)` and `heap_base`'s 72 bytes at `2672(%rsp)` (`fw`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessHeap

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (maxCells Run Stream heapBaseS popStream)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (outOfMemoryTag)
open Witness (putRunSeg)

@[expose] public section

/-- **The hint at `q` is `WitnessHeap { ptr, lo, len, .. }`**: `ptr`'s, `lo`'s and `len`'s `u32`s
at `4`, `8` and `12`. -/
def HintAt (d : DataMem) (q : BitVec 64) (ptr lo len : Nat) : Prop :=
  WordAt d (q + 4#64) 4 ptr ∧ WordAt d (q + 8#64) 4 lo ∧ WordAt d (q + 12#64) 4 len

/-- What the handler writes in its frame: `WitnessStack.fw`, `Stream::pop`'s 72-byte result at
`2384` and `heap_base`'s 72 bytes at `2672`. -/
def fw (c : HCtx) (p : BitVec 64) : Prop :=
  WitnessStack.fw c p ∨ InRange (c.R + 2384#64) 72 p ∨ InRange (c.R + 2672#64) 72 p

/-- **`WitnessHeap`'s ends**, its code placed at `k`, the run `r`'s streams at `sp`: the next hint, the error exit 9849 of a failed pop,
the error exits of a cell past `MAX_CELLS` (10079), of `heap_base`'s fault (9580) and of a run past `MAX_CELLS` (9593), or a stop. -/
abbrev SpecPost [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (r : Run) (sp : BitVec 64) (es : Nat → BitVec 64 × Nat)
    (ptr lo len : Nat) (m : MachineState) : Prop :=
  (m.pc = Host.addrOf (k + 250) ∧ c.fp + ptr < maxCells ∧
    ∃ hb s1, heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s = .ok (hb, s1) ∧
      hb + lo + len ≤ maxCells ∧
      ∃ vs st, popStream r.streams c.sid len = .ok (vs, st) ∧
        WitnessNext c (fw c) WitnessStack.kept (putRunSeg s1 (hb + lo) vs) sp st es m.data) ∨
  (m.pc = Host.addrOf (k + 9849) ∧ c.fp + ptr < maxCells ∧
    ∃ hb s1, heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s = .ok (hb, s1) ∧
      hb + lo + len ≤ maxCells ∧ ∃ f, popStream r.streams c.sid len = .error f ∧
        ErrOut c (fw c) WitnessStack.kept s1 (ErrStored c (faultTag f)) m.data) ∨
  (m.pc = Host.addrOf (k + 10079) ∧ maxCells ≤ c.fp + ptr ∧
    ErrOut c (fw c) WitnessStack.kept c.s (CellAddress.ErrIn c .rax .rdx outOfMemoryTag) m.data) ∨
  (m.pc = Host.addrOf (k + 9580) ∧ c.fp + ptr < maxCells ∧
    (∃ e, heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s = .error e) ∧
    ∃ s' tag, s'.seg.rows = c.s.seg.rows ∧ (tag = 2 ∨ tag = 3) ∧
      ErrOut c (fw c) WitnessStack.kept s' (ErrStored c tag) m.data) ∨
  (m.pc = Host.addrOf (k + 9593) ∧ c.fp + ptr < maxCells ∧
    ∃ hb s1, heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s = .ok (hb, s1) ∧
      maxCells < hb + lo + len ∧
      ErrOut c (fw c) WitnessStack.kept s1 (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) m.data) ∨
  ρ.Stp m

/-- **`WitnessHeap`'s contract**: from its entry, one of its ends. -/
def Spec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (r : Run) (sp : BitVec 64) (es : Nat → BitVec 64 × Nat)
    (ptr lo len : Nat) : Prop :=
  Eventually ρ.tr (SpecPost ρ k c r sp es ptr lo len) ⟨c.m0, Host.addrOf (k + 582)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessHeap
