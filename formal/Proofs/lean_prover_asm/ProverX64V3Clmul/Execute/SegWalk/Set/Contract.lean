module

public import ProverAsm.Model.Segments.SegEmits
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.Set.Model
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Set` handler (x86-64): its contract

`Op::Set { o, k }` at `c.q` (`SetAt`: the offset's `u32` at `4`, the word's lanes at `8`, `16`,
`24`), from the handler's entry `.LBB520_838` (directive 4650) under `OpPre`:

- `c = fp + o < MAX_CELLS`: at the back edge (directive 9534), the machine stepped to
  `setMem c.s c k` (`OpNext`), which `set_step` (`Set/Model.lean`) says is the model's `runOpS`,
  the pc `pc + 1`, `fp` kept;
- `c ≥ MAX_CELLS`: at the error exit `.LBB520_1667` (directive 10452) with the `ExecError` of
  `OutOfMemory` at `192(%rsp)` (`OpErrOut`), the model's `.error .outOfMemory`;
- or a stop entry, in a callee or an allocation failure.

The handler writes in its frame only `fw`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **The op at `c.q` is `Set { o, k }`**: the offset's `u32` at `4`, the word's lanes at `8`,
`16`, `24`. -/
def SetAt (c : OpCtx) (o : Nat) (k : E) : Prop :=
  opWord c 4 4 = o ∧ opWord c 8 8 = k.c0.lane.toNat ∧ opWord c 16 8 = k.c1.lane.toNat ∧
    opWord c 24 8 = k.c2.lane.toNat

/-- What the handler writes in its frame: its scratch words (`32`, `48`, `64`, `96`), the error
at `192` (first the word for `spread`, then the pending counts' drain), the fault's tag at `528`,
table `2`'s header and count. -/
def fw (c : OpCtx) : BitVec 64 → Prop :=
  frameW c [(32, 8), (48, 8), (64, 8), (96, 8), (192, errBytes), (528, 4), (rowsOff 2, 32)]

/-- **The handler's exits**, its code placed at `k`, under the run `ρ`: the back edge with
`put_counted(fp + o, v)` and the row (the pc, `fp`, the cell's count and the bytecode count
before the step), the error exit with `OutOfMemory`, or a stop entry. -/
def Done [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (o : Nat) (v : E) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 9534) ∧ c.fp + o < maxCells ∧
    OpNext c (fw c) (setMem c.s (c.fp + o) v) (c.pc + 1) c.fp 2
      (drowFields c.pc c.fp [ProverAsm.Model.Segments.segCnt c.s (c.fp + o)] c.cnt) st.data) ∨
  (st.pc = Host.addrOf (k + 10452) ∧ maxCells ≤ c.fp + o ∧
    OpErrOut c (fw c) (faultTag .outOfMemory) 10452 st.data) ∨ ρ.Stp st

/-- **`Set`'s contract**: from the entry (directive 4650) to one of its exits (`Done`). -/
def Spec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (o : Nat) (v : E) : Prop :=
  Eventually ρ.tr (Done ρ k c o v) ⟨c.m0, Host.addrOf (k + 4650)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Set
