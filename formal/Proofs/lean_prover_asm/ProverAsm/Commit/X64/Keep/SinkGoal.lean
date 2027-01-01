module

public import ProverAsm.Commit.X64.Keep.RunStable
public import ProverAsm.Contract.Commit.TransformOnce
import ProverAsm.Heavy

/-!
# What the commitment asks of its sink

- `WinRealizedOnce Bad`: the sink's code realizes the claims' steps on a window (`SinkStepsRealizedOnce`), for the calls
  whose stacks are off `Bad`. The steps are those of the model with the opener (`runLab`).
- `KeepSink`: this for each pin, context, place of the model's flags and window, with the contract of one call
  (`SinkSpec`). `keep_start` (`Keep/PubStart.lean`) has it as its premise on the sink's code. `keepSink_placed`
  (`Keep/SinkCallees.lean`) proves it.

`transform`'s contract is not needed to state or to prove these facts.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {eff : Nat → List K → DataMem → DataMem}
  {Pre : Nat → List K → DataMem → Prop}

theorem merkleJob_eff : (merkleJob p base units uptr N cut lh tabs Arena Free eff Pre).eff = eff := rfl

theorem merkleJob_same :
    (merkleJob p base units uptr N cut lh tabs Arena Free eff Pre).Same = MerkleSame p Arena Free := rfl

end

section
variable [Host]

/-- **The sink's code realizes the published claims' steps on the window `w`** of `2^pin.b`, the initializer's call
split, for the calls whose stacks are off `Bad` (`SinkStepsRealizedOnce`, in the laid out program, with `Ss` bytes of
stack, synchronizing through some aligned words `L` and some `Once` words `W`, its writes off
`dispatchRo`). The job is `readJobP` with the model's
flags at `a`, its bytes `readJ`, its heap `readHeap`. The claims' steps are `runLab`. The code stops only in `Stp`. -/
def WinRealizedOnceTo (Stp : MachineState → Prop) (Bad : BitVec 64 → Prop) (rt : Runtime) (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches)
    (lanes : Nat) (m0 : MachineData) (msg : List K) (cx : Ctx) (pin : JPins) (a : BitVec 64) (w : Nat) : Prop :=
  ∃ (L : DataMem → List (BitVec 64 × Nat)) (W : BitVec 64 → Prop), (∀ d, AlignedWords (L d)) ∧
    SinkStepsRealizedOnceTo Stp Bad (dispatchRo T) Host.exe rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a)
      (readJ m0 lanes pin) (readHeap lanes m0 pin) T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (keepArgs m0 msg pin.b w pin.buf).firstRow cx.sh.b
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane)
      L W (runLab cx σ0 T sc lanes m0 pin a w) runL0 (readPReady cx σ0 T sc lanes m0 msg pin a w)
      (MerkleSame (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc))

/-- `WinRealizedOnceTo` with each stop entry as a stop. -/
abbrev WinRealizedOnce := WinRealizedOnceTo AtStop

/-- **What `commit_keeping`'s proof leaves open of the sink's code** at a start `m0` (the runtime at `σ0`, `T` workers,
the scratches `sc`, the message `msg`), `lanes` the builder's batch width, `Ss` the stack of `transform`'s sink. For
each pin's entry `d`, the Merkle sink's context `cx` and each gap `a` of `G0` unmapped bytes in `d` for the model's
flags (`FlagsGap`), all in the hole (`InHole`), for the published job `readJobP` with its flags at `a`: the sink's
contract for a call alone (`SinkSpec`), and on each window the sink's code realizing the claims' steps for the calls
whose stacks are off the hole, the initializer's call split (`WinRealizedOnceTo`). Both stop only in `Stp`.
`keepSink_named` proves it for the stop of `calloc`'s call.

**Only gaps in the hole.** `keep_start` uses the obligations at one gap, `2^62`. Such a gap exists: the
hole is unmapped at the start (`CommitPre`) and at each pin's entry (`PinStart`'s `HoleKept`), so `2^62` is one
(`flagsGap_of_hole`), and its `G0 ≤ 2^62` bytes are in the hole (`gap_in_hole`). So the smaller obligation is enough.
For a gap outside the hole the sink's `excl` can be false: a call's stack can hold the model's flags
(`sinkCodeSteps_stack_conflict`). The obligations hold for each gap in the hole, uniformly in `a`. -/
def KeepSinkTo (Stp : MachineState → Prop) (rt : Runtime) (Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 : MachineData) : Prop :=
  ∀ pin σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d → ∀ cx, KeepCtx cx T lanes m0 msg →
    ∀ a, FlagsGap cx.G0 d.dmem a → (∀ q, InRange a cx.G0 q → InHole q) →
      Sink.SinkSpecTo Stp rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
        (readHeap lanes m0 pin) ∧
      ∀ w, 0 < w → w ≤ 2 ^ pin.b → WinRealizedOnceTo Stp InHole rt Ss σ0 T sc lanes m0 msg cx pin a w

/-- `KeepSinkTo` with each stop entry as a stop. -/
abbrev KeepSink := KeepSinkTo AtStop

theorem WinRealizedOnceTo.mono {Stp Stp' : MachineState → Prop} (hs : ∀ st, Stp st → Stp' st) {Bad : BitVec 64 → Prop}
    {rt : Runtime} {Ss : Nat} {σ0 : RtState} {T : Nat} {sc : Scratches} {lanes : Nat} {m0 : MachineData} {msg : List K}
    {cx : Ctx} {pin : JPins} {a : BitVec 64} {w : Nat}
    (h : WinRealizedOnceTo Stp Bad rt Ss σ0 T sc lanes m0 msg cx pin a w) :
    WinRealizedOnceTo Stp' Bad rt Ss σ0 T sc lanes m0 msg cx pin a w :=
  let ⟨L, W, h1, h2⟩ := h
  ⟨L, W, h1, h2.mono hs⟩

theorem KeepSinkTo.mono {Stp Stp' : MachineState → Prop} (hs : ∀ st, Stp st → Stp' st) {rt : Runtime} {Ss lanes : Nat}
    {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : KeepSinkTo Stp rt Ss lanes σ0 T pool wp cell sc msg m0) :
    KeepSinkTo Stp' rt Ss lanes σ0 T pool wp cell sc msg m0 := fun pin σ d hp cx hcx a hg ha ↦
  let ⟨h1, h2⟩ := h pin σ d hp cx hcx a hg ha
  ⟨h1.mono hs, fun w h3 h4 ↦ (h2 w h3 h4).mono hs⟩

end

end

end ProverAsm.Commit.X64.Keep
