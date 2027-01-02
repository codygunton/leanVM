module

public import ProverAsm.Commit.X64.Keep.KeepPlace
public import ProverAsm.Commit.X64.Keep.SinkGoal
import ProverAsm.Heavy

/-!
# What the commitment asks of the code of its sink

`KeepSink`: for each pin, context, place of the model's flags and window, the contract of one call (`SinkSpec`) and the claims' steps on the window (`WinRealizedOnce`), at the place `keepPlace`. `keep_start` (`Keep/PubStart.lean`)
has it as its premise on the sink's code. `keepSink_placed` (`Keep/KeepSink.lean`) proves it.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host]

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
      ∀ w, 0 < w → w ≤ 2 ^ pin.b → WinRealizedOnceTo Stp InHole rt Ss (keepPlace σ0 T sc lanes m0 msg pin) cx a w

/-- `KeepSinkTo` with each stop entry as a stop. -/
abbrev KeepSink := KeepSinkTo AtStop

theorem KeepSinkTo.mono {Stp Stp' : MachineState → Prop} (hs : ∀ st, Stp st → Stp' st) {rt : Runtime} {Ss lanes : Nat}
    {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : KeepSinkTo Stp rt Ss lanes σ0 T pool wp cell sc msg m0) :
    KeepSinkTo Stp' rt Ss lanes σ0 T pool wp cell sc msg m0 := fun pin σ d hp cx hcx a hg ha ↦
  let ⟨h1, h2⟩ := h pin σ d hp cx hcx a hg ha
  ⟨h1.mono hs, fun w h3 h4 ↦ (h2 w h3 h4).mono hs⟩

end

end

end ProverAsm.Commit.X64.Keep
