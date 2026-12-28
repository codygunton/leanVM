module

public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverAsm.Model.Segments.E1
public import ProverX64V3Clmul.Execute.LoopEnv
import ProverAsm.Heavy

/-!
# The segments' dispatch's facts at `Launch` (2006) (x86-64)

- `threads_two_of_launch`: a dispatch has two threads or more. `qualifies` asks for two segments, and there are at most as many as threads. So the inline path of
  `map_collect` (fewer than two threads) is never taken from `Launch`;
- `launch_names`: the streams' names at the workers' entry.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)

public section

variable [Host] {c : Ctx}

/-- **A launch has two threads or more**: it has two segments, at most one a thread. -/
theorem threads_two_of_launch {s t v : WalkState GPow} {p : Prediction Arg} {n : Nat} (hv : Pass c s t p n v) : 2 ≤ c.threads :=
  Nat.le_trans (ProverAsm.Model.Segments.prep_segs hv.prep).1
    (ProverAsm.Model.Segments.segmentCount_le_threads n c.threads)

/-- **The streams' names at the workers' entry** (`WorkerPre.names`), from the cut `Launch`
(`Launch.names`): the call's shared reads among the workers' `Kr`, memory `d'` agreeing with
`Launch`'s on the streams' `Vec`'s header (at the `Run`) and block. The pool's job's `WorkerPre`
takes it. -/
theorem launch_names {yp : WalkState GPow} {st : MachineState}
    (hN : ∀ (hs : VecHdr) (len : Nat), VecHdrAt st.data.dmem c.ra hs len → ∀ i < yp.2.1.streams.size,
      SegWalk.StreamNameIn c.K.reads st.data.dmem (hs.ptr + BitVec.ofNat 64 (40 * i)))
    {Kr : BitVec 64 → Prop} (hKr : ∀ q, c.K.reads q → Kr q) {d' : DataMem} {hs : VecHdr}
    (hv : VecHdrAt d' c.ra hs yp.2.1.streams.size)
    (hag : ∀ q, InRange c.ra 24 q ∨ InRegions (hs.block 40) q →
      d'.get? q = st.data.dmem.get? q) :
    ∀ i < yp.2.1.streams.size,
      SegWalk.StreamNameIn Kr d' (hs.ptr + BitVec.ofNat 64 (40 * i)) := by
  have hv0 : VecHdrAt st.data.dmem c.ra hs yp.2.1.streams.size :=
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree hv fun q hq ↦ (hag q (.inl hq)).symm
  exact fun i hi ↦ (hN hs _ hv0 i hi).transfer hKr fun j hj ↦
    hag _ (.inr (LoopEnv.VecHdr.inBlock (size := 40) (Nat.lt_of_lt_of_le hi hv0.2.2.2) (by omega)))

end

#guard_axioms threads_two_of_launch
#guard_axioms launch_names

end ProverX64V3Clmul.Execute.SegRun.Launch
