module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Join
public import ProverX64V3Clmul.Execute.WalkMem.BareKit
import ProverX64V3Clmul.Execute.WalkMem.BareFoot
import ProverX64V3Clmul.Execute.SegRun.Launch.Names
import ProverAsm.Heavy

/-!
# The claims' needs at the launch (x86-64)

`launch_narrow`: what a claim of the segments' job needs to stop only at a failed allocation (`SegJob.Narrow`), at 2006: the program's names are none and the streams' names are short.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem (BareKit bare_noLong)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n S : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {hc hd ha hpv hs hcv : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat}

/-- **At the launch.** -/
theorem launch_narrow (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hb : BareKit c.K) :
    (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Narrow st.data.dmem where
  short prog hw := by
    obtain ⟨ph, hsh, -⟩ := L.launch.env.1.shared
    obtain rfl : prog = ph.program.toNat := hw.2.symm.trans (c.K.shared_plan _ _ _ _ _ hsh).program.2
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact bare_noLong (hb _ _ _ _ _ hsh)
  names i hi v hv := by
    obtain ⟨_, sl, -, h8, hlt, -⟩ := L.keep.objs.names hs _ hH.run.streams i hi
    obtain rfl : v = sl := hv.2.symm.trans h8.2
    exact hlt.trans_le (by decide)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_narrow
