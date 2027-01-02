module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Callees
public import ProverX64V3Clmul.Execute.WalkMem.BareKit
public import ProverX64V3Clmul.Execute.PopFail.Contract
import ProverX64V3Clmul.Execute.WalkMem.SitesShort
import ProverAsm.Heavy

/-!
# The claims of a dispatch stop only at a failed allocation (x86-64)

`launch_narrow`: what a claim of the segments' job needs for that (`SegJob.Narrow`), at 2006: the program has few bytes of names and lines, the call's reads have no long one (`hn`), and each segment's walk
has room for its lists (`hw`).
`claimRuns_narrow`: so the claims of each dispatch of the call run, with the stops `AllocAbort`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg WalkRoom segInit)
open ProverX64V3Clmul.Hints (GPowHdr tableLabel)
open ProverX64V3Clmul.Execute.WalkMem (ShortKit)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n S : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {hc hd ha hpv hs hcv : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat}

/-- **At the launch.** -/
theorem launch_narrow (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hb : ShortKit c.K)
    (hn : SegWalk.NoLong c.K.reads)
    (hw : ∀ (x : WalkState GPow) (p : Prediction Arg) (bs : List Nat) (i : Nat), WalkRoom c.plan (segInit x p bs i)) :
    (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Narrow st.data.dmem where
  short prog hw := by
    obtain ⟨ph, hsh, -⟩ := L.launch.env.1.shared
    obtain rfl : prog = ph.program.toNat := hw.2.symm.trans (c.K.shared_plan _ _ _ _ _ hsh).program.2
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (hb _ _ _ _ _ hsh).noLong
  names i hi := (L.keep.objs.names hs _ hH.run.streams i hi).few hn
  walk i := hw _ _ _ i

/-- **The claims' runs of each dispatch**, from the callees' placed code. -/
theorem claimRuns_narrow {ks : Nat} (hps : Placed ExecuteRunClosure0.code ks) (W : WorkerPlaced) (hS : c.rt.budget + 6128 ≤ S) (hal : (addrOf tableLabel).toNat % 8 = 0)
    (hb : ShortKit c.K) (hn : SegWalk.NoLong c.K.reads) (hw : ∀ (x : WalkState GPow) (p : Prediction Arg) (bs : List Nat) (i : Nat), WalkRoom c.plan (segInit x p bs i)) : ClaimRuns AllocAbort c S := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L hH hR A hSd hdr hro _ hs'
  exact launch_runs_at .alloc (fun _ _ h ↦ h) (.inr (launch_narrow L hH hb hn hw)) (fun _ _ hpc hr ⟨⟨l, hl, e⟩, h⟩ ↦ ⟨⟨l, hl, hpc.trans e⟩, h.1.of_eq hpc (congrArg (·.get64 .rdi) hr), h.2⟩)
    hps L hH hR A hSd (by omega) hdr hro hal (fun short ↦ callees_because W hS L hH hR short (fun _ h ↦ h)) hs'

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_narrow
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.claimRuns_narrow
