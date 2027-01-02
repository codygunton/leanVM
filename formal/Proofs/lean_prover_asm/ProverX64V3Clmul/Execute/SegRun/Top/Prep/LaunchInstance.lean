module

public import ProverX64V3Clmul.Pool.SegRun.Instance
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
import ProverAsm.Heavy

/-!
# At each launch the segments' claims are a job that the pool can run (x86-64)

**`launch_instance_at`**: `JobInstance`, the premise on the job in P.05's clauses on the segments' dispatch, for the job of the prover's own launch (`launchJob`). Its premises are those of `launch_runs_at` but for the pool's contract: the launch (`LIn`), its objects, the pool's place (`PoolSite`), and the contracts of the claims' callees. The call `c` is any: the one that was
entered with a pool, or the rebased one after the setup made the pool (`ColdPool.pool` is this `PoolSite`). So the lemma serves the warm clause and the cold one.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt tableLabel tableBytes tableCellZ tableCell_all ClaimTable inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunRoRegions segRunRoRegions_of_segJt segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (walkConsts segJtRegions workerFrame outBytes)
open ProverX64V3Clmul.Execute.SegRun.Worker (SegJob Callees seg_claims_at seg_use segJob_w)
open ProverX64V3Clmul.Execute.WalkMem (pageBytes)
open ProverX64V3Clmul.Pool.SegRun (cellJob cell_runs seg_dispatch_in seg_pass segCodeCold CellOut SegOut segVt segTrampoline)
open ProverX64V3Clmul.Pool.FinishCall (SiteG)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n S : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {q : BitVec 64} {hc hd ha hpv hs hcv : VecHdr}
  {ent : Nat → BitVec 64 × Nat} {pcs : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat}

/-- **The job of a launch is one that the pool can run**, at each memory that differs from the launch's in `IN_TASK` only. -/
theorem launch_instance_at {Stp J : MachineState → Prop} {ends : Prop → MachineState → Prop} (hC : CauseStops ends Stp) (hP : ∀ short st, allocN (Host.because short) st → ends short st)
    (hN : (∀ short st, AtAllocFailure st → ends short st) ∨ (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Narrow st.data.dmem)
    (hst : ∀ s st : MachineState, st.pc = s.pc → st.data.regs = s.data.regs → Stp s → J st) {ks : Nat} (hps : Placed ExecuteRunClosure0.code ks) (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hR : RoomIn yp p) (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem)
    (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) 
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q) (hal : (addrOf tableLabel).toNat % 8 = 0)
    (hcal : ∀ short, @JobCalleesAt (Host.because short) (ends short) c.rt (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem) {e : DataMem} (hs' : SameOutside st.data.dmem e (InRange (site c P σ l st.data.dmem).it 1)) :
    JobInstance (site c P σ l st.data.dmem) c.rt (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb) 16 e
      (CellOut (site c P σ l st.data.dmem) (segmentCount n c.threads) (tableCellZ (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages) (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Ran) J := by
  obtain ⟨own', hO, hn0, hhu, hcl⟩ := launch_claims hC hP hN hst hps L hH hR A hSd hbud hro hal hcal hs'
  exact fun {o m slot priv out J₀ I} ↦ cell_instance (ids := False) A.ctx (launch_jobPre (S := S) L hH A hro) hn0 (SegRun.Launch.threads_two_of_launch L.launch.pass.choose_spec.1) hhu
    L.launch.env.1.consts.1.2.1.2.1.2.1 (fun h ↦ h.elim) hO hcl

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_instance_at
