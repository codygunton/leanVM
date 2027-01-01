module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
public import ProverX64V3Clmul.Runtime.AllocAbort
import Elf.X64.Sym.Lemmas
import ProverAsm.Heavy

/-!
# Why the stops of the segments' dispatch have `resume_unwind` (x86-64)

The pool's contract takes only stops with `StopsOk`: each of them ends the process, or the entry of `resume_unwind` is among them.

- `joinStop_least`: `AtAllocFailure` names `raw_vec::handle_error` with any RDI, a capacity overflow's panic too. So each such set of stops with all of `AtAllocFailure`
  has `resume_unwind`: `JoinStop` is the least one.
- `allocAbort_ok`: with RDI not `0` there (`AllocAbort`) the set needs no `resume_unwind`; `allocAbort_not_resume`: and it does not have it.
- `launch_dispatch_to`: the dispatch with the pool set up ends at 2131 or at a stop of its claims, for each set of stops that the claims keep to. The site's own code
  adds none: with no claim's panic its test of the payload falls through.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Execute.SegRun (workerFrame)
open ProverX64V3Clmul.Hints (GPowHdr tableCellZ)
open ProverX64V3Clmul.Pool.SegRun (CellOut seg_dispatch_in)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-- **The stops that are failed allocations** may be a dispatch's, without `resume_unwind`. -/
theorem allocAbort_ok [Kraken.Labels] : StopsOk AllocAbort :=
  ⟨fun _ h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1, .inl fun _ h ↦ h.2⟩

/-- **A failed allocation's stop is not `resume_unwind`**, where that entry is at none of the allocation failures' addresses. -/
theorem allocAbort_not_resume [Kraken.Labels] (hne : ∀ l ∈ allocFailureEntries, Kraken.label! resumeUnwindLabel ≠ Kraken.label! l) {st : MachineState}
    (h : AllocAbort st) : st.pc ≠ Kraken.label! resumeUnwindLabel := fun e ↦
  have ⟨l, hl, hpc⟩ := h.1
  hne l hl (e.symm.trans hpc)

/-- **`JoinStop` is the least set of a dispatch's stops with all of `AtAllocFailure`**, where `raw_vec::handle_error` is at none of the aborting entries' addresses. -/
theorem joinStop_least [Kraken.Labels] {stop : MachineState → Prop} (hne : ∀ l ∈ abortEntries, Kraken.label! rawVecHandleErrorLabel ≠ Kraken.label! l)
    (hst : StopsOk stop) (ha : ∀ st, AtAllocFailure st → stop st) : ∀ st, JoinStop st → stop st := by
  intro st h
  refine h.elim (ha st) fun h ↦ ?_
  rcases hst.2 with hb | hr
  · -- a capacity overflow's panic is a stop, and it does not end the process
    let s : MachineState := ⟨{ st.data with regs := st.data.regs.set64 .rdi 0#64 }, Kraken.label! rawVecHandleErrorLabel⟩
    have hs : AtAllocFailure s := ⟨_, by simp [allocFailureEntries, rawVecHandleErrorLabel], rfl⟩
    rcases hb s (ha s hs) with ⟨l, hl, e⟩ | ⟨-, h0⟩
    · exact absurd e (hne l hl)
    · exact (h0 (show (st.data.regs.set64 .rdi 0#64).get64 .rdi = 0 from NativeRustcX64.Sym.get64_set64_self _ _ _)).elim
  · exact hr st h

/-- **The segments' dispatch, with the stops of its claims and no other** (`launch_dispatch` for each set `stop`). `hrun`: the job runs to those stops. -/
theorem launch_dispatch_to [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n S : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
    {σ : RtState} {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {hc hd ha hpv hs hcv : VecHdr}
    {ent : Nat → BitVec 64 × Nat} {pcs : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {stop : MachineState → Prop}
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (A : AtSite c P σ l tb (bl ++ own) st.data.dmem) (hSd : P.Sd = S + workerFrame)
    (hbud : c.rt.budget ≤ S) (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q) (hst : StopsOk stop)
    (hrun : ∀ e, SameOutside st.data.dmem e (InRange (site c P σ l st.data.dmem).it 1) →
      (site c P σ l st.data.dmem).JobRunsIn c.rt (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb) 16 e
        (CellOut (site c P σ l st.data.dmem) (segmentCount n c.threads) (tableCellZ (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages)
          (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Ran) stop) :
    Eventually (step1 Host.exe) (fun st' ↦ stop st' ∨ SegEnd c P σ l tb (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem (reg st.data .rbx) st') st := by
  have b := L.launch.base
  refine (seg_dispatch_in hp (by show c.rt.budget ≤ P.Sd; omega) A.ctx A.clear A.inTask L.launch.segs (launch_jobPre (S := S) L hH A.toPoolSite hro) hst
    (fun _ e _ hs' ↦ hrun e hs') b.at'.1 b.at'.2 b.df rfl).mono fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨-, hT, -⟩ | ⟨h1, -, h2⟩
  · exact .inl h1
  · exact absurd hT (Nat.not_lt.2 (SegRun.Launch.threads_two_of_launch L.launch.pass.choose_spec.1))
  · exact .inr ⟨h1, h2⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.allocAbort_ok
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.joinStop_least
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.allocAbort_not_resume
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_dispatch_to
