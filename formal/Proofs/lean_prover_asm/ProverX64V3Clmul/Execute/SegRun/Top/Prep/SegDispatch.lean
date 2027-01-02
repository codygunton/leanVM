module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegJobOk
public import ProverX64V3Clmul.Execute.SegRun.Top.Site
public import ProverX64V3Clmul.Pool.SegRun.Once
public import ProverX64V3Clmul.Pool.SegRun.ColdCode
public import ProverX64V3Clmul.Shim.Spec
import ProverAsm.Heavy

/-!
# The segments' dispatch from `Launch` (2006) to the end of the dispatch (2131) (x86-64)

- `launch_jobPre`: the segments' job at `Launch`, with the pool's site (`PoolSite`), is a job that the pool may run (`SiteG.JobPreWide`);
- `launch_runs`: the job runs (`SiteG.JobRunsIn`): each claim's walk is `seg_claims`';
- `launch_dispatch`: the dispatch with the pool set up, from 2006; `launch_dispatch_cold`: from the lock (2028), after the setup in the call. There are two threads or
  more (`threads_two_of_launch`), so the inline call does not occur.

Premises that are not facts of the launch: `hro`, the read-only data and the plan are none of the pool's bytes; the callees' contracts under a claim's run (`JobCallees`); `TABLE`'s
alignment.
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

/-- The worker's precondition does not name the cause of a refused request. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.WorkerPre.because [Host] {T : Type} {K : SegRun.WalkKit T} {rt S σ plan s p bs E hc hd ha hp hs hcv es pcs pg n m}
    (h : SegRun.WorkerPre K rt S σ plan s p bs E hc hd ha hp hs hcv es pcs pg n m) (short : Prop) : @SegRun.WorkerPre (Host.because short) T K rt S σ plan s p bs E hc hd ha hp hs hcv es pcs pg n m := by
  because_of h at short

/-- Nor do the facts of a job's claims. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Worker.SegJob.ClaimAt.because [H : Host] {j : SegJob GPow} {e : DataMem} {rt : Runtime} {lo hi : Nat} {σ : RtState} {m : MachineData}
    (h : j.ClaimAt e rt lo hi σ m) (short : Prop) : letI : Host := Host.because short; j.ClaimAt e rt lo hi σ m := by
  because_of h at short

theorem _root_.ProverX64V3Clmul.Execute.SegRun.Worker.SegJob.Ok.because [H : Host] {j : SegJob GPow} {e : DataMem} {J : BitVec 64 → Prop} (h : j.Ok e J) (short : Prop) :
    letI : Host := Host.because short; j.Ok e J := by
  have a : letI : Host := Host.because short; ∀ rt σ m lo hi, lo < hi → hi ≤ j.segs → j.ClaimAt e rt lo hi σ m → (j.call rt σ m).Entry := fun rt σ m lo hi h1 h2 h3 ↦
    SegRun.WorkerPre.because (h.pre rt σ m lo hi h1 h2 (@SegJob.ClaimAt.because (Host.because short) _ _ _ _ _ _ _ h3 H.refuses)) short
  because_of h at short

theorem _root_.ProverX64V3Clmul.Execute.SegRun.Worker.SegJob.Narrow.because [Host] {j : SegJob GPow} {e : DataMem} (h : j.Narrow e) (short : Prop) : letI : Host := Host.because short; j.Narrow e := by
  because_of h at short

end

@[expose] public section

/-- The segments' job for the pool: what its claims write is their outputs, their own cells and `TABLE`. -/
abbrev segPassJob [Host] (j : SegJob GPow) (e : DataMem) (tb : Option GPowHdr) : ProverX64V3Clmul.Pool.FinishCall.PassJob :=
  cellJob j.segs (jobBytes j e tb) (j.Rd e) (fun q ↦ j.Wr 0 j.segs q ∨ InRange (addrOf tableLabel) tableBytes q) (fun c q ↦ c.stop ≤ j.segs ∧ j.W c q) (tableCellZ j.Pages)

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n S : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {q : BitVec 64} {hc hd ha hpv hs hcv : VecHdr}
  {ent : Nat → BitVec 64 × Nat} {pcs : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat}

/-- **A byte of the job is in the frame, or no part of the dispatch touches it.** -/
theorem launch_quiet (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q)
    (h : jobBytes (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb q) :
    (∃ i, 24 ≤ i ∧ i < 2448 ∧ c.R + BitVec.ofNat 64 i = q) ∨ QuietRo (site c P σ l st.data.dmem) q := by
  have k : ∀ {q}, Quiet (site c P σ l st.data.dmem) q → QuietRo (site c P σ l st.data.dmem) q := fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  have blk : ∀ {b : Region} {q}, b ∈ bl ++ own → InRange b.1 b.2 q → QuietRo (site c P σ l st.data.dmem) q := fun hb h ↦ k (A.blk_quiet L.sofar hb h)
  have touch : ∀ {q}, (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Wr 0 (segmentCount n c.threads) q ∨ (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages q → QuietRo (site c P σ l st.data.dmem) q := fun h ↦ by
    obtain ⟨b, hb, -, h⟩ := launchJob_touch L h
    exact blk hb h
  rcases h with h | h | h | h
  · rcases launchJob_rd L hH h with h | ⟨x, hx, h⟩ | ⟨-, i, -, hb, h⟩
    · rcases h with h | h | h | h | ⟨b, hb, -, -, h⟩
      · exact .inl h
      · exact .inr (k (A.objs q ⟨_, ra_obj c, h⟩))
      · exact .inr (hro q (constRead_ro h))
      · exact .inr (A.ro q ⟨_, low_mem, h⟩)
      · exact .inr (blk hb h)
    · rcases List.mem_append.mp hx with hx | hx
      · exact .inr (hro q (walk_ro c ⟨x, hx, h⟩))
      · exact .inr (A.ro q ⟨x, segRunRoRegions_of_segJt hx, h⟩)
    · exact .inr (blk (List.mem_append_left _ hb) h)
  · exact .inr (touch (.inl h))
  · exact .inr (touch (.inr h))
  · exact .inr (k (A.table q h))

/-- **What the job writes, no part of the dispatch reads or writes.** -/
private theorem launch_wr (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem)
    (h : (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Wr 0 (segmentCount n c.threads) q ∨ InRange (addrOf tableLabel) tableBytes q) : Quiet (site c P σ l st.data.dmem) q := by
  rcases h with h | h
  · obtain ⟨b, hb, -, h⟩ := launchJob_touch L (.inl h)
    exact A.blk_quiet L.sofar hb h
  · exact A.table q (.inl h)

/-- **The segments' job at `Launch` is one that the pool may run** (see the module's docstring). -/
theorem launch_jobPre (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q) :
    (site c P σ l st.data.dmem).JobPreWide (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb) := by
  have vt : (addrOf segVt, ProverAsm.Runtime.vtableCall + 8) ∈ segRunRoRegions := List.mem_append_left _ List.mem_cons_self
  have vtIn : ∀ {q}, InRange (addrOf segVt + BitVec.ofNat 64 ProverAsm.Runtime.vtableCall) 8 q → InRegions segRunRoRegions q := fun hq ↦
    ⟨_, vt, ProverX64V3Clmul.Hints.inRange_sub (o := ProverAsm.Runtime.vtableCall) (M := ProverAsm.Runtime.vtableCall + 8) (by decide) hq⟩
  exact {
    at_ := fun q hq ↦ by
      rcases launch_quiet L hH A hro hq with ⟨i, h1, h2, rfl⟩ | h
      · refine .inl ?_
        show InRange (c.R + BitVec.ofNat 64 24) 2424 _
        rw [show c.R + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 24 + BitVec.ofNat 64 (i - 24) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h1]]
        exact inRange_off0 (by omega)
      · exact .inr h.1
    free := fun _ q hq hS ↦ by
      rcases launch_quiet L hH A hro hq with ⟨i, h1, h2, rfl⟩ | h
      · exact absurd ((stk_iff c st.data.dmem _).2 (fr_stack L.sofar h2)) hS.stk
      · exact A.quietRo_pool h
    rd := fun _ h ↦ .inl h
    wr := fun _ q h ↦ by
      rcases h with ⟨h1, h2⟩ | h
      · exact .inl (Worker.wr_sub (Nat.zero_le _) h1 h2)
      · exact .inr (tableCell_all.mp h)
    wrJ := fun q h ↦ by
      have hQ := launch_wr L A h
      exact ⟨h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr (.inl h))), hQ.1, fun hs ↦ hs.elim hQ.2.1 hQ.2.2.1, hQ.2.2.2⟩
    vt := by
      have h0 := L.orig.segRo.1.1.2.2.2.2.2
      exact h0.of_agree fun i hi ↦ (L.segRo (vtIn (inRange_off0 hi))).2.2
    vtNw := (L.orig.segRo.2 _ vt).2.1
    vtOff := fun q hq ↦ by
      have h := vtIn hq
      have hS := (A.ro q h).1
      refine ⟨hS, fun hw ↦ ?_, fun hs ↦ hS.stk ((stk_iff c st.data.dmem q).2 hs)⟩
      rcases hw with hw | hw
      · obtain ⟨b, hb, -, hin⟩ := launchJob_touch L (.inl hw)
        exact (L.segRo h).2.1 ⟨b, L.sofar.live_of_lv hb, hin⟩
      · exact L.segRo_notTable h (.inl hw)
    tasks := by
      have h := (L.sofar.apart.2.2 _ (L.sofar.live_of_lv (List.mem_append_right bl L.keep.keep.out))).2.2.2.1
      have h : 584 * segmentCount n c.threads < 2 ^ 56 := h
      show segmentCount n c.threads < 2 ^ 55
      omega
    ed := show (448 : Nat) < 2448 by decide }

/-- **The stops of a claim of the segments' dispatch**: an allocation failure, or the entry at which the dispatcher raises a claim's panic again. -/
@[expose] def JoinStop (st : MachineState) : Prop := AtAllocFailure st ∨ st.pc = Kraken.label! resumeUnwindLabel

theorem joinStop_ok : StopsOk JoinStop :=
  ⟨fun _ h ↦ h.elim ProverX64V3Clmul.Shim.atStop_of_atAllocFailure fun h ↦ ⟨resumeUnwindLabel, by decide +kernel, h⟩, .inr fun _ h ↦ .inr h⟩

/-- **`JobCallees` for a claim's run with the stops `Stp`.** -/
@[expose] def JobCalleesAt (Stp : MachineState → Prop) (rt : Runtime) (j : SegJob GPow) (d : DataMem) : Prop :=
  ∀ tb cl m, ClaimTable (j.F d) j.Sd (j.Rd0 d) (j.W cl) j.Pages m m.dmem → (∀ q, InWords (j.F d) q → ¬ GBase j.Sd (j.Rd0 d) (j.W cl) (tableCellZ j.Pages).B m q) →
    Callees ({ onceCfg (tableCellZ j.Pages) (j.F d) rt j.Sd tb (j.Rd0 d) (j.W cl) m with Stp := Stp } : RunCfg) j.K (ghostRt rt j.Sd tb (j.Rd0 d) (j.W cl) (tableCellZ j.Pages).B m) j.S

/-- **The callees' contracts under each claim's run of the job** `j`, whose bytes are as in `d`: the claims' walks take them (`seg_claims`). -/
@[expose] def JobCallees (rt : Runtime) (j : SegJob GPow) (d : DataMem) : Prop := ∀ short : Prop, @JobCalleesAt (Host.because short) AtAllocFailure rt j d

/-- **The claims of a launch, as the pool takes them**: the stops `own` that they have for each cause, each claim's confined walk, and the use of `TABLE`, at each publication of the job. `launch_runs_at` and `launch_instance_at` (`Prep/LaunchInstance.lean`) take the dispatch from it. Its premises are those of `launch_runs_at`. -/
theorem launch_claims {Stp J : MachineState → Prop} {ends : Prop → MachineState → Prop} (hC : CauseStops ends Stp) (hP : ∀ short st, allocN (Host.because short) st → ends short st)
    (hN : (∀ short st, AtAllocFailure st → ends short st) ∨ (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Narrow st.data.dmem)
    (hst : ∀ s st : MachineState, st.pc = s.pc → st.data.regs = s.data.regs → Stp s → J st) {ks : Nat} (hps : Placed ExecuteRunClosure0.code ks) (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hR : RoomIn yp p) (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem)
    (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q) (hal : (addrOf tableLabel).toNat % 8 = 0)
    (hcal : ∀ short, @JobCalleesAt (Host.because short) (ends short) c.rt (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem) {e : DataMem} (hs' : SameOutside st.data.dmem e (InRange (site c P σ l st.data.dmem).it 1)) :
    ∃ own' : Prop → MachineState → Prop, CauseStops own' J ∧ 0 < segmentCount n c.threads ∧ HoleUnmapped (site c P σ l st.data.dmem).d ∧
      ∀ m : MachineData, (site c P σ l st.data.dmem).Pub (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb) 16 e m.dmem → rspOf m = (site c P σ l st.data.dmem).R - 8#64 → reg m .rdi = (site c P σ l st.data.dmem).p →
        (∀ short : Prop, ∃ N, @ClaimRunOnce (Host.because short) (tableCellZ (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages) c.rt (site c P σ l st.data.dmem).Sd (site c P σ l st.data.dmem).T (site c P σ l st.data.dmem).tbs False ((site c P σ l st.data.dmem).jobOf (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb)) (site c P σ l st.data.dmem).cell
          (jobBytes (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb) (fun _ ↦ (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb).Rd) (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb).W (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Ran N (fun st ↦ own' short st ∨ J st) m.dmem) ∧
        OnceUse (site c P σ l st.data.dmem).T (segmentCount n c.threads) (jobBytes (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb) (tableCellZ (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages) (fun _ ↦ (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb).Rd) (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb).W (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Ran m.dmem := by
  have hj := launch_jobPre (S := S) L hH A hro
  have hk := launchJob_ok (S := S) L hH hR
  have hn0 : 0 < segmentCount n c.threads := by
    have := L.now.segs2
    rw [L.segs] at this
    omega
  have hhu : HoleUnmapped st.data.dmem := fun q hq ↦ L.sofar.hole q hq (L.layout.hole q hq)
  have hT : DlogTableAt σ st.data.dmem tb := L.launch.env.1.table.1
  -- the claims' stops as the pool sees them, for each cause
  let own' : Prop → MachineState → Prop := fun short u ↦ ∃ s : MachineState, u.pc = s.pc ∧ u.data.regs = s.data.regs ∧ ends short s
  have hO : CauseStops own' J := ⟨fun short h u ⟨s, h1, h2, h3⟩ ↦ hst s u h1 h2 (hC.here short h s h3), fun short u ⟨s, h1, h2, h3⟩ ↦ (hC.ends short s h3).imp (hst s u h1 h2)
    fun ⟨⟨l, hl, e⟩, h⟩ ↦ ⟨⟨l, hl, h1.trans e⟩, h.of_eq h1 (congrArg (·.get64 .rdi) h2)⟩⟩
  have hG := fun short : Prop ↦ @seg_claims_at GPow _ _ (Host.because short)
  have hN := fun short : Prop ↦ hG short (rt := c.rt) (T' := c.threads) (tbs := P.tbs) (cell := P.cell) (stop := fun u ↦ own' short u ∨ J u)
    (job := (site c P σ l st.data.dmem).jobOf (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb)) hps (hk.because short) hbud (hP short)
    (hN.imp (· short) (·.because short)) (fun s u h1 h2 h3 ↦ .inl ⟨s, h1, h2, h3⟩) (hcal short) rfl rfl rfl
  refine ⟨own', hO, hn0, hhu, fun m Pb _ _ ↦ ?_⟩
  -- the job's bytes are as at the launch
  have hsame : ∀ q, jobBytes (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb q → m.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    rcases launch_quiet L hH A hro hq with ⟨i, h1, h2, rfl⟩ | h
    · exact (Pb.fr i h2 (.inr h1)).trans (hs' _ (ProverX64V3Clmul.Pool.SegRun.frame_not_it A.ctx h2))
    · exact Pb.near.still h.1
  have hw := fun (cl : Claim) (h : ClaimOf c.threads (segmentCount n c.threads) cl) ↦ segJob_w (j := (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs)) h
  have hrt := Pb.near.rtAt A.ctx
  have hF : (site c P σ l st.data.dmem).Sd = (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Sd := hSd
  refine ⟨?_, ?_⟩
  · intro short
    rw [hF]
    obtain ⟨N, hN⟩ := hN short
    have g := @ClaimRunOnce.congr (Host.because short)
    exact ⟨N, g hw (hN m.dmem fun q hq ↦ hsame q (hq.elim .inl fun h ↦ .inr (.inl h)))⟩
  · refine (seg_use hk (hT.of_agree fun q hq ↦ Pb.near.still (A.table q hq).1) hal (fun h e q hq ↦ ?_) hrt.2.2 hrt.2.1).congr hw
    have hm : TableMem tb q := .inr ⟨h, e, hq⟩
    exact ⟨.inr (.inr (.inr hm)), fun h ↦ launchJob_notTable L hH h hm⟩

/-- **`launch_runs` for each stop set `Stp`** of the claims' runs, `J` their stops as the pool sees them: `Stp` has every allocation failure, or the failed allocations and the claims
need no more (`hN`). `ends` names `Stp` for each cause of a refused request. -/
theorem launch_runs_at {Stp J : MachineState → Prop} {ends : Prop → MachineState → Prop} (hC : CauseStops ends Stp) (hP : ∀ short st, allocN (Host.because short) st → ends short st)
    (hN : (∀ short st, AtAllocFailure st → ends short st) ∨ (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Narrow st.data.dmem)
    (hst : ∀ s st : MachineState, st.pc = s.pc → st.data.regs = s.data.regs → Stp s → J st) {ks : Nat} (hps : Placed ExecuteRunClosure0.code ks) (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hR : RoomIn yp p) (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem)
    (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt P.Sd P.cell P.off)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q) (hal : (addrOf tableLabel).toNat % 8 = 0)
    (hcal : ∀ short, @JobCalleesAt (Host.because short) (ends short) c.rt (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem) {e : DataMem} (hs' : SameOutside st.data.dmem e (InRange (site c P σ l st.data.dmem).it 1)) :
    (site c P σ l st.data.dmem).JobRunsIn c.rt (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb) 16 e
      (CellOut (site c P σ l st.data.dmem) (segmentCount n c.threads) (tableCellZ (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages) (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Ran) J := by
  obtain ⟨own', hO, hn0, hhu, hcl⟩ := launch_claims hC hP hN hst hps L hH hR A hSd hbud hro hal hcal hs'
  exact fun {o m slot priv out J₀ I} ↦ cell_runs (ids := False) hdr A.ctx (launch_jobPre (S := S) L hH A hro) hn0 (SegRun.Launch.threads_two_of_launch L.launch.pass.choose_spec.1) hhu
    L.launch.env.1.consts.1.2.1.2.1.2.1 (fun h ↦ h.elim) hO hcl

/-- **The segments' job runs** at each memory that differs from the launch's in `IN_TASK` only: each claim's walk is `seg_claims`'. -/
theorem launch_runs {ks : Nat} (hps : Placed ExecuteRunClosure0.code ks) (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hR : RoomIn yp p) (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem)
    (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt P.Sd P.cell P.off)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q) (hal : (addrOf tableLabel).toNat % 8 = 0)
    (hcal : JobCallees c.rt (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem) {e : DataMem} (hs' : SameOutside st.data.dmem e (InRange (site c P σ l st.data.dmem).it 1)) :
    (site c P σ l st.data.dmem).JobRunsIn c.rt (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb) 16 e
      (CellOut (site c P σ l st.data.dmem) (segmentCount n c.threads) (tableCellZ (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages) (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Ran) JoinStop :=
  launch_runs_at .plain (fun _ _ h ↦ h.1) (.inl fun _ _ h ↦ h) (fun _ _ hpc _ ⟨l, hl, e⟩ ↦ .inl ⟨l, hl, hpc.trans e⟩) hps L hH hR A hSd hbud hdr hro hal hcal hs'

/-- **The segments' job `j` runs**, with the claims' stops in `J`, at each memory that differs from the launch's, `d`, in `IN_TASK` only. -/
@[expose] def LaunchRuns (J : MachineState → Prop) (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (j : SegJob GPow) (tb : Option GPowHdr) (d : DataMem) : Prop :=
  ∀ {e : DataMem}, SameOutside d e (InRange (site c P σ l d).it 1) →
    (site c P σ l d).JobRunsIn c.rt (segPassJob j d tb) 16 e (CellOut (site c P σ l d) j.segs (tableCellZ j.Pages) j.Ran) J

/-- **What the dispatch leaves at 2131** (`SegOut`). -/
@[expose] def SegEnd (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (tb : Option GPowHdr) (j : SegJob GPow) (d : DataMem) (b : BitVec 64)
    (st' : MachineState) : Prop :=
  st'.pc = Host.addrOf (c.k + 2131) ∧ SegOut (site c P σ l d) c.rt (segPassJob j d tb) (CellOut (site c P σ l d) j.segs (tableCellZ j.Pages) j.Ran) b st'.data

/-- **The segments' dispatch** with the pool set up, for each stop set `J` of its claims (`hr`), from 2006 to 2131 or a stop. -/
theorem launch_dispatch_at {J : MachineState → Prop} (hJ : StopsOk J) (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (A : AtSite c P σ l tb (bl ++ own) st.data.dmem) (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q)
    (hr : LaunchRuns J c P σ l (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) tb st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ SegEnd c P σ l tb (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem (reg st.data .rbx) st') st := by
  have b := L.launch.base
  refine (seg_dispatch_in hp (by show c.rt.budget ≤ P.Sd; omega) A.ctx A.clear A.inTask L.launch.segs (launch_jobPre (S := S) L hH A.toPoolSite hro) hJ
    (fun _ _ _ hs' ↦ hr hs') b.at'.1 b.at'.2 b.df rfl).mono fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨-, hT, -⟩ | ⟨h1, -, h2⟩
  · exact .inl h1
  · exact absurd hT (Nat.not_lt.2 (SegRun.Launch.threads_two_of_launch L.launch.pass.choose_spec.1))
  · exact .inr ⟨h1, h2⟩

/-- **The segments' dispatch** with the pool set up, from 2006 to 2131 or a stop. -/
theorem launch_dispatch {ks : Nat} (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (hps : Placed ExecuteRunClosure0.code ks)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hR : RoomIn yp p)
    (A : AtSite c P σ l tb (bl ++ own) st.data.dmem) (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S)
    (hdr : DrainSpecMachine c.rt P.Sd P.cell P.off) (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q)
    (hal : (addrOf tableLabel).toNat % 8 = 0) (hcal : JobCallees c.rt (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ JoinStop st' ∨ SegEnd c P σ l tb (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem (reg st.data .rbx) st') st :=
  launch_dispatch_at joinStop_ok hp L hH A hSd hbud hro fun hs' ↦ launch_runs hps L hH hR A.toPoolSite hSd hbud hdr hro hal hcal hs'

/-- **The segments' dispatch** after the pool's setup in the call, for each stop set `J` of its claims (`hr`), from 2028 to 2131 or a stop. -/
theorem launch_dispatch_cold_at {J : MachineState → Prop} (hJ : StopsOk J) (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem) (hit : WordAt st.data.dmem (c.R + BitVec.ofNat 64 64) 8 (site c P σ l st.data.dmem).it.toNat)
    (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q)
    (hr : LaunchRuns J c P σ l (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) tb st.data.dmem)
    {st1 : MachineState} (hpc : st1.pc = Host.addrOf (c.k + 2028)) (hdata : st1.data = st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ SegEnd c P σ l tb (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem (reg st.data .rbx) st') st1 := by
  have b := L.launch.base
  have h := seg_pass (stop := J) (st := st1) segCodeCold ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hp (by show c.rt.budget ≤ P.Sd; omega) A.ctx
    (SegRun.Launch.threads_two_of_launch L.launch.pass.choose_spec.1) hit L.launch.segs (launch_jobPre (S := S) L hH A hro)
    (fun _ _ hs' ↦ hr hs') hpc (hdata ▸ b.at'.2) (hdata ▸ b.df) (hdata ▸ fun _ h ↦ h) (hdata ▸ fun _ _ ↦ rfl) hJ
  rw [hdata] at h
  exact h

/-- **The segments' dispatch** after the pool's setup in the call, from 2028 to 2131 or a stop: `st` has the launch's facts and `st1`, at the lock, its data. -/
theorem launch_dispatch_cold {ks : Nat} (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (hps : Placed ExecuteRunClosure0.code ks)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hR : RoomIn yp p)
    (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem) (hit : WordAt st.data.dmem (c.R + BitVec.ofNat 64 64) 8 (site c P σ l st.data.dmem).it.toNat)
    (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt P.Sd P.cell P.off)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q) (hal : (addrOf tableLabel).toNat % 8 = 0) (hcal : JobCallees c.rt (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem)
    {st1 : MachineState} (hpc : st1.pc = Host.addrOf (c.k + 2028)) (hdata : st1.data = st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ JoinStop st' ∨ SegEnd c P σ l tb (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem (reg st.data .rbx) st') st1 :=
  launch_dispatch_cold_at joinStop_ok hp L hH A hit hSd hbud hro (fun hs' ↦ launch_runs hps L hH hR A hSd hbud hdr hro hal hcal hs') hpc hdata

end

#guard_axioms launch_jobPre
#guard_axioms launch_runs_at
#guard_axioms launch_dispatch_at
#guard_axioms launch_dispatch_cold_at
#guard_axioms launch_dispatch
#guard_axioms launch_dispatch_cold

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
