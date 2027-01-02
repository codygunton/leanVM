module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinRan
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Cold
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteEnv
import ProverAsm.Heavy

/-!
# The segments' dispatch from `Launch` (2006) to the merge's first cut (2131) (x86-64)

- `launch_room`: the counts at the launch leave room for the segments' counts (`RoomIn`), from the counts at the loop's head (`CountsBy`);
- `launch_joined`: from the launch, with the pool set up, to a stop (`JoinStop`) or to `JoinedAt`: `Merge.AtRan`, the pool there (`SiteIn`), the outputs at `ob` with the model's segments;
- `launch_joined_cold`: in a process with no pool, first to the pool set up in the call (2028) or a stop of the setup (`Stp`), then the same for the rebased call.

Premises that are not facts of the launch: the callees' contracts under a claim's run (`ClaimCallees`), `TABLE`'s alignment (`hal`), the read-only data and the links' static
empty group quiet w.r.t. the pool (`hro`, `hgr`), and what the pool's environment reads (`hEr`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver reach segmentCount)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr TableMem tableLabel)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (outBytes workerFrame slot)
open ProverX64V3Clmul.Pool.FinishCall (FrameFit inScratch_regions)

@[expose] public section

/-- **The claims' callees from the launch's facts** (`LIn`, `LHdrs`), with `S` bytes of stack below the worker's frame: the contracts of `walk::<Segment>`,
`Prediction::args`, `Prediction::own` and the output's drop under a claim's run, for the call `c` at any launch. -/
def ClaimCallees [Host] (c : Ctx) (S : Nat) : Prop :=
  ∀ {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr}
    {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {hc hd ha hpv hs hcv : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat},
    LIn c s t yp p n es' bl own σ tb ob pg r st → LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs → RoomIn yp p →
      JobCallees c.rt (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem

/-- **The claims of each dispatch of the call `c` run**, with `S` bytes of stack below the worker's frame and their stops in `J`. -/
def ClaimRuns [Host] (J : MachineState → Prop) (c : Ctx) (S : Nat) : Prop :=
  ∀ {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr}
    {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {hc hd ha hpv hs hcv : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat} {P : PoolPlace}
    {l : Nat → BitVec 64 × Nat},
    LIn c s t yp p n es' bl own σ tb ob pg r st → LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs → RoomIn yp p →
      PoolSite c P σ l tb (bl ++ own) st.data.dmem → P.Sd = S + workerFrame → DrainSpecMachine c.rt P.Sd P.cell P.off →
      (∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q) → LaunchRuns J c P σ l (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) tb st.data.dmem

/-- **The merge's first cut with the model's segments**: `Merge.AtRan`, the outputs at `ob`, which the frame's word `536` has, output `i` the model's segment `i`. An empty links'
table has the static group (`LinksStatic`) if it had it in the memory `d`, before the dispatch. `N`: where the pool is held (`SiteOf`). -/
def JoinedOf [Host] (N : Prop) (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (ob : BitVec 64)
    (d : DataMem) (st' : MachineState) : Prop :=
  ∃ nb σ' tb', Merge.AtRan c s t yp p n es' bl (own ++ nb) σ' tb' st' ∧ SiteOf N c σ' tb' (bl ++ (own ++ nb)) st'.data.dmem ∧ (ExecOnce.LinksStatic d c.ma → ExecOnce.LinksStatic st'.data.dmem c.ma) ∧ (∃ pg obl, RanSegs c yp p n ob pg obl (own ++ nb) st'.data.dmem) ∧
    WordAt st'.data.dmem (c.R + 536#64) 8 ob.toNat ∧
    ∀ (s' : WalkState GPow) (gs : List SegOut), RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
      ∀ i g, gs[i]? = some g → SegRun.SlotAt st'.data.dmem (slot ob i) (some g)

/-- **`JoinedOf` where the environment is one that `finish` takes** (`ReadsOff`, `SiteIn`). -/
def JoinedAt [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (ob : BitVec 64)
    (d : DataMem) (st' : MachineState) : Prop := JoinedOf (ReadsOff c) c s t yp p n es' bl own ob d st'

end

public section

/-- **The counts that a dispatch starts from.** -/
theorem launch_room [Host] {c : Ctx} {s t v yp : WalkState GPow} {p : Prediction Arg} {n : Nat} (hs : CountsBy s) (hp : Pass c s t p n v)
    (hyp : yp = (execDriver c.plan).prepare v (reach p n)) : RoomIn yp p := by
  have ht : CountsBy t := CountsBy.reaches (plan := c.plan) hp.walk.reaches hs
  obtain ⟨hv, ha⟩ := Merge.countsBy_prep ht hp.prep
  have hle : ProverAsm.Model.Execute.cellBumps * v.2.1.steps ≤ ProverAsm.Model.Execute.cellBumps * ProverAsm.Model.Execute.maxSteps := Nat.mul_le_mul_left _ hv.2
  refine ⟨fun k ↦ ?_, fun a h ↦ (ha a h).trans hle⟩
  subst hyp
  exact (hv.1 k).trans hle

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n S : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own lv : List Region} {σ : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {d : DataMem}

/-- **From the callees' contracts**, with each allocation failure and `resume_unwind` as the stops. -/
theorem claimRuns_join {ks : Nat} (hps : Placed ExecuteRunClosure0.code ks) (hbud : c.rt.budget ≤ S) (hal : (addrOf tableLabel).toNat % 8 = 0) (hcal : ClaimCallees c S) :
    ClaimRuns JoinStop c S := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L hH hR A hSd hdr hro _ hs'
  exact launch_runs hps L hH hR A hSd hbud hdr hro hal (hcal L hH hR) hs'

/-- The links' fact from an earlier memory `d1`. -/
theorem JoinedAt.from {d1 : DataMem} {st' : MachineState} (h : JoinedAt c s t yp p n es' bl own ob d st')
    (hd : ExecOnce.LinksStatic d1 c.ma → ExecOnce.LinksStatic d c.ma) : JoinedAt c s t yp p n es' bl own ob d1 st' :=
  have ⟨nb, σ', tb', h1, h2, h3, h4⟩ := h
  ⟨nb, σ', tb', h1, h2, h3 ∘ hd, h4⟩

/-- **`launch_joined` for each stop set `J`** of the claims (`hr`), with the pool held where `N` holds (`hfit`). -/
theorem launch_joined_of {N : Prop} {J : MachineState → Prop} (hJ : StopsOk J) (hr : ClaimRuns J c S) (hp : NativeRustcX64.Sym.PlacedBut 2131 ProverX64V3Clmul.Execute.SegmentsRun.code c.k)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hcnt : CountsBy s)
    (A : AtSite c P σ l tb (bl ++ own) st.data.dmem) (hw : ∀ q, SiteW (site c P σ l st.data.dmem) q → EnvW c q)
    (hfit : N → SiteNamed c P) (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt P.Sd P.cell P.off)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → (site c P σ l st.data.dmem).Still q)
    (hEr : ∀ q, c.E.reads (c.virt st.data.dmem) q → (site c P σ l st.data.dmem).Still q)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)) :
    Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ JoinedOf N c s t yp p n es' bl own ob st.data.dmem st') st := by
  obtain ⟨v, hv, hyp⟩ := L.launch.pass
  have hR := launch_room hcnt hv hyp
  obtain ⟨hc, hd, ha, hpv, hs, hcv, ent, pcs, hH⟩ := L.hdrs
  refine (launch_dispatch_at hJ hp L hH A hSd hbud hro (hr L hH hR A.toPoolSite hSd hdr hro)).mono fun st' h ↦ h.imp_right fun ho ↦ ?_
  obtain ⟨nb, σ', tb', h1, hsi, hls', ⟨pg', obl, h2⟩, h3⟩ := launch_ran L hH hR A.toPoolSite A.inTask hro hgr hw hfit hEr hbx hcnt ho
  exact ⟨nb, σ', tb', h1, hsi, hls', ⟨pg', obl, h2⟩, h3, fun _ _ hrun ↦ ran_slots h1 h2 hrun⟩

/-- **`launch_joined` for each stop set `J`** of the claims (`hr`). -/
theorem launch_joined_at {J : MachineState → Prop} (hJ : StopsOk J) (hr : ClaimRuns J c S) (hp : NativeRustcX64.Sym.PlacedBut 2131 ProverX64V3Clmul.Execute.SegmentsRun.code c.k)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hcnt : CountsBy s)
    (A : AtSite c P σ l tb (bl ++ own) st.data.dmem) (hw : ∀ q, SiteW (site c P σ l st.data.dmem) q → EnvW c q)
    (hfit : ReadsOff c → SiteNamed c P) (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt P.Sd P.cell P.off)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → (site c P σ l st.data.dmem).Still q)
    (hEr : ∀ q, c.E.reads (c.virt st.data.dmem) q → (site c P σ l st.data.dmem).Still q)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)) :
    Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ JoinedAt c s t yp p n es' bl own ob st.data.dmem st') st :=
  launch_joined_of hJ hr hp L hcnt A hw hfit hSd hbud hdr hro hgr hEr hbx

/-- **The segments' dispatch, from the launch to the merge's first cut** (see the module's docstring). -/
theorem launch_joined {ks : Nat} (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (hps : Placed ExecuteRunClosure0.code ks)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hcnt : CountsBy s)
    (A : AtSite c P σ l tb (bl ++ own) st.data.dmem) (hw : ∀ q, SiteW (site c P σ l st.data.dmem) q → EnvW c q)
    (hfit : ReadsOff c → SiteNamed c P) (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt P.Sd P.cell P.off)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → (site c P σ l st.data.dmem).Still q)
    (hEr : ∀ q, c.E.reads (c.virt st.data.dmem) q → (site c P σ l st.data.dmem).Still q)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)) (hal : (addrOf tableLabel).toNat % 8 = 0) (hcal : ClaimCallees c S) :
    Eventually (step1 Host.exe) (fun st' ↦ JoinStop st' ∨ JoinedAt c s t yp p n es' bl own ob st.data.dmem st') st :=
  launch_joined_at joinStop_ok (claimRuns_join hps hbud hal hcal) hp L hcnt A hw hfit hSd hbud hdr hro hgr hEr hbx

/-! ## In a process with no pool -/

/-- **The call's stack below the frame**, from the runtime's precondition. -/
theorem Sofar.frameFit (so : Sofar c σ lv tb d) : FrameFit (c.S + WalkMem.walkFrame) c.R := by
  have h1 : c.S + segRunFrame ≤ (rspOf c.m0).toNat := so.rtPre.1.1
  have h2 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := so.rtPre.1.2.1
  have e : c.R.toNat = (rspOf c.m0).toNat - 2440 := by
    show (rspOf c.m0 - BitVec.ofNat 64 2440).toNat = _
    have := (rspOf c.m0).isLt
    unfold segRunFrame at h1
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  unfold segRunFrame at h1
  exact ⟨by omega, by omega⟩

omit [Host] in
theorem Layout.align16 [Host] {c : Ctx} (hL : Layout c) (h : 2440 ≤ (rspOf c.m0).toNat) : c.R.toNat % 16 = 0 := by
  have := hL.align
  have e : c.R.toNat = (rspOf c.m0).toNat - 2440 := by
    show (rspOf c.m0 - BitVec.ofNat 64 2440).toNat = _
    have := (rspOf c.m0).isLt
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  omega

/-- **What the setup writes is an object of the setups.** -/
theorem setupW_obj {tls : BitVec 64} {T : Nat} {q : BitVec 64} (h : PoolWrites tls T q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q) :
    ∃ o ∈ setupObjs, InRange (o.at tls).1 (o.at tls).2 q := by
  rcases h with (h | ⟨-, h⟩) | h
  · exact ⟨_, pool_obj, h⟩
  · obtain ⟨o, ho, hin⟩ := inStatics_objs (spawnStatics_eq (tb := tls) ▸ h)
    exact ⟨o, spawn_setup ho, hin⟩
  · exact ⟨_, inTask_obj, h⟩

/-- **`lock_joined` for each stop set `J`** of the claims (`hr`). -/
theorem lock_joined_at {J : MachineState → Prop} (hJ : StopsOk J) (hr : ClaimRuns J c S) (hp : NativeRustcX64.Sym.PlacedBut 2131 ProverX64V3Clmul.Execute.SegmentsRun.code c.k)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r ⟨st.data, Host.addrOf (c.k + 2006)⟩) (hcnt : CountsBy s) (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem)
    (hw : ∀ q, SiteW (site c P σ l st.data.dmem) q → EnvW c q) (hfit : ReadsOff c → SiteNamed c P)
    (hwit : WordAt st.data.dmem (c.R + BitVec.ofNat 64 64) 8 (site c P σ l st.data.dmem).it.toNat) (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S)
    (hdr : DrainSpecMachine c.rt P.Sd P.cell P.off) (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → (site c P σ l st.data.dmem).Still q) (hEr : ∀ q, c.E.reads (c.virt st.data.dmem) q → (site c P σ l st.data.dmem).Still q)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads))
    (hpc : st.pc = Host.addrOf (c.k + 2028)) :
    Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ JoinedAt c s t yp p n es' bl own ob st.data.dmem st') st := by
  obtain ⟨v, hv, hyp⟩ := L.launch.pass
  have hR := launch_room hcnt hv hyp
  obtain ⟨hc, hd, ha, hpv, hs, hcv, ent, pcs, hH⟩ := L.hdrs
  refine (launch_dispatch_cold_at (st := ⟨st.data, Host.addrOf (c.k + 2006)⟩) hJ hp L hH A hwit hSd hbud hro (hr L hH hR A hSd hdr hro) hpc rfl).mono
    fun st' h ↦ h.imp_right fun ho ↦ ?_
  obtain ⟨nb, σ', tb', h1, hsi, hls', ⟨pg', obl, h2⟩, h3⟩ := launch_ran L hH hR A hwit hro hgr hw hfit hEr hbx hcnt ho
  exact ⟨nb, σ', tb', h1, hsi, hls', ⟨pg', obl, h2⟩, h3, fun _ _ hrun ↦ ran_slots h1 h2 hrun⟩

/-- **The segments' dispatch from the lock (2028)**, where the pool has just been set up: `launch_joined`, for the context that goes on from there. `L`: the launch's facts,
at 2006 with the data of the lock. -/
theorem lock_joined {ks : Nat} (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (hps : Placed ExecuteRunClosure0.code ks)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r ⟨st.data, Host.addrOf (c.k + 2006)⟩) (hcnt : CountsBy s) (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem)
    (hw : ∀ q, SiteW (site c P σ l st.data.dmem) q → EnvW c q) (hfit : ReadsOff c → SiteNamed c P)
    (hwit : WordAt st.data.dmem (c.R + BitVec.ofNat 64 64) 8 (site c P σ l st.data.dmem).it.toNat) (hSd : P.Sd = S + workerFrame) (hbud : c.rt.budget ≤ S)
    (hdr : DrainSpecMachine c.rt P.Sd P.cell P.off) (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → (site c P σ l st.data.dmem).Still q) (hEr : ∀ q, c.E.reads (c.virt st.data.dmem) q → (site c P σ l st.data.dmem).Still q)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)) (hal : (addrOf tableLabel).toNat % 8 = 0) (hcal : ClaimCallees c S)
    (hpc : st.pc = Host.addrOf (c.k + 2028)) :
    Eventually (step1 Host.exe) (fun st' ↦ JoinStop st' ∨ JoinedAt c s t yp p n es' bl own ob st.data.dmem st') st :=
  lock_joined_at joinStop_ok (claimRuns_join hps hbud hal hcal) hp L hcnt A hw hfit hwit hSd hbud hdr hro hgr hEr hbx hpc

/-- **What the setup writes is off `TOPOLOGY`.** -/
theorem setupW_topo {I : Image} {tls : BitVec 64} {T : Nat} {q : BitVec 64} (K : ImageLink I tls) (hI : setupImage.Sub I)
    (h : PoolWrites tls T q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q) : ¬ InRange (addrOf topologyLabel) topoBytes q := fun ht ↦ by
  have key : ∀ o ∈ setupObjs, o ≠ .static (topologyLabel, 24) → ¬ InRange (o.at tls).1 (o.at tls).2 q := fun o ho hne hin ↦
    obj_disjoint K (setupObj_in hI ho) (setupObj_in hI topology_obj) hne hin (Nat.lt_of_lt_of_le ht (show topoBytes ≤ 24 by decide))
  rcases h with (h | ⟨-, h⟩) | h
  · exact key _ pool_obj (by decide +kernel) h
  · have ne : ∀ o ∈ spawnObjs, o ≠ .static (topologyLabel, 24) := by decide +kernel
    obtain ⟨o, ho, hin⟩ := inStatics_objs (spawnStatics_eq (tb := tls) ▸ h)
    exact key o (spawn_setup ho) (ne o ho) hin
  · exact key _ inTask_obj (by decide +kernel) h

/-- The call's objects are not empty and do not wrap. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Layout.objs_pos (h : Layout c) : ∀ r ∈ objRegions c, 0 < r.2 ∧ NoWrap r.1 r.2 := fun r hr ↦ by
  refine ⟨?_, h.objs_noWrap r hr⟩
  simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _

/-- **The launch's facts across the setup** of `launch_setup`: from `st` (2006) to the lock, `warm` (2028), with the runtime at `σ1`, the pool at `P`, the setup's live
blocks `pn`. `home` to `random`: `cold_setup_std`'s; `launch`, `pool`: the facts of the rebased call; `quiet`, `empty`: what was off the setups' objects is off the pool. -/
structure AtLock (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (ob : BitVec 64) (pg : Nat → BitVec 64) (r : Fx) (tls : BitVec 64) (off Sd : Nat) (line : BitVec 64 × Nat) (st : MachineState)
    (σ1 : RtState) (pn : List Region) (p' wp : BitVec 64) (warm : MachineState) : Prop where
  at' : c.At 2028 warm
  new : ∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live
  step : SetupStep c (fun q ↦ PoolWrites tls c.threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q) σ st.data.dmem σ1 warm.data.dmem
  stack : (site c (coldPlace σ1 tls p' wp off Sd) σ1 (coldLines line) warm.data.dmem).CtxStack
  home : PoolHome c (coldPlace σ1 tls p' wp off Sd) σ1 (coldLines line) warm.data.dmem
  main : σ1.tls 0 = tls
  fresh : ∀ q, PoolMem p' wp c.threads warm.data.dmem q ∨ LateOwn σ1 c.threads σ1.tls q → σ.own q ∨ (st.data.dmem.get? q).isNone
  src : ∀ q, PoolBytes σ1 c.threads p' wp (tls + addrOf workerIdDtpoffLabel) σ1.tls warm.data.dmem q ∨
    ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ1 off line).regions c.threads) q → ColdSrc σ st.data.dmem tls line q
  scr : ∀ q, ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ1 off line).regions c.threads) q → ScrSrc σ st.data.dmem tls line q
  std : StdUsable tls warm.data.dmem
  random : RandomStatics warm.data.dmem
  launch : LIn (c.rebase σ1 pn) s t yp p n es' bl own σ1 tb ob pg r ⟨warm.data, Host.addrOf (c.k + 2006)⟩
  pool : PoolSite (c.rebase σ1 pn) (coldPlace σ1 tls p' wp off Sd) σ1 (coldLines line) tb (bl ++ own) warm.data.dmem
  wr : ∀ q, SiteW (site (c.rebase σ1 pn) (coldPlace σ1 tls p' wp off Sd) σ1 (coldLines line) warm.data.dmem) q → EnvW (c.rebase σ1 pn) q
  wit : WordAt warm.data.dmem (c.R + BitVec.ofNat 64 64) 8 (σ1.tls 0 + addrOf inTaskDtpoffLabel).toNat
  quiet : ∀ q, Plain c σ tls line st.data.dmem q →
    QuietRo (site (c.rebase σ1 pn) (coldPlace σ1 tls p' wp off Sd) σ1 (coldLines line) warm.data.dmem) q
  empty : ∀ ctrl : BitVec 64, WordAt warm.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt warm.data.dmem (c.ma + 704#64) 8 0 →
    ∀ q, InRange ctrl 16 q → Plain c σ tls line st.data.dmem q
  links : WalkMem.LinksKept c.ma st.data.dmem warm.data.dmem
  rbx : reg warm.data .rbx = reg st.data .rbx

/-- **From the launch to the lock in a process with no pool, with the setup's call and return named.** -/
theorem launch_setup_call {Stp : MachineState → Prop} (hp : NativeRustcX64.Sym.PlacedBut 2131 ProverX64V3Clmul.Execute.SegmentsRun.code c.k)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {I : Image} {tls : BitVec 64} {off Si Sd : Nat} {line : BitVec 64 × Nat}
    {W : BitVec 64 → Prop} (hinit : PoolInitOf W Stp c.rt Si tls off) (hSi : Si ≤ c.S + WalkMem.walkFrame) (C : ColdSite I c σ tls off line st.data.dmem)
    (held : ColdHeld c σ tls line tb (bl ++ own) st.data.dmem) (hsd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → Plain c σ tls line st.data.dmem q)
    (hit : WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt st.data.dmem (c.R + 64#64) 8 (tls + addrOf inTaskDtpoffLabel).toNat)
    (hW : ∀ q, PoolWrites tls c.threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q →
      c.E.writes c.m0 q ∧ ¬ TableMem tb q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ Top.RoByte c q)
    (hEl : ∀ q, StartStatic q ∨ InRange (tls + addrOf scratchDtpoffLabel) scratchCellBytes q ∨ InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q)
    (hok : ∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads) :
    NamedCall (fun s ↦ s.pc = Kraken.label! poolInitLabel) Stp (fun s e (g : RtState × BitVec 64 × BitVec 64) ↦ SegSetupAt I c.rt Si σ g.1 tls off line c.threads g.2.1 g.2.2 s e)
      (fun o warm ↦ ∃ s' e σ1 p' wp, o = some (s', e, (σ1, p', wp)) ∧ W p' ∧ ∃ pn, AtLock c s t yp p n es' bl own σ tb ob pg r tls off Sd line st σ1 pn p' wp warm) st := by
  have b := L.launch.base
  have so := L.sofar
  have hF := Sofar.frameFit so
  have hR16 : c.R.toNat % 16 = 0 := Layout.align16 L.layout (by
    have h1 : c.S + segRunFrame ≤ (rspOf c.m0).toNat := so.rtPre.1.1
    unfold segRunFrame at h1
    omega)
  refine (cold_setup_std_call (Sd := Sd) hp hinit C hF hR16 hSi (by omega) hit hwit b.at'.1 b.at'.2 b.df rfl).mono fun _ st1 ⟨s', e, σ1, p', wp, ho, hWp, hpc1, hrsp1, hdf1, hbx1, hfr1, home, main, fresh, src, scr, std, random, H⟩ ↦ ?_
  have hO := L.layout.objs_pos
  obtain ⟨pn, hpn, so1, S1, hq1⟩ := cold_next so ⟨hF, hR16, hsd, fun q hq ↦ (stk_iff c _ q).1 hq⟩ H home main fresh src held L.orig.table (fun q hq ↦ (hW q hq).1)
    (fun q hq ↦ (hW q hq).2) hO (hok _ _ _ _ home)
  -- the setup's bytes are none of the call's
  have hP : PoolOff c (bl ++ own) st.data.dmem (fun q ↦ PoolWrites tls c.threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q) := fun q hq ↦ by
    obtain ⟨o, ho, hin⟩ := setupW_obj hq
    refine ⟨fun h ↦ (hW q hq).2.2.2 (constRead_ro h), fun ⟨x, hx, hxq⟩ ↦ ?_, fun ctrl h1 h2 h3 ↦ (hgr ctrl h1 h2 q h3).2.2.2.2.1 o ho hin⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact (held.objs q (.inl ⟨x, hx, hxq⟩)).1.2.2.2.2.1 o ho hin
    · exact ((C.cold.image _ (Obj.region (setupObj_in C.sub ho))).2 q hin).2 x (so.live_of_lv hx) hxq
  have L1 := L.setup H hP (fun q hq ↦ (hW q hq).2.1) hfr1 hpn so1 hrsp1 hdf1
  -- the objects' words are as before the setup
  have obj : ∀ {q}, InRange c.ma WalkMem.memBytes q → st1.data.dmem.get? q = st.data.dmem.get? q := fun {q} hq ↦
    H.safe_same (so.obj_safe L.layout (r := (c.ma, WalkMem.memBytes)) (by simp [objRegions]) hq) fun hw ↦ (hP q hw).2.1
      ⟨(c.ma, WalkMem.memBytes), List.mem_append_left _ (by simp [objRegions]), hq⟩
  have maw : ∀ {o v : Nat}, o + 8 ≤ 768 → WordAt st1.data.dmem (c.ma + BitVec.ofNat 64 o) 8 v → WordAt st.data.dmem (c.ma + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hw.of_agree fun i hi ↦ (obj (ProverX64V3Clmul.Hints.inRange_off (by show _ + i < 768; omega))).symm
  refine ⟨s', e, σ1, p', wp, ho, hWp, pn, {
    at' := ⟨hpc1, hrsp1⟩
    new := hpn
    step := H
    stack := ⟨hF, hR16, hsd, fun q hq ↦ (stk_iff c _ q).1 hq⟩
    home := home
    main := main
    fresh := fresh
    src := src
    scr := scr
    std := std
    random := random
    launch := L1
    pool := S1
    wr := fun q hq ↦ cold_wr so main fresh scr (fun q hq ↦ (hW q (.inr hq)).1) hEl pn hq
    wit := ?_
    quiet := hq1
    empty := fun ctrl h1 h2 ↦ hgr ctrl (maw (o := 696) (by decide) h1) (maw (o := 704) (by decide) h2)
    links := .of_same fun _ hq ↦ obj hq
    rbx := hbx1 }⟩
  rw [main]
  exact hwit.of_agree fun i hi ↦ by
    rw [show c.R + 64#64 + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (64 + i) from win_add ..]
    exact hfr1 _ (by omega)

/-- **From the launch to the lock in a process with no pool**: the pool's setup in the call. -/
theorem launch_setup {Stp : MachineState → Prop} (hp : NativeRustcX64.Sym.PlacedBut 2131 ProverX64V3Clmul.Execute.SegmentsRun.code c.k)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {I : Image} {tls : BitVec 64} {off Si Sd : Nat} {line : BitVec 64 × Nat}
    (hinit : PoolInitIn Stp c.rt Si tls off) (hSi : Si ≤ c.S + WalkMem.walkFrame) (C : ColdSite I c σ tls off line st.data.dmem)
    (held : ColdHeld c σ tls line tb (bl ++ own) st.data.dmem) (hsd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → Plain c σ tls line st.data.dmem q)
    (hit : WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt st.data.dmem (c.R + 64#64) 8 (tls + addrOf inTaskDtpoffLabel).toNat)
    (hW : ∀ q, PoolWrites tls c.threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q →
      c.E.writes c.m0 q ∧ ¬ TableMem tb q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ Top.RoByte c q)
    (hEl : ∀ q, StartStatic q ∨ InRange (tls + addrOf scratchDtpoffLabel) scratchCellBytes q ∨ InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q)
    (hok : ∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads) :
    Eventually (step1 Host.exe) (fun warm ↦ Stp warm ∨ ∃ σ1 pn p' wp,
      AtLock c s t yp p n es' bl own σ tb ob pg r tls off Sd line st σ1 pn p' wp warm) st :=
  (launch_setup_call hp L hinit.of_true hSi C held hsd hgr hit hwit hW hEl hok).eventually (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ ↦ .inl) fun _ _ _ _ _ ⟨_, _, σ1, p', wp, _, _, pn, h⟩ ↦ .inr ⟨σ1, pn, p', wp, h⟩

/-- **From the lock after the setup in the call to the join**, for the call with the setup's runtime `σ1` and its new blocks `pn`. -/
theorem AtLock.joined {J : MachineState → Prop} (hJ : StopsOk J) (hp : NativeRustcX64.Sym.PlacedBut 2131 ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (hcnt : CountsBy s) {tls : BitVec 64} {off Sd : Nat} {line : BitVec 64 × Nat}
    {σ1 : RtState} {pn : List Region} {p' wp : BitVec 64} {warm : MachineState} (h : AtLock c s t yp p n es' bl own σ tb ob pg r tls off Sd line st σ1 pn p' wp warm) (hscr : ScratchDtpoff off) (hpool : c.E.writes c.m0 (addrOf poolLabel))
    (hSd : Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt Sd (tls + addrOf workerIdDtpoffLabel) off)
    (hro : ∀ q, Top.RoByte c q → Plain c σ tls line st.data.dmem q) (hEr : ∀ d q, c.E.reads (c.virt d) q → InRange (addrOf topologyLabel) topoBytes q)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)) (hcal : ClaimRuns J (c.rebase σ1 pn) S) :
    Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ JoinedAt (c.rebase σ1 pn) s t yp p n es' bl own ob st.data.dmem st') warm :=
  (lock_joined_at (c := c.rebase σ1 pn) (P := coldPlace σ1 tls p' wp off Sd) (l := coldLines line) hJ hcal hp h.launch hcnt h.pool h.wr (fun _ ↦ ⟨hscr, fun _ ↦ .inr hpool⟩) h.wit hSd hbud hdr (fun q hq ↦ h.quiet q (hro q hq))
    (fun ctrl h1 h2 q hq ↦ (h.quiet q (h.empty ctrl h1 h2 q hq)).1) (fun q hq ↦ h.pool.ctx.stat (.inl (.inl (hEr _ q hq)))) (h.rbx.trans hbx) h.at'.1).mono fun _ h1 ↦ h1.imp_right (·.from fun hl ↦ hl.kept h.links)

/-- **`launch_joined_cold` for each stop set `J`** of the claims (`hcal`). -/
theorem launch_joined_cold_at {Stp J : MachineState → Prop} (hJ : StopsOk J) (hp : NativeRustcX64.Sym.PlacedBut 2131 ProverX64V3Clmul.Execute.SegmentsRun.code c.k)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hcnt : CountsBy s) {I : Image} {tls : BitVec 64} {off Si Sd : Nat} {line : BitVec 64 × Nat}
    (hinit : PoolInitIn Stp c.rt Si tls off) (hSi : Si ≤ c.S + WalkMem.walkFrame) (C : ColdSite I c σ tls off line st.data.dmem)
    (held : ColdHeld c σ tls line tb (bl ++ own) st.data.dmem) (hSd : Sd = S + workerFrame) (hsd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame)
    (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt Sd (tls + addrOf workerIdDtpoffLabel) off)
    (hro : ∀ q, Top.RoByte c q → Plain c σ tls line st.data.dmem q)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → Plain c σ tls line st.data.dmem q)
    (hit : WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt st.data.dmem (c.R + 64#64) 8 (tls + addrOf inTaskDtpoffLabel).toNat)
    (hW : ∀ q, PoolWrites tls c.threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q →
      c.E.writes c.m0 q ∧ ¬ TableMem tb q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ Top.RoByte c q)
    (hEl : ∀ q, StartStatic q ∨ InRange (tls + addrOf scratchDtpoffLabel) scratchCellBytes q ∨ InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q)
    (hok : ∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads) (hEr : ∀ d q, c.E.reads (c.virt d) q → InRange (addrOf topologyLabel) topoBytes q)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads))
    (hcal : ∀ {σ1 pn warm}, c.At 2028 warm → (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) →
      SetupStep c (fun q ↦ PoolWrites tls c.threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q) σ st.data.dmem σ1 warm.data.dmem → ClaimRuns J (c.rebase σ1 pn) S) :
    Eventually (step1 Host.exe) (fun warm ↦ Stp warm ∨ ∃ σ1 pn, (c.At 2028 warm ∧ (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧
      SetupStep c (fun q ↦ PoolWrites tls c.threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q) σ st.data.dmem σ1 warm.data.dmem) ∧
      Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ JoinedAt (c.rebase σ1 pn) s t yp p n es' bl own ob st.data.dmem st') warm) st := by
  refine (launch_setup hp L hinit hSi C held hsd hgr hit hwit hW hEl hok).mono fun st1 h ↦ h.imp_right fun ⟨σ1, pn, p', wp, h⟩ ↦
    ⟨σ1, pn, ⟨h.at', h.new, h.step⟩, h.joined hJ hp hcnt C.cold.loader.scratch (hW _ (.inl (.inl (inRange_self (by decide))))).1 hSd hbud hdr hro hEr hbx (hcal h.at' h.new h.step)⟩

/-- **The segments' dispatch in a process with no pool** (see the module's docstring): the pool's setup in the call, to the lock (2028), then the dispatch of the rebased call,
whose first cut of the merge is the target. `hEl`: the pool's environment writes the statics of a thread's
start, the dispatcher's `SCRATCH` and its line; `hEr`: it reads `TOPOLOGY` only. -/
theorem launch_joined_cold {Stp : MachineState → Prop} {ks : Nat} (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (hps : Placed ExecuteRunClosure0.code ks)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hcnt : CountsBy s) {I : Image} {tls : BitVec 64} {off Si Sd : Nat} {line : BitVec 64 × Nat}
    (hinit : PoolInitIn Stp c.rt Si tls off) (hSi : Si ≤ c.S + WalkMem.walkFrame) (C : ColdSite I c σ tls off line st.data.dmem)
    (held : ColdHeld c σ tls line tb (bl ++ own) st.data.dmem) (hSd : Sd = S + workerFrame) (hsd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame)
    (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt Sd (tls + addrOf workerIdDtpoffLabel) off)
    (hro : ∀ q, Top.RoByte c q → Plain c σ tls line st.data.dmem q)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → Plain c σ tls line st.data.dmem q)
    (hit : WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt st.data.dmem (c.R + 64#64) 8 (tls + addrOf inTaskDtpoffLabel).toNat)
    (hW : ∀ q, PoolWrites tls c.threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q →
      c.E.writes c.m0 q ∧ ¬ TableMem tb q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ Top.RoByte c q)
    (hEl : ∀ q, StartStatic q ∨ InRange (tls + addrOf scratchDtpoffLabel) scratchCellBytes q ∨ InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q)
    (hok : ∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads) (hEr : ∀ d q, c.E.reads (c.virt d) q → InRange (addrOf topologyLabel) topoBytes q)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)) (hal : (addrOf tableLabel).toNat % 8 = 0)
    (hcal : ∀ {σ1 pn warm}, c.At 2028 warm → (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) →
      SetupStep c (fun q ↦ PoolWrites tls c.threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q) σ st.data.dmem σ1 warm.data.dmem → ClaimCallees (c.rebase σ1 pn) S) :
    Eventually (step1 Host.exe) (fun warm ↦ Stp warm ∨ ∃ σ1 pn, (c.At 2028 warm ∧ (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧
      SetupStep c (fun q ↦ PoolWrites tls c.threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q) σ st.data.dmem σ1 warm.data.dmem) ∧
      Eventually (step1 Host.exe) (fun st' ↦ JoinStop st' ∨ JoinedAt (c.rebase σ1 pn) s t yp p n es' bl own ob st.data.dmem st') warm) st :=
  launch_joined_cold_at joinStop_ok hp L hcnt hinit hSi C held hSd hsd hbud hdr hro hgr hit hwit hW hEl hok hEr hbx fun {σ1 pn _} h1 h2 h3 ↦ claimRuns_join (c := c.rebase σ1 pn) hps hbud hal (hcal h1 h2 h3)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.claimRuns_join
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_setup_call
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_joined_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_joined_of
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.lock_joined_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_joined
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.AtLock.joined
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_joined_cold_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_joined_cold
