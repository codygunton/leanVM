import ProverX64V3Clmul.Execute.Wave0.Execution
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Join
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Seed
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ToLaunch
import ProverX64V3Clmul.Execute.SegRun.Top.PoolCall
import ProverX64V3Clmul.Execute.SegRun.Top.RoOff
import ProverX64V3Clmul.Execute.SegRun.Top.FinObjs
import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrame
import ProverX64V3Clmul.Execute.SegRun.Top.SitePlace
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# P.06, clause 3: from the launch (2006) to the joined segments (2131) (x86-64)

`warm_joins`, `cold_joins`: the two arms of `completedEvents`' third clause, for the real call's environment (`Ctx.withW`), not the frozen `SeedDispatchEnv` (`seed_env_topology`). Two more changes of the clause's premises:

- `ClaimRoom'`: `ClaimRoom` with the frames of `heap_base::<Segment>` and `GPow::find`, 160 bytes, on the way to `bounded_dlog`;
- `JoinStop`: the stop is an allocation failure's entry, whatever RDI is, or `resume_unwind`.

One more premise of `ready_joins`: `ScratchDtpoff off`, a fact of the link as the alignments are (`off`, which the C library's contracts name, is `SCRATCH`'s offset).
That an empty links' table has hashbrown's static control group (`LinksStatic`) is in the pool's state (`PoolAt.links`), and each join gives it again for the merge.

`seed_of_ready`: the walk that reaches 2006 (`Prep.ready_toLaunch`) gives all of `LaunchSeed`, and `IN_TASK` clear; so the numbers in the premises are the code's.

`ClaimCallees` (the contracts of a claim's callees under its confined run) is what the claims' callees' own proofs give.
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.DispKit (ColdStop)
open ProverX64V3Clmul.Pool.FinishCall (inScratch_regions)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop JoinedAt ClaimCallees LIn)

/-- `ClaimRoom` with the frames of `heap_base::<Segment>` and `GPow::find`. -/
def ClaimRoom' (libcStack Sw Sd S : Nat) : Prop :=
  libcStack + 3168 + 160 + 2800 + SegRun.workerFrame ≤ Sd ∧ Sd ≤ Sw ∧ Sd + drainFrame + 232 ≤ S

section
variable [Host] {rt : Runtime} {libcStack workerStack : Nat} {tls cell : BitVec 64} {off kw : Nat} {c : SegRun.Top.Ctx} {s t yp : WalkState GPow}
  {p : Prediction Arg} {n : Nat} {es : List Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState} {ob : BitVec 64}
  {s' : WalkState GPow} {gs : List SegOut}

/-- The model's segments are the joined slots. -/
theorem joinedEvents_of {d : DataMem} {st' : MachineState} (h : JoinedAt c s t yp p n es bl own ob d st')
    (hrun : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))) :
    ∃ bl' own' σ' tb', JoinedEvents c s t yp p n es bl' own' σ' tb' ob gs st' ∧ SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
      (ExecOnce.LinksStatic d c.ma → ExecOnce.LinksStatic st'.data.dmem c.ma) := by
  obtain ⟨nb, σ', tb', h1, hs, hls, h2, h3, h4⟩ := h
  exact ⟨bl, own ++ nb, σ', tb', ⟨h1, h1.ran.site, h3, h2, h4 s' gs hrun⟩, hs, hls⟩

/-- **The launch's facts from the ready dispatch frame.** `htopo`: `TOPOLOGY` does not wrap. -/
theorem lin_of_seed (hpl : NoWrap c.pl 48) (hks : ∀ q, c.KSreads q → c.K.reads q)
    (h0 : ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) (htopo : NoWrap (addrOf topologyLabel) 20)
    (hS : LaunchSeed c s t yp p n es bl own σ tb ob st) : ∃ pg r, LIn c s t yp p n es bl own σ tb ob pg r st := by
  obtain ⟨hb, hpass, hPE, -, hMK, hO, ⟨it, hs, -⟩, -, -, -, -, -, ⟨bp, h112, hwe, -⟩, -, hpar, hH, hM⟩ := hS
  have E := entryFacts h0 hks hpl htopo (.inl rfl) hb.sofar
    ⟨(hMK.env.1.runRo _ List.mem_cons_self).2.2, (hMK.env.1.runRo _ (.tail _ List.mem_cons_self)).2.2⟩
  exact LIn.of_seed E.layout h0 hb hpass hPE hMK hO ⟨it, hs⟩ ⟨bp, h112, hwe⟩ hpar hH hM

/-- **`SeedDispatchEnv` is not the environment of the real call** (E41): it writes `TOPOLOGY`, which it also reads, so no dispatch of it may leave what it reads alone.
`Ctx.withW` with the exact write set (`PoolCall`) has neither. -/
theorem seed_env_topology (hE : SeedDispatchEnv c) {q : BitVec 64} (hq : InRange (addrOf topologyLabel) topoBytes q) :
    c.E.writes c.m0 q ∧ ∀ m, c.E.reads m q := by
  obtain ⟨_, _, -, -, -, e⟩ := hE
  rw [e]
  exact ⟨.inl (topology_returnW (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide))), fun _ ↦ hq⟩

/-- The call's environment reads `TOPOLOGY` only. -/
theorem topo_reads {W : BitVec 64 → Prop} (hE : c.E = ExecOnce.topoEnv W) : ∀ d q, c.E.reads (c.virt d) q → InRange (addrOf topologyLabel) topoBytes q := by
  intro d q hq
  rw [hE] at hq
  exact hq

/-- **`hclear`'s producer**: the pool's site at a cut of the call (`AtSite`), from the caller's ready state on. -/
theorem clear_of_site {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {lv : List Region} {d : DataMem} (A : AtSite c P σ l tb lv d) (h : P.tbs 0 = tls) :
    WordAt d (tls + addrOf inTaskDtpoffLabel) 1 0 := h ▸ A.clear

/-- **What the preparation leaves at 2006 is the target's premise** (`Prep.ready_toLaunch`'s conclusions, for the counts at the loop's head `hcnt`), and `IN_TASK` is clear. -/
theorem seed_of_ready {σ0 : RtState} {d0 : DataMem} {lv0 bl0 : List Region} {it bp : BitVec 64} {hm : WalkMem.MemHdrs} {pg : Nat → BitVec 64} (hL : Layout c)
    (hcnt : Prep.CountsBy s) (hLa : Launch c s t yp p n es bl own σ tb st) (hP : PoolAt c σ tb (bl ++ own) st.data.dmem)
    (hr : Prep.FxOk c (Prep.fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) yp (c.es0 ++ es) bl0)
    (hF : Prep.LaunchFacts c (Prep.fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) yp (c.es0 ++ es) ob pg bl own σ st.data)
    (hK : LaunchKeep c yp p n ob pg (c.es0 ++ es) bl own σ tb st.data.dmem)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (SegRun.outBytes * ProverAsm.Model.Segments.segmentCount n c.threads))
    (h112 : WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat) :
    LaunchSeed c s t yp p n es bl own σ tb ob st ∧ (ReadsOff c → WordAt st.data.dmem (σ.tls 0 + addrOf inTaskDtpoffLabel) 1 0) := by
  have ht : σ.tls = c.σ0.tls := hLa.base.sofar.threads.1
  have N := Prep.LNow.of_facts hL hr hF
  obtain ⟨h, buf, hH, e1, e2⟩ := hK.held
  obtain ⟨it', hs⟩ := hLa.slots
  obtain ⟨hc, hd, ha, h1, h2, -⟩ := hK.keep.pred
  obtain ⟨bp', k1, -, k3, -⟩ := hK.keep.bounds
  obtain rfl : bp' = bp := BitVec.eq_of_toNat_eq (k1.2.symm.trans h112.2)
  obtain ⟨ph, ctrl, tt, hM⟩ := hF.mem
  obtain ⟨cp, hcp, -, hw⟩ := N.copy
  have hcp : ProverAsm.Statement.TranscriptTier.VecHdrAt st.data.dmem (c.R + 776#64) cp yp.1.pages := hcp
  obtain ⟨_, hv⟩ := hH.pages
  obtain rfl := SegWalk.vecHdr_unique hv hcp
  refine ⟨⟨hLa.base, hLa.pass, hLa.passE, hcnt, hK.keep, hK.objs, ⟨it', hs, ?_⟩, hbx, hLa.segs, hLa.env.1, hLa.env.2, hLa.ownLive, ⟨bp', h112, ?_, ?_⟩, ⟨hc, hd, ha, h1, h2⟩,
    ?_, ⟨h, buf, e1, e2, hH⟩, ph, h.hp, pg, ctrl, tt, hM, hcp, fun b hb ↦ ?_, fun i hi ↦ ⟨hw i hi, (hF.pgs i hi).1⟩⟩, ?_⟩
  · rw [ht]
    exact hP.it_eq hs
  · rw [Prep.bs_len]
    exact hF.env
  · intro j hj
    rw [Prep.bs_len] at hj
    exact k3 j hj
  · have h' : SegRun.ParLoAt st.data.dmem (c.R + 768#64) (Prep.parLo32 (SegRun.own32 p ((Pass.bs n c.threads).getD 0 0)
      ((Pass.bs n c.threads).getD (ProverAsm.Model.Segments.segmentCount n c.threads) 0))) := hF.parLo
    rw [Prep.parLo32_fit hK.keep.fit.1] at h'
    exact h'
  · -- the copy's block: by name among the function's, and not the outputs'
    have hx : b ∈ h.vecs := by
      unfold Hdrs.vecs
      simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr hb))))
    refine ⟨(hH.mem b).mpr (.inl (List.mem_append_left _ hx)), fun e ↦ ?_⟩
    have hn := (List.nodup_append'.1 hH.nodup).1
    unfold Hdrs.vecs at hn
    simp only [List.append_assoc] at hn
    refine (List.nodup_append'.1 hn).2.2 (List.mem_singleton_self _) (List.mem_append_left _ (?_ : (h.ob, SegRun.outBytes * h.cap) ∈ h.hp.block 8))
    rw [e1, e2, ← e]
    exact hb
  · rw [ht]
    exact hP.clear

/-- **Clause 3, the pool set up** (see the module's docstring). -/
theorem warm_joins (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hal : (addrOf Hints.tableLabel).toNat % 8 = 0) (hrt : c.rt = rt) (htls : σ.tls 0 = tls)
    (hp : Placed SegmentsRun.code c.k) (hps : Placed ExecuteRunClosure0.code kw) (hpl : NoWrap c.pl 48) {W : BitVec 64 → Prop} (hE : c.E = ExecOnce.topoEnv W) (hks : ∀ q, c.KSreads q → c.K.reads q)
    (h0 : ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) (hS : LaunchSeed c s t yp p n es bl own σ tb ob st)
    (hrun : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))) {P : PoolPlace} {l : Nat → BitVec 64 × Nat}
    (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem) (hw : ∀ q, SiteW (site c P σ l st.data.dmem) q → EnvW c q)
    (hfit : ReadsOff c → ScratchDtpoff P.off) (h1 : P.tbs 0 = tls) (h2 : P.cell = cell) (h3 : P.off = off) (hR : ClaimReadsHeld c st.data.dmem (QuietRo (site c P σ l st.data.dmem)) (site c P σ l st.data.dmem).Still)
    (hroom : ClaimRoom' libcStack workerStack P.Sd (c.S + WalkMem.walkFrame)) (hclear : WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0)
    (hcal : ClaimCallees c (P.Sd - SegRun.workerFrame)) :
    Eventually (step1 Host.exe) (fun st' ↦ JoinStop st' ∨ ∃ bl' own' σ' tb', JoinedEvents c s t yp p n es bl' own' σ' tb' ob gs st' ∧
      SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧ (ExecOnce.LinksStatic st.data.dmem c.ma → ExecOnce.LinksStatic st'.data.dmem c.ma)) st := by
  subst hrt htls h2 h3
  obtain ⟨pg, r, L⟩ := lin_of_seed hpl hks h0 A.ctx.topoNw hS
  obtain ⟨-, -, -, hcnt, -, -, ⟨it, hs, rfl⟩, hbx, -⟩ := hS
  obtain ⟨⟨⟨hbud, -⟩, -⟩, hdr, -⟩ := hRC
  obtain ⟨r1, r2, -⟩ := hroom
  have AS : AtSite c P σ l tb (bl ++ own) st.data.dmem := ⟨A, by
    show WordAt _ _ 8 (P.tbs 0 + addrOf inTaskDtpoffLabel).toNat
    rw [h1]
    exact hs.inTask, by
    show WordAt _ (P.tbs 0 + addrOf inTaskDtpoffLabel) 1 0
    rw [h1]
    exact hclear⟩
  refine (Prep.launch_joined hp hps L hcnt AS hw hfit (S := P.Sd - SegRun.workerFrame) (by omega) (by omega) (hdr _ (by omega) r2) hR.1 hR.2
    (fun q hq ↦ A.ctx.stat (.inl (.inl (topo_reads hE _ q hq)))) hbx hal hcal).mono fun st' h ↦ h.imp_right fun h ↦ joinedEvents_of h hrun

/-- **Clause 3, no pool** (see the module's docstring). -/
theorem cold_joins (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hal : (addrOf Hints.tableLabel).toNat % 8 = 0) (hdk : DfKept) (hrt : c.rt = rt)
    (htls : σ.tls 0 = tls)
    (hp : Placed SegmentsRun.code c.k) (hps : Placed ExecuteRunClosure0.code kw) (hpl : NoWrap c.pl 48) {W : BitVec 64 → Prop} (hE : c.E = ExecOnce.topoEnv W) (hks : ∀ q, c.KSreads q → c.K.reads q)
    (h0 : ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) (hS : LaunchSeed c s t yp p n es bl own σ tb ob st)
    (hrun : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))) {I : Image} {line : BitVec 64 × Nat} {Sd : Nat}
    (C : ColdSite I c σ tls off line st.data.dmem) (held : ColdHeld c σ tls line tb (bl ++ own) st.data.dmem)
    (hR : ClaimReadsHeld c st.data.dmem (Plain c σ tls line st.data.dmem) (Plain c σ tls line st.data.dmem))
    (hit : WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0)
    (hW : ∀ q, ColdSetupWrites tls c.threads q →
      c.E.writes c.m0 q ∧ ¬ ProverX64V3Clmul.Hints.TableMem tb q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ RoByte c q)
    (hroom : ClaimRoom' libcStack workerStack Sd (c.S + WalkMem.walkFrame))
    (hwr : ∀ q, ColdWr tls c.threads off line q → c.E.writes c.m0 q)
    (hcal : ∀ {σ1 pn warm}, ColdSetupAt c σ σ1 pn st warm → ClaimCallees (c.rebase σ1 pn) (Sd - SegRun.workerFrame)) :
    Eventually (step1 Host.exe) (fun warm ↦ ColdStop warm ∨ ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧
      Eventually (step1 Host.exe) (fun st' ↦ JoinStop st' ∨ ∃ bl' own' σ' tb', JoinedEvents (c.rebase σ1 pn) s t yp p n es bl' own' σ' tb' ob gs st' ∧
        SiteIn (c.rebase σ1 pn) σ' tb' (bl' ++ own') st'.data.dmem ∧
          (ExecOnce.LinksStatic st.data.dmem c.ma → ExecOnce.LinksStatic st'.data.dmem c.ma)) warm) st := by
  subst hrt htls
  have htopo : NoWrap (addrOf topologyLabel) 20 := by
    have h1 : NoWrap (addrOf topologyLabel) 24 := C.link.noWrap (Obj.region (setupObj_in C.sub topology_obj))
    unfold NoWrap at *
    omega
  obtain ⟨pg, r, L⟩ := lin_of_seed hpl hks h0 htopo hS
  have so := L.sofar
  obtain ⟨-, -, -, hcnt, -, -, ⟨it, hs, rfl⟩, hbx, -⟩ := hS
  obtain ⟨⟨⟨hbud, -⟩, rfl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpool, -, -⟩, hdr, -⟩ := hRC
  obtain ⟨r1, r2, r3⟩ := hroom
  have hEl : ∀ q, StartStatic q ∨ InRange (σ.tls 0 + addrOf scratchDtpoffLabel) scratchCellBytes q ∨
      InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q := by
    rintro q (hq | hq | hq)
    · exact hwr q (.inr (.inl hq))
    · exact hwr q (.inr (.inr (.inl (by rw [scratchCell_obj C.cold.loader.scratch]; exact hq))))
    · exact hwr q (.inr (.inr (.inr hq)))
  refine (Prep.launch_joined_cold hp hps L hcnt (DispKit.poolInit_cold hdk hpool) (by omega) C held (S := Sd - SegRun.workerFrame) (by omega) r3 (by omega) (hdr _ (by omega) r2) hR.1 hR.2 hit
    hs.inTask hW hEl (fun P σ' l' d' h ↦ ?_) (topo_reads hE) hbx hal fun h1 h2 h3 ↦ hcal ⟨⟨_, _, so⟩, h1, h2, h3⟩).mono fun warm h ↦ h.imp_right fun ⟨σ1, pn, ⟨h1, h2, h3⟩, h4⟩ ↦
      ⟨σ1, pn, ⟨⟨_, _, so⟩, h1, h2, h3⟩, h4.mono fun st' h ↦ h.imp_right fun h ↦ joinedEvents_of h hrun⟩
  rw [hE]
  exact h.env_ok _

/-- **From `Ready` (1873) to the joined segments**, whatever the pool. The serial part's end gives `IN_TASK` clear, the pool and the launch's premises (`seed_of_ready`);
the claims' room is for one `Sd`, which the pool there takes (`PoolSite.withPlace`). With no pool the launch (2006) goes to the lock (2028) first: `ColdSetupAt` is that
setup, and the rebased call goes on from there; `ColdStop` is a stop of the setup only.

The call `c` is `e.withW W`: `execute_once`'s call with the environment that writes exactly the bytes `W` that a dispatch writes of the pool there. `pool_exact` gives `W`, and `hP`
at the entry (`PoolCall.rest`), from the call's precondition for each write set in the shared memory, the empty one too; `RealCall` (`ExecOnce.OnceReal`) has the precondition so.
This is not the frozen clause's call: there the environment is `topoEnv (DispatchWrites …)`, which also writes `TOPOLOGY`, which it reads (`seed_env_topology`). A bridge would need the
clause for a write set that has no byte of `TOPOLOGY` and none that the call reads, or a proof that the machine's run does not depend on the environment's ghost sets. -/
theorem ready_joins {Sd : Nat} {e : SegRun.Top.Ctx} {W : BitVec 64 → Prop} (hc : c = e.withW W) (hRC : RuntimeContracts rt libcStack workerStack tls cell off)
    (hal : (addrOf Hints.tableLabel).toNat % 8 = 0) (hdk : DfKept) (hrt : c.rt = rt) (htls : c.σ0.tls 0 = tls) (hp : Placed SegmentsRun.code c.k)
    (hps : Placed ExecuteRunClosure0.code kw) (hpl : NoWrap c.pl 48) (hRo : RoOff c) (hr : ReadsOff c) (hoff : ScratchDtpoff off)
    (hks : ∀ q, c.KSreads q → c.K.reads q) (h0 : ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) (hL : Layout c)
    (hcal : ∀ c' : SegRun.Top.Ctx, c'.rt = rt → ClaimCallees c' (Sd - SegRun.workerFrame)) (hroom : ClaimRoom' libcStack workerStack Sd (c.S + WalkMem.walkFrame))
    (hown : Prep.OwnSpecA c.rt (c.S + WalkMem.walkFrame - SegRun.ownFrame)) (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame))
    (hcpy : MemcpySpec (c.S + WalkMem.walkFrame)) (hN : Prep.GPowNewSpecA c.rt (c.S + WalkMem.walkFrame - Hints.gpowNewFrame)) (hcnt : Prep.CountsBy s)
    (hR : Ready c s t yp p n es bl own σ tb st) (hP : PoolAt c σ tb (bl ++ own) st.data.dmem)
    (hrun : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))) :
    Eventually (step1 Host.exe) (fun st1 ↦ JoinStop st1 ∨
      (∃ bl' own' σ' tb' ob, JoinedEvents c s t yp p n es bl' own' σ' tb' ob gs st1 ∧ SiteIn c σ' tb' (bl' ++ own') st1.data.dmem ∧
        ExecOnce.LinksStatic st1.data.dmem c.ma) ∨ ColdStop st1 ∨
      ∃ σ0 σ1 pn launch ob, c.At 2006 launch ∧ ColdSetupAt c σ0 σ1 pn launch st1 ∧ Eventually (step1 Host.exe) (fun st' ↦ JoinStop st' ∨
        ∃ bl' own' σ' tb', JoinedEvents (c.rebase σ1 pn) s t yp p n es bl' own' σ' tb' ob gs st' ∧
          SiteIn (c.rebase σ1 pn) σ' tb' (bl' ++ own') st'.data.dmem ∧ ExecOnce.LinksStatic st'.data.dmem c.ma) st1) st := by
  have hE : c.E = ExecOnce.topoEnv W := by rw [hc]; rfl
  refine (Prep.ready_toLaunch hp hL hown hRA hcpy hN hR hP).bind fun st1 h ↦ ?_
  rcases h with h | ⟨bl1, own1, σ1, it, bp, ob, hm, pg, hLa, hP1, hr1, hF, hK, hbx, h112⟩
  · exact .done _ (.inl (.inl h.1))
  obtain ⟨hS, hclear⟩ := seed_of_ready hL hcnt hLa hP1 hr1 hF hK hbx h112
  replace hclear := hclear hr
  have so := hLa.base.sofar
  have ht : σ1.tls 0 = tls := (congrFun so.threads.1 0).trans htls
  -- an empty links' table's control group is hashbrown's static one
  have hg : ∀ ctrl : BitVec 64, WordAt st1.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st1.data.dmem (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q → RoByte c q :=
    fun ctrl h1 h2 q hq ↦ by
      obtain rfl := hP1.links hr ctrl h1 h2
      exact roByte_of ExecOnce.emptyGroup_mem hq
  rw [ht] at hclear
  rcases hP1.pool hr with ⟨P, l, A, e, hh⟩ | ⟨I, off', line, C, hCo, hl⟩
  · have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off := hoff.trans hh.fit.symm
    have hcell : P.cell = cell := by
      have h1 : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := A.ready.1.2.2.2.2.1
      rw [h1, e, htls]
      exact hRC.1.2.1.symm
    have A' : PoolSite c { P with Sd := Sd, off := off } σ1 l tb (bl1 ++ own1) st1.data.dmem := A.withPlace hroom.2.2 ho
    have hh' : PoolHeld c { P with Sd := Sd, off := off } σ1 l st1.data.dmem := hh.withPlace ho
    have e' : ({ P with Sd := Sd, off := off } : PoolPlace).tbs 0 = c.σ0.tls 0 := e
    exact (warm_joins hRC hal hrt ht hp hps hpl hE hks h0 hS hrun A' hh'.wr (fun _ ↦ hh'.fit) (e.trans htls) hcell rfl
      ⟨fun q hq ↦ ro_quiet so A' hh' e' hRo hq, fun ctrl h1 h2 q hq ↦ (ro_quiet so A' hh' e' hRo (hg ctrl h1 h2 q hq)).1⟩ hroom hclear (hcal c hrt)).mono fun st' h ↦
        h.imp_right fun ⟨bl', own', σ', tb', h1, h2, h3⟩ ↦ .inl ⟨bl', own', σ', tb', ob, h1, h2, h3 (hP1.links hr)⟩
  · have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 off' := hoff.trans C.cold.loader.scratch.symm
    replace C := C.withOff ho
    have hwr : ∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q := fun q hq ↦ hl q (hq.imp_right (Or.imp_right (Or.imp_left fun h ↦
      scratchCell_off ho (c.σ0.tls 0) ▸ h)))
    have hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q := fun q hq ↦ hwr q (.inr (.inr (.inr hq)))
    have hro : ∀ q, RoByte c q → Plain c σ1 (c.σ0.tls 0) line st1.data.dmem q := fun q hq ↦ ro_plain so hRo hline hq
    have henv := hLa.env.1.table
    have held := coldHeld_at so hRo C hCo hline hL.objs_noWrap fun q hq ↦ table_mem so henv.1 henv.2.1 henv.2.2 hq
    have hW : ∀ q, ColdSetupWrites (c.σ0.tls 0) c.threads q →
        c.E.writes c.m0 q ∧ ¬ Hints.TableMem tb q ∧ ¬ c.E.reads (c.virt st1.data.dmem) q ∧ ¬ RoByte c q := fun q hq ↦ by
      obtain ⟨o, ho, hin⟩ := Prep.setupW_obj hq
      have hw : c.E.writes c.m0 q := hwr q (.inl hq)
      exact ⟨hw, (hCo q (.inl ⟨_, Obj.region (setupObj_in C.sub ho), hin⟩)).2, fun h ↦ Prep.setupW_topo C.link C.sub hq (topo_reads hE _ q h),
        fun h ↦ (hRo q h).2.1 hw⟩
    rw [htls] at C held hro hW hwr
    refine (cold_joins hRC hal hdk hrt ht hp hps hpl hE hks h0 hS hrun C held ⟨hro, fun ctrl h1 h2 q hq ↦ hro q (hg ctrl h1 h2 q hq)⟩ hclear hW hroom hwr
      @fun σ2 pn _ _ ↦ @hcal (c.rebase σ2 pn) hrt).mono fun st2 h ↦ .inr (.inr (h.imp_right fun ⟨σ2, pn, h1, h2⟩ ↦ ⟨σ1, σ2, pn, st1, ob, hLa.base.at', h1,
        h2.mono fun _ h ↦ h.imp_right fun ⟨bl', own', σ', tb', h1, h2, h3⟩ ↦ ⟨bl', own', σ', tb', h1, h2, h3 (hP1.links hr)⟩⟩))

end

end Wave0.Execution

#guard_axioms Wave0.Execution.seed_of_ready
#guard_axioms Wave0.Execution.warm_joins
#guard_axioms Wave0.Execution.cold_joins
#guard_axioms Wave0.Execution.ready_joins
#guard_axioms Wave0.Execution.seed_env_topology
