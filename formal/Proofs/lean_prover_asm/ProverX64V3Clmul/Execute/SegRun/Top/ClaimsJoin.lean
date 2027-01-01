module

public import ProverX64V3Clmul.Execute.SegRun.Top.WorkerCode
public import ProverX64V3Clmul.Execute.SegRun.Top.SeedWords
public import ProverX64V3Clmul.Execute.SegRun.Top.Origin
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Join
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Seed
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Callees
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.SegRun.Top.PoolCall
public import ProverAsm.Contract.Prove.ReturnsWarm
import ProverAsm.Heavy

/-!
# P.06, clause 3 of `completedEvents`: the claims' join, in the form that the proof needs (x86-64)

`ClaimsJoin` is the frozen clause 3 with these changes only (each one a premise or a stop, not a new theorem about the machine):

- the pool set up: `IN_TASK` is clear at 2006;
- no pool: the environment writes the dispatcher's scratch line;
- `ClaimRoom'`: 160 bytes more for a claim (`heap_base::<Segment>`, `GPow::find`);
- `JoinStop`: an allocation failure's entry, whatever RDI is (a capacity overflow's panic too), or `resume_unwind`; the frozen `ClaimStop` has RDI not 0;
- `extraCode ⊆ fns.map Prod.snd`: the bodies of a claim that `workerCode` does not name are in the inventory `fns` too.

The environment is the frozen `SeedDispatchEnv`; it writes `TOPOLOGY`, which it also reads, so `not_readsOff`: the facts that `finish` takes of the pool (`PoolHeld`) are not asked of it.
The frozen clause is not proved by this, and no credit on it follows.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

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
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop JoinedAt ClaimCallees LIn claim_callees)

@[expose] public section

/-- Pin the Rust arguments that `execute_once` passes at the interpreter's call (frozen text). -/
def SeedCall (c : ExecOnce.Call) (m : MachineData) : Prop :=
  rspOf m = c.fr.base ∧ reg m .rdi = c.fr.base + 216#64 ∧
  reg m .rsi = c.fr.base + 600#64 ∧ reg m .rdx = c.fr.base + 1496#64 ∧
  reg m .rcx = c.fr.base + 808#64 ∧ reg m .r8 = c.vec

/-- The pool's caller-owned frame and the cold setup footprint (frozen text). -/
def DispatchWrites [Kraken.Labels] (c : ExecOnce.Call) (pool : PoolSt) (T : Nat) (q : BitVec 64) : Prop :=
  ReturnW c.σ (c.σ.tls 0) pool c.m0.dmem q ∨ ColdSetupWrites (c.σ.tls 0) T q

/-- The environment received from `execute_once` (frozen text). -/
def SeedDispatchEnv [Kraken.Labels] (c : SegRun.Top.Ctx) : Prop :=
  ∃ (src : ExecOnce.Call) (pool : PoolSt),
    SeedCall src c.m0 ∧ c.rt = src.rt ∧ c.σ0.tls 0 = src.σ.tls 0 ∧
    c.E = ExecOnce.topoEnv (DispatchWrites src pool c.threads)

/-- A running claim keeps the caller's read set and the empty link group (frozen text). -/
def ClaimReadsHeld [Kraken.Labels] (c : SegRun.Top.Ctx) (d : DataMem)
    (ro group : BitVec 64 → Prop) : Prop :=
  (∀ q, RoByte c q → ro q) ∧
  ∀ (ctrl : BitVec 64), WordAt d (c.ma + 696#64) 8 ctrl.toNat →
    WordAt d (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q → group q

/-- The old pool's dispatch effects that `Sofar.same` must allow (frozen text). -/
def WarmDispatchFrame [Kraken.Labels] (c : SegRun.Top.Ctx) (P : PoolPlace) (σ : RtState)
    (l : Nat → BitVec 64 × Nat) (d : DataMem) : Prop :=
  ∀ q, InRange (site c P σ l d).it 1 q ∨
    PoolMem P.p P.wp c.threads d q ∨ (2 ≤ c.threads ∧ LateMem σ c.threads P.tbs q) ∨
    InRegions (ProverAsm.Statement.Commit.X64.Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q →
    c.E.writes c.m0 q

/-- `ClaimRoom` with the frames of `heap_base::<Segment>` and `GPow::find`. -/
def ClaimRoom' (libcStack Sw Sd S : Nat) : Prop :=
  libcStack + 3168 + 160 + 2800 + SegRun.workerFrame ≤ Sd ∧ Sd ≤ Sw ∧ Sd + drainFrame + 232 ≤ S

end

public section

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

/-- **`SeedDispatchEnv` is not the environment of the real call**: it writes `TOPOLOGY`, which it also reads, so no dispatch of it may leave what it reads alone. -/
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

/-- **Clause 3, the pool set up.** -/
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

/-- **Clause 3, no pool.** -/
theorem cold_joins (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hal : (addrOf Hints.tableLabel).toNat % 8 = 0) (hdk : ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off) (hrt : c.rt = rt)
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
    Eventually (step1 Host.exe) (fun warm ↦ ColdStop c.rt warm ∨ ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧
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
  refine (Prep.launch_joined_cold hp hps L hcnt ((ProverX64V3Clmul.DispKit.setupStops_cold fun _ h ↦ h).pool hbud hpool hdk.pool) (by omega) C held (S := Sd - SegRun.workerFrame) (by omega) r3 (by omega) (hdr _ (by omega) r2) hR.1 hR.2 hit
    hs.inTask hW hEl (fun P σ' l' d' h ↦ ?_) (topo_reads hE) hbx hal fun h1 h2 h3 ↦ hcal ⟨⟨_, _, so⟩, h1, h2, h3⟩).mono fun warm h ↦ h.imp_right fun ⟨σ1, pn, ⟨h1, h2, h3⟩, h4⟩ ↦
      ⟨σ1, pn, ⟨⟨_, _, so⟩, h1, h2, h3⟩, h4.mono fun st' h ↦ h.imp_right fun h ↦ joinedEvents_of h hrun⟩
  rw [hE]
  exact h.env_ok _

/-- **The claims' callees from the clause's own placement**: `ClaimCallees` from `PinnedCalleePlacement fns workerCode`, the alignment of `place_value`'s constant, `ExtraPlaced` and the stack. -/
theorem claimCallees_of {fns : List (Kraken.Label × List Directive)} {Sd S : Nat} (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hrt : c.rt = rt)
    (h : PinnedCalleePlacement fns workerCode) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (hx : ExtraPlaced) (hroom : ClaimRoom' libcStack workerStack Sd S) :
    ClaimCallees c (Sd - SegRun.workerFrame) := by
  obtain ⟨⟨⟨hbud, -⟩, -⟩, -⟩ := hRC
  obtain ⟨r1, -⟩ := hroom
  exact claim_callees (workerPlaced_of h hal hx) (by rw [hrt]; omega)

/-- **The frozen environment reads what it writes** (`TOPOLOGY`). `h1`, `h2`: a call with `e`'s environment and entry, as `e.rebase` is. -/
theorem not_readsOff {c e : SegRun.Top.Ctx} (hE : SeedDispatchEnv e) (h1 : c.E = e.E) (h2 : c.m0 = e.m0) : ¬ ReadsOff c := fun h ↦ by
  have hq : InRange (addrOf topologyLabel) topoBytes (addrOf topologyLabel) := by
    show (addrOf topologyLabel - addrOf topologyLabel).toNat < 20
    rw [BitVec.sub_self]
    decide
  obtain ⟨k1, k2⟩ := seed_env_topology hE hq
  exact h c.m0 _ (by rw [h1]; exact k2 _) (.inl (by rw [h1, h2]; exact k1))

/-- **What a dispatch writes in a process with no pool is in the frozen environment**, but for the dispatcher's line (`hl`). -/
theorem coldWr_seed {off : Nat} {line : BitVec 64 × Nat} (hE : SeedDispatchEnv c) (hoff : ScratchDtpoff off)
    (hl : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q) (q : BitVec 64)
    (h : ColdWr (c.σ0.tls 0) c.threads off line q) : c.E.writes c.m0 q := by
  rcases h with h | ⟨l, hm, h⟩ | h | h
  · obtain ⟨_, _, -, -, e1, e⟩ := hE
    rw [e]
    exact .inr (e1 ▸ h)
  · obtain ⟨_, _, -, -, -, e⟩ := hE
    rw [e]
    exact .inl (.inl ⟨(addrOf l.1, l.2), List.mem_map.mpr ⟨l, List.mem_append_right _ hm, rfl⟩, h⟩)
  · obtain ⟨_, _, -, -, e1, e⟩ := hE
    rw [e]
    rw [scratchCell_obj hoff, e1] at h
    exact .inl (.inr (.inl ⟨_, List.mem_map.mpr ⟨(scratchDtpoffLabel, scratchCellBytes), List.mem_cons_self, rfl⟩, h⟩))
  · exact hl q h

/-- **P.06, clause 3** (changed form): see the module's docstring for each difference from the frozen text. -/
def ClaimsJoin (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off →
  (addrOf ".LCPI195_0").toNat % 32 = 0 →
  (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0 →
  PinnedCalleePlacement fns workerCode → extraCode ⊆ fns.map Prod.snd → DfKept →
  ∀ (c : SegRun.Top.Ctx) (kw : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut),
    c.rt = rt → σ.tls 0 = tls → libcStack + 3344 ≤ c.S →
    Placed SegmentsRun.code c.k → Placed ExecuteRunClosure0.code kw →
    Kraken.label! ExecuteRunClosure0.entryLabel = Host.addrOf kw →
    NoWrap c.pl 48 → SeedDispatchEnv c → (∀ q, c.KSreads q → c.K.reads q) →
    ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 →
    LaunchSeed c s t yp p n es bl own σ tb ob st →
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    (let joined := fun (c' : SegRun.Top.Ctx) (st' : MachineState) ↦ JoinStop st' ∨
       ∃ bl' own' σ' tb', JoinedEvents c' s t yp p n es bl' own' σ' tb' ob gs st'
     (∀ P l, PoolSite c P σ l tb (bl ++ own) st.data.dmem →
       P.tbs 0 = tls → P.cell = cell → P.off = off →
       WarmDispatchFrame c P σ l st.data.dmem →
       WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 →
       ClaimReadsHeld c st.data.dmem (QuietRo (site c P σ l st.data.dmem))
         (site c P σ l st.data.dmem).Still →
       ClaimRoom' libcStack workerStack P.Sd (c.S + WalkMem.walkFrame) →
       Eventually (step1 Host.exe) (joined c) st) ∧
     (∀ I line Sd, ColdSite I c σ tls off line st.data.dmem →
       ColdHeld c σ tls line tb (bl ++ own) st.data.dmem →
       ClaimReadsHeld c st.data.dmem (Plain c σ tls line st.data.dmem)
         (Plain c σ tls line st.data.dmem) →
       WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 →
       (∀ q, ColdSetupWrites tls c.threads q →
         c.E.writes c.m0 q ∧ ¬ ProverX64V3Clmul.Hints.TableMem tb q ∧
         ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ RoByte c q) →
       (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q) →
       ClaimRoom' libcStack workerStack Sd (c.S + WalkMem.walkFrame) →
       Eventually (step1 Host.exe) (fun warm ↦ ColdStop c.rt warm ∨
         ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧
           Eventually (step1 Host.exe) (joined (c.rebase σ1 pn)) warm) st))

/-- **`ClaimsJoin` with `LibDf` in the place of `DfKept`**: `bcmp` and the two setups return with the direction flag clear. -/
def ClaimsJoinLibDf (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off →
  (addrOf ".LCPI195_0").toNat % 32 = 0 →
  (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0 →
  PinnedCalleePlacement fns workerCode → extraCode ⊆ fns.map Prod.snd → ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off →
  ∀ (c : SegRun.Top.Ctx) (kw : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut),
    c.rt = rt → σ.tls 0 = tls → libcStack + 3344 ≤ c.S →
    Placed SegmentsRun.code c.k → Placed ExecuteRunClosure0.code kw →
    Kraken.label! ExecuteRunClosure0.entryLabel = Host.addrOf kw →
    NoWrap c.pl 48 → SeedDispatchEnv c → (∀ q, c.KSreads q → c.K.reads q) →
    ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 →
    LaunchSeed c s t yp p n es bl own σ tb ob st →
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    (let joined := fun (c' : SegRun.Top.Ctx) (st' : MachineState) ↦ JoinStop st' ∨
       ∃ bl' own' σ' tb', JoinedEvents c' s t yp p n es bl' own' σ' tb' ob gs st'
     (∀ P l, PoolSite c P σ l tb (bl ++ own) st.data.dmem →
       P.tbs 0 = tls → P.cell = cell → P.off = off →
       WarmDispatchFrame c P σ l st.data.dmem →
       WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 →
       ClaimReadsHeld c st.data.dmem (QuietRo (site c P σ l st.data.dmem))
         (site c P σ l st.data.dmem).Still →
       ClaimRoom' libcStack workerStack P.Sd (c.S + WalkMem.walkFrame) →
       Eventually (step1 Host.exe) (joined c) st) ∧
     (∀ I line Sd, ColdSite I c σ tls off line st.data.dmem →
       ColdHeld c σ tls line tb (bl ++ own) st.data.dmem →
       ClaimReadsHeld c st.data.dmem (Plain c σ tls line st.data.dmem)
         (Plain c σ tls line st.data.dmem) →
       WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 →
       (∀ q, ColdSetupWrites tls c.threads q →
         c.E.writes c.m0 q ∧ ¬ ProverX64V3Clmul.Hints.TableMem tb q ∧
         ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ RoByte c q) →
       (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q) →
       ClaimRoom' libcStack workerStack Sd (c.S + WalkMem.walkFrame) →
       Eventually (step1 Host.exe) (fun warm ↦ ColdStop c.rt warm ∨
         ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧
           Eventually (step1 Host.exe) (joined (c.rebase σ1 pn)) warm) st))

/-- **`ClaimsJoinLibDf` holds**, from its own premises only. -/
theorem claimsJoin_libDf {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64} :
    ClaimsJoinLibDf fns rt libcStack workerStack tls cell off := by
  intro hRC hal' hal hpin hin hdk c kw s t yp p n es bl own σ tb st ob s' gs hrt htls _ hp hps _ hpl hEnv hks h0 hS hrun
  have hx : ExtraPlaced := .of_inventory hin hpin.2
  obtain ⟨W, hE⟩ : ∃ W, c.E = ExecOnce.topoEnv W := by
    obtain ⟨_, _, -, -, -, e⟩ := id hEnv
    exact ⟨_, e⟩
  refine ⟨fun P l A h1 h2 h3 hF hclear hR hroom ↦ ?_, fun I line Sd C held hR hit hW hl hroom ↦ ?_⟩
  · exact (warm_joins hRC hal hrt htls hp hps hpl hE hks h0 hS hrun A (fun q hq ↦ .inl (hF q (siteW_warm hq))) (fun h ↦ (not_readsOff hEnv rfl rfl h).elim)
      h1 h2 h3 hR hroom hclear (claimCallees_of hRC hrt hpin hal' hx hroom)).mono fun _ h ↦ h.imp_right fun ⟨bl', own', σ', tb', h, _⟩ ↦ ⟨bl', own', σ', tb', h⟩
  · have ht : c.σ0.tls 0 = tls := (congrFun hS.1.sofar.threads.1 0).symm.trans htls
    exact (cold_joins hRC hal hdk hrt htls hp hps hpl hE hks h0 hS hrun C held hR hit hW hroom (fun q hq ↦ coldWr_seed hEnv C.cold.loader.scratch hl q (ht.symm ▸ hq))
      (fun {σ1 pn _} _ ↦ claimCallees_of (c := c.rebase σ1 pn) hRC (by rw [← hrt]; rfl) hpin hal' hx hroom)).mono fun _ h ↦ h.imp_right fun ⟨σ1, pn, h1, h2⟩ ↦
        ⟨σ1, pn, h1, h2.mono fun _ h ↦ h.imp_right fun ⟨bl', own', σ', tb', h, _⟩ ↦ ⟨bl', own', σ', tb', h⟩⟩

/-- **It holds**, from its own premises only: `claimsJoin_libDf`, with `LibDf` from the contracts and `DfKept`. -/
theorem claimsJoin {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64} :
    ClaimsJoin fns rt libcStack workerStack tls cell off :=
  fun hRC hal' hal hpin hin hdk ↦ claimsJoin_libDf hRC hal' hal hpin hin (.of_contracts hdk hRC)

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.warm_joins
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.cold_joins
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.claimCallees_of
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.not_readsOff
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.claimsJoin
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.claimsJoin_libDf
