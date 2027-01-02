module

public import ProverX64V3Clmul.Execute.Frozen.P06.Words
public import ProverX64V3Clmul.Execute.SegRun.Top.EventsWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.EventsLaunch
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ToLaunch
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.LibOf
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkFromMem
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.ColdTopology
import ProverAsm.Heavy

/-!
# The frozen `completedEvents`, and what is missing for it (x86-64)

`completedEvents` is the text frozen at `eb503720c4`, word for word. It has three clauses: the serial walk, the way to the launch of a dispatch, and the dispatch up to the join.

**`frozen_completedEvents_of`** proves it from the landed theorems. Each thing that is not proved is a hypothesis with a name. There are two kinds:

- `h_extraCode`, `h_runRoAligned`, `h_topologyNoWrap`: facts of the linked file;
- all others are gaps: **the frozen clause itself, for the calls that lack one named fact** (`WalkGap`, `LaunchGap`, `DispatchGap`). For the calls that have all the facts the clause is proved.

`gaps_of_frozen`: the frozen text gives each gap. So no gap asks more than the frozen text, and if one of them is false, then the frozen text is false.
`launchSeed_tabReads`, `launchSeed_planOff`, `launchSeed_counts`: facts that the launch itself has. So where such a fact is missing, the frozen clause says that an allocation always fails.

The second and the third clause have the same premise on the environment, `SeedDispatchEnv c`, and both are proved under it. It writes `TOPOLOGY`, which it also reads, so main's `ReadsOff c` does not hold of it
(`not_readsOff`). The frozen text does not ask `ReadsOff`: only `finish` needs it, and that is after the join. So this module does not use main's `LaunchClause`, which asks it.
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.Execute (Plan Mem Run WalkState ExecError walk Stop)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver reach prep Walk SizesBy WalkRoom segInit)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.DispKit (ColdStop)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

@[expose] public section

/-- **The frozen text** (`eb503720c4`), word for word.
It is a record: its premise `DfKept` is false of a process with glibc, so the text says nothing of one, and nothing may be built on it. -/
def completedEvents [Host] (fns : List (Kraken.Label × List Directive))
    (rt : Runtime) (libcStack workerStack : Nat)
    (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off →
  (addrOf ".LCPI195_0").toNat % 32 = 0 →
  (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0 →
  PinnedCalleePlacement fns workerCode → DfKept →
  (∀ (K : WalkMem.MemWalkKit) (S k : Nat),
    K.Held = EventsAt → libcStack + 3344 ≤ S → Placed ExecuteMem.code k →
    ∀ σ plan prog (x : WalkState GPow) es stop bl tb b m r ks,
      walk plan stop x.2.2 x.1 x.2.1 = (.ok (b, m, r, ks) : Except ExecError (Bool × Mem GPow × Run × Array KeccakState)) →
      ∀ entry, WalkMem.WalkMemPre K rt S σ plan prog x es stop bl tb entry →
        Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
          st.pc = retOf entry ∧ rspOf st.data = rspOf entry + 8#64 ∧
          WalkMem.WalkMemPost K rt S σ plan prog x es stop bl entry st.data)
          ⟨entry, Host.addrOf k⟩) ∧
  (∀ (c : SegRun.Top.Ctx) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (entry : MachineState),
    c.rt = rt → c.σ0.tls 0 = tls → libcStack + 3344 ≤ c.S → Placed SegmentsRun.code c.k →
    NoWrap c.pl 48 → SeedDispatchEnv c → (∀ q, c.KSreads q → c.K.reads q) →
    ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 →
    (s = c.x0 ∧ c.x0.2.1.steps = 0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨
      ∃ es bl own σ tb, Base c 44 σ (bl ++ own) tb entry ∧ Prep.CountsBy s ∧
        Cont c s ∧ ContE c s es ∧
        GoOk c s (c.es0 ++ es) ∧ WalkMem.ObjsAt c.K entry.data.dmem c.ma c.ra c.la s
          (c.es0 ++ es) bl) →
    Walk (execDriver c.plan).toInterp .first s (.ok (true, t)) →
    prep (execDriver c.plan) c.threads t (.ready p n v) →
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n))
        p n es bl own σ tb ob st) entry) ∧
  (∀ (c : SegRun.Top.Ctx) (kw : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut),
    c.rt = rt → σ.tls 0 = tls → libcStack + 3344 ≤ c.S →
    Placed SegmentsRun.code c.k → Placed ExecuteRunClosure0.code kw →
    Kraken.label! ExecuteRunClosure0.entryLabel = Host.addrOf kw →
    NoWrap c.pl 48 → SeedDispatchEnv c → (∀ q, c.KSreads q → c.K.reads q) →
    ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 →
    LaunchSeed c s t yp p n es bl own σ tb ob st →
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    (let joined := fun (c' : SegRun.Top.Ctx) (st' : MachineState) ↦ ClaimStop st' ∨
       ∃ bl' own' σ' tb', JoinedEvents c' s t yp p n es bl' own' σ' tb' ob gs st'
     (∀ P l, PoolSite c P σ l tb (bl ++ own) st.data.dmem →
       P.tbs 0 = tls → P.cell = cell → P.off = off →
       WarmDispatchFrame c P σ l st.data.dmem →
       ClaimReadsHeld c st.data.dmem (QuietRo (site c P σ l st.data.dmem))
         (site c P σ l st.data.dmem).Still →
       ClaimRoom libcStack workerStack P.Sd (c.S + WalkMem.walkFrame) →
       Eventually (step1 Host.exe) (joined c) st) ∧
     (∀ I line Sd, ColdSite I c σ tls off line st.data.dmem →
       ColdHeld c σ tls line tb (bl ++ own) st.data.dmem →
       ClaimReadsHeld c st.data.dmem (Plain c σ tls line st.data.dmem)
         (Plain c σ tls line st.data.dmem) →
       WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 →
       (∀ q, ColdSetupWrites tls c.threads q →
         c.E.writes c.m0 q ∧ ¬ ProverX64V3Clmul.Hints.TableMem tb q ∧
         ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ RoByte c q) →
       ClaimRoom libcStack workerStack Sd (c.S + WalkMem.walkFrame) →
       Eventually (step1 Host.exe) (fun warm ↦ ColdStop warm ∨
         ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧
           Eventually (step1 Host.exe) (joined (c.rebase σ1 pn)) warm) st)))

/-! ## The clauses, with the calls that lack a fact -/

/-- The outer premises of `completedEvents`. -/
def Given [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off ∧ (addrOf ".LCPI195_0").toNat % 32 = 0 ∧ (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0 ∧
    PinnedCalleePlacement fns workerCode ∧ DfKept

/-- **The frozen first clause for the calls with `X`.** -/
def WalkGap [Host] (rt : Runtime) (libcStack : Nat) (X : Stop → WalkState GPow → Prop) : Prop :=
  ∀ (K : WalkMem.MemWalkKit) (S k : Nat),
    K.Held = EventsAt → libcStack + 3344 ≤ S → Placed ExecuteMem.code k →
    ∀ σ plan prog (x : WalkState GPow) es stop bl tb b m r ks,
      walk plan stop x.2.2 x.1 x.2.1 = (.ok (b, m, r, ks) : Except ExecError (Bool × Mem GPow × Run × Array KeccakState)) →
      ∀ entry, WalkMem.WalkMemPre K rt S σ plan prog x es stop bl tb entry → X stop x →
        Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
          st.pc = retOf entry ∧ rspOf st.data = rspOf entry + 8#64 ∧
          WalkMem.WalkMemPost K rt S σ plan prog x es stop bl entry st.data)
          ⟨entry, Host.addrOf k⟩

/-- **The frozen second clause for the calls with `X`.** -/
def LaunchGap [Host] (rt : Runtime) (libcStack : Nat) (tls : BitVec 64) (X : SegRun.Top.Ctx → WalkState GPow → MachineState → Prop) : Prop :=
  ∀ (c : SegRun.Top.Ctx) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (entry : MachineState),
    c.rt = rt → c.σ0.tls 0 = tls → libcStack + 3344 ≤ c.S → Placed SegmentsRun.code c.k →
    NoWrap c.pl 48 → SeedDispatchEnv c → (∀ q, c.KSreads q → c.K.reads q) →
    ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 →
    (s = c.x0 ∧ c.x0.2.1.steps = 0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨
      ∃ es bl own σ tb, Base c 44 σ (bl ++ own) tb entry ∧ Prep.CountsBy s ∧
        Cont c s ∧ ContE c s es ∧
        GoOk c s (c.es0 ++ es) ∧ WalkMem.ObjsAt c.K entry.data.dmem c.ma c.ra c.la s
          (c.es0 ++ es) bl) →
    Walk (execDriver c.plan).toInterp .first s (.ok (true, t)) →
    prep (execDriver c.plan) c.threads t (.ready p n v) → X c s entry →
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n))
        p n es bl own σ tb ob st) entry

/-- **The premises of the frozen third clause**, up to the pool. -/
def DispatchCall [Host] (rt : Runtime) (libcStack : Nat) (tls : BitVec 64) (c : SegRun.Top.Ctx) (kw : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut) : Prop :=
  c.rt = rt ∧ σ.tls 0 = tls ∧ libcStack + 3344 ≤ c.S ∧
    Placed SegmentsRun.code c.k ∧ Placed ExecuteRunClosure0.code kw ∧
    Kraken.label! ExecuteRunClosure0.entryLabel = Host.addrOf kw ∧
    NoWrap c.pl 48 ∧ SeedDispatchEnv c ∧ (∀ q, c.KSreads q → c.K.reads q) ∧
    ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 ∧
    LaunchSeed c s t yp p n es bl own σ tb ob st ∧
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))

/-- **The join of the frozen third clause**, or a stop of a claim. -/
def Joined [Host] (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (ob : BitVec 64) (gs : List SegOut) (c' : SegRun.Top.Ctx) (st' : MachineState) : Prop :=
  ClaimStop st' ∨ ∃ bl' own' σ' tb', JoinedEvents c' s t yp p n es bl' own' σ' tb' ob gs st'

/-- **The frozen third clause with the pool set up, for the calls with `X`.** `X` speaks of the call, the claims' stack and the state at the launch. -/
def WarmGap [Host] (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) (X : SegRun.Top.Ctx → Nat → MachineState → Prop) : Prop :=
  ∀ c kw s t yp p n es bl own σ tb st ob s' gs, DispatchCall rt libcStack tls c kw s t yp p n es bl own σ tb st ob s' gs →
    ∀ P l, PoolSite c P σ l tb (bl ++ own) st.data.dmem →
      P.tbs 0 = tls → P.cell = cell → P.off = off →
      WarmDispatchFrame c P σ l st.data.dmem →
      ClaimReadsHeld c st.data.dmem (QuietRo (site c P σ l st.data.dmem))
        (site c P σ l st.data.dmem).Still →
      ClaimRoom libcStack workerStack P.Sd (c.S + WalkMem.walkFrame) → X c P.Sd st →
      Eventually (step1 Host.exe) (Joined s t yp p n es ob gs c) st

/-- **The frozen third clause with no pool, for the calls with `X`.** `X` speaks of the call, the claims' stack and the line of the dispatcher's scratch. -/
def ColdGap [Host] (rt : Runtime) (libcStack workerStack : Nat) (tls : BitVec 64) (off : Nat) (X : SegRun.Top.Ctx → Nat → BitVec 64 × Nat → Prop) : Prop :=
  ∀ c kw s t yp p n es bl own σ tb st ob s' gs, DispatchCall rt libcStack tls c kw s t yp p n es bl own σ tb st ob s' gs →
    ∀ I line Sd, ColdSite I c σ tls off line st.data.dmem →
      ColdHeld c σ tls line tb (bl ++ own) st.data.dmem →
      ClaimReadsHeld c st.data.dmem (Plain c σ tls line st.data.dmem)
        (Plain c σ tls line st.data.dmem) →
      WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 →
      (∀ q, ColdSetupWrites tls c.threads q →
        c.E.writes c.m0 q ∧ ¬ ProverX64V3Clmul.Hints.TableMem tb q ∧
        ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ RoByte c q) →
      ClaimRoom libcStack workerStack Sd (c.S + WalkMem.walkFrame) → X c Sd line →
      Eventually (step1 Host.exe) (fun warm ↦ ColdStop warm ∨
        ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧
          Eventually (step1 Host.exe) (Joined s t yp p n es ob gs (c.rebase σ1 pn)) warm) st

/-- **Both arms of the frozen third clause, for the calls with `X`.** -/
def DispatchGap [Host] (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) (X : SegRun.Top.Ctx → Nat → Prop) : Prop :=
  WarmGap rt libcStack workerStack tls cell off (fun c Sd _ ↦ X c Sd) ∧ ColdGap rt libcStack workerStack tls off fun c Sd _ ↦ X c Sd

/-- **A claim's stack has the room that the proof needs**: `ClaimRoom`'s first bound with the frames of `heap_base::<Segment>` and `GPow::find`. -/
def RoomFor (libcStack Sd : Nat) : Prop := libcStack + 3168 + 160 + 2800 + SegRun.workerFrame ≤ Sd

/-- **The texts that a claim can print are short**: the program's names and lines, and each run of the call's shared reads. -/
def ShortTexts [Host] (c : SegRun.Top.Ctx) : Prop := WalkMem.ShortKit c.K ∧ SegWalk.NoLong c.K.reads

/-- **Each segment's walk has room for its lists.** For a valid input, `eventsFit` gives it (`walkRoom_init`). -/
def EventsRoom (plan : Plan) : Prop := ∀ (x : WalkState GPow) (p : Prediction Arg) (bs : List Nat) (i : Nat), WalkRoom plan (segInit x p bs i)

/-- **The start of a pass has what the proof takes**: it is `segments::run`'s entry, or the loop's head with the frame's words and `segments::run`'s precondition for the state there (`Head`). -/
def Starts [Host] (c : SegRun.Top.Ctx) (s : WalkState GPow) (entry : MachineState) : Prop :=
  s = c.x0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨ ∃ es bl σ tb, Head c s es bl σ tb entry

end

public section

variable [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64}

/-! ## What the launch itself has -/

section
variable {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {ob : BitVec 64} {st : MachineState}

/-- At the launch the counts are bounded by the steps. -/
theorem launchSeed_counts (h : LaunchSeed c s t yp p n es bl own σ tb ob st) : Prep.CountsBy s := h.2.2.2.1

/-- At the launch the plan's first word is off what the call writes. -/
theorem launchSeed_planOff (h : LaunchSeed c s t yp p n es bl own σ tb ob st) {q : BitVec 64} (hq : InRange c.pl 8 q) : ¬ Hints.TableMem tb q ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q :=
  have a := h.1.sofar.image q (.inr (.inr hq))
  ⟨a.2.1, a.1.2.2.2⟩

/-- At the launch the pool's environment reads nothing of `TABLE`. -/
theorem launchSeed_tabReads (h : LaunchSeed c s t yp p n es bl own σ tb ob st) {q : BitVec 64} (hq : c.E.reads (c.virt st.data.dmem) q) : ¬ Hints.TableMem tb q :=
  h.1.sofar.tabReads q hq

end

/-! ## The clauses, for the calls that have the facts -/

/-- **The second clause**, for the calls that have its missing facts. It asks nothing of the pool. -/
theorem launch_of (hG : Given fns rt libcStack workerStack tls cell off) (h_extraCode : extraCode ⊆ fns.map Prod.snd)
    (h_runRoAligned : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) (h_topologyNoWrap : NoWrap (addrOf topologyLabel) 20) :
    LaunchGap rt libcStack tls fun c s entry ↦ c.threads < 2 ^ 64 ∧ (∀ q, c.E.reads c.m0 q → ¬ Hints.TableMem c.tb0 q) ∧
      (∀ q, InRange c.pl 8 q → ¬ Hints.TableMem c.tb0 q ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q) ∧ SizesBy s ∧ Starts c s entry := by
  obtain ⟨hRC, hal', -, hpin, hdk⟩ := hG
  intro c s t v p n entry hrt htls hS hp hpl hEnv hks h0 harm hw hpr ⟨hT, hTab, hOff, hz, hstart⟩
  subst hrt
  have hn : ¬ ReadsOff c := not_readsOff hEnv rfl rfl
  have hst : Leave.StartPre c := { h0 with tabReads := hTab, planOff := hOff }
  have hx : ExtraPlaced := .of_inventory h_extraCode hpin.2
  have hsr : SegRunPlaced := fun b hb ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (hpin.1 (segRunCode_sub hb))
    exact hpin.2 g hg
  have L : Serial.Lib c := Serial.lib_of_entry hp hst hks hpl h_topologyNoWrap h_runRoAligned hRC.1 (by omega)
  have J := joinLib_of_contracts L hRC hsr hx (ProverX64V3Clmul.DispKit.LibDf.of_contracts hdk hRC).bcmp hS
  have M := mergeLib_placed hRC (show libcStack + 1008 ≤ c.S + WalkMem.walkFrame by omega) hsr.merge (ProverX64V3Clmul.DispKit.LibDf.of_contracts hdk hRC).bcmp
  have W : Serial.WalkFails c := Serial.walkFails_of_mem (WalkMem.walkMem_placed (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hRC hal' (by
    rw [List.map_map]
    exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
    exact hsr.walk b hb) hS)
  have hcnt : Prep.CountsBy s := by
    rcases harm with ⟨rfl, h1, -⟩ | ⟨_, _, _, _, _, -, h, -⟩
    · exact ⟨fun k ↦ by
        have h4 := h0.counts.1.1 k
        have h5 := h0.counts.1.2.1
        rw [h1] at h5
        omega, by rw [h1]; exact Nat.zero_le _⟩
    · exact h
  -- from the loop's head on, the two arms are one
  have key : ∀ {es : List Emit} {bl : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}, Head c s es bl σ tb st →
      Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨ ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st) st :=
    fun h ↦ (Serial.pass_ready J W hz hw hpr ⟨_, _, _, _, h⟩).bind fun st1 h1 ↦ by
      rcases h1 with h1 | ⟨es', bl, own, σ, tb, hR, hP⟩
      · exact .done _ (.inl ⟨h1.1, h1.2.1⟩)
      · refine (Prep.ready_toLaunch hp L.layout J.counts.own M.alloc M.memcpy (gpowNew_of_contracts hRC hsr hS) hR hP).mono fun st2 h2 ↦ h2.imp (fun h ↦ ⟨h.1, h.2.1⟩)
          fun ⟨bl1, own1, σ1, it, bp, ob, hm, pg, hLa, hP1, hr, hF, hK, hbx, h112⟩ ↦ ?_
        exact ⟨es', bl1, own1, σ1, tb, ob, LaunchedAt.seed ⟨_, _, _, _, it, bp, hm, pg, hLa, hP1, hr, hF, hK, hbx, h112⟩ L.layout hcnt⟩
  rcases hstart with ⟨rfl, h2, h3⟩ | ⟨es, bl, σ, tb, hh⟩
  · obtain ⟨m, pc⟩ := entry
    obtain rfl : m = c.m0 := h2
    obtain rfl : pc = Host.addrOf c.k := h3
    exact (segRun_head hp hst L.layout hRC.1 (by omega) htls.symm ⟨fun h ↦ (hn h).elim, fun h ↦ (hn h).elim, fun h ↦ (hn h).elim, hT⟩).bind fun _ ⟨_, h, _⟩ ↦ key h
  · exact key hh

/-- The claims of the call `c` stop only at a failed allocation. -/
theorem claims_narrow (hG : Given fns rt libcStack workerStack tls cell off) (h_extraCode : extraCode ⊆ fns.map Prod.snd) {c : SegRun.Top.Ctx} {kw Sd : Nat} (hrt : c.rt = rt)
    (hps : Placed ExecuteRunClosure0.code kw) (hroom : RoomFor libcStack Sd) (hs : ShortTexts c) (he : EventsRoom c.plan) : Prep.ClaimRuns ProverX64V3Clmul.Runtime.AllocAbort c (Sd - SegRun.workerFrame) := by
  obtain ⟨hRC, hal', hal, hpin, -⟩ := hG
  obtain ⟨⟨⟨hbud, -⟩, -⟩, -⟩ := hRC
  subst hrt
  unfold RoomFor at hroom
  exact Prep.claimRuns_narrow hps (workerPlaced_of hpin hal' (.of_inventory h_extraCode hpin.2)) (by omega) hal hs.1 hs.2 he

/-- **The third clause with the pool set up**, for the calls that have its missing facts. -/
theorem warm_of (hG : Given fns rt libcStack workerStack tls cell off) (h_extraCode : extraCode ⊆ fns.map Prod.snd) :
    WarmGap rt libcStack workerStack tls cell off fun c Sd st ↦ WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 ∧ RoomFor libcStack Sd ∧ ShortTexts c ∧ EventsRoom c.plan := by
  intro c kw s t yp p n es bl own σ tb st ob s' gs ⟨hrt, htls, _, hp, hps, _, hpl, hEnv, hks, h0, hS, hrun⟩ P l A h1 h2 h3 hF hR hroom ⟨hclear, hroom', hs, he⟩
  have hcl : Prep.ClaimRuns ProverX64V3Clmul.Runtime.AllocAbort c (P.Sd - SegRun.workerFrame) := claims_narrow hG h_extraCode hrt hps hroom' hs he
  obtain ⟨hRC, -, -, -, -⟩ := hG
  subst hrt htls h2 h3
  obtain ⟨pg, r, L⟩ := lin_of_seed hpl hks h0 A.ctx.topoNw hS
  obtain ⟨-, -, -, hcnt, -, -, ⟨it, hsl, rfl⟩, hbx, -⟩ := hS
  obtain ⟨⟨⟨hbud, -⟩, -⟩, hdr, -⟩ := hRC
  obtain ⟨r1, r2, -⟩ := hroom
  have AS : AtSite c P σ l tb (bl ++ own) st.data.dmem := ⟨A, by
    show WordAt _ _ 8 (P.tbs 0 + addrOf inTaskDtpoffLabel).toNat
    rw [h1]
    exact hsl.inTask, by
    show WordAt _ (P.tbs 0 + addrOf inTaskDtpoffLabel) 1 0
    rw [h1]
    exact hclear⟩
  obtain ⟨_, _, -, -, -, hE⟩ := id hEnv
  exact (Prep.launch_joined_at Prep.allocAbort_ok hcl hp L hcnt AS (fun q hq ↦ .inl (hF q (siteW_warm hq))) (fun h ↦ (not_readsOff hEnv rfl rfl h).elim) (S := P.Sd - SegRun.workerFrame)
    (by omega) (by omega) (hdr _ (by omega) r2) hR.1 hR.2 (fun q hq ↦ A.ctx.stat (.inl (.inl (topo_reads hE _ q hq)))) hbx).mono fun st' h ↦
      h.elim (fun h ↦ .inl (.inl ⟨h.1, h.2.1⟩)) fun h ↦ .inr (let ⟨bl', own', σ', tb', h, _⟩ := joinedEvents_of h hrun; ⟨bl', own', σ', tb', h⟩)

open ProverAsm.Contract.Prove.EntryImage in
/-- **The third clause with no pool**, for the calls that have its missing facts. -/
theorem cold_of (hG : Given fns rt libcStack workerStack tls cell off) (h_extraCode : extraCode ⊆ fns.map Prod.snd) :
    ColdGap rt libcStack workerStack tls off fun c Sd line ↦ (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q) ∧ RoomFor libcStack Sd ∧ ShortTexts c ∧
      EventsRoom c.plan := by
  intro c kw s t yp p n es bl own σ tb st ob s' gs ⟨hrt, htls, _, hp, hps, _, hpl, hEnv, hks, h0, hS, hrun⟩ I line Sd C held hR hit hW hroom ⟨hl, hroom', hs, he⟩
  replace C := C.main
  have hcl : ∀ (σ1 : RtState) (pn : List Region), Prep.ClaimRuns ProverX64V3Clmul.Runtime.AllocAbort (c.rebase σ1 pn) (Sd - SegRun.workerFrame) := fun σ1 pn ↦
    claims_narrow (c := c.rebase σ1 pn) hG h_extraCode hrt hps hroom' hs he
  obtain ⟨hRC, -, -, -, hdk⟩ := hG
  have ht : c.σ0.tls 0 = tls := (congrFun hS.1.sofar.threads.1 0).symm.trans htls
  subst hrt htls
  have htopo : NoWrap (addrOf topologyLabel) 20 := by
    have h1 : NoWrap (addrOf topologyLabel) 24 := C.link.noWrap (Obj.region (setupObj_in C.sub topology_obj))
    unfold NoWrap at *
    omega
  obtain ⟨pg, r, L⟩ := lin_of_seed hpl hks h0 htopo hS
  have so := L.sofar
  obtain ⟨-, -, -, hcnt, -, -, ⟨it, hsl, rfl⟩, hbx, -⟩ := hS
  obtain ⟨⟨⟨hbud, -⟩, rfl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpool, -, -⟩, hdr, -⟩ := hRC
  obtain ⟨r1, r2, r3⟩ := hroom
  have hwr : ∀ q, ColdWr (σ.tls 0) c.threads off line q → c.E.writes c.m0 q := fun q hq ↦ coldWr_seed hEnv C.cold.loader.scratch hl q (ht.symm ▸ hq)
  have hEl : ∀ q, StartStatic q ∨ InRange (σ.tls 0 + addrOf scratchDtpoffLabel) scratchCellBytes q ∨
      InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q := by
    rintro q (hq | hq | hq)
    · exact hwr q (.inr (.inl hq))
    · exact hwr q (.inr (.inr (.inl (by rw [scratchCell_obj C.cold.loader.scratch]; exact hq))))
    · exact hwr q (.inr (.inr (.inr hq)))
  obtain ⟨_, _, -, -, -, hE⟩ := id hEnv
  refine (Prep.launch_joined_cold_at Prep.allocAbort_ok hp L hcnt ((DispKit.setupStops_cold fun _ h ↦ h).pool hbud hpool (.of_spec hdk hpool)) (by omega) C held (S := Sd - SegRun.workerFrame) (by omega) r3 (by omega)
    (hdr _ (by omega) r2) hR.1 hR.2 hit hsl.inTask hW hEl (fun P σ' l' d' h ↦ ?_) (topo_reads hE) hbx fun {σ1 pn _} _ _ _ ↦ hcl σ1 pn).mono fun warm h ↦ h.imp_right
      fun ⟨σ1, pn, ⟨h1, h2, h3⟩, h4⟩ ↦ ⟨σ1, pn, ⟨⟨_, _, so⟩, h1, h2, h3⟩, h4.mono fun st' h ↦
        h.elim (fun h ↦ .inl (.inl ⟨h.1, h.2.1⟩)) fun h ↦ .inr (let ⟨bl', own', σ', tb', h, _⟩ := joinedEvents_of h hrun; ⟨bl', own', σ', tb', h⟩)⟩
  rw [hE]
  exact h.env_ok _

/-! ## The frozen text -/

/-- **The frozen `completedEvents`, from what is proved and the named hypotheses.** Each hypothesis has its meaning beside it. A gap is the frozen clause for the calls that lack the fact. -/
theorem frozen_completedEvents_of
    -- The list of the linked functions has the twelve bodies that a pass and a claim reach and `workerCode` does not name.
    (h_extraCode : extraCode ⊆ fns.map Prod.snd)
    -- The three constant pools of `segments::run` are at multiples of 16.
    (h_runRoAligned : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0)
    -- `TOPOLOGY` does not wrap around the address space.
    (h_topologyNoWrap : NoWrap (addrOf topologyLabel) 20)
    -- Clause 1: the early stop names a stream that the run does not have, or a list is longer than the steps can make it.
    (h_walkIn : WalkGap rt libcStack fun stop x ↦ ¬ WalkMem.WalkIn stop x)
    -- Clause 2: `TOPOLOGY` holds `2 ^ 64` threads or more.
    (h_threadsFit : LaunchGap rt libcStack tls fun c _ _ ↦ ¬ c.threads < 2 ^ 64)
    -- Clause 2: `TOPOLOGY` has a byte in `bounded_dlog`'s table.
    (h_topologyOffTable : LaunchGap rt libcStack tls fun c _ _ ↦ ¬ ∀ q, c.E.reads c.m0 q → ¬ Hints.TableMem c.tb0 q)
    -- Clause 2: the plan's first word has a byte in this table, or in what the call writes.
    (h_planOff : LaunchGap rt libcStack tls fun c _ _ ↦ ¬ ∀ q, InRange c.pl 8 q → ¬ Hints.TableMem c.tb0 q ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q)
    -- Clause 2: a list of the model's state is longer than its steps can make it.
    (h_listsFit : LaunchGap rt libcStack tls fun _ s _ ↦ ¬ SizesBy s)
    -- Clause 2, a later pass: the loop's head lacks the frame's words, or `segments::run`'s precondition for the state there.
    (h_laterHead : LaunchGap rt libcStack tls fun c s entry ↦ ¬ Starts c s entry)
    -- Clause 3, the pool set up: `IN_TASK` is not clear.
    (h_inTaskClear : WarmGap rt libcStack workerStack tls cell off fun _ _ st ↦ ¬ WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0)
    -- Clause 3, no pool: the environment does not write the dispatcher's scratch line.
    (h_scratchLine : ColdGap rt libcStack workerStack tls off fun c _ line ↦ ¬ ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q)
    -- Clause 3: a claim has less than the 160 bytes of stack that the proof takes above the frozen room.
    (h_claimRoom : DispatchGap rt libcStack workerStack tls cell off fun _ Sd ↦ ¬ RoomFor libcStack Sd)
    -- Clause 3: the program's names, or a run of the shared reads, can have `2 ^ 59` bytes or more.
    (h_shortTexts : DispatchGap rt libcStack workerStack tls cell off fun c _ ↦ ¬ ShortTexts c)
    -- Clause 3: a segment's walk can come to more events than a `Vec` can hold.
    (h_eventsFit : DispatchGap rt libcStack workerStack tls cell off fun c _ ↦ ¬ EventsRoom c.plan) :
    completedEvents fns rt libcStack workerStack tls cell off := by
  intro hRC hal' hal hpin hdk
  have hG : Given fns rt libcStack workerStack tls cell off := ⟨hRC, hal', hal, hpin, hdk⟩
  refine ⟨fun K S k hK hS hk σ plan prog x es stop bl tb b m r ks hw entry hpre ↦ ?_, fun c s t v p n entry a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ↦ ?_,
    fun c kw s t yp p n es bl own σ tb st ob s' gs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ↦ ?_⟩
  · by_cases hin : WalkMem.WalkIn stop x
    · exact (walkClause hRC hal' hal hpin K S k hS hk σ plan prog x es stop bl tb _ hw hin entry hpre).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1⟩
    · exact h_walkIn K S k hK hS hk σ plan prog x es stop bl tb b m r ks hw entry hpre hin
  · have key {X : SegRun.Top.Ctx → WalkState GPow → MachineState → Prop} (h : LaunchGap rt libcStack tls X) (hX : X c s entry) :=
      h c s t v p n entry a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hX
    by_cases b1 : c.threads < 2 ^ 64
    swap
    · exact key h_threadsFit b1
    by_cases b2 : ∀ q, c.E.reads c.m0 q → ¬ Hints.TableMem c.tb0 q
    swap
    · exact key h_topologyOffTable b2
    by_cases b3 : ∀ q, InRange c.pl 8 q → ¬ Hints.TableMem c.tb0 q ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q
    swap
    · exact key h_planOff b3
    by_cases b4 : SizesBy s
    swap
    · exact key h_listsFit b4
    by_cases b5 : Starts c s entry
    swap
    · exact key h_laterHead b5
    exact key (launch_of hG h_extraCode h_runRoAligned h_topologyNoWrap) ⟨b1, b2, b3, b4, b5⟩
  · have D : DispatchCall rt libcStack tls c kw s t yp p n es bl own σ tb st ob s' gs := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    refine ⟨fun P l b1 b2 b3 b4 b5 b6 b7 ↦ ?_, fun I line Sd b1 b2 b3 b4 b5 b6 ↦ ?_⟩
    · have key {X : SegRun.Top.Ctx → Nat → MachineState → Prop} (h : WarmGap rt libcStack workerStack tls cell off X) (hX : X c P.Sd st) :=
        h c kw s t yp p n es bl own σ tb st ob s' gs D P l b1 b2 b3 b4 b5 b6 b7 hX
      by_cases d1 : WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0
      swap
      · exact key h_inTaskClear d1
      by_cases d2 : RoomFor libcStack P.Sd
      swap
      · exact key h_claimRoom.1 d2
      by_cases d3 : ShortTexts c
      swap
      · exact key h_shortTexts.1 d3
      by_cases d4 : EventsRoom c.plan
      swap
      · exact key h_eventsFit.1 d4
      exact key (warm_of hG h_extraCode) ⟨d1, d2, d3, d4⟩
    · have key {X : SegRun.Top.Ctx → Nat → BitVec 64 × Nat → Prop} (h : ColdGap rt libcStack workerStack tls off X) (hX : X c Sd line) :=
        h c kw s t yp p n es bl own σ tb st ob s' gs D I line Sd b1 b2 b3 b4 b5 b6 hX
      by_cases d1 : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q
      swap
      · exact key h_scratchLine d1
      by_cases d2 : RoomFor libcStack Sd
      swap
      · exact key h_claimRoom.2 d2
      by_cases d3 : ShortTexts c
      swap
      · exact key h_shortTexts.2 d3
      by_cases d4 : EventsRoom c.plan
      swap
      · exact key h_eventsFit.2 d4
      exact key (cold_of hG h_extraCode) ⟨d1, d2, d3, d4⟩

/-- **The frozen text gives each clause for the calls with any `X`**, so each gap of `frozen_completedEvents_of`: no gap asks more than the frozen text. -/
theorem gaps_of_frozen (h : completedEvents fns rt libcStack workerStack tls cell off) (hG : Given fns rt libcStack workerStack tls cell off) :
    (∀ X, WalkGap rt libcStack X) ∧ (∀ X, LaunchGap rt libcStack tls X) ∧ (∀ X, WarmGap rt libcStack workerStack tls cell off X) ∧
      (∀ X, ColdGap rt libcStack workerStack tls off X) ∧ ∀ X, DispatchGap rt libcStack workerStack tls cell off X := by
  obtain ⟨h1, h2, h3⟩ := h hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2
  have hw : ∀ X, WarmGap rt libcStack workerStack tls cell off X :=
    fun _ c kw s t yp p n es bl own σ tb st ob s' gs ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ P l b1 b2 b3 b4 b5 b6 b7 _ ↦
      (h3 c kw s t yp p n es bl own σ tb st ob s' gs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).1 P l b1 b2 b3 b4 b5 b6 b7
  have hc : ∀ X, ColdGap rt libcStack workerStack tls off X :=
    fun _ c kw s t yp p n es bl own σ tb st ob s' gs ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ I line Sd b1 b2 b3 b4 b5 b6 _ ↦
      (h3 c kw s t yp p n es bl own σ tb st ob s' gs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).2 I line Sd b1 b2 b3 b4 b5 b6
  exact ⟨fun _ K S k a1 a2 a3 σ plan prog x es stop bl tb b m r ks a4 entry a5 _ ↦ h1 K S k a1 a2 a3 σ plan prog x es stop bl tb b m r ks a4 entry a5,
    fun _ c s t v p n entry a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 _ ↦ h2 c s t v p n entry a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, hw, hc, fun _ ↦ ⟨hw _, hc _⟩⟩

end

end Frozen.P06

#guard_axioms Frozen.P06.launch_of
#guard_axioms Frozen.P06.warm_of
#guard_axioms Frozen.P06.cold_of
#guard_axioms Frozen.P06.frozen_completedEvents_of
#guard_axioms Frozen.P06.gaps_of_frozen
