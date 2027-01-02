module

public import ProverX64V3Clmul.Execute.Frozen.P06.CompletedEvents
public import ProverX64V3Clmul.Execute.SegRun.Top.SegJoin
public import ProverX64V3Clmul.Execute.SegRun.Top.SegPasses
public import ProverX64V3Clmul.Execute.SegRun.Top.RunFits
public import ProverAsm.Witness.SetupConditions
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ToLaunch
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.LibOf
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkFromMem
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.ColdTopology
import ProverAsm.Contract.Prove.EntryRest
import ProverAsm.Heavy

/-!
# `completedEvents` with the facts that its frozen words lack (x86-64)

**`P06EventsFixed`** has the three clauses of the frozen `completedEvents`, with the facts that the machine code needs. **`p06_eventsFixed`** proves it, with no premise.

The facts are in four groups. Beside each: where it is shown at the prover's own call.

- `EventsLinked`, **the linked file**. `code`: the placed code, with the bodies that the frozen `workerCode` does not name (`execCode_of_listPlaced`, `extraCode_sub`). `keccakPool`, `table`, `runPools`: alignments (`ExecLoaded.align`,
  `ExecLoaded.tableAt`). `scratch`: the offset of `SCRATCH` (`LoaderAt.scratch`). `fixedFacts_hold`: they hold on one model host.
- **the stacks**. `ClaimRoom'`: 160 bytes more for a claim than the frozen `ClaimRoom` (`launch_facts`, from the bound on a worker's stack).
- `CallFacts`, **the call of `segments::run`**: the entry's facts that the call keeps (`EntryPre`), the addresses of its objects (`Layout`), and the workers' reads (`KitImage`). They stand for the frozen `SegRunPre`, which the text asks at the
  entry only. Shown at each pass of the run (`pass_facts`).
- **the run**. `WalkIn`: the stop names a stream of the run, and the lists are within the steps (`events_at_own`: at each walk of each pass). `LoopBy`: the lists and the counts are within the steps (`pass_facts`). `PoolRest`: the pool's state at the
  entry (`OnceEntry.pool`; its bound on the threads too). `EventsRoom`: each segment has room for its events (`eventsRoom_of_fit`, from `eventsFit`, which is approved). `ShortTexts`: no text of 2^59 bytes (`shortTexts_of_few`, from
  `RunCallTight`).

At the launch (`launch_facts`): `IN_TASK` is clear, and the environment lets the dispatch write the pool's memory, or, with no pool, the dispatcher's scratch line too.

**What the text asks less than the frozen one**: the environment. The frozen `SeedDispatchEnv` writes `TOPOLOGY`, which it also reads. The run of the prover has an environment that does not (`OnceEntry.reads`), so the frozen clauses do not speak of it.
Here each environment that reads only `TOPOLOGY` will do. A pass after a setup of the pool in the same call has no `SegRunPre`; the second clause covers it too. The kit's `Held` is any.
So neither of the two texts gives the other.

**The ends with no pool**: the frozen text allows the ends of the setups' contracts (`TopologyInitEnd`, with any stop entry; `PoolInitEnd`). This text names the ends (`NamedSetupStop`), and takes `SetupConditions` for it, only at a launch with no pool. No theorem gives `SetupConditions` for a process.

**What it says more**: the launch comes with the pool's state (`PoolAt`), which gives the premises of the third clause (`launch_facts`).

**At the prover's own calls** (`EventsAtProve.lean`, `SeedAtProve.lean`): `events_at_prove` shows all premises of each clause, at each pass.

**A state on a model host with two threads meets all premises of each clause**: `Runtime/Witness/Joint/FixedCalls.lean` has one for the serial walk, `Runtime/Witness/Joint/Launch/AtLaunch.lean` one from the entry to the launch and one from
the launch with the pool set up, and `Runtime/Witness/Joint/Launch/ColdLaunch.lean` one from the launch with no pool.
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage (Image)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.Execute (Plan Mem Run WalkState ExecError walk Stop)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver reach prep Walk SizesBy WalkRoom segInit segmentCount eventsFit)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverX64V3Clmul.DispKit (NamedSetupStop SetupConditions eventually_tied namedSetupStop_of setupStops_ends)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy CallLib LaunchLib)

@[expose] public section

/-! ## The facts -/

/-- **The facts of the linked file**: the placed code, four alignments, and the offset of `SCRATCH` in a thread's block. -/
structure EventsLinked [Host] (fns : List (Kraken.Label × List Directive)) (off : Nat) : Prop where
  code : PinnedCalleePlacement fns (workerCode ++ extraCode)
  keccakPool : (addrOf ".LCPI195_0").toNat % 32 = 0
  table : (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0
  runPools : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0
  scratch : ScratchDtpoff off

/-- **The facts of a call of `segments::run`**, at each of its passes. -/
structure CallFacts [Host] (c : SegRun.Top.Ctx) : Prop where
  /-- What the call keeps of the facts of its entry. -/
  pre : Leave.EntryPre c
  /-- The addresses of the call's objects and of its constants. -/
  layout : Layout c
  /-- What the segments' walks read is what the call only reads. -/
  kit : Merge.KitImage c

/-- **The launch with the pool set up**, for the claims' stack `P.Sd`. -/
structure WarmLaunch [Host] (c : SegRun.Top.Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (tb : Option GPowHdr) (lv : List Region) (d : DataMem)
    (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop where
  place : PoolSite c P σ l tb lv d
  main : P.tbs 0 = tls ∧ P.cell = cell ∧ P.off = off
  /-- `IN_TASK` is clear: no job of this thread runs. -/
  clear : WordAt d (tls + addrOf inTaskDtpoffLabel) 1 0
  /-- What the dispatch writes beside its job the call may write, or it was the runtime's at the entry. -/
  writes : ∀ q, SiteW (site c P σ l d) q → EnvW c q
  reads : ClaimReadsHeld c d (QuietRo (site c P σ l d)) (site c P σ l d).Still
  room : ClaimRoom' libcStack workerStack P.Sd (c.S + WalkMem.walkFrame)

/-- **The launch with no pool**, for the image `I`, the dispatcher's scratch line `line` and the claims' stack `Sd`. -/
structure ColdLaunch [Host] (c : SegRun.Top.Ctx) (I : Image) (line : BitVec 64 × Nat) (Sd : Nat) (σ : RtState) (tb : Option GPowHdr) (lv : List Region) (d : DataMem)
    (libcStack workerStack : Nat) (tls : BitVec 64) (off : Nat) : Prop where
  place : SegRun.Top.ColdSite I c σ tls off line d
  held : ColdHeld c σ tls line tb lv d
  /-- `IN_TASK` is clear: no job of this thread runs. -/
  clear : WordAt d (tls + addrOf inTaskDtpoffLabel) 1 0
  setup : ∀ q, ColdSetupWrites tls c.threads q →
    c.E.writes c.m0 q ∧ ¬ ProverX64V3Clmul.Hints.TableMem tb q ∧ ¬ c.E.reads (c.virt d) q ∧ ¬ RoByte c q
  /-- The call may write all that this dispatch writes, the scratch line too. -/
  writes : ∀ q, ColdWr tls c.threads off line q → c.E.writes c.m0 q
  reads : ClaimReadsHeld c d (Plain c σ tls line d) (Plain c σ tls line d)
  room : ClaimRoom' libcStack workerStack Sd (c.S + WalkMem.walkFrame)

/-! ## The text -/

/-- **The join of the third clause, or a failed allocation in a claim.** The frozen clause (`Joined`) also allows `resume_unwind`, a claim's panic raised again. -/
def JoinedOrAbort [Host] (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (ob : BitVec 64) (gs : List SegOut) (c' : SegRun.Top.Ctx) (st' : MachineState) : Prop :=
  AllocationAbort st' ∨ ∃ bl' own' σ' tb', JoinedEvents c' s t yp p n es bl' own' σ' tb' ob gs st'

/-- **The completed events, with the facts that the frozen words lack**: the serial walk, the way to the launch of a dispatch, and the dispatch up to the join. -/
def P06EventsFixed [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off → EventsLinked fns off → ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off →
  -- The serial walk returns with the model's walk.
  (∀ (K : WalkMem.MemWalkKit) (S k : Nat), libcStack + 3344 ≤ S → Placed ExecuteMem.code k →
    ∀ σ plan prog (x : WalkState GPow) es stop bl tb b m r ks,
      walk plan stop x.2.2 x.1 x.2.1 = (.ok (b, m, r, ks) : Except ExecError (Bool × Mem GPow × Run × Array KeccakState)) → WalkMem.WalkIn stop x →
      ∀ entry, WalkMem.WalkMemPre K rt S σ plan prog x es stop bl tb entry →
        Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
          st.pc = retOf entry ∧ rspOf st.data = rspOf entry + 8#64 ∧ WalkMem.WalkMemPost K rt S σ plan prog x es stop bl entry st.data) ⟨entry, Host.addrOf k⟩) ∧
  -- A pass that dispatches comes to the launch, from the entry or from the loop's head.
  (∀ (c : SegRun.Top.Ctx) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (entry : MachineState),
    c.rt = rt → c.σ0.tls 0 = tls → libcStack + 3344 ≤ c.S → Placed SegmentsRun.code c.k → CallFacts c → LoopBy s →
    (Leave.StartPre c ∧ PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem ∧ s = c.x0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨
      ∃ es bl σ tb, Head c s es bl σ tb entry) →
    Walk (execDriver c.plan).toInterp .first s (.ok (true, t)) → prep (execDriver c.plan) c.threads t (.ready p n v) →
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem) entry) ∧
  -- From the launch the dispatch comes to the join, where each slot has the model's segment.
  (∀ (c : SegRun.Top.Ctx) (kw : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut),
    c.rt = rt → c.σ0.tls 0 = tls → Placed SegmentsRun.code c.k → Placed ExecuteRunClosure0.code kw → CallFacts c → (∃ W, c.E = ExecOnce.topoEnv W) →
    ShortTexts c → EventsRoom c.plan →
    LaunchSeed c s t yp p n es bl own σ tb ob st → RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    (∀ P l, WarmLaunch c P σ l tb (bl ++ own) st.data.dmem libcStack workerStack tls cell off → Eventually (step1 Host.exe) (JoinedOrAbort s t yp p n es ob gs c) st) ∧
    -- With no pool, under the conditions of the two setups: first the setup of the pool, or a stop inside it at an end with a name.
    ∀ I line Sd kl, ColdLaunch c I line Sd σ tb (bl ++ own) st.data.dmem libcStack workerStack tls off → SetupConditions rt tls off kl StartRefused st →
      Eventually (step1 Host.exe) (fun warm ↦ (AllocationAbort warm ∨ NamedSetupStop rt tls off kl StartRefused st warm) ∨
        ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧ Eventually (step1 Host.exe) (JoinedOrAbort s t yp p n es ob gs (c.rebase σ1 pn)) warm) st)

end

public section

variable [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64}

/-- The code of the frozen list. -/
private theorem EventsLinked.worker (h : EventsLinked fns off) : PinnedCalleePlacement fns workerCode := ⟨fun _ hb ↦ h.code.1 (List.mem_append_left _ hb), h.code.2⟩

private theorem EventsLinked.extra (h : EventsLinked fns off) : ExtraPlaced := .of_inventory (fun _ hb ↦ h.code.1 (List.mem_append_right _ hb)) h.code.2

/-- The code of `segments::run`. -/
private theorem EventsLinked.segRun (h : EventsLinked fns off) : SegRunPlaced := fun b hb ↦ by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (h.worker.1 (segRunCode_sub hb))
  exact h.code.2 g hg

/-! ## The second clause -/

/-- **From the entry, or from the loop's head, to the launch.** -/
private theorem launch_fixed (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hF : EventsLinked fns off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off) {c : SegRun.Top.Ctx} {s t v : WalkState GPow}
    {p : Prediction Arg} {n : Nat} {entry : MachineState} (hrt : c.rt = rt) (htls : c.σ0.tls 0 = tls) (hS : libcStack + 3344 ≤ c.S) (hp : Placed SegmentsRun.code c.k) (hC : CallFacts c)
    (hs : LoopBy s) (hstart : Leave.StartPre c ∧ PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem ∧ s = c.x0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨ ∃ es bl σ tb, Head c s es bl σ tb entry)
    (hw : Walk (execDriver c.plan).toInterp .first s (.ok (true, t))) (hpr : prep (execDriver c.plan) c.threads t (.ready p n v)) :
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem) entry := by
  subst hrt
  have hsr := hF.segRun
  have hup := contracts_up hRC.1 (show libcStack ≤ c.S + WalkMem.walkFrame by omega)
  have L : Serial.Lib c := ⟨hp, hC.pre, hC.layout, hC.kit, hF.runPools, hup.2.2.2.2.1, hup.2.2.2.2.2.2.2.2.1⟩
  have J := joinLib_of_contracts L hRC hsr hF.extra hdk.bcmp hS
  have M := mergeLib_placed hRC (show libcStack + 1008 ≤ c.S + WalkMem.walkFrame by omega) hsr.merge hdk.bcmp
  have W : Serial.WalkFails c := Serial.walkFails_of_mem (WalkMem.walkMem_placed (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hRC hF.keccakPool (by
    rw [List.map_map]
    exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
    exact hsr.walk b hb) hS)
  have key : ∀ {es : List Emit} {bl : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}, Head c s es bl σ tb st →
      Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨ ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st ∧
        PoolAt c σ tb (bl ++ own) st.data.dmem) st :=
    fun h ↦ (Serial.pass_ready J W hs.sizes hw hpr ⟨_, _, _, _, h⟩).bind fun st1 h1 ↦ by
      rcases h1 with h1 | ⟨es', bl, own, σ, tb, hR, hP⟩
      · exact .done _ (.inl ⟨h1.1, h1.2.1⟩)
      · refine (Prep.ready_toLaunch hp L.layout J.counts.own M.alloc M.memcpy (gpowNew_of_contracts hRC hsr hS) hR hP).mono fun st2 h2 ↦ h2.imp (fun h ↦ ⟨h.1, h.2.1⟩)
          fun ⟨bl1, own1, σ1, it, bp, ob, hm, pg, hLa, hP1, hr, hFa, hK, hbx, h112⟩ ↦ ?_
        exact ⟨es', bl1, own1, σ1, tb, ob, LaunchedAt.seed ⟨_, _, _, _, it, bp, hm, pg, hLa, hP1, hr, hFa, hK, hbx, h112⟩ L.layout hs.counts, hP1⟩
  rcases hstart with ⟨hst, hpool, rfl, h2, h3⟩ | ⟨es, bl, σ, tb, hh⟩
  · obtain ⟨m, pc⟩ := entry
    obtain rfl : m = c.m0 := h2
    obtain rfl : pc = Host.addrOf c.k := h3
    exact (segRun_head hp hst L.layout hRC.1 (by omega) htls.symm hpool).bind fun _ ⟨_, h, _⟩ ↦ key h
  · exact key hh

/-! ## The third clause -/

open ProverX64V3Clmul.Execute.SegRun (WorkerEnvAt ParLoAt outBytes own32) in
open ProverX64V3Clmul.Execute.WalkMem (pageBytes) in
open ProverX64V3Clmul.Pool.FinishCall (live_mapped) in
open Prep in
/-- **The launch's facts from the cut at 2006** as `Prep.LIn.of_seed`, from the facts that the call keeps (`Prep.Orig`) in the place of `SegRunPre`. -/
private theorem lin_of_orig {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {ob : BitVec 64}
    {st : MachineState} (hL : Layout c) (h0 : Orig c)
    (hb : Base c 2006 σ (bl ++ own) tb st)
    (hp : ∃ v, Pass c s t p n v ∧ yp = (ProverAsm.Model.Segments.execDriver c.plan).prepare v (ProverAsm.Model.Segments.reach p n)) (hE : PassE c p n yp es')
    (hK : MergeKeep c yp p n ob bl own σ tb st.data.dmem) (hO : ObjsHeld c σ tb st.data.dmem yp (c.es0 ++ es') bl)
    (hs : ∃ it, HeadSlots c it st.data.dmem)
    (hbp : ∃ bp : BitVec 64, WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat ∧ WorkerEnvAt st.data.dmem (launchEnv c ob bp) (Pass.bs n c.threads).length)
    (hpl : ParLoAt st.data.dmem (c.R + 768#64) (ProverAsm.Model.Segments.parLo p (Pass.bs n c.threads)))
    (hh : ∃ (h : Hdrs) (buf : List Region), h.ob = ob ∧ h.cap = segmentCount n c.threads ∧ OwnHeld c yp own (fun _ ↦ False) h buf st.data.dmem)
    (hpg : ∃ (h cp : VecHdr) (pg : Nat → BitVec 64), ∃ ctrl ht, SegRun.MemAt st.data.dmem c.ma h pg ctrl ht yp.1 ∧ VecHdrAt st.data.dmem (c.R + 776#64) cp yp.1.pages ∧
      (∀ b ∈ cp.block 8, b ∈ own ∧ b ≠ outBlock c n ob) ∧
      ∀ i < yp.1.pages, WordAt st.data.dmem (cp.ptr + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat ∧ (pg i, pageBytes) ∈ bl) :
    ∃ pg r, LIn c s t yp p n es' bl own σ tb ob pg r st := by
  obtain ⟨bp, h112, henv⟩ := hbp
  obtain ⟨h, buf, e1, e2, hH⟩ := hh
  obtain ⟨ph, cp, pg, ctrl, ht, hM, hcp, hcb, hw⟩ := hpg
  have so := hb.sofar
  have hpw := hK.disj.2
  rw [bs_len] at henv
  have own' : ∀ {b}, b ∈ own → b ∈ bl ++ own := fun hb ↦ List.mem_append_right _ hb
  have hrd : ∀ {b}, b ∈ bl ++ own → ∀ q, InRange b.1 b.2 q → ¬ c.K.reads q := fun hb q hin hq ↦ so.off_block (.inr (.inl hq)) hb hin
  refine ⟨pg, ⟨σ, st.data.dmem, bl ++ own, tb, 0, bp, 0, yp.1.pages, segmentCount n c.threads,
    own32 p ((Pass.bs n c.threads).getD 0 0) ((Pass.bs n c.threads).getD (segmentCount n c.threads) 0), h.hg, yp.1.g⟩, hL, h0,
    ⟨hb, hp, hE, hs, hK.segs, hK.env, ?_⟩, ⟨hE.1.inv, hH.table, fun b hb ↦ hH.table_sub hb, ?_, ?_, henv, ?_, ?_, ?_, hH.len, hE.1.streams⟩,
    ⟨hK, hO, ?_, h, buf, hH, e1, e2⟩, rfl, rfl, rfl, rfl⟩
  · obtain ⟨bp', h1, -, h3, h4, -⟩ := hK.bounds
    obtain rfl : bp' = bp := BitVec.eq_of_toNat_eq (h1.2.symm.trans h112.2)
    exact ⟨ob, bp', henv, hK.out, h4, h3⟩
  · -- the table's blocks: each once among the function's
    exact List.Pairwise.imp_of_mem (fun h1 h2 hne ↦ apart_of_ne hpw (own' (hH.table_sub h1)) (own' (hH.table_sub h2)) hne)
      (List.nodup_append'.1 (List.nodup_append'.1 hH.nodup).2.1).1
  · obtain ⟨v, hv, -⟩ := hp
    exact (ProverAsm.Model.Segments.prep_segs hv.prep).1
  · show ParLoAt _ _ (parLo32 _)
    rw [parLo32_fit hK.fit.1]
    exact hpl
  · refine ⟨cp, hcp, fun h0 ↦ ?_, fun i hi ↦ (hw i hi).1⟩
    have h0 : 0 < yp.1.pages := h0
    have hle := hcp.2.2.2
    have hm : (cp.ptr, 8 * cp.cap.toNat) ∈ cp.block 8 := by
      unfold VecHdr.block
      rw [ite_eq_right fun e ↦ by rw [e] at hle; simp at hle; omega]
      exact List.mem_singleton_self _
    obtain ⟨ho, hne⟩ := hcb _ hm
    refine ⟨ho, fun x hx ↦ ?_, hrd (own' ho), apart_of_ne hpw (own' hK.out) (own' ho) fun e ↦ hne e.symm⟩
    obtain ⟨_, hv⟩ := hH.pages
    obtain rfl := SegWalk.vecHdr_unique hv hcp
    have hvec : (h.hp.ptr, 8 * h.hp.cap.toNat) ∈ h.vecs := by
      unfold Hdrs.vecs
      simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr hm))))
    exact apart_of_ne hpw (own' ho) (own' (hH.table_sub hx)) fun e ↦ (List.nodup_append'.1 hH.nodup).2.2 hvec (List.mem_append_left _ (e ▸ hx))
  · exact fun i hi ↦ ⟨(hw i hi).2, hrd (List.mem_append_left _ (hw i hi).2)⟩
  · intro pt hpt i hi
    obtain rfl : pt = ph.ptr := BitVec.eq_of_toNat_eq (hpt.2.symm.trans hM.pages.hdr.2.2)
    exact hM.pages.ptr i hi

/-- **The launch's facts from the ready dispatch frame**, at each pass. -/
theorem lin_fixed {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {ob : BitVec 64}
    {st : MachineState} (hC : CallFacts c) (hS : LaunchSeed c s t yp p n es bl own σ tb ob st) : ∃ pg r, Prep.LIn c s t yp p n es bl own σ tb ob pg r st := by
  obtain ⟨hb, hpass, hPE, -, hMK, hO, ⟨it, hs, -⟩, -, -, -, -, -, ⟨bp, h112, hwe, -⟩, -, hpar, hH, hM⟩ := hS
  exact lin_of_orig hC.layout (.of_entry hC.pre) hb hpass hPE hMK hO ⟨it, hs⟩ ⟨bp, h112, hwe⟩ hpar hH hM

/-- The claims of the call `c` stop only at a failed allocation. -/
theorem claims_fixed (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hF : EventsLinked fns off) {c : SegRun.Top.Ctx} {kw Sd S : Nat} (hrt : c.rt = rt)
    (hps : Placed ExecuteRunClosure0.code kw) (hroom : ClaimRoom' libcStack workerStack Sd S) (hs : ShortTexts c) (he : EventsRoom c.plan) :
    Prep.ClaimRuns ProverX64V3Clmul.Runtime.AllocAbort c (Sd - SegRun.workerFrame) := by
  obtain ⟨⟨⟨hbud, -⟩, -⟩, -⟩ := hRC
  subst hrt
  obtain ⟨hroom, -⟩ := hroom
  exact Prep.claimRuns_narrow hps (workerPlaced_of hF.worker hF.keccakPool hF.extra) (by omega) hF.table hs.1 hs.2 he

/-- **The dispatch with the pool set up.** -/
private theorem warm_fixed (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hF : EventsLinked fns off) {c : SegRun.Top.Ctx} {kw : Nat} {s t yp : WalkState GPow} {p : Prediction Arg}
    {n : Nat} {es : List Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {ob : BitVec 64} {st : MachineState} {s' : WalkState GPow} {gs : List SegOut} (hrt : c.rt = rt)
    (htls : c.σ0.tls 0 = tls) (hp : Placed SegmentsRun.code c.k) (hps : Placed ExecuteRunClosure0.code kw) (hC : CallFacts c) (hE : ∃ W, c.E = ExecOnce.topoEnv W) (ht : ShortTexts c) (he : EventsRoom c.plan)
    (hS : LaunchSeed c s t yp p n es bl own σ tb ob st) (hrun : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))) {P : PoolPlace} {l : Nat → BitVec 64 × Nat}
    (W : WarmLaunch c P σ l tb (bl ++ own) st.data.dmem libcStack workerStack tls cell off) : Eventually (step1 Host.exe) (JoinedOrAbort s t yp p n es ob gs c) st := by
  obtain ⟨A, ⟨h1, h2, h3⟩, hclear, hw, hR, hroom⟩ := W
  have hcl : Prep.ClaimRuns ProverX64V3Clmul.Runtime.AllocAbort c (P.Sd - SegRun.workerFrame) := claims_fixed hRC hF hrt hps hroom ht he
  obtain ⟨pg, r, L⟩ := lin_fixed hC hS
  obtain ⟨W, hE⟩ := hE
  subst hrt h2 h3
  have htl : σ.tls 0 = P.tbs 0 := ((congrFun L.sofar.threads.1 0).trans htls).trans h1.symm
  obtain ⟨-, -, -, hcnt, -, -, ⟨it, hsl, rfl⟩, hbx, -⟩ := hS
  obtain ⟨⟨⟨hbud, -⟩, -⟩, hdr, -⟩ := hRC
  obtain ⟨r1, r2, -⟩ := hroom
  have AS : AtSite c P σ l tb (bl ++ own) st.data.dmem := ⟨A, by
    show WordAt _ _ 8 (P.tbs 0 + addrOf inTaskDtpoffLabel).toNat
    rw [← htl]
    exact hsl.inTask, by
    show WordAt _ (P.tbs 0 + addrOf inTaskDtpoffLabel) 1 0
    rw [h1]
    exact hclear⟩
  exact (Prep.launch_joined_of (N := False) Prep.allocAbort_ok hcl hp L hcnt AS hw nofun (S := P.Sd - SegRun.workerFrame)
    (by omega) (by omega) (hdr _ (by omega) r2) hR.1 hR.2 (fun q hq ↦ A.ctx.stat (.inl (.inl (topo_reads hE _ q hq)))) hbx).mono fun st' h ↦
      h.elim (fun h ↦ .inl ⟨h.1, h.2.1⟩) fun ⟨nb, σ', tb', h1, _, _, h2, h3, h4⟩ ↦ .inr ⟨bl, own ++ nb, σ', tb', h1, h1.ran.site, h3, h2, h4 s' gs hrun⟩

open ProverAsm.Contract.Prove.EntryImage in
/-- **The dispatch with no pool.** -/
private theorem cold_fixed (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hF : EventsLinked fns off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off) {c : SegRun.Top.Ctx} {kw : Nat} {s t yp : WalkState GPow}
    {p : Prediction Arg} {n : Nat} {es : List Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {ob : BitVec 64} {st : MachineState} {s' : WalkState GPow} {gs : List SegOut}
    (hrt : c.rt = rt) (htls : c.σ0.tls 0 = tls) (hp : Placed SegmentsRun.code c.k) (hps : Placed ExecuteRunClosure0.code kw) (hC : CallFacts c) (hE : ∃ W, c.E = ExecOnce.topoEnv W)
    (ht : ShortTexts c) (he : EventsRoom c.plan) (hS : LaunchSeed c s t yp p n es bl own σ tb ob st)
    (hrun : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))) {I : Image} {line : BitVec 64 × Nat} {Sd kl : Nat}
    (Q : ColdLaunch c I line Sd σ tb (bl ++ own) st.data.dmem libcStack workerStack tls off) (hU : SetupConditions rt tls off kl StartRefused st) :
    Eventually (step1 Host.exe) (fun warm ↦ (AllocationAbort warm ∨ NamedSetupStop rt tls off kl StartRefused st warm) ∨
      ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧ Eventually (step1 Host.exe) (JoinedOrAbort s t yp p n es ob gs (c.rebase σ1 pn)) warm) st := by
  obtain ⟨C, held, hit, hW, hwr, hR, hroom⟩ := Q
  have hcl : ∀ (σ1 : RtState) (pn : List Region), Prep.ClaimRuns ProverX64V3Clmul.Runtime.AllocAbort (c.rebase σ1 pn) (Sd - SegRun.workerFrame) := fun σ1 pn ↦
    claims_fixed (c := c.rebase σ1 pn) hRC hF hrt hps hroom ht he
  obtain ⟨pg, r, L⟩ := lin_fixed hC hS
  obtain ⟨W, hE⟩ := hE
  have so := L.sofar
  have ht : σ.tls 0 = tls := (congrFun so.threads.1 0).trans htls
  subst hrt ht
  obtain ⟨-, -, -, hcnt, -, -, ⟨it, hsl, rfl⟩, hbx, -⟩ := hS
  obtain ⟨⟨⟨hbud, -⟩, rfl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpool, -, -⟩, hdr, -⟩ := hRC
  obtain ⟨r1, r2, r3⟩ := hroom
  have hEl : ∀ q, StartStatic q ∨ InRange (σ.tls 0 + addrOf scratchDtpoffLabel) scratchCellBytes q ∨
      InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q := by
    rintro q (hq | hq | hq)
    · exact hwr q (.inr (.inl hq))
    · exact hwr q (.inr (.inr (.inl (by rw [scratchCell_obj C.cold.loader.scratch]; exact hq))))
    · exact hwr q (.inr (.inr (.inr hq)))
  -- the setup's stops, inside the run from this launch
  have hstops := setupStops_ends (G := fun warm ↦ AllocationAbort warm ∨ NamedSetupStop c.rt (σ.tls 0) off kl StartRefused st warm) (s0 := st) hU.ends (fun _ h _ ↦ .inl ⟨h.1, h.2.1⟩) fun _ h ↦ .inr (namedSetupStop_of h)
  refine (eventually_tied (((Prep.launch_joined_cold_at Prep.allocAbort_ok hp L hcnt (hstops.pool hbud hpool hdk.pool) (by omega) C held (S := Sd - SegRun.workerFrame) (by omega) r3 (by omega)
    (hdr _ (by omega) r2) hR.1 hR.2 hit hsl.inTask hW hEl (fun P σ' l' d' h ↦ ?_) (topo_reads hE) hbx fun {σ1 pn _} _ _ _ ↦ hcl σ1 pn).mono fun warm h ↦ h.symm.imp_left
      fun ⟨σ1, pn, ⟨h1, h2, h3⟩, h4⟩ ↦ ⟨σ1, pn, ⟨⟨_, _, so⟩, h1, h2, h3⟩, h4.mono fun st' h ↦
        h.elim (fun h ↦ .inl ⟨h.1, h.2.1⟩) fun h ↦ .inr (let ⟨bl', own', σ', tb', h, _⟩ := joinedEvents_of h hrun; ⟨bl', own', σ', tb', h⟩)⟩))).mono fun _ h ↦ h.symm
  rw [hE]
  exact h.env_ok _

/-! ## The text holds -/

/-- **`P06EventsFixed` holds**, with no premise. -/
theorem p06_eventsFixed : P06EventsFixed fns rt libcStack workerStack tls cell off := by
  intro hRC hF hdk
  refine ⟨fun K S k hS hk σ plan prog x es stop bl tb b m r ks hw hin entry hpre ↦ (WalkMem.walkMem_success hRC hF.keccakPool (fun b hb ↦ hF.worker.1 (walkMemCode_sub hb)) hF.worker.2 hS hk hw hin hpre).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1⟩,
    fun c s t v p n entry a1 a2 a3 a4 a5 a6 a7 a8 a9 ↦ launch_fixed hRC hF hdk a1 a2 a3 a4 a5 a6 a7 a8 a9,
    fun c kw s t yp p n es bl own σ tb st ob s' gs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ↦ ⟨fun P l W ↦ warm_fixed hRC hF a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 W, fun I line Sd kl Q hC ↦
      cold_fixed hRC hF hdk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 Q hC⟩⟩

/-! ## The facts at the prover's own call -/

omit [Host] in
/-- **`WalkIn` at the first state of a program's run**, for the walk without a stop. -/
theorem walkIn_seed {cp : ProverAsm.Model.Execute.Compiled} {wit : List (String × List (List LeanVM.Parameters.E))} {mf : Nat} {v0 v1 : LeanVM.Parameters.E} :
    WalkMem.WalkIn .never (ExecOnce.seedState cp wit mf v0 v1) := ⟨nofun, (loopBy_seed (cp := cp) (wit := wit) (mf := mf) (v0 := v0) (v1 := v1)).sizes⟩

omit [Host] in
/-- **`EventsRoom` from `eventsFit`**, for the plan of the program that `start` makes of a valid input whose run halts. -/
theorem eventsRoom_of_fit {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {m1 : Mem GPow} {y : WalkState GPow} {es : List Emit} (hv : ProverAsm.Statement.ValidInput x)
    (hsp : Shim.StartProgram x program) (hser : ProverAsm.Contract.Prove.SerialRun x program m1 y es) (hf : eventsFit x.adv = true) :
    EventsRoom (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 := (runFits_start hv hsp hser hf).room

/-- **`ShortTexts` for the kit of the prover's call** (`FewKit`, which `RunCallTight` gives). -/
theorem shortTexts_of_few [WalkMem.SitesLaw] {c : SegRun.Top.Ctx} (h : FewKit c.K) : ShortTexts c := ⟨WalkMem.BareKit.short h.1, h.2⟩

/-- **The facts of the second clause at each pass of the prover's run**, the first and each later one, also after a setup of the pool. `segRun_pass` gives `PassAt` there. -/
theorem pass_facts {Stop : MachineState → Prop} {e : SegRun.Top.Ctx} {s : WalkState GPow} {st : MachineState} (h : PassAt Stop off e s st) :
    ∃ c, Later e c ∧ CallFacts c ∧ LoopBy s ∧ Placed SegmentsRun.code c.k ∧ (∃ W, c.E = ExecOnce.topoEnv W) ∧ ScratchDtpoff off ∧ ∃ es bl σ tb, Head c s es bl σ tb st := by
  obtain ⟨c, h1, ⟨tls, cell, Sd, S, L, F⟩, h2, h3, -⟩ := h
  exact ⟨c, h1, ⟨L.join.lib.pre, L.join.lib.layout, L.join.lib.kit⟩, h2, L.join.lib.placed, F.env, L.finish.scr, h3⟩

open ProverAsm.Contract.Prove.EntryImage in
/-- **The facts of the third clause at each launch of the prover's run**, with the pool set up or with none. `L`, `F`, `h`: what each launch has (`segRun_pass`, `DispatchCuts`). `hw`: the claims' stack fits in a worker's. -/
theorem launch_facts {c : SegRun.Top.Ctx} {S Sd : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {st : MachineState} (L : CallLib c tls cell off Sd) (F : LaunchLib c off S)
    (hs : LoopBy s) (h : AtLaunch c s t yp p n st) (hw : S + SegRun.workerFrame ≤ workerStack) :
    CallFacts c ∧ ∃ es bl own σ tb ob, LaunchSeed c s t yp p n es bl own σ tb ob st ∧
      ((∃ P l, WarmLaunch c P σ l tb (bl ++ own) st.data.dmem c.rt.budget workerStack (c.σ0.tls 0) (c.σ0.tls 0 + addrOf workerIdDtpoffLabel) off) ∨
        ∃ I line, ColdLaunch c I line (S + SegRun.workerFrame) σ tb (bl ++ own) st.data.dmem c.rt.budget workerStack (c.σ0.tls 0) off) := by
  obtain ⟨es, bl, own, σ, tb, σ0, d0, lv0, bl0, it, bp, ob, hm, pg, hLa, hP, hr0, hFa, hK, hbx, h112⟩ := h
  have hL := L.join.lib.layout
  have LI := Prep.LIn.of_launch hL (.of_entry L.join.lib.pre) hLa hr0 hFa hK h112
  have hr := L.finish.reads
  have hls := hP.links hr
  have so := LI.sofar
  have hroom : ClaimRoom' c.rt.budget workerStack (S + SegRun.workerFrame) (c.S + WalkMem.walkFrame) := ⟨by have := F.claimRoom; omega, hw, F.room⟩
  refine ⟨⟨L.join.lib.pre, hL, L.join.lib.kit⟩, es, bl, own, σ, tb, ob, LaunchedAt.seed ⟨σ0, d0, lv0, bl0, it, bp, hm, pg, hLa, hP, hr0, hFa, hK, hbx, h112⟩ hL hs.counts, ?_⟩
  rcases hP.pool hr with ⟨P, l, A, h0, hh⟩ | ⟨I, off', line, C, hoff, hl⟩
  · have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off := L.finish.scr.trans hh.fit.symm
    have hcell : P.cell = c.σ0.tls 0 + addrOf workerIdDtpoffLabel := by
      have h1 : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := A.ready.1.2.2.2.2.1
      rw [h1, h0]
    have A' : PoolSite c { P with Sd := S + SegRun.workerFrame, off := off } σ l tb (bl ++ own) st.data.dmem := A.withPlace F.room ho
    have hh' : PoolHeld c { P with Sd := S + SegRun.workerFrame, off := off } σ l st.data.dmem := hh.withPlace ho
    have ro : ∀ q, RoByte c q → QuietRo (site c { P with Sd := S + SegRun.workerFrame, off := off } σ l st.data.dmem) q := fun q hq ↦ ro_quiet so A' hh' h0 L.finish.ro hq
    exact .inl ⟨_, l, A', ⟨h0, hcell, rfl⟩, hP.clear hr, hh'.wr, ⟨ro, fun ctrl h1 h2 q hq ↦ (ro q (hls.ro ctrl h1 h2 q hq)).1⟩, hroom⟩
  · have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 off' := L.finish.scr.trans C.cold.loader.scratch.symm
    replace C := C.withOff ho
    obtain ⟨W, hE⟩ := F.env
    have hwr : ∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q := fun q hq ↦ hl q (hq.imp_right (Or.imp_right (Or.imp_left fun h ↦
      scratchCell_off ho (c.σ0.tls 0) ▸ h)))
    have hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q := fun q hq ↦ hwr q (.inr (.inr (.inr hq)))
    have hro : ∀ q, RoByte c q → Plain c σ (c.σ0.tls 0) line st.data.dmem q := fun q hq ↦ ro_plain so L.finish.ro hline hq
    have henv := LI.launch.env.1.table
    have held := coldHeld_at so L.finish.ro C hoff hline LI.layout.objs_noWrap fun q hq ↦ table_mem so henv.1 henv.2.1 henv.2.2 hq
    refine .inr ⟨I, line, C, held, hP.clear hr, fun q hq ↦ ?_, hwr, ⟨hro, fun ctrl h1 h2 q hq ↦ hro q (hls.ro ctrl h1 h2 q hq)⟩, hroom⟩
    obtain ⟨o, ho, hin⟩ := Prep.setupW_obj hq
    have hw : c.E.writes c.m0 q := hwr q (.inl hq)
    refine ⟨hw, (hoff q (.inl ⟨_, Obj.region (setupObj_in C.sub ho), hin⟩)).2, fun h ↦ ?_, fun h ↦ (L.finish.ro q h).2.1 hw⟩
    rw [hE] at h
    exact Prep.setupW_topo C.link C.sub hq h

end

end Frozen.P06

#guard_axioms Frozen.P06.p06_eventsFixed
#guard_axioms Frozen.P06.walkIn_seed
#guard_axioms Frozen.P06.eventsRoom_of_fit
#guard_axioms Frozen.P06.shortTexts_of_few
#guard_axioms Frozen.P06.pass_facts
#guard_axioms Frozen.P06.launch_facts
