import ProverX64V3Clmul.Execute.Wave0.SeedRun
import ProverX64V3Clmul.Execute.Wave0.FinishFrameLinks
import ProverX64V3Clmul.Execute.WalkMem.Success
import ProverX64V3Clmul.Execute.SegRun.Top.PoolShare

/-!
# The PROPOSED P.06 `completedEvents` and P.07 `finishFrame` hold (x86-64)

`completedEvents` and `finishFrame` here are those of the proposed `Execution.lean`, not the frozen ones. `Wave0/OfFrozen.lean`: the frozen ones give them.
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input SliceAt AtAllocFailure OutputWritten)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (Plan Mem Run WalkState ExecError maxCells planNew walk)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver mergeAll reach prep Walk
  segmentCount parLo)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.DispKit (ColdStop)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverAsm.Model.Segments (SizesBy)

variable [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64}

omit [Host] in
/-- **The functions that `walk::<Mem>` reaches are in the target's list.** -/
theorem walk_sub_worker : WalkMem.walkMemCode ⊆ workerCode := by
  simp only [WalkMem.walkMemCode, WalkMem.walkHintsCode, WalkMem.walkFmtCode, workerCode, walkCode, mergeCode, errorFormatCode, dispatchCode,
    List.cons_append, List.nil_append, List.cons_subset, List.nil_subset, List.mem_cons, true_or, or_true, and_true]

/-- **The one open condition of the proposed P.06**: its third clause, with the frozen stop. `claimsJoin` proves it with `JoinStop` in place of `ClaimStop`, that is without `RDI ≠ 0` at
`raw_vec::handle_error`. What is missing (E53): no claim's vector asks for more than `2 ^ 63` bytes. For all vectors but a segment's events the run's steps give it. -/
def ClaimsGuarded (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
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
    (let joined := fun (c' : SegRun.Top.Ctx) (st' : MachineState) ↦ ClaimStop st' ∨
       ∃ bl' own' σ' tb', JoinedEvents c' s t yp p n es bl' own' σ' tb' ob gs st'
     (∀ P l, PoolSite c P σ l tb (bl ++ own) st.data.dmem →
       P.tbs 0 = tls → P.cell = cell → P.off = off →
       WarmDispatchFrame c P σ l st.data.dmem →
       WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 →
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
       (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q) →
       ClaimRoom libcStack workerStack Sd (c.S + WalkMem.walkFrame) →
       Eventually (step1 Host.exe) (fun warm ↦ ColdStop warm ∨
         ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧
           Eventually (step1 Host.exe) (joined (c.rebase σ1 pn)) warm) st))

/-- **The proposed P.06 holds**, but for the open condition: the serial walk, the way to the dispatch, and the dispatch's joined events. -/
theorem completedEventsProposed (hclaims : ClaimsGuarded rt libcStack workerStack tls cell off) : completedEvents fns rt libcStack workerStack tls cell off :=
  fun hRC hal hal8 hI hpin hdk ↦
    ⟨fun _ _ _ _ hS hk _ _ _ _ _ _ _ _ _ _ _ _ hw hin _ hpre ↦
      WalkMem.walkMem_success hRC hal (List.Subset.trans walk_sub_worker hpin.1) hpin.2 hdk hS hk hw hin hpre,
    fun c s t v p n entry h1 h2 h3 h4 h5 h6 h7 h8 hB harm ↦
      seedLaunch hRC hal hal8 hI.roAlign hI.topoWrap hpin hI.extra hdk c s t v p n entry h1 h2 h3 h4 h5 h6 h7 h8 hB.threads hB.topoOff hB.planOff
        (harm.imp (fun ⟨a, b, d⟩ ↦ ⟨a, b, hB.sizes, d⟩) fun ⟨es, bl, own, σ, tb, a1, a2, a3, a4, a5, a6, b⟩ ↦
          ⟨es, bl, own, σ, tb, a1, a2, a3, a4, a5, a6, b.own, b.sizes, b.slots, b.pre⟩),
    hclaims⟩

/-- **The proposed P.07 holds.** -/
theorem finishFrameProposed : finishFrame fns libcStack workerStack tls cell off := finishFrameWithLinks

omit [Host] in
/-- **The seed that P.06 hands over is within its bounds**, for every program: `CallBounds.sizes` and `WalkIn` at the real calls. -/
theorem sizesBy_seedOf (p : ProverAsm.Model.Shim.Program) : SizesBy (seedOf p) := .of_seed (fun _ ↦ rfl) rfl rfl (Nat.zero_le _)

/-- **The real call is within its bounds**: from what `ExecOnce.seed_end` gives at the call of `segments::run` (`CallShare`, the precondition for each write
set in the shared memory). `hE`: only the environment's reads count, so any write set will do. -/
theorem callBounds_of_share {G G' W0 : BitVec 64 → Prop} {σs : RtState} {ms : MachineData} {tb : BitVec 64} {Sd : Nat} {c : SegRun.Top.Ctx}
    (h : ExecOnce.CallShare tb cell off σs ms G c.S c.threads c.σ0 c.tb0 c.m0 c.K.reads c.bl0)
    (hP : ∀ W : BitVec 64 → Prop, (∀ q, W q → G' q) →
      ExecOnce.SegRunPre c.K (ExecOnce.topoEnv W) c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hG : ∀ q, G q → G' q) (hSd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame) (hE : c.E = ExecOnce.topoEnv W0) (hz : SizesBy c.x0) :
    CallBounds c := by
  obtain ⟨W, -, h1, -, h2, -⟩ := SegRun.Top.pool_of_call (c := c) h hP hG hSd
  exact ⟨hz, h2.threads, fun q hq ↦ h1.tabReads q (by rw [hE] at hq; exact hq), h1.planOff⟩

/-- **The real loop's head is within its bounds**: from the landed state there (`Serial.Head`), which `Serial.segRun_head` gives at the first pass and
`Serial.drops_head` at each later one. `hz`: `LoopBy.pass`. -/
theorem headBounds_of_head {c : SegRun.Top.Ctx} {s : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow} {es : List ProverAsm.Model.Trace.Emit}
    {bl : List ProverAsm.Statement.TranscriptTier.Region} {σ : RtState} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {st : MachineState}
    (h : SegRun.Top.Head c s es bl σ tb st) (hz : SizesBy s) : HeadBounds c s es bl [] σ tb st.data.dmem :=
  have ⟨_, hs⟩ := h.slots
  ⟨rfl, hz, { hs with inTask := h.site.inTask }, h.pre⟩

omit [Host] in
/-- **A process with no pool: the frozen write set has the dispatcher's scratch line**, when the seed's pool state names that line. -/
theorem coldLine_seed [Kraken.Labels] {c : SegRun.Top.Ctx} {src : ExecOnce.Call} {line : BitVec 64 × Nat} {T : Nat}
    (hE : c.E = ExecOnce.topoEnv (DispatchWrites src (.cold line) T)) (q : BitVec 64)
    (h : InRange (ProverAsm.Runtime.lineBlock line).1 (ProverAsm.Runtime.lineBlock line).2 q) : c.E.writes c.m0 q := by
  rw [hE]
  exact .inl (.inr (.inr h))

end Wave0.Execution

#guard_axioms Wave0.Execution.completedEventsProposed
#guard_axioms Wave0.Execution.finishFrameProposed
#guard_axioms Wave0.Execution.sizesBy_seedOf
#guard_axioms Wave0.Execution.callBounds_of_share
#guard_axioms Wave0.Execution.headBounds_of_head
#guard_axioms Wave0.Execution.coldLine_seed
