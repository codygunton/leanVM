import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrame
import ProverX64V3Clmul.Execute.SegRun.Top.MergeLibPlaced
import ProverX64V3Clmul.Execute.SegRun.Top.ColdNext
import ProverAsm.Contract.Prove.ReturnsWarm
import ProverX64V3Clmul.Execute.ExecOnce.Call0
import ProverX64V3Clmul.Execute.ExecOnce.PoolEnv
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellVec
import ProverAsm.Heavy

/-!
# From the workers' join to `finish`, with a bound on the cells' links (x86-64)

`FinishFrameWithLinks`: the statement `finishFrame` with one more premise, `LinksBy s`: each cell's list of links in the state at the pass's head is bounded by the steps.
`finishFrameWithLinks`: it holds, with no other premise. The loop gives `LinksBy s` at each pass (`LoopBy.sizes.links`).
The environment here writes `TOPOLOGY`, which it also reads (`not_readsOff`), so the pool's facts for `finish` (`PoolHeld`) are not asked. The calls that `execute_once` makes have
an environment with `ReadsOff`; for them `ran_next` is the theorem.
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine mergeAll LinksBy)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

/-- The arguments that `execute_once` passes at either interpreter call. -/
def SeedCall (c : ExecOnce.Call) (m : MachineData) : Prop :=
  rspOf m = c.fr.base ∧ reg m .rdi = c.fr.base + 216#64 ∧
  reg m .rsi = c.fr.base + 600#64 ∧ reg m .rdx = c.fr.base + 1496#64 ∧
  reg m .rcx = c.fr.base + 808#64 ∧ reg m .r8 = c.vec

/-- The formatting code below `ExecError::new`. -/
def errorFormatCode : List (List Directive) :=
  [Runtime.FormatInner.code, Runtime.FmtWrite.code, Runtime.StringWriteStr.code,
   Runtime.ReserveAlloc.code, Runtime.FmtPad.code, Runtime.FmtPadIntegral.code,
   Runtime.FmtWritePrefix.code, Runtime.FmtStrVerifier.code, Runtime.FmtStrCore.code,
   Runtime.FmtString.code, Runtime.FmtUsize.code, Runtime.FmtU32.code]

/-- The functions that the merge reaches. -/
def mergeCode : List (List Directive) :=
  [MemGrow.code, MemLink.code, MemConflict.code, MemSpread.code, MemClosure20.code,
   ExecuteCellClosure0.code, ExecuteCellGrowOne.code, ExecuteCellHashMap.code, ExecuteCellVec.code,
   ExecErrorNew.code, PredictionArgs.code, ExecuteRunVec2.code, SegmentsSegmentSegment.code,
   TraceRowSetRowSet.code, ExecuteFoldClosure02.code, Isa.RustcRustAlloc.code,
   Isa.RawVecInnerFinishGrow.code, Runtime.ReserveCore.code, Runtime.FinishGrowCore.code,
   Std.RawVecGrowOne7.code, Std.AllocGlobal.code, ExecuteExecErrorResult2.code] ++ errorFormatCode

/-- The functions of the inventory are placed, and it has these bodies. -/
def PinnedCalleePlacement [Host] (fns : List (Kraken.Label × List Directive))
    (localBodies : List (List Directive)) : Prop :=
  localBodies ⊆ fns.map Prod.snd ∧ ∀ f ∈ fns, ∃ k, Placed f.2 k

/-- What the setup of the pool and `IN_TASK` writes. -/
def ColdSetupWrites [Kraken.Labels] (tls : BitVec 64) (threads : Nat) (q : BitVec 64) : Prop :=
  PoolWrites tls threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q

/-- What a dispatch writes, for the pool at `execute_once`'s entry. -/
def DispatchWrites [Kraken.Labels] (c : ExecOnce.Call)
    (pool : ProverAsm.Contract.Prove.EntryImage.PoolSt) (T : Nat) (q : BitVec 64) : Prop :=
  ProverAsm.Contract.Prove.EntryImage.ReturnW c.σ (c.σ.tls 0) pool c.m0.dmem q ∨
  ColdSetupWrites (c.σ.tls 0) T q

/-- The environment that `execute_once` gives `segments::run`. -/
def SeedDispatchEnv [Kraken.Labels] (c : SegRun.Top.Ctx) : Prop :=
  ∃ (src : ExecOnce.Call) (pool : ProverAsm.Contract.Prove.EntryImage.PoolSt),
    SeedCall src c.m0 ∧ c.rt = src.rt ∧ c.σ0.tls 0 = src.σ.tls 0 ∧
    c.E = ExecOnce.topoEnv (DispatchWrites src pool c.threads)

/-- An allocation failure's entry that aborts. -/
def AllocationAbort [Kraken.Labels] (st : MachineState) : Prop :=
  AtAllocFailure st ∧ AbortStop st

/-- Each output's slot has the model's segment. -/
def JoinedSlots (ob : BitVec 64) (gs : List SegOut) (d : DataMem) : Prop :=
  ∀ i g, gs[i]? = some g → SegRun.SlotAt d (SegRun.slot ob i) (some g)

/-- The setup of the pool at 2028. -/
def ColdSetupAt [Host] (c : SegRun.Top.Ctx) (σ σ1 : RtState) (pn : List Region)
    (start warm : MachineState) : Prop :=
  (∃ lv tb0, Sofar c σ lv tb0 start.data.dmem) ∧
  c.At 2028 warm ∧ (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧
    SetupStep c (ColdSetupWrites (σ.tls 0) c.threads) σ start.data.dmem σ1 warm.data.dmem

/-- The state at the workers' join (2131). -/
def JoinedEvents [Host] (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (ob : BitVec 64) (gs : List SegOut) (st : MachineState) : Prop :=
  Merge.AtRan c s t yp p n es bl own σ tb st ∧
    (∃ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem) ∧
    WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat ∧
    (∃ pg obl, RanSegs c yp p n ob pg obl own st.data.dmem) ∧
    JoinedSlots ob gs st.data.dmem

/-- **`finishFrame` with the links' bound** `LinksBy s`. -/
def FinishFrameWithLinks [Host] (fns : List (Kraken.Label × List Directive))
    (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit)
    (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (z : StackParts),
    RuntimeContracts c.rt libcStack workerStack tls cell off → libcStack ≤ c.S →
    PinnedCalleePlacement fns mergeCode → DfKept → Placed SegmentsRun.code c.k →
    (∀ q, c.KSreads q → c.K.reads q) →
    (∃ entry : SegRun.Top.Ctx,
      NoWrap entry.pl 48 ∧ SeedDispatchEnv entry ∧
      ExecOnce.SegRunPre entry.K entry.E entry.rt entry.S entry.σ0 entry.plan entry.prog entry.threads
        entry.x0 entry.es0 entry.bl0 entry.tb0 entry.m0 ∧
      (c = entry ∨ ∃ σ0 σ1 pn launch warm, ColdSetupAt entry σ0 σ1 pn launch warm ∧
        c = entry.rebase σ1 pn)) →
    JoinedEvents c s t yp p n es bl own σ tb ob gs st → LinksBy s →
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1)
      0 s' gs = some w →
    (∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem →
      z.Fit (c.S + WalkMem.walkFrame) P.Sd) →
    Eventually (step1 Host.exe) (fun fin ↦ AllocationAbort fin ∨
      ∃ bl' own' σ' tb' P l obl fx sb,
        let F := finG c P σ' l fin.data.dmem obl fx z
        c.At 3625 fin ∧ AtFin c s t yp p n es bl' own' σ' tb' fin ∧
        AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧
        z.Fit (c.S + WalkMem.walkFrame) P.Sd ∧
        F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧
        WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧
        WalkMem.InsMatch c.plan c.prog ∧ F.FinPre c.rt ∧ F.OutsHeap obl ∧
        PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧
        F.RowSetForm fin.data.dmem) st

section

variable [Host] {fns : List (Kraken.Label × List Directive)} {libcStack workerStack : Nat} {tls cell : BitVec 64} {off : Nat}

/-- **The environment reads what it writes** (`TOPOLOGY`). `h1`, `h2`: a call with `e`'s environment and entry, as `e.rebase` is. -/
theorem not_readsOff {c e : SegRun.Top.Ctx} (hE : SeedDispatchEnv e) (h1 : c.E = e.E) (h2 : c.m0 = e.m0) : ¬ ReadsOff c := fun h ↦ by
  obtain ⟨src, pool, -, -, -, e1⟩ := hE
  refine h c.m0 (addrOf topologyLabel) ?_ (.inl ?_)
  · rw [h1, e1]
    exact ProverAsm.Runtime.inRange_self (show 0 < topoBytes by decide)
  · rw [h1, h2, e1]
    exact .inl (ProverAsm.Contract.Prove.EntryImage.topology_returnW (ProverAsm.Runtime.inRange_self (by decide)))

omit [Host] in
/-- The code of the functions that the merge reaches is in the target's list. -/
theorem mergeFnCodes_subset : Merge.mergeFnCodes ⊆ mergeCode := by
  intro code h
  simp only [Merge.mergeFnCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mergeCode, errorFormatCode, List.mem_append, List.mem_cons, true_or, or_true]

theorem mergePlaced_of_pinned (h : PinnedCalleePlacement fns mergeCode) : Merge.MergePlaced :=
  .of_codes fun code hc ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (h.1 (mergeFnCodes_subset hc))
    exact h.2 f hf

/-- **It holds**, from its own premises only. -/
theorem finishFrameWithLinks : FinishFrameWithLinks fns libcStack workerStack tls cell off := by
  intro c s t yp p n es bl own σ tb st ob s' gs w z hR hS hP hdf hp hks ⟨e, hpl, hEnv, he, hc⟩ hJ hlk hr hm hz
  have hn : ¬ ReadsOff c := by
    rcases hc with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> exact not_readsOff hEnv rfl rfl
  have hks' : ∀ q, e.KSreads q → e.K.reads q := by
    rcases hc with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> exact hks
  have hO : Origin e c := by
    rcases hc with rfl | ⟨σ0, σ1, pn, launch, warm, ⟨⟨lv, tb0, so⟩, _, hpn, H⟩, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨σ0, σ1, pn, lv, tb0, _, _, _, so, H, hpn, rfl⟩
  have L := mergeLib_placed (S := c.S + WalkMem.walkFrame) hR (by unfold WalkMem.walkFrame; omega) (mergePlaced_of_pinned hP) hdf
  refine (finish_frame_of_pre L hp he hks' hpl hO hJ.1 hlk hJ.2.2.1 hr hm (hJ.2.1.imp fun _ ⟨l, h⟩ ↦ ⟨l, h, fun h ↦ (hn h).elim⟩) hz).mono
    fun _ h ↦ h.imp_right fun ⟨bl', own', σ', tb', P, l, obl, fx, sb, h1, h2, h3, _, h4⟩ ↦ ⟨bl', own', σ', tb', P, l, obl, fx, sb, h1, h2, h3, h4⟩

end

end Wave0.Execution

#guard_axioms Wave0.Execution.finishFrameWithLinks
