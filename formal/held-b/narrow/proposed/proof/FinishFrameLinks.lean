import ProverX64V3Clmul.Execute.Wave0.ClaimsJoin
import ProverX64V3Clmul.Execute.SegRun.Top.MergeLibPlaced

/-!
# PROPOSED target for P.07: `finishFrame` with the bound on the cells' links (x86-64)

`FinishFrameWithLinks` is the frozen `finishFrame` (`Execution.lean`, sha256 `bf20649f8ba4…`), its text copied, with one
more premise of the same call: `LinksBy s`, the bound on the lists of the serial state at the pass's head (E31).
`FinishFrameWithSizes` has `SizesBy s` there: the bound that the loop's head keeps for all lists.
Nothing here is a premise about other calls. The frozen `finishFrame` implies it (`finishFrame_of_frozen`).
`finishFrameWithLinks`: it holds, with no other premise.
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
  segmentCount parLo LinksBy)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.DispKit (ColdStop)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

/-- **P.07 with the links' bound** (proposed): the frozen `finishFrame`, and `LinksBy s` among its premises. -/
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

/-- **P.07 with the bounds by the steps** (proposed): the frozen `finishFrame`, and `SizesBy s` among its premises. -/
def FinishFrameWithSizes [Host] (fns : List (Kraken.Label × List Directive))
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
    JoinedEvents c s t yp p n es bl own σ tb ob gs st → ProverAsm.Model.Segments.SizesBy s →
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

variable [Host] {fns : List (Kraken.Label × List Directive)} {libcStack workerStack : Nat} {tls cell : BitVec 64}
  {off : Nat}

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

/-- **P.07 with the links' bound**, from the target's own premises only. The frozen environment reads what it writes (`not_readsOff`), so the pool's facts for `finish`
(`PoolHeld`) are not asked at the join. -/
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

/-- **P.07 with the bounds by the steps**, from the target's own premises only. `LoopBy.pass` keeps the bounds at each pass's head; the seed has them. -/
theorem finishFrameWithSizes : FinishFrameWithSizes fns libcStack workerStack tls cell off :=
  fun c s t yp p n es bl own σ tb st ob s' gs w z h1 h2 h3 h4 h5 h6 h7 h8 h9 ↦ finishFrameWithLinks c s t yp p n es bl own σ tb st ob s' gs w z h1 h2 h3 h4 h5 h6 h7 h8 h9.links

end

end Wave0.Execution

#guard_axioms Wave0.Execution.finishFrameWithLinks
#guard_axioms Wave0.Execution.finishFrameWithSizes
