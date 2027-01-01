import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrame
import ProverAsm.Heavy

/-!
# C6.02: from the segments' join to `finish`

`RealFinishEntry`: in `segments::run`, where the workers have joined (directive 2131) and the model's segments and their merge succeed, every run comes to `finish` (3625) with all that `finish` takes, or to a failed allocation.

**No example of a state at the join is shown.** `Runtime.Witness.Joint.c602_host_joint` shows the premises on the host together.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM.Semantics ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Runtime

/-- C6.02 (`segments.rs::merge`, `.LBB485_567` at 3625).
The only other end is a failed allocation (`AllocAbort`).
Begin at the actual join (`AtRan`), not at `AtFin`. Placement/layout and pool-stack
bounds belong to the caller; the runtime state, parts, and finish view are outputs.
Scoped reuse: `Top.Merge.ran_atFin` (`Merge/FirstHalf.lean`), `Top.AtFin.finIn` (`FinOf.lean`),
and the `FinCut.passOff` projection in `FinIn.lean`; do not assume the second-half merge result.
`MergeLib` has the contracts of all functions that the merge calls (`mergeLib_placed` gives them); `Merge.Callees` has those
of its first half only. `LinksBy`: each cell's links are bounded by the steps. `PoolHeld`: where the call's writes stay off its reads, what the pool
may write is among the call's writes; the merge carries it with the pool's place (`SiteIn`).
The pool's place at the end is `P'`: the stack of a claim, `WORKER_ID`, the threads' blocks and, where the call's writes stay off the pool's reads, `SCRATCH`'s offset are those of `P`.
**Not said**: that the pool and its workers are at the addresses `P.p` and `P.wp` still: no cut of the merge says that `POOL`'s own word is kept. It is enough: the contracts of
`drain` and of `__tls_get_addr`, which `finish` takes, are for the first four, and `AtSite c P'` has the pool's addresses there.
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that.
`c` is the call from its entry, or, where the call itself set the pool up, from the end of that setup (`Ctx.rebase`). So the entry's `SegRunPre` is no premise: it is false of the
second kind; `EntryFacts` holds of both. -/
def RealFinishEntry [Host] (c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region)
    (σ : RtState) (tb : Option GPowHdr) (P : PoolPlace) (l : Nat → BitVec 64 × Nat)
    (z : StackParts) (st : MachineState) : Prop :=
  MergeLib c.rt (c.S + WalkMem.walkFrame) → Placed SegmentsRun.code c.k → EntryFacts c → LinksBy s →
  AtSite c P σ l tb (bl ++ own) st.data.dmem → (ReadsOff c → PoolHeld c P σ l st.data.dmem) → z.Fit (c.S + WalkMem.walkFrame) P.Sd →
  Merge.AtRan c s t yp p n es bl own σ tb st →
  2 ≤ segmentCount n c.threads →
  (∃ mid gs, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (mid, gs)) ∧
    ∃ g₀ g₁, gs[0]? = some g₀ ∧ gs[1]? = some g₁ ∧ 0 < g₀.1.steps ∧ 0 < g₁.1.steps ∧
      mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 mid gs ≠ none) →
  Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨
    ∃ bl' own' σ' tb' P' l' obl fx sb,
      AtFin c s t yp p n es bl' own' σ' tb' out ∧
      P'.Sd = P.Sd ∧ P'.cell = P.cell ∧ (∀ i < c.threads, P'.tbs i = P.tbs i) ∧
      (ReadsOff c → P'.off = P.off ∧ PoolHeld c P' σ' l' out.data.dmem) ∧
      AtSite c P' σ' l' tb' (bl' ++ own') out.data.dmem ∧
      WordAt out.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧
      ProverX64V3Clmul.Execute.WalkMem.InsMatch c.plan c.prog ∧
      let F := finG c P' σ' l' out.data.dmem obl fx z
      2 ≤ F.L ∧ F.FinPre c.rt ∧ F.OutsHeap obl ∧ PassOff F c.ra ∧
      F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs) st

theorem RealFinishEntry_holds [Host] (c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region)
    (σ : RtState) (tb : Option GPowHdr) (P : PoolPlace) (l : Nat → BitVec 64 × Nat) (z : StackParts) (st : MachineState) : RealFinishEntry c s t yp p n es bl own σ tb P l z st := by
  intro hL hp hE hlk hS hPH hz hR _ ⟨mid, gs, hrun, g₀, g₁, _, hg₁, _, _, hm⟩
  obtain ⟨w, hm⟩ := Option.ne_none_iff_exists'.1 hm
  obtain ⟨ob, pg, obl, -, hK, -⟩ := id hR.outs
  refine (finish_frame_at hL hp hE hR hlk hK.keep.outVec.2 hrun hm hS hPH hz).mono fun out h ↦ ?_
  rcases h with h | ⟨bl', own', σ', tb', P', l', obl', fx, sb, ⟨e1, e2, e3, e4⟩, _, hA, hS', hH, _, _, hlen, _, hmask, hins, h1, h2, h3, h4, h5, h6, h7, _⟩
  · exact .inl h
  · refine .inr ⟨bl', own', σ', tb', P', l', obl', fx, sb, hA, e1, e2, e3, fun hr ↦ ⟨e4 hr, hH hr⟩, hS', hmask, hins, ?_, h1, h2, h3, h4, h5, h6, h7⟩
    exact hlen ▸ (List.getElem?_eq_some_iff.1 hg₁).1

#guard_axioms RealFinishEntry_holds

end Deployment.C6.Target
