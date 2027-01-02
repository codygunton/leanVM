import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Join
import ProverX64V3Clmul.Execute.SegRun.Top.FinishEntryTarget
import ProverX64V3Clmul.Execute.SegRun.Top.MergeWorkersTarget
import ProverAsm.Heavy

/-!
# C6.02 and C6.19: a state at the workers' join with all premises of the two rows

The state is that of `finishFrame_met` (`Join.lean`): `segments::run` on a host with two threads, at directive 2131, where the two segments of a dispatch have ended and each output owns four blocks.

- **`c602_state`**: the premises of `RealFinishEntry` hold at it (the library's contracts of the merge, the placed code, `EntryFacts`, `LinksBy`, the pool's place with `PoolHeld`, the stacks, `AtRan`, the model's two segments with
  steps and their merge), and the row's theorem gives its end there;
- **`c619_state`**: the premises of `MergeWorkers` hold at it, for a `ObPin` that fixes the outputs' array to the address that the frame holds, with the links' static group and `SiteIn`, and the row's theorem gives its end there.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (segmentCount segMachine SegOut RunSegs mergeAll LinksBy Prediction Arg)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Runtime (AllocAbort)
open Deployment.C6.Target
open Cells1216 (wf)

/-- **C6.02 (`RealFinishEntry`): a state at the join with all premises of the row**, with two threads, and the row's theorem applied there. -/
theorem c602_state : ∃ (_ : Host) (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (P : PoolPlace) (l : Nat → BitVec 64 × Nat) (z : StackParts) (st : MachineState),
    c.threads = 2 ∧
    (MergeLib c.rt (c.S + WalkMem.walkFrame) ∧ NativeRustcX64.Placed SegmentsRun.code c.k ∧ EntryFacts c ∧ LinksBy s ∧
      AtSite c P σ l tb (bl ++ own) st.data.dmem ∧ (ReadsOff c → PoolHeld c P σ l st.data.dmem) ∧ z.Fit (c.S + WalkMem.walkFrame) P.Sd ∧
      Merge.AtRan c s t yp p n es bl own σ tb st ∧ 2 ≤ segmentCount n c.threads ∧
      (∃ mid gs, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (mid, gs)) ∧
        ∃ g₀ g₁, gs[0]? = some g₀ ∧ gs[1]? = some g₁ ∧ 0 < g₀.1.steps ∧ 0 < g₁.1.steps ∧
          mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 mid gs ≠ none)) ∧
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
        F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs) st := by
  obtain ⟨_, c, tls, off, Sw, P, l, R, hB, S0⟩ := real_exists
  obtain ⟨σ0, xb, d0, E, S1, -⟩ := entry_of R (warm_carried R.layout) S0
  obtain ⟨σ, d, H, S⟩ := join_of R E (E.warm S1)
  obtain ⟨hS, L⟩ := E.lib R
  have hb : Pass.bs 22 (SegRun.Top.Ctx.threads (call2 c σ0 d0)) = ProverAsm.Model.Segments.bounds 22 (segmentCount 22 2) := (ec_bs R).trans bounds_eq.symm
  have hst : (call2 c σ0 d0).S = 8000 := R.stack.trans (by rw [hB])
  have hsite := site_of H S
  have hsd : P.Sd + drainFrame + 232 ≤ (call2 c σ0 d0).S + WalkMem.walkFrame := hsite.1.ctx.stack.sd
  rw [hst] at hsd
  have hz : (⟨8000 + WalkMem.walkFrame, 8000 + WalkMem.walkFrame, 8000 + WalkMem.walkFrame, 8000 + WalkMem.walkFrame - 232, 0⟩ : StackParts).Fit (8000 + WalkMem.walkFrame) P.Sd :=
    ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by dsimp only; omega, Nat.zero_le _, by dsimp only; omega⟩
  have hR : ∃ mid gs, RunSegs (segMachine (call2 c σ0 d0).plan) pred (Pass.bs 22 (SegRun.Top.Ctx.threads (call2 c σ0 d0))) 0 (St 5) (some (mid, gs)) ∧
      ∃ g₀ g₁, gs[0]? = some g₀ ∧ gs[1]? = some g₁ ∧ 0 < g₀.1.steps ∧ 0 < g₁.1.steps ∧
        mergeAll (segMachine (call2 c σ0 d0).plan) pred (Pass.bs 22 (SegRun.Top.Ctx.threads (call2 c σ0 d0))) ((Pass.bs 22 (SegRun.Top.Ctx.threads (call2 c σ0 d0))).length - 1) 0 mid gs ≠ none :=
    ⟨_, [outK 5, outK 13], hb ▸ segs_run, outK 5, outK 13, rfl, rfl, by decide, by decide, by rw [hb, show (call2 c σ0 d0).plan = thePlan from rfl, segs_merge]; exact nofun⟩
  have hA := joined R E H S
  have hp1 : MergeLib (call2 c σ0 d0).rt ((call2 c σ0 d0).S + WalkMem.walkFrame) := R.lib.merge
  have hz' : (StackParts.Fit ⟨8000 + WalkMem.walkFrame, 8000 + WalkMem.walkFrame, 8000 + WalkMem.walkFrame, 8000 + WalkMem.walkFrame - 232, 0⟩ ((call2 c σ0 d0).S + WalkMem.walkFrame) P.Sd) := by
    rw [hst]; exact hz
  have h2 : 2 ≤ segmentCount 22 (SegRun.Top.Ctx.threads (call2 c σ0 d0)) := by rw [ec_seg R]
  refine ⟨_, call2 c σ0 d0, St 0, St 0, St 5, pred, 22, ems 5, blV, ownV ++ (oblO 0 ++ oblO 1), σ, (call2 c σ0 d0).tb0, P, l,
    ⟨8000 + WalkMem.walkFrame, 8000 + WalkMem.walkFrame, 8000 + WalkMem.walkFrame, 8000 + WalkMem.walkFrame - 232, 0⟩, machine (call2 c σ0 d0) 2131 d, R.threads,
    ⟨hp1, L.placed, L.facts, fun _ ↦ Nat.zero_le _, hsite.1, fun _ ↦ hsite.2, hz', hA, h2, hR⟩, ?_⟩
  exact RealFinishEntry_holds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 L.placed L.facts (fun _ ↦ Nat.zero_le _) hsite.1 (fun _ ↦ hsite.2) hz' hA h2 hR

#guard_axioms c602_state

/-- **C6.19 (`MergeWorkers`): a state at the join with all premises of the row**, with two threads, and the row's theorem applied there. `ObPin` fixes the outputs' array to the address that the frame holds at word 536. -/
theorem c619_state : ∃ (_ : Host) (I : ObPin) (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState),
    c.threads = 2 ∧
    (MergeLib c.rt (c.S + WalkMem.walkFrame) ∧ NativeRustcX64.Placed SegmentsRun.code c.k ∧ EntryFacts c ∧ LinksBy s ∧
      (∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → I.holds ob) ∧ SiteIn c σ tb (bl ++ own) st.data.dmem ∧ ExecOnce.LinksStatic st.data.dmem c.ma ∧
      Merge.AtRan c s t yp p n es bl own σ tb st) ∧
    Eventually (step1 Host.exe) (fun out ↦ Merge.FailOrStop c s t yp p n es out ∨
      ∃ bl' own' σ' tb', own' ⊆ own ∧ AtFin c s t yp p n es bl' own' σ' tb' out ∧ SiteIn c σ' tb' (bl' ++ own') out.data.dmem) st := by
  obtain ⟨_, c, tls, off, Sw, P, l, R, hB, S0⟩ := real_exists
  obtain ⟨σ0, xb, d0, E, S1, -⟩ := entry_of R (warm_carried R.layout) S0
  obtain ⟨σ, d, H, S⟩ := join_of R E (E.warm S1)
  obtain ⟨hS, L⟩ := E.lib R
  have hsite := site_of H S
  have hA := joined R E H S
  have hp1 : MergeLib (call2 c σ0 d0).rt ((call2 c σ0 d0).S + WalkMem.walkFrame) := R.lib.merge
  have hob : WordAt (machine (call2 c σ0 d0) 2131 d).data.dmem ((call2 c σ0 d0).R + 536#64) 8 obA.toNat := fr H 536 _ rfl (by decide) rfl
  let I : ObPin := ⟨(· = obA), True⟩
  have hpin : ∀ ob, WordAt (machine (call2 c σ0 d0) 2131 d).data.dmem ((call2 c σ0 d0).R + 536#64) 8 ob.toNat → I.holds ob :=
    fun ob h' ↦ BitVec.eq_of_toNat_eq (h'.2.symm.trans hob.2)
  have hma : Has d ((call2 c σ0 d0).ma, 768, wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) (pl + 80#64) gN (GPow.new 0) N0 2)) := H.bytes _ (List.mem_append_right _ (by simp [objP]))
  have hls : ExecOnce.LinksStatic (machine (call2 c σ0 d0) 2131 d).data.dmem (call2 c σ0 d0).ma :=
    by
      intro ctrl h1 _
      exact BitVec.eq_of_toNat_eq (h1.2.symm.trans (has_word hma 696 (addrOf SegRun.Args.emptyGroupLabel).toNat rfl (by decide) rfl).2)
  have hsi : SiteIn (call2 c σ0 d0) σ (call2 c σ0 d0).tb0 (blV ++ (ownV ++ (oblO 0 ++ oblO 1))) (machine (call2 c σ0 d0) 2131 d).data.dmem := ⟨P, l, hsite.1, fun _ ↦ hsite.2⟩
  refine ⟨_, I, call2 c σ0 d0, St 0, St 0, St 5, pred, 22, ems 5, blV, ownV ++ (oblO 0 ++ oblO 1), σ, (call2 c σ0 d0).tb0, machine (call2 c σ0 d0) 2131 d, R.threads,
    ⟨hp1, L.placed, L.facts, fun _ ↦ Nat.zero_le _, hpin, hsi, hls, hA⟩, ?_⟩
  exact MergeWorkers_holds (I := I) _ _ _ _ _ _ _ _ _ _ _ _ hp1 L.placed L.facts (fun _ ↦ Nat.zero_le _) hpin hsi hls hA

#guard_axioms c619_state

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
