module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
public import ProverX64V3Clmul.Execute.SegRun.Top.RunLanes
public import ProverX64V3Clmul.Execute.SegRun.Top.RunFits
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.WalkMem.HolesOfLib
import ProverX64V3Clmul.Runtime.SetupsFrom
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# The runs of `segments::run` on an input that fails: each stop is a failed allocation (x86-64)

- `walkRoom_start`: on a valid input whose hints look at few cells (`eventsFit`), each segment's walk has room for its lists. That the run halts is not asked;
- **`onceRuns_lanes_narrow`**: `onceRuns_lanes` for a kit with few shared reads, where each stop is a failed allocation (`AllocAbort`): of the claims, of the serial walks, also of one that fails (`walkMem_placed_few`), and of the merge (`BareMerge`). None is at `resume_unwind`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (segInit Prediction Arg WalkRoom eventsFit)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-- **Each segment's walk of the input's plan has room for its lists.** `hf`: the hints look at few cells. -/
theorem walkRoom_start {x : Input} {program : ProverAsm.Model.Shim.Program} (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hf : eventsFit x.adv = true) (s : WalkState GPow)
    (p : Prediction Arg) (bs : List Nat) (i : Nat) : WalkRoom (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 (segInit s p bs i) := by
  obtain ⟨hgood, henc, hw, -, hctx, -⟩ := hsp.context hv
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
  obtain ⟨hP, -⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc (by rw [hw]; exact hv.2.2.2.2) hC
  refine ProverAsm.Model.Segments.walkRoom_init hP (hctx.symm.trans hC) hv.2.2.2.1 hf ?_ s p bs i
  show 0 < (program.decoded.compiled program.decoded.hints).prog.size
  rw [henc.size]
  exact Nat.two_pow_pos _

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sr off Sd Sc : Nat} {cell : BitVec 64} {σs : RtState} {ms : MachineData}
  {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}

/-- **`onceRuns_lanes` with each stop at a failed allocation**, for the kits with few shared reads. `hroom`: each segment's walk has room for its lists; `hp`, `hR`: the placed code and the C library for the merge's calls that make an error's text. -/
theorem onceRuns_lanes_narrow [WalkMem.SitesLaw] {tb : BitVec 64} {plan : ProverAsm.Model.Execute.Plan} {x0 : WalkState GPow} (hroom : ∀ (s : WalkState GPow) (p : Prediction Arg) (bs : List Nat) (i : Nat), WalkRoom plan (segInit s p bs i))
    (hp' : Merge.MergePlaced) (hR : LibSpecs rt rt.budget) (hst : ∀ st, AllocAbort st → Stp st) (h2 : PoolUninit ms.dmem → SetupStops Stp rt tb off) (hS : Sr ≤ S)
    (hcell : cell = tb + addrOf workerIdDtpoffLabel) (hc : Contracts rt Sr tb cell off) (hlib : OnceLibsAt FewKit rt S cell off Sd Sc σs ms KE) (hW : ∀ K, WalkMemSpecLanesIf (¬ SegWalk.NoLong K.reads) K rt S) :
    OnceRunsAnd LanesOnErr FewKit (fun p s ↦ p = plan ∧ s = x0) (fun s ↦ LoopBy s ∧ ShortBy s) Stp rt S cell off σs ms KE := by
  intro R H e a0 a1 a2 a3 a4 a5 hp hF hE
  obtain ⟨L, F⟩ := hlib R H e a0 a1 a2 a3 a4 a5 hp hE
  have ht : e.σ0.tls 0 = tb := hE.ready.elim fun _ K ↦ BitVec.add_left_inj _ |>.mp (K.ready.st.cellEq.symm.trans hcell)
  have hrt : ∀ {c}, OnceFam cell off Sd Sc σs ms H e c → c.rt = rt := fun h ↦ (h.1.elim fun _ hr ↦ hr.from.rt).trans a4
  have hG : ∀ {c}, OnceFam cell off Sd Sc σs ms H e c → CallLib c (e.σ0.tls 0) cell off Sd := fun h ↦ h.2.1
  have claims : ∀ {c}, OnceFam cell off Sd Sc σs ms H e c → Prep.ClaimRuns AllocAbort c Sc := fun h ↦ h.1.elim fun _ hr ↦ by
    have hk := hr.from.kit ▸ a0
    obtain ⟨_, hps⟩ := h.2.2.closure
    exact Prep.claimRuns_narrow hps h.2.2.code h.2.2.claimRoom h.2.2.table (WalkMem.BareKit.short hk.1) hk.2 (hr.from.plan.trans hF.1 ▸ hroom)
  have joins : Joins (OnceFam cell off Sd Sc σs ms H e) (fun s ↦ LoopBy s ∧ ShortBy s) Stp :=
    joins_of_at Prep.allocAbort_ok (fun _ h ↦ h) claims hG (fun h ↦ h.2.2) (fun s (h : LoopBy s ∧ ShortBy s) ↦ h.1) (fun h K ↦
      ⟨h.1.elim fun _ hr ↦ ⟨_, hr.setup hE.pre.rt.2.2.1 (fun b hb ↦ (hE.pre.live b hb).1) hE.writes K⟩, h.2.1.cold K, h.2.2.cold K⟩) (fun st h ↦ hst st h) fun h hw ↦ by
        rw [hrt h, ht]
        exact (h2 (h.1.elim fun _ hr ↦ hr.pool_cold hw)).poolEnds
  have hk : ∀ {c}, OnceFam cell off Sd Sc σs ms H e c → FewKit c.K := fun h ↦ h.1.elim fun _ hr ↦ hr.from.kit ▸ a0
  have bare : ∀ {c}, OnceFam cell off Sd Sc σs ms H e c → Merge.BareMerge c := fun {c} h ↦ by
    have h1 := h.2.2.claimRoom
    have h2 := h.2.2.room
    have h3 : LibSpecs c.rt c.rt.budget := by rw [hrt h]; exact hR
    exact ⟨WalkMem.BareKit.short (hk h).1, WalkMem.memConflictBareHole_of_lib hp'.mem h3 (by omega), WalkMem.memSpreadBareHole_of_lib hp'.mem h3 (by omega)⟩
  have turns := turns_lanes_if (N := False) hG (fun {c} h ↦ by
    have e1 : c.S = S := (h.1.elim fun _ hr ↦ hr.from.stack).trans a5
    have hn := (hk h).2
    rw [hrt h, e1]
    exact (hW _).imp fun hw ↦ hw hn) joins (fun _ h ↦ h) (fun _ _ h ↦ hst _ (h.abort (·.2))) fun h h' ↦ hst _ (h'.abort (absurd (bare h)))
  refine ⟨OnceFam cell off Sd Sc σs ms H e, fun c h ↦ ⟨h.1, h.2.1.join.lib.pre, h.2.1.code, h.2.1.join.lib.layout, h.2.1.finish.reads⟩, ?_⟩
  exact (segRun_all (fun h ↦ (hG h).code) (fun h ↦ (hG h).join) turns (fun _ ↦ bounds_keep) ⟨hE.ready, L, F⟩ hE.pre (fun h ↦ (hG h).merge.memcpy) (fun h ↦ (hG h).drop) (by rw [a4, ht]; exact hc) (a5 ▸ hS)
    L.finish.tls.symm hE.pool hE.loop).mono fun _ h ↦ h.imp_left fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, h2.1, h2.2⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.walkRoom_start
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.onceRuns_lanes_narrow
