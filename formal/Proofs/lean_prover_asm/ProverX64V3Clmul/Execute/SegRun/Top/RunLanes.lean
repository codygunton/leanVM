module

public import ProverX64V3Clmul.Execute.SegRun.Top.OnceRuns
public import ProverX64V3Clmul.Execute.SegRun.Top.RanHead
import ProverAsm.Heavy

/-!
# The runs of `segments::run`, after an error with the steps' `Vec` whole (x86-64)

`onceRuns_lanes`: `onceRuns_of_libs` with `LanesOnErr` at the epilogue, from the same premises and `walk::<Mem>`'s contract with that clause (`WalkMemSpecLanes`). An error comes from a walk of the serial part
(`turns_serial_pin`); after a failed dispatch the result is `Ok(false)` (`ran_next_ok`), so the clause asks nothing there.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- **At the epilogue** (`AtRet`), after an error with the steps' `Vec` whole. -/
def AtRetLanes [Host] (c : Ctx) (st : MachineState) : Prop := AtRet c st ∧ LanesOnErr st.data.dmem c.res c.la

end

public section

variable [Host] {G : Ctx → Prop} {I : WalkState GPow → Prop} {Stp : MachineState → Prop} {rt : Runtime} {S Sr off Sd Sc : Nat} {tls cell : BitVec 64} {σs : RtState} {ms : MachineData}
  {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}

/-- **`turns_of_joins` with `AtRetLanes`**, for calls that have `walk::<Mem>`'s contract with the clause (`hW`). `N`: where a capacity overflow in the text of an error is allowed; `hS`, `hM`: the stops of the serial part and of the merge. -/
theorem turns_lanes_if {N : Prop} (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (hW : ∀ {c}, G c → WalkMemSpecLanesIf N c.K c.rt c.S) (J : Joins G I Stp) (hI : ∀ s, I s → LoopBy s ∧ ShortBy s)
    (hS : ∀ {c s st}, G c → Cont c s → PassStopIf N c s st → Stp st) (hM : ∀ {c st}, G c → ProverX64V3Clmul.Runtime.FailStop (¬ Merge.BareMerge c) st → Stp st) : TurnsTo AtRetLanes G I Stp where
  serial hc hs h := by
    let _ : LanesPin := ⟨True⟩
    exact (turns_serial_pin (fun h ↦ (hG h).join) (fun h x stop hin σ es bl tb m hm ↦ (hW h σ _ _ x es stop bl tb hin m hm).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ ↦ h.2.2.2⟩)
      (fun h ↦ ⟨(hI _ h).1.sizes, (hI _ h).2⟩) hS hc hs h).mono
        fun _ h ↦ h.imp_right (·.imp_right (·.imp_left fun h ↦ ⟨⟨h.1.1, h.1.2 trivial⟩, h.2⟩))
  launch {_ s _} hc hs h := (J hc hs h).bind fun st1 h1 ↦ by
    rcases h1 with h1 | ⟨c', hc', _, _, _, _, _, _, _, _, _, _, hA, hsi, hls, hob⟩
    · exact .done _ (.inr (.inr h1))
    have L := hG hc'
    exact (ran_next_ok L.code L.join.lib L.merge L.drop L.finish hA hsi hls hob (hI _ hs).1).mono fun _ h2 ↦ by
      rcases h2 with ⟨t, yp, p, n, h2⟩ | ⟨h2, hr⟩ | h2
      · exact .inl ⟨c', t, yp, p, n, hc', h2⟩
      · exact .inr (.inl ⟨c', hc', ⟨h2.1, .of_ok (h2.1.okFalse hr).1⟩, h2.2⟩)
      · exact .inr (.inr (hM hc' h2))

/-- **`turns_of_joins` with `AtRetLanes`**, for calls that have `walk::<Mem>`'s contract with the clause (`hW`). -/
theorem turns_lanes (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (hW : ∀ {c}, G c → WalkMemSpecLanes c.K c.rt c.S) (J : Joins G I Stp) (hI : ∀ s, I s → LoopBy s ∧ ShortBy s)
    (hst : ∀ st, ProverAsm.Statement.AtAllocFailure st → Stp st) : TurnsTo AtRetLanes G I Stp :=
  turns_lanes_if (N := True) hG (fun h σ plan prog x es stop bl tb hin m hm ↦ (hW h σ plan prog x es stop bl tb hin m hm).mono fun _ h ↦ h.imp_right (·.imp fun h ↦ ⟨h, trivial⟩)) J hI
    (fun _ _ h ↦ hst _ h.atAlloc) fun _ h ↦ hst _ h.atAlloc

/-- **`onceRuns_of_libs` with `LanesOnErr` at the epilogue**, for the calls with the plan `plan` and the first state `x0`. `hW`: `walk::<Mem>`'s contract with the clause. -/
theorem onceRuns_lanes {tb : BitVec 64} {plan : ProverAsm.Model.Execute.Plan} {x0 : WalkState GPow} (h1 : ∀ st, Prep.JoinStop st → Stp st) (h2 : SetupStops Stp rt tb off) (hS : Sr ≤ S)
    (hcell : cell = tb + addrOf workerIdDtpoffLabel) (hc : Contracts rt Sr tb cell off) (hlib : OnceLibs rt S cell off Sd Sc σs ms KE) (hW : ∀ K, WalkMemSpecLanes K rt S) :
    OnceRunsAnd LanesOnErr FixedKit (fun p s ↦ p = plan ∧ s = x0) (fun s ↦ LoopBy s ∧ ShortBy s) Stp rt S cell off σs ms KE := by
  intro R H e a0 a1 a2 a3 a4 a5 hp _ hE
  obtain ⟨L, F⟩ := hlib.fixed R H e a0 a1 a2 a3 a4 a5 hp hE
  have ht : e.σ0.tls 0 = tb := hE.ready.elim fun _ K ↦ BitVec.add_left_inj _ |>.mp (K.ready.st.cellEq.symm.trans hcell)
  have hrt : ∀ {c}, OnceFam cell off Sd Sc σs ms H e c → c.rt = rt := fun h ↦ (h.1.elim fun _ hr ↦ hr.from.rt).trans a4
  have hG : ∀ {c}, OnceFam cell off Sd Sc σs ms H e c → CallLib c (e.σ0.tls 0) cell off Sd := fun h ↦ h.2.1
  have joins : Joins (OnceFam cell off Sd Sc σs ms H e) (fun s ↦ LoopBy s ∧ ShortBy s) Stp :=
    joins_of hG (fun h ↦ h.2.2) (fun s (h : LoopBy s ∧ ShortBy s) ↦ h.1) (fun h K ↦
      ⟨h.1.elim fun _ hr ↦ ⟨_, hr.setup hE.pre.rt.2.2.1 (fun b hb ↦ (hE.pre.live b hb).1) hE.writes K⟩, h.2.1.cold K, h.2.2.cold K⟩) h1 fun h ↦ by
        rw [hrt h, ht]
        exact h2
  have turns := turns_lanes hG (fun {c} h ↦ by
    have e1 : c.S = S := (h.1.elim fun _ hr ↦ hr.from.stack).trans a5
    rw [hrt h, e1]
    exact hW _) joins (fun _ h ↦ h) fun st h ↦ h1 st (.inl h)
  refine ⟨OnceFam cell off Sd Sc σs ms H e, fun c h ↦ ⟨h.1, h.2.1.join.lib.pre, h.2.1.code, h.2.1.join.lib.layout, h.2.1.finish.reads⟩, ?_⟩
  exact (segRun_all (fun h ↦ (hG h).code) (fun h ↦ (hG h).join) turns (fun _ ↦ bounds_keep) ⟨hE.ready, L, F⟩ hE.pre (fun h ↦ (hG h).merge.memcpy) (fun h ↦ (hG h).drop) (by rw [a4, ht]; exact hc) (a5 ▸ hS)
    L.finish.tls.symm hE.pool hE.loop).mono fun _ h ↦ h.imp_left fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, h2.1, h2.2⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.turns_lanes
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.onceRuns_lanes
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.turns_lanes_if
