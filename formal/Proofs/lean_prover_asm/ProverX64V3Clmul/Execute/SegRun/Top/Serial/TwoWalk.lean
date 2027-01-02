module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.OneGo
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksZ

/-!
# `segments::run`'s serial part (x86-64): the walk to iteration 2

`two_walk`: from 360 (`One360`) to the return of `walk::<Mem>` to iteration 2 (373, `Two373`): iteration 1's facts, its cursors and `frame1`
as they were, and what the walk left (`AfterWalk`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions Disjoint)
open ProverAsm.Commit.X64 (not_inRange_of_apart')
open ProverAsm.Model.Execute (WalkState Stream interpMark)
open ProverAsm.Model.Segments (Walk execInterp)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim leaf_of)

@[expose] public section

/-- What the leaf to the call writes: the return address, the stop. -/
def limTw : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1752, 1776)]

/-- `w3`'s ghosts from the call's memory. -/
def resM3 : List (Nat × Nat × Nat) :=
  [(0, 1032, 103), (0, 1040, 104), (4, 272, 105), (4, 280, 106), (4, 8, 107), (4, 16, 108)]

/-- **At the return of the walk to iteration 2** (373): iteration 1's facts at `t`, the blocks of `frame1` and of the cursors kept, the walk from
`t` done (`AfterWalk`). -/
def Two373 [Host] [LanesPin] (c : Ctx) (s : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit) (st : MachineState) : Prop :=
  ∃ (y t : WalkState GPow) (mk : Nat) (e : BitVec 64 × Nat) (sm : Stream) (g : Nat → BitVec 64) (bl : List Region)
    (tb : Option GPowHdr) (σ : RtState) (fb : List Region) (d : DataMem), One c s y t mk e sm es' g ∧ g 65 ≠ 0#64 ∧ t.1.Clean ∧
      F1Own c y t g fb st.data.dmem ∧ Disjoint (bl ++ (fb ++ [(g 65, 8 * t.2.1.streams.size)])) ∧
      At2 c.k c.m0 frameSize (Out c) NoH w3
        (AfterWalk c (itOf c) t (c.es0 ++ it1Es c s y mk es') (.at y.2.1.pc mk 2) σ bl
          (fb ++ [(g 65, 8 * t.2.1.streams.size)]) tb limTw d) g st c.rel

end

public section

/-- The checks of the leaf to the launch: its registers, its writes, the four words of the stop, and that it fits the next cut. -/
theorem two_leaf : WalkRegs wZz.S0 ∧ writesWithin wZz.S0 limTw = true ∧ FrLim limTw ∧ stFree none zc.S = true ∧
    Ends.writesWords wZz.S0.mem [(0, 1752, 4, .lit 2), (0, 1756, 4, lo32 47),
      (0, 1760, 4, .un .trunc .W32 (.var 51)), (0, 1768, 8, .lit 2)] = true ∧
    callOk2 [] [] resM3 (zc.withRet 373) w3 13 wZz.S0 limTw [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)] [] = true ∧
    ((zc.withRet 373).dirty ++ limTw ++ [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)]).all
      (covered [] (exOf [] resM3) (zc.withRet 373) w3) = true := by
  decide +kernel

variable [Host] {c : Ctx} {st : MachineState} {s : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit} {σ σ' : RtState}
  {bl own own' nb : List Region} {tb tb' : Option GPowHdr} {d d' : DataMem}

/-- **The function's own blocks keep their bytes across a call that changes the objects.** -/
theorem Back.own_same (hB : Back c σ σ' bl own own nb tb tb' d d') (hL : Layout c) (hd : Disjoint (bl ++ own)) :
    ∀ q, InRegions own q → d'.get? q = d.get? q := fun q ⟨b, hb, hin⟩ ↦ by
  have hbσ := hB.before.live_of_lv (List.mem_append_right bl hb)
  have hs := hB.before.live_safe hbσ hin
  have hnw := (hB.before.apart.2.2 b hbσ).2.1
  refine hB.same q hs.1 hs.2 (fun h ↦ ?_) fun h ↦
    (table_off_own hB.after hB.table (fun x hx ↦ List.mem_append_left nb hx) h).2.2 ⟨b, hb, hin⟩
  obtain ⟨r, hr, hr'⟩ := h
  have hr : r ∈ objRegions c ++ bl := hr
  rcases List.mem_append.mp hr with hr | hr
  · exact not_inRange_of_apart' (hB.before.objsLive r hr b hbσ) (hL.objs_noWrap _ hr) hnw hr' hin
  · exact not_inRange_of_apart' ((List.pairwise_append.mp hd.2).2.2 r hr b hb)
      (hB.before.apart.2.2 r (hB.before.live_of_lv (List.mem_append_left own hr))).2.1 hnw hr' hin

/-- **`two_cut` with the return** of the walk to iteration 2. -/
theorem two_cut_back [LanesPin] (G : Lib c) (h : One360 c s es' st) {Stp : MachineState → Prop} (hwalk : ∀ y t mk,
      Walk (execInterp c.plan) .first s (.ok (true, y)) → interpMark c.plan y.2.1.pc = some mk →
      Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t)) → WalkFromPin c t (.at y.2.1.pc mk 2) Stp) :
    Eventually (step1 Host.exe) (fun w ↦ ∃ y t mk, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ interpMark c.plan y.2.1.pc = some mk ∧
      Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t)) ∧ AtWalk c 373 t (.at y.2.1.pc mk 2) w ∧
        Eventually (step1 Host.exe) (fun st' ↦ WalkBack c t (.at y.2.1.pc mk 2) w st' ∧ Two373 c s es' st' ∨ Stp st') w) st := by
  obtain ⟨y, t, mk, e, sm, g, bl, tb, σ, fb, hO, h65, hH, hF⟩ := h
  obtain ⟨hregs, hw, hlim, hS, hww, hok, hcv⟩ := two_leaf
  have hso := hH.core.sofar
  have hAr : (zc.withRet 373).regions g = baseRegions c :=
    (hH.baseG.regions 360 _ _ [] [] [] [] [] 373 [] [] []).trans (List.append_nil _)
  have hA : At2 c.k c.m0 frameSize (Out c) NoH (zc.withRet 373) (fun _ _ ↦ True) g st c.rel := At2.withRet hH.at2 hS 373
  refine At2.walkRetB G.placed hH.at2 hS wZz 373 ⟨fun _ ↦ rfl, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have h0 : ((zc.withRet 373).envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) := by
    show ((zc.withRet 373).regions g)[0]? = _
    rw [hAr]; rfl
  have hstop : StopAtE st1.data.dmem (Ctx.R c + 1744#64) (.at y.2.1.pc mk 2) := stop_written hm1 hww h0 hO.it1.ghosts.pc hO.it1.ghosts.mark hO.it1.ghosts.markLt (by decide)
  refine .done _ ⟨y, t, mk, hO.it1.walk1, hO.it1.mark, hO.it1.walk2, at_walk G.pre G.layout hA (fun _ _ ↦ by rw [hAr]) (hH.core.pre G.pre G.layout) hso hH.df hm1 hregs hw hlim hpc1 hstop,
    (walk_call_back G.pre G.layout (hwalk _ _ _ hO.it1.walk1 hO.it1.mark hO.it1.walk2) G.pre.table.1 (i' := 373) (ret' := 0) (B := w3) rfl hH.baseG hA (fun _ _ ↦ by rw [hAr])
    (hH.core.pre G.pre G.layout) hso (fun b hb hm ↦ ?_) hH.df hm1 hregs hw hlim (by decide) hH.core.site hpc1
    hstop
    (fun r b n hr h ↦ by
      rw [hAr, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
      cases h)
    (σs := []) (res := []) (resM := resM3) (by decide) (by decide) hok hcv).mono fun st2 h ↦ h.imp_left fun ⟨h, hb⟩ ↦ ⟨hb, ?_⟩⟩
  · exact not_apart_self (hH.core.pos (List.mem_append_right _ hb))
      ((List.pairwise_append.mp hH.core.apart.2).2.2 b hm b hb)
  · have gk : ∀ j, (exOf [] resM3).contains j = false →
        gC [] [] resM3 ((zc.withRet 373).envAt c.k g st.data) st2.data j = g j := fun j hj ↦
      gC_gok [] [] resM3 ((zc.withRet 373).envAt c.k g st.data) st2.data j hj
    obtain ⟨-, m1, σ', nb, tb', hl, hW, -⟩ := h.p
    refine ⟨y, t, mk, e, sm, _, bl, tb, σ, fb, st.data.dmem, hO.congr fun j hj ↦ gk j ?_, by rw [gk 65 (by decide)]; exact h65,
      hH.core.going.go.counts.2, hF.congr (fun j hj ↦ gk j ?_) fun q hq ↦ ?_, by rw [gk 65 (by decide)]; exact hH.core.apart, by
      rw [gk 65 (by decide)]; exact h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨b, hb, hin⟩ := hq
      exact (hW.back.own_same G.layout hH.core.apart q ⟨b, hb, hin⟩).trans
        (hl.out q (hso.live_safe (hso.live_of_lv (List.mem_append_right _ hb)) hin).2)

/-- **From 360 to the call of `walk::<Mem>` to iteration 2**, and from there to its return (373), or a stop of the walk. -/
theorem two_cut [LanesPin] (G : Lib c) (h : One360 c s es' st) {Stp : MachineState → Prop} (hwalk : ∀ y t mk,
      Walk (execInterp c.plan) .first s (.ok (true, y)) → interpMark c.plan y.2.1.pc = some mk →
      Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t)) → WalkFromPin c t (.at y.2.1.pc mk 2) Stp) :
    Eventually (step1 Host.exe) (fun w ↦ ∃ y t mk, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ interpMark c.plan y.2.1.pc = some mk ∧
      Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t)) ∧ AtWalk c 373 t (.at y.2.1.pc mk 2) w ∧
        Eventually (step1 Host.exe) (fun st' ↦ Two373 c s es' st' ∨ Stp st') w) st :=
  (two_cut_back G h hwalk).mono fun _ ⟨y, t, mk, e1, e2, e3, a, h⟩ ↦ ⟨y, t, mk, e1, e2, e3, a, h.mono fun _ h ↦ h.imp_left And.right⟩

/-- **The walk to iteration 2** (360 to 373). -/
theorem two_walk [LanesPin] (G : Lib c) (h : One360 c s es' st) {Stp : MachineState → Prop} (hwalk : ∀ y t mk,
      Walk (execInterp c.plan) .first s (.ok (true, y)) → interpMark c.plan y.2.1.pc = some mk →
      Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t)) → WalkFromPin c t (.at y.2.1.pc mk 2) Stp) :
    Eventually (step1 Host.exe) (fun st' ↦ Two373 c s es' st' ∨ Stp st') st :=
  (two_cut G h hwalk).bind fun _ ⟨_, _, _, _, _, _, _, h⟩ ↦ h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
