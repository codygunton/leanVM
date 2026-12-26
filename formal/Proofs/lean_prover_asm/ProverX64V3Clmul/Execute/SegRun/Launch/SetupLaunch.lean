module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnvInst
public import ProverX64V3Clmul.Runtime.DispKit.InitSite
public import ProverX64V3Clmul.Execute.SegRun.Launch.SegJt
public import ProverX64V3Clmul.Execute.SegRun.Launch.Frame
public import ProverAsm.Runtime.DispatchRt

/-!
# `segments::run` part (c): the head's facts at `Launch` with the pool not set up (x86-64)

`seg_disp_uninit` (`Launch/PoolInit`) takes the kit's
facts at the segments' dispatch before the pool's setup, `HeadInvU`. `headInvU_launch` gives them from the cut
`Launch`, the entry's precondition and the state before the setups there, for the kit's context `segCtx`
(`Launch/Frame`):

- `setupAt_of_cold`: the state before the setups (`SetupAt`), from `runEnv`'s with the pool not set up.
- `ro_byte`: a byte of `segments::run`'s read-only objects at a later cut (`Sofar`): the entry's, not the runtime's, in
  no live block. `AtFin.finEnv` and `AtFin.roOffLive` are the same for `finish`'s regions.
- `launch_setupSite`: `SetupSite` at `Launch`.
- `headInvU_launch`: `HeadInvU` at `Launch`.

Hypotheses, each open with its producer:

- `hE`: the pool's environment is `runEnv`; `PoolUninit`: `POOL` is not set up yet.
- `hL`: the static layout (`SetupLayout`); owner: the linked host.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)

public section

/-- The bytes a setup reads or writes are the dispatcher's fixed bytes. -/
theorem setupBytes_fix [Kraken.Labels] {off : Nat} {σ : RtState} {q : BitVec 64}
    (hq : SetupBytes (itOf σ) (cellOf σ) (scratchCell (σ.tls 0) off) q) : DispFix off σ q := by
  rcases hq with (hq | hq | hq | rfl | hq) | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr (.inl (ProverAsm.Runtime.inRange_self (by decide)))))
  · exact .inr (.inr (.inr (.inr (.inl hq))))
  · exact .inr (.inr (.inr (.inr (.inr hq))))

/-- The pool's environment reads them. -/
theorem setupBytes_reads [Kraken.Labels] {off : Nat} {σ : RtState} {d : DataMem} {q : BitVec 64}
    (hq : SetupBytes (itOf σ) (cellOf σ) (scratchCell (σ.tls 0) off) q) : RunReads off σ d q :=
  .inl (setupBytes_fix hq)

/-- **The state before the setups**, from the pool's environment on two threads or more with `POOL` not set up. -/
theorem setupAt_of_cold [Kraken.Labels] {off T : Nat} {σ : RtState} {d : DataMem} (h : RunOk off σ d T)
    (hun : PoolUninit d) (hT : 2 ≤ T) : ∃ line, SetupAt σ (itOf σ) (cellOf σ) σ.tls off line d := by
  have hc : Cold off σ d T := h.pool.resolve_right fun ⟨p, wp, lines, hu⟩ ↦
    no_pool hun (hu.ready.1.2.1 hT).pool
  obtain ⟨line, hl⟩ := hc.tls
  have hR := fun q ↦ setupBytes_reads (off := off) (σ := σ) (d := d) (q := q)
  exact ⟨line, {
    uninit := hun
    noPanic := hc.noPanic
    poolMap := fun i hi ↦ (h.reads _ (hR _ (.inl (.inr (.inl (DispKit.inRange_of_lt _ hi)))))).2.1
    topoMap := fun i hi ↦ (h.reads _ (hR _ (.inl (.inl (DispKit.inRange_of_lt _ hi))))).2.1
    inTask := hc.inTask
    cellW := hc.cell
    cell0 := rfl
    tls := hl
    own := fun q hq ↦ (h.reads q (hR q hq)).1
    offLive := fun q hq b hb hin ↦ by
      obtain ⟨_, -, -, _, _, hp, -⟩ := (h.reads q (hR q hq)).2.2 b hb hin
      exact no_pool hun hp }⟩

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}

/-- **A byte of `segments::run`'s read-only objects at a later cut**: as at the entry, not the runtime's and in no live
block. -/
theorem ro_byte (so : Sofar c σ lv tb d)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) {r : Region}
    (hr : r ∈ segRunRoRegions) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    d.get? q = c.m0.dmem.get? q ∧ ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  have hro : RoByte c q := .inl ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hq⟩
  have hP : RoPlaced c.E c.S c.σ0 c.bl0 c.tb0 c.m0 segRunRoRegions := h0.segRo.2.1
  obtain ⟨hm, hs, ho, hw, -, he, hl⟩ := hP.byte ⟨r, hr, hq⟩
  obtain ⟨k1, k2, k3⟩ := ro_of_sofar so ⟨hm, hs, ho, hw, he, hl⟩ (so.image q hro).2.1
  exact ⟨k1, k2, fun b hb hin ↦ k3 ⟨b, hb, hin⟩⟩

/-- **The site's facts at `Launch`** (`SetupSite`): the frame's numbers, the call's stack and the worker's vtable off
the bytes a setup reads or writes, the runtime's memory and the live blocks. -/
theorem launch_setupSite (so : Sofar c σ lv tb d)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) {X : DispPool}
    (hRd : ∀ q, SetupBytes X.it X.cell (scratchCell (X.tbs 0) X.off) q → c.E.reads σ (c.virt d) q)
    (hWr : ∀ q, SetupBytes X.it X.cell (scratchCell (X.tbs 0) X.off) q → c.E.writes σ (c.virt d) q ∨
      PoolVars σ q)
    {m : MachineData} (hm : m.dmem = d) : SetupSite segK (segCtx c X) σ m := by
  subst hm
  have hr : (addrOf SegRun.segWorkerVt, vtableCall + 8) ∈ segRunRoRegions := by
    unfold segRunRoRegions
    exact List.mem_append_left _ List.mem_cons_self
  have hP : RoPlaced c.E c.S c.σ0 c.bl0 c.tb0 c.m0 segRunRoRegions := h0.segRo.2.1
  -- The vtable's `call` word.
  have hin : ∀ i < 8, InRange (addrOf SegRun.segWorkerVt) (vtableCall + 8)
      (addrOf SegRun.segWorkerVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [DispKit.add_add_ofNat]
    exact DispKit.inRange_of_lt _ (by omega)
  have hvb := fun i hi ↦ ro_byte so h0 hr (hin i hi)
  exact {
    fr := segCtx_frameOk c X so.stk.1 so.stk.2 h0.align
    stkMapped := fun q hq ↦ so.stack_mapped ((segCtx_stk c X q).mp hq)
    stkOwn := fun q hq ↦ (so.stack_good ((segCtx_stk c X q).mp hq)).1
    stkGot := fun l hl i hi hq ↦ so.rtPre.2.2.2.2.2 l hl i hi ((segCtx_stk c X _).mp hq)
    stkOff := fun q hq ↦ ⟨fun h ↦ (so.reads q (hRd q h)).2.1 ((segCtx_stk c X q).mp hq), fun b hb hin ↦
      ProverAsm.Runtime.not_both_of_apart (so.stackLive b hb) (so.apart.2.2 b hb).2.1 so.stack_noWrap hin
        ((segCtx_stk c X q).mp hq)⟩
    vt := ⟨h0.segRo.1.1.2.2.2.2.2.of_agree fun i hi ↦ (hvb i hi).1, (h0.segRo.2.1 _ hr).2.1⟩
    vtOff := fun i hi ↦ by
      obtain ⟨-, hs, -⟩ := hP.byte ⟨_, hr, hin i hi⟩
      refine ⟨fun hq ↦ hs ((segCtx_stk c X _).mp hq), fun hq ↦ ?_, (hvb i hi).2.2, (hvb i hi).2.1⟩
      rcases hWr _ hq with h | h
      · exact so.ro_writes
          (.inl ⟨_, List.mem_append_right _ (List.mem_append_left _ hr), hin i hi⟩) h
      · rw [DispKit.add_add_ofNat] at h
        exact h0.vtVars i hi ((PoolVars.congr so.next.tls0).mp h) }

/-- **The kit's facts at `Launch` before the pool's setup**, for `seg_disp_uninit`. -/
theorem headInvU_launch {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {st : MachineState}
    (hLa : Launch c s t yp p n es' bl own σ tb st)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) {X : DispPool}
    {tb0 : BitVec 64} (hE : c.E = runEnv tb0 X.off) (hun : PoolUninit st.data.dmem) (hT2 : 2 ≤ c.threads)
    (hT : X.T = c.threads) (hw0 : X.w0 = 0) (hit : X.it = itOf σ) (hcell : X.cell = cellOf σ)
    (htbs : X.tbs = σ.tls) (hL : SetupLayout X.it X.cell (scratchCell (X.tbs 0) X.off)) :
    ∃ line, HeadInvU segK (segCtx c X) σ line st.data := by
  have so := hLa.base.sofar
  have hpool := so.pool
  rw [hE] at hpool
  have hok : RunOk X.off σ st.data.dmem c.threads := hpool.2
  obtain ⟨line, hA⟩ := setupAt_of_cold hok hun hT2
  rw [← hit, ← hcell, ← htbs] at hA
  refine ⟨line, HeadInvU.of_setup (launch_setupSite so h0 (fun q hq ↦ ?_) (fun q hq ↦ ?_) rfl) hL hA
    ⟨so.inv, so.apart, so.got⟩ ?_ hw0⟩
  · rw [hE]
    rw [hit, hcell, htbs] at hq
    exact setupBytes_reads hq
  · rw [hE]
    rw [hit, hcell, htbs] at hq
    exact dispFix_writes hok.topo hT2 (setupBytes_fix hq)
  · show TopologyAt X.T st.data.dmem
    rw [hT]
    exact hok.topo

end

#guard_axioms setupAt_of_cold
#guard_axioms ro_byte
#guard_axioms launch_setupSite
#guard_axioms headInvU_launch

end ProverX64V3Clmul.Execute.SegRun.Launch
