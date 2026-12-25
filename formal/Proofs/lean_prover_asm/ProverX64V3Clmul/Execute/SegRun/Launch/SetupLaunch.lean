module

public import ProverX64V3Clmul.Execute.ExecOnce.SetupEnv
public import ProverX64V3Clmul.Execute.SegRun.Launch.Frame
public import ProverAsm.Runtime.DispatchRt

/-!
# `segments::run` part (c): the head's facts at `Launch` with the pool not set up (x86-64)

`seg_disp_uninit` (`Launch/PoolInit`) and, with one thread, `launch_serial` (by `HeadInvU.headInv_one`) take the kit's
facts at the segments' dispatch before the pool's setup, `HeadInvU`. `headInvU_launch` gives them from the cut
`Launch`, the entry's precondition and the state before the setups there, for the kit's context `segCtx`
(`Launch/Frame`):

- `ro_byte`: a byte of `segments::run`'s read-only objects at a later cut (`Sofar`): the entry's, not the runtime's, in
  no live block. `AtFin.finEnv` and `AtFin.roOffLive` are the same for `finish`'s regions.
- `launch_setupSite`: `SetupSite` at `Launch`.
- `headInvU_launch`: `HeadInvU` at `Launch`.

Hypotheses, each open with its producer:

- `hOk`: the state before the setups at `Launch`. With `c.E = setupEnv …` it is `Sofar.pool` (`setupOk_of_env`); that
  state starts at the end of `Plan::new`'s dispatch (`AtDoneU.setupAt`).
- `hRd`: the pool's environment reads the bytes a setup reads or writes. By `rfl` for `setupEnv`.
- `hTv`: `TABLE` and its blocks apart from the worker's vtable: a fact about `tb` alone, from `Ready.pre`'s `segRo`,
  as `Launch.segJtTable`.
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

private theorem addr_off' (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}

/-- **A byte of `segments::run`'s read-only objects at a later cut**: as at the entry, not the runtime's and in no live
block, for a region apart from `TABLE` and its blocks. -/
theorem ro_byte (so : Sofar c σ lv tb d)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) {r : Region}
    (hr : r ∈ segRunRoRegions) (htb : OffTable tb [r]) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    d.get? q = c.m0.dmem.get? q ∧ ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨hm, hn, -, hx⟩ := h0.segRo.2.1 r hr
  obtain ⟨ht1, ht2⟩ := htb r (List.mem_singleton_self r)
  have hi : (q - r.1).toNat < r.2 := hq
  obtain ⟨hscr, hown0, hww, -, hew, -, hlv0⟩ := hx _ hi
  have hmq := hm _ hi
  rw [addr_off'] at hscr hown0 hww hew hlv0 hmq
  have hnone : ¬ (c.m0.dmem.get? q).isNone := DispKit.not_isNone_of_isSome hmq
  have htm : ¬ TableMem tb q := by
    have hd := (so.table c.tb0 h0.table.1).1
    rintro (h1 | ⟨hh, rfl, b, hb, hin⟩)
    · exact ProverAsm.Runtime.not_both_of_apart ht1 hn hd.2.1 hq h1
    · exact ProverAsm.Runtime.not_both_of_apart (ht2 hh rfl b hb) hn (hd.2.2.2.2.2.2.2.1 b hb).2.2 hq hin
  refine ⟨so.same q ?_, fun ho ↦ ?_, fun b hb hin ↦ ?_⟩
  · rintro (h1 | h1 | (h1 | h1) | h1 | h1)
    · exact hown0 h1
    · refine hscr ?_
      unfold scratch InRange at h1
      unfold scratchRet InRange
      omega
    · exact hww h1
    · exact hew h1
    · exact htm h1
    · exact hnone h1
  · rcases so.own q ho with h1 | h1 | ⟨r', hr', hq'⟩
    · exact hown0 h1
    · exact hnone h1
    · exact hww ⟨r', List.mem_append_right _ hr', hq'⟩
  · rcases (so.swap b).1 hb with ⟨hb0, -⟩ | hb'
    · exact hlv0 b hb0 hin
    rcases List.mem_append.1 hb' with hlv | htn
    · rcases so.handed b hlv with hbl | hd
      · exact hlv0 b (h0.live b hbl).1 hin
      · have hy := (hd.2.2 (q - b.1).toNat hin).1
        rw [addr_off'] at hy
        rcases hy with hy | hy | ⟨b', hb', hin'⟩
        · exact hown0 hy
        · exact hnone hy
        · exact hlv0 b' (h0.live b' hb').1 hin'
    · obtain ⟨hg, rfl, hbt⟩ := mem_tableNew htn
      exact ProverAsm.Runtime.not_both_of_apart (ht2 hg rfl b hbt) hn (so.apart.2.2 b hb).2.1 hq hin

/-- **The site's facts at `Launch`** (`SetupSite`): the frame's numbers, the call's stack and the worker's vtable off
the bytes a setup reads or writes, the runtime's memory and the live blocks. -/
theorem launch_setupSite (so : Sofar c σ lv tb d)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) {X : DispPool}
    (hRd : ∀ m q, SetupBytes X.it X.cell (scratchCell (X.tbs 0) X.off) q → c.E.reads m q)
    (hTv : OffTable tb [(addrOf SegRun.segWorkerVt, vtableCall + 8)]) {m : MachineData} (hm : m.dmem = d) :
    SetupSite segK (segCtx c X) σ m := by
  subst hm
  have hr : (addrOf SegRun.segWorkerVt, vtableCall + 8) ∈ segRunRoRegions := by
    unfold segRunRoRegions
    exact List.mem_append_left _ List.mem_cons_self
  obtain ⟨-, hvn, -, hvx⟩ := h0.segRo.2.1 _ hr
  -- The vtable's `call` word.
  have hin : ∀ i < 8, InRange (addrOf SegRun.segWorkerVt) (vtableCall + 8)
      (addrOf SegRun.segWorkerVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [DispKit.add_add_ofNat]
    exact DispKit.inRange_of_lt _ (by omega)
  have hvb := fun i hi ↦ ro_byte so h0 hr hTv (hin i hi)
  exact {
    fr := segCtx_frameOk c X so.stk.1 so.stk.2 h0.align
    stkMapped := fun q hq ↦ so.stack_mapped ((segCtx_stk c X q).mp hq)
    stkOwn := fun q hq ↦ (so.stack_good ((segCtx_stk c X q).mp hq)).1
    stkGot := fun l hl i hi hq ↦ so.rtPre.2.2.2.2.2 l hl i hi ((segCtx_stk c X _).mp hq)
    stkOff := fun q hq ↦ ⟨fun h ↦ (so.reads q (hRd _ q h)).2.1 ((segCtx_stk c X q).mp hq), fun b hb hin ↦
      ProverAsm.Runtime.not_both_of_apart (so.stackLive b hb) (so.apart.2.2 b hb).2.1 so.stack_noWrap hin
        ((segCtx_stk c X q).mp hq)⟩
    vt := ⟨h0.segRo.1.1.2.2.2.2.2.of_agree fun i hi ↦ (hvb i hi).1, hvn⟩
    vtOff := fun i hi ↦ by
      obtain ⟨hs, -, -, -, -, he, -⟩ := hvx _ (hin i hi)
      rw [addr_off'] at hs he
      exact ⟨fun hq ↦ hs ((segCtx_stk c X _).mp hq), fun hq ↦ he (hRd _ _ hq), (hvb i hi).2.2, (hvb i hi).2.1⟩ }

/-- The state before the setups at a cut of a run whose pool environment is `setupEnv`: `Sofar.pool`. -/
theorem setupOk_of_env (so : Sofar c σ lv tb d) {X : DispPool} (hE : c.E = setupEnv X.it X.cell X.tbs X.off) :
    (setupEnv X.it X.cell X.tbs X.off).Ok σ (c.virt d) c.threads := by
  have h := so.pool
  rwa [hE] at h

/-- **The kit's facts at `Launch` before the pool's setup**, for `seg_disp_uninit`, and with one thread for
`launch_serial` (`HeadInvU.headInv_one`). -/
theorem headInvU_launch {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {st : MachineState}
    (hLa : Launch c s t yp p n es' bl own σ tb st)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) {X : DispPool}
    (hT : X.T = c.threads) (hw0 : X.w0 = 0) (hL : SetupLayout X.it X.cell (scratchCell (X.tbs 0) X.off))
    (hRd : ∀ m q, SetupBytes X.it X.cell (scratchCell (X.tbs 0) X.off) q → c.E.reads m q)
    (hTv : OffTable tb [(addrOf SegRun.segWorkerVt, vtableCall + 8)])
    (hOk : (setupEnv X.it X.cell X.tbs X.off).Ok σ (c.virt st.data.dmem) c.threads) :
    ∃ line, HeadInvU segK (segCtx c X) σ line st.data := by
  have so := hLa.base.sofar
  obtain ⟨ht, line, hA⟩ := hOk
  refine ⟨line, HeadInvU.of_setup (launch_setupSite so h0 hRd hTv rfl) hL hA ⟨so.inv, so.apart, so.got⟩ ?_ hw0⟩
  show TopologyAt X.T st.data.dmem
  rw [hT]
  exact ht

end

#guard_axioms ro_byte
#guard_axioms launch_setupSite
#guard_axioms headInvU_launch

end ProverX64V3Clmul.Execute.SegRun.Launch
