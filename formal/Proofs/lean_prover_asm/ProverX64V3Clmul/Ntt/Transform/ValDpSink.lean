module

public import ProverX64V3Clmul.Ntt.Transform.ValDpRows
public import ProverX64V3Clmul.Ntt.Transform.ValDpHin
public import ProverX64V3Clmul.Ntt.Transform.ValDpKit
public import ProverX64V3Clmul.Ntt.Transform.ValDpTramp
public import ProverX64V3Clmul.Ntt.Transform.ValSinkDone
public import ProverX64V3Clmul.Ntt.Transform.ValHoRF

/-!
# The deep pass's job, fusing rows: its contract and `drain`'s

When the plan fuses rows the deep pass's claims call the sink on the blocks' finished rows. Their effect is the
hand-over's (`Call.dpEff_hoEff`), so the sink's facts (`Call.HoLinOk`, `Call.HoRFOk`, `Call.HoEffOk`) serve unchanged.

- `Call.DpOpen`: the entry's facts that `TransformPre` does not state, each with its producer;
- `Call.dp_X`: a byte of the job's regions or its window: off the sink's bytes but for the read-only regions, off
  `Fresh`, the `SCRATCH` cells and the entry's heap;
- `Call.dp_agreeX`: two memories with the sink's invariant that agree off its bytes agree on these;
- `Call.dpGuard_same`, `Call.dpGuard_free`, `Call.dpGuard_wr`: the readiness's guard is kept by the sink's `Same`, by a
  change of the cells, by the race-free claims' writes;
- `Call.DpJob`, `Call.dp_jobSpecS`: the job's contract for the sink's invariant, the readiness `Call.dpReadyS` and the
  effect `Call.hoEff`, `Same` the sink's (worker `0`'s cell absorbed by `conv`);
- `Call.dp_readySteps`, `Call.dp_drainLin`, `Call.dp_drainRF`: `drain`'s contract on either route.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-- **The entry's facts the fused deep segment takes beyond `TransformPre`** (named hypotheses, for one call). Producer:
lane A's `TransformEntryAt` (`ProverAsm/Contract/Commit/TransformEntry.lean`), field by field:
- `wNz`: the window not at address `0` (`wNz`);
- `slotR`, `slotW`: the sink's `call` slot among the regions, off `transform`'s writes (`rw`, `scr`, `shared`);
- `slotJ`, `argJ`, `tabJ`: the slot, the cuts' argument regions and the table's buffers off the sink's bytes (`slotJ`,
  `offJ`);
- `roJ`: the sink's bytes may meet `twiddle`'s tables and the read-only regions the dispatches read (`roRs`), and its
  invariant fixes such a byte to the entry's (`roJ`);
- `heap`, `heapRo`: the entry's heap off the statics, the arguments, the slot and the read-only regions (`heap`);
- `fresh`, `freshR`: `Fresh` off the mapped bytes of the stack, `IN_TASK`, the pool's reads and the regions (`fresh`);
- `heapSame`, `heapFree`: the sink's `Same` moves the heap onto old bytes or `Fresh`, and the heap's list does not read
  the `SCRATCH` cells (`sink`, `SinkFrames`);
- `conv`: a claim's result up to `Same` absorbs a change of worker `0`'s `SCRATCH` cell (`conv`). -/
structure Call.DpOpen [Host] (c : Call) : Prop where
  wNz : c.a.w ≠ 0
  slotR : c.SlotR4
  slotW : ∀ p, InRange c.slotA 8 p → ¬ c.Wr p
  slotJ : ∀ p, InRange c.slotA 8 p → ¬ c.J p
  argJ : ∀ q, c.J q → ¬ InRange (off (rspOf c.m0) 8) 8 q ∧ ¬ InRange (reg c.m0 .rdx) 33 q ∧
    ¬ InRange (reg c.m0 .rsi) 48 q
  tabJ : ∀ ev tb, c.DpTab ev tb → ∀ p, InRegions (nttRegions (reg c.m0 .rsi) ev tb c.a.N) p → ¬ c.J p
  roJ : ∀ d p, c.j.Inv d → InRegions (tableRegions transformTables ++ roRs) p → c.J p → d.get? p = c.m0.dmem.get? p
  heap : c.HoEntryHeapOff
  heapRo : ∀ ev tb, c.DpTab ev tb → ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H c.m0.dmem q →
    ¬ InRegions (c.dpRo ev tb) q ∧ ¬ InRegions roRs q
  fresh : c.FreshOff
  freshR : ∀ ev tb, c.DpTab ev tb → ∀ q, (c.m0.dmem.get? q).isSome →
    c.ArgR q ∨ InRange c.slotA 8 q ∨ InRegions (c.dpRo ev tb) q ∨ InRegions roRs q → ¬ c.j.Fresh q
  heapSame : ∀ d d', c.j.Same d d' → ∀ p, ProverAsm.Statement.Commit.X64.HeapAt c.H d' p →
    ProverAsm.Statement.Commit.X64.HeapAt c.H d p ∨ c.j.Fresh p
  heapFree : HeapIgnores c.H c.cellsF
  conv : ∀ (cl : Claim) d0 d d', cl.start < cl.stop → c.a.claimReady c.j c.kL cl d0 →
    SameOutside d d' (fun p ↦ InRange (scratchCell (c.sc.tbs 0) c.sc.off) scratchCellBytes p) →
    c.j.Same d' (c.hoEff cl d0) → c.j.Same d (c.hoEff cl d0)

section
variable [Host] {c : Call}

/-- The sink's invariant fixes the bytes of the job's read-only regions among its own. -/
theorem Call.DpOpen.tabs (hO : c.DpOpen) : TablesKept c.j c.J := fun d d' p hi hi' ⟨r, hr, hin⟩ hJ ↦
  have hp : InRegions (tableRegions transformTables ++ roRs) p :=
    ⟨r, (List.mem_append.mp hr).elim (List.mem_append_left _) fun h ↦
      List.mem_append_right _ (List.mem_append_right _ h), hin⟩
  (hO.roJ d p hi hp hJ).trans (hO.roJ d' p hi' hp hJ).symm

/-- A byte of the job's regions or its window. -/
abbrev Call.dpX (c : Call) (ev tb : BitVec 64) (p : BitVec 64) : Prop :=
  InRegions ((c.dpArgs ev tb).rs ++ [(c.dpArgs ev tb).win]) p

/-- A safe byte is in no worker's `SCRATCH` cell. -/
theorem Call.ArgSafe.notCell {q : BitVec 64} (hs : c.ArgSafe q) : ¬ c.cellsF q := fun ⟨i, hi, hc⟩ ↦
  hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩

/-- **A byte of the job's regions or its window**, at the entry: one of the sink's only in a read-only region; not in
`Fresh`; in no `SCRATCH` cell; in no block of the job's heap. -/
theorem Call.dp_X (h : Pre c) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p) {ev tb : BitVec 64} (htab : c.DpTab ev tb) (hok : c.TabOk ev tb)
    {p : BitVec 64} (hp : c.dpX ev tb p) :
    (c.J p → InRegions deepRo p) ∧ ¬ c.j.Fresh p ∧ ¬ c.cellsF p ∧
      ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H c.m0.dmem p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hIDP, -⟩ := h.pre
  obtain ⟨r, hr, hin⟩ := hp
  rcases List.mem_append.mp hr with hr | hr
  · rcases c.dp_rs_cases hr with ⟨o, n, hon, hn, rfl⟩ | hr | ⟨-, rfl⟩
    · have hsr : scratchRet c.m0 c.S p := h.frame_sr (by omega) hin
      exact ⟨fun hJ ↦ absurd hJ (h.frame_off_J hsr), hO.fresh p (h.entry_frame_mapped hsr) (.inl hsr),
        fun ⟨i, hi, hc⟩ ↦ hIDP.2.1 p ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩ hsr,
        fun hh ↦ (c.entryHeap_off h hO.heap hh).1 hsr⟩
    · have hs := (h.dpRo_safe hok ⟨r, hr, hin⟩).1
      refine ⟨fun hJ ↦ ?_, hO.freshR ev tb htab p hs.mapped (.inr (.inr (.inl ⟨r, hr, hin⟩))), hs.notCell,
        fun hh ↦ (hO.heapRo ev tb htab p hh).1 ⟨r, hr, hin⟩⟩
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact absurd hJ (hO.tabJ ev tb htab p ⟨r, hr, hin⟩)
        · exact ⟨r, List.mem_append_left _ hr, hin⟩
      · exact ⟨r, List.mem_append_right _ hr, hin⟩
    · have hs := hO.slotR.argSafe h hin
      exact ⟨fun hJ ↦ absurd hJ (hO.slotJ p hin), hO.freshR ev tb htab p hs.mapped (.inr (.inl hin)), hs.notCell,
        fun hh ↦ (hO.heap p hh).2.2.2 hin⟩
  · obtain rfl := List.mem_singleton.mp hr
    have hs := h.argSafe (.inl hin)
    exact ⟨fun hJ ↦ absurd hJ (h.win_off_J hin), hWF p hin, hs.notCell,
      fun hh ↦ (c.entryHeap_off h hO.heap hh).2.2.2.2 ⟨_, Call.win_rs, hin⟩⟩

/-! ## The guard, kept -/

/-- **The guard moves** to memory with the sink's invariant that agrees on the job's regions and the window, its heap
off them. -/
theorem Call.dpGuard_agree {ev tb : BitVec 64} {d d' : DataMem} (hg : c.dpGuard ev tb d)
    (hinv : c.j.Inv d') (hag : ∀ p, c.dpX ev tb p → d'.get? p = d.get? p)
    (hh : ∀ p, ProverAsm.Statement.Commit.X64.HeapAt c.H d' p → ¬ c.dpX ev tb p) : c.dpGuard ev tb d' := by
  obtain ⟨-, ⟨hE, hw⟩, -⟩ := hg
  have hwin : ∀ q, c.dpWin q → d'.get? q = d.get? q := fun q hq ↦
    hag q ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hq⟩
  refine ⟨hinv, ⟨hE.of_agree (fun p ⟨r, hr, hin⟩ ↦ hag p ⟨r, List.mem_append_left _ hr, hin⟩) fun i hi ↦ ?_,
    hw.congr hwin⟩, hh⟩
  show (d'.get? (c.a.w + BitVec.ofNat 64 i)).isSome = true
  rw [hwin _ (ProverAsm.Commit.X64.inRange_add _ hi)]
  exact hE.2.2.2.2.2.1 i hi

/-- **Two memories with the sink's invariant agree on the job's regions and the window** when they do off the sink's
bytes: the sink's bytes there are read-only ones, which its invariant fixes (`TablesKept`). -/
theorem Call.dp_agreeX (h : Pre c) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p) {ev tb : BitVec 64} (htab : c.DpTab ev tb)
    (hok : c.TabOk ev tb) {d d' : DataMem} (hi : c.j.Inv d) (hi' : c.j.Inv d')
    (hag : ∀ p, c.dpX ev tb p → ¬ c.J p → d'.get? p = d.get? p) : ∀ p, c.dpX ev tb p → d'.get? p = d.get? p := by
  intro p hp
  by_cases hJ : c.J p
  · exact hO.tabs d' d p hi' hi ((c.dp_X h hO hWF htab hok hp).1 hJ) hJ
  · exact hag p hp hJ

/-- **The sink's `Same` keeps the guard.** -/
theorem Call.dpGuard_same (h : Pre c) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p) {ev tb : BitVec 64} (htab : c.DpTab ev tb)
    (hok : c.TabOk ev tb) {x : HoEffW} (hx : c.HoEffOk x) (his : InvSame c.j.Same c.j.Inv) {d d' : DataMem}
    (hs : c.j.Same d d') (hg : c.dpGuard ev tb d) : c.dpGuard ev tb d' := by
  have hi' := his d d' hs hg.1
  refine Call.dpGuard_agree hg hi' (c.dp_agreeX h hO hWF htab hok hg.1 hi' fun p hp hJ ↦ ?_) fun p hh hp ↦ ?_
  · obtain ⟨-, hF, hC, -⟩ := c.dp_X h hO hWF htab hok hp
    exact (hx.hu.agree d d' hs p (fun hb ↦ hF (hx.hB d p hb)) (fun hb ↦ hF (hx.hB d' p hb))
      fun hP ↦ (hx.hP p hP).elim hJ fun h' ↦ h'.elim hF hC).symm
  · exact (hO.heapSame d d' hs p hh).elim (hg.2.2 p · hp) (c.dp_X h hO hWF htab hok hp).2.1

/-- **A change of the workers' `SCRATCH` cells keeps the guard.** -/
theorem Call.dpGuard_free (h : Pre c) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p) {ev tb : BitVec 64} (htab : c.DpTab ev tb)
    (hok : c.TabOk ev tb) {eff : Claim → DataMem → DataMem} {Rdy : Claim → DataMem → Prop}
    (hff : FreeFrame eff c.j.Inv Rdy c.cellsF) {d d' : DataMem} (hg : c.dpGuard ev tb d) (hk : Kept d d')
    (hs : SameOutside d d' c.cellsF) : c.dpGuard ev tb d' :=
  Call.dpGuard_agree hg (hff.inv d d' hg.1 hk hs)
    (fun p hp ↦ hs p (c.dp_X h hO hWF htab hok hp).2.2.1) fun p ⟨b, hb, hin⟩ ↦
      hg.2.2 p ⟨b, by rw [← hO.heapFree d d' hs]; exact hb, hin⟩

/-- **The race-free claims' writes keep the guard**: their footprints are the sink's bytes, they keep its invariant, and
the heap's list does not read them. -/
theorem Call.dpGuard_wr (h : Pre c) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p) {ev tb : BitVec 64} (htab : c.DpTab ev tb)
    (hok : c.TabOk ev tb) {W : Claim → BitVec 64 → Prop} (hWJ : ∀ cl p, W cl p → c.J p)
    (hif : InvFrame c.j.Inv W)
    (hHw : HeapIgnores c.H fun p ↦ ∃ cl, W cl p) {d d' : DataMem} (hg : c.dpGuard ev tb d) (hk : Kept d d')
    (hs : SameOutside d d' fun p ↦ ∃ cl, W cl p) : c.dpGuard ev tb d' :=
  have hi' := hif d d' hg.1 hk hs
  Call.dpGuard_agree hg hi'
    (c.dp_agreeX h hO hWF htab hok hg.1 hi' fun p _ hJ ↦ hs p fun ⟨cl, hw⟩ ↦ hJ (hWJ cl p hw)) fun p ⟨b, hb, hin⟩ ↦
      hg.2.2 p ⟨b, by rw [← hHw d d' hs]; exact hb, hin⟩

/-! ## The job's contract -/

/-- **The deep job's contract, fusing rows**, with `Sd` bytes of stack for the claims: `JobSpecInLive` for the sink's
invariant, the readiness `Call.dpReadyS`, the effect `Call.hoEff` and the sink's `Same`. -/
def Call.DpJob (c : Call) (ev tb : BitVec 64) (Sd : Nat) : Prop :=
  JobSpecInLive c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell c.j.Inv ((c.dpArgs ev tb).bytes c.J)
    (c.dpReadyS ev tb) c.hoEff c.j.Same c.H c.j.Fresh (LiveInHeap c.T c.H)

/-- **`Call.DpJob`** from the deep closure's contract at `transform`'s site (`Call.dp_jobSpec`): the invariant's clauses
that the sink's facts do not frame are carried in the readiness, the effect is the blocks' (`Call.dpEff_hoEff`), and the
change of worker `0`'s cell is absorbed (`DpOpen.conv`). -/
theorem Call.dp_jobSpecS (h : Pre c) (hfr : c.plan.fusesRows = true) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p)
    (hcomp : c.j.Composes c.J c.H) {ev tb : BitVec 64} {Sd : Nat}
    (hj : JobSpecInLive c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell (c.dpArgs ev tb).Inv
      ((c.dpArgs ev tb).bytes c.J) (c.dpArgs ev tb).ready c.dpEff (SameAfterCell (c.sc.tbs 0) c.sc.off c.dpBase)
      c.dpH (c.dpArgs ev tb).fresh (LiveInHeap c.T c.dpH)) : c.DpJob ev tb Sd := by
  have hsk := c.dpSink_of_fuses hfr
  have hb : c.dpBase = c.j.Same := by unfold Call.dpBase; rw [hsk]
  have hF : (c.dpArgs ev tb).fresh = c.j.Fresh := by
    funext q
    show (∀ s ∈ c.dpSink, s.2.Fresh q) = _
    rw [hsk]
    simp
  rw [hb, c.dpH_of_fuses hfr, hF] at hj
  have h2 := JobSpecInLive.weaken2 hj (Inv' := c.j.Inv) (Ready' := c.dpReadyS ev tb) (eff' := c.hoEff)
    (fun cl d hcl hinv ⟨hr, _, ⟨hE, hw⟩, hh⟩ ↦ ⟨Deep.DArgs.inv_iff.mpr ⟨hE, fun s hs ↦ ?_, fun s hs b hb i hi hq ↦ ?_⟩,
      c.dp_ready_of_claimReady h hfr hcl.2.1 hw hr ev tb⟩)
    fun cl d hcl _ ⟨_, _, ⟨_, hw⟩, hh⟩ ↦ c.dpEff_hoEff h hfr hcomp hWF hcl.2.1 hw fun p hp hhp ↦
      hh p hhp ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hp⟩
  · exact JobSpecInLive.of_outside h2 fun cl d0 hcl _ ⟨hr, _⟩ d d' hdd hs ↦ hO.conv cl d0 d d' hcl.1 hr hdd hs
  · obtain ⟨-, rfl⟩ := c.dpSink_mem hs
    exact hinv
  · have hb' : b ∈ c.H d := by rw [← c.dpH_of_fuses hfr]; exact hb
    exact hh _ ⟨b, hb', ProverAsm.Commit.X64.inRange_add _ hi⟩ hq

/-! ## `drain`'s contract -/

/-- **The dispatch's run's precondition**: `SinkAdmissible`'s, the regions' words, the window holding `Call.final`, the
heap off the regions and the window. -/
def Call.dpPre (c : Call) (ev tb : BitVec 64) (d : DataMem) : Prop :=
  c.preS d ∧ ((c.dpArgs ev tb).E d ∧ c.WinAt c.final d) ∧
    ∀ p, ProverAsm.Statement.Commit.X64.HeapAt c.H d p → ¬ c.dpX ev tb p

omit [Host] in
/-- Fusing rows, the job's tasks are the window's blocks of `2^kL` rows. -/
theorem Call.dp_nEq (hfr : c.plan.fusesRows = true) : c.a.windowRows / 2 ^ c.kL = c.dpN := by rw [c.kL_fuses hfr]

/-- With a sink the job's bytes hold the sink's. -/
theorem Call.dp_bytesJ (hfr : c.plan.fusesRows = true) (ev tb : BitVec 64) {p : BitVec 64} (hJ : c.J p) :
    (c.dpArgs ev tb).bytes c.J p :=
  .inr ⟨by show c.dpSink.isSome = true; rw [c.dpSink_of_fuses hfr]; rfl, hJ⟩

/-- **`ReadySteps` for the deep job on the linearizable route**: from the sink's (`HoLinOk`), the guard kept along the
run: a step writes only its footprint (the sink's bytes) and the blocks it allocates (in `Fresh`), and it keeps the
sink's invariant, which fixes the sink's bytes among the job's regions; the heap grows only into `Fresh`. -/
theorem Call.dp_readySteps (h : Pre c) (hfr : c.plan.fusesRows = true) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p)
    {ev tb : BitVec 64} (htab : c.DpTab ev tb) (hok : c.TabOk ev tb) {x : HoLinW} (hx : c.HoLinOk x) :
    ReadySteps (c.dpPre ev tb) c.j.Inv x.l0 (c.dpReadyS ev tb) x.steps (c.dpArgs ev tb).job.tasks := by
  have hrs := hx.hrs
  rw [c.dp_nEq hfr] at hrs
  obtain ⟨Q, h0, hQI, hQs, hR⟩ := HandOver.HoArgs.readySteps_lift_gen
    (E := fun d ↦ (c.dpArgs ev tb).E d ∧ c.WinAt c.final d) (H := c.H) (X := c.dpX ev tb) (Fresh := c.j.Fresh) hrs
    (fun d d' ⟨hE, hw⟩ hag ↦ by
      have hwin : ∀ q, c.dpWin q → d'.get? q = d.get? q := fun q hq ↦
        hag q ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hq⟩
      refine ⟨hE.of_agree (fun p ⟨r, hr, hin⟩ ↦ hag p ⟨r, List.mem_append_left _ hr, hin⟩) fun i hi ↦ ?_, hw.congr hwin⟩
      show (d'.get? (c.a.w + BitVec.ofNat 64 i)).isSome = true
      rw [hwin _ (ProverAsm.Commit.X64.inRange_add _ hi)]
      exact hE.2.2.2.2.2.1 i hi)
    (fun cl _ f hf s hi hi' _ ↦ c.dp_agreeX h hO hWF htab hok hi hi' fun p hp hJ ↦ hx.stepW cl f hf s p fun hw ↦
      hw.elim (fun hw ↦ hJ (hx.hWJ cl p hw)) fun hb ↦ (c.dp_X h hO hWF htab hok hp).2.1 (hx.hB _ p hb))
    (fun cl _ f hf s p hh ↦ hx.stepH cl f hf s p hh) fun p hp ↦ (c.dp_X h hO hWF htab hok hp).2.1
  refine ⟨Q, h0, fun s hq ↦ (hQI s hq).1, hQs, fun cl cl' hc hc' hap f hf s hq hrg ↦
    ⟨hR cl cl' hc hc' hap f hf s hq hrg.1, ?_⟩⟩
  exact hQI _ (hQs cl' hc' f hf s hq)

/-- **`drain`'s contract for the deep job on the linearizable route** (`kit_drain_lin_ok`), for a trampoline
whose code keeps the machine's heap `HeapOk` (`StepsRealizedOk`). -/
theorem Call.dp_drainLin (h : Pre c) (hfr : c.plan.fusesRows = true) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p)
    {ev tb : BitVec 64} (htab : c.DpTab ev tb) (hok : c.TabOk ev tb) {Sd : Nat} (hjob : c.DpJob ev tb Sd)
    (hd : DrainSpecLinearizable c.rt Sd c.cell c.sc.off) {x : HoLinW} (hx : c.HoLinOk x)
    {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd0 : c.DoneAt bs σc lines d) (w0 : Nat) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.T (c.dpArgs ev tb).job c.cell 0 w0 m ∧
        DrainInLin c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell x.L x.O x.steps x.l0 c.j.Same
          (c.dpPre ev tb) c.j.Inv ((c.dpArgs ev tb).bytes c.J) (c.dpReadyS ev tb) c.cellsF c.H c.j.Fresh
          (c.hoBf σc lines d) σc lines m ∧
        StepsRealizedOk c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell x.L x.O x.steps x.l0 c.j.Same
          c.j.Inv ((c.dpArgs ev tb).bytes c.J) (c.dpReadyS ev tb) c.cellsF σc lines c.H m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        (c.hoBf σc lines d) c.rt σc c.T c.sc.tbs c.sc.off lines
        (JobValOld c.T (c.dpArgs ev tb).job.tasks c.hoEff c.j.Same (drainStk Sd) c.cellsF c.sc.tbs c.sc.off c.H)
        m m') :=
  kit_drain_lin_ok hd hx.hu hjob
    (fun d d' hag ↦ h.heapReads d d' fun p hp ↦ hag p (hp.imp_left (c.dp_bytesJ hfr ev tb))) hx.hcf hx.hif
    (c.dp_readySteps h hfr hO hWF htab hok hx) hx.his
    (fun cl d d' hs ⟨hr, hg⟩ ↦ ⟨hx.hrsm cl d d' hs hr, c.dpGuard_same h hO hWF htab hok hx.eff hx.his hs hg⟩)
    ⟨hx.hff.inv, fun cl d d' ⟨hr, hg⟩ hk hso ↦ ⟨hx.hff.ready cl d d' hr hk hso,
      c.dpGuard_free h hO hWF htab hok hx.hff hg hk hso⟩, hx.hff.eff⟩
    hx.hL hx.hO ⟨hx.hlin.1, fun cl n cs ht ι hι d hp ↦ hx.hlin.2 cl n cs ht ι hι d hp.1⟩
    (c.hoBf_drain h hO.fresh hd0 hx.hWJ hx.hB hx.hP) h.cellsGot

/-- **`drain`'s contract for the deep job on the race-free route** (`kit_drain_rf`). -/
theorem Call.dp_drainRF (h : Pre c) (hfr : c.plan.fusesRows = true) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p)
    {ev tb : BitVec 64} (htab : c.DpTab ev tb) (hok : c.TabOk ev tb) {Sd : Nat} (hjob : c.DpJob ev tb Sd)
    (hd : DrainSpecRaceFree c.rt Sd c.cell c.sc.off) {x : HoRFW} (hx : c.HoRFOk x)
    (hHw : HeapIgnores c.H fun p ↦ ∃ cl, x.W cl p) {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd0 : c.DoneAt bs σc lines d) (w0 : Nat) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.T (c.dpArgs ev tb).job c.cell 0 w0 m ∧
        DrainInRF c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.j.Inv ((c.dpArgs ev tb).bytes c.J)
          (c.dpReadyS ev tb) c.H c.j.Fresh (c.hoBf σc lines d) σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        (c.hoBf σc lines d) c.rt σc c.T c.sc.tbs c.sc.off lines
        (JobValOld c.T (c.dpArgs ev tb).job.tasks c.hoEff c.j.Same (drainStk Sd) c.cellsF c.sc.tbs c.sc.off c.H)
        m m') :=
  kit_drain_rf hd hx.hu hjob
    (fun d d' hag ↦ h.heapReads d d' fun p hp ↦ hag p (hp.imp_left (c.dp_bytesJ hfr ev tb)))
    ⟨fun cl d q hq ↦ hx.hcf.1 cl d q fun h ↦ h.elim hq (hx.hBe _ q), hx.hcf.2.1, hx.hcf.2.2⟩ hx.hif
    (fun cl d d' ⟨hr, hg⟩ hk hso ↦ ⟨hx.hrf cl d d' hr hk hso,
      c.dpGuard_wr h hO hWF htab hok hx.hWJ hx.hif hHw hg hk fun q hq ↦ hso q fun ⟨c', _, h⟩ ↦ hq ⟨c', h⟩⟩) hx.his
    (fun cl d d' hs ⟨hr, hg⟩ ↦ ⟨hx.hrsm cl d d' hs hr, c.dpGuard_same h hO hWF htab hok hx.eff hx.his hs hg⟩)
    ⟨hx.hff.inv, fun cl d d' ⟨hr, hg⟩ hk hso ↦ ⟨hx.hff.ready cl d d' hr hk hso,
      c.dpGuard_free h hO hWF htab hok hx.hff hg hk hso⟩, hx.hff.eff⟩
    hx.hrace hx.hat hx.hcom (c.hoBf_drain h hO.fresh hd0 hx.hWJ (fun d p h ↦ (hx.hBe d p h).elim) hx.hP)
    h.cellsGot

end

#guard_axioms Call.dp_jobSpecS
#guard_axioms Call.dp_drainLin
#guard_axioms Call.dp_drainRF

end

end ProverX64V3Clmul.Ntt.Transform
