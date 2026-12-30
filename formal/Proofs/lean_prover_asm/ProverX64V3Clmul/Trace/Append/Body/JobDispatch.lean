module

public import ProverX64V3Clmul.Trace.Append.Body.JobMem
public import ProverX64V3Clmul.Trace.Append.Body.XJobBytes
public import ProverX64V3Clmul.Trace.Append.Body.XRelJoin
public import ProverX64V3Clmul.Trace.Append.Body.PoolFree

/-!
# A table's job at `drain`'s call: where its bytes are, its claims apart, `JobOk` (x86-64)

ONE PROOF FOR EVERY TABLE, its rows of any kind. For the job `L = tLayout tb C hv dp cp` at `POOL`'s test (`JobSt`), with the
resize's and the copy's state (`AState`, `DstOk`) and what the tasks' loop's start and end give (`JobLoop`), and at the view `md` of
the pooled dispatch's call of `drain`:

- `DSrc`: a byte that the table's loop, resize and copy may have taken: the runtime's at the loop's start `σL`, unmapped at `m0`,
  or in a block of the table or the parts. `src_of_fresh`: so is a byte `Fresh` at the resize's start.
- `tsrc_loose`, `src_apart`: such a byte is `Loose` at the entry (`PoolWayNew.since` at `σL`), so none of the pool's bytes, off the call's
  stack, the table's vtable's slot and the threads' read-only words (`EntryOk`); `src_cell`: nor the dispatcher's `WORKER_ID`.
- `src_off`: in a block live at `σ`, such a byte is off the runtime's state and the scratches of the lines `l` (`OffRt`).
- `job_readsWhere`, `job_rowWhere`, `job_jWhere`: a job byte is a frame word (`JobFr`) or in a block live at `σ` and
  `DSrc`.
- `job_rowsApart`, `job_readsOff`, `job_confinedR`, `job_hap`: the rows apart from each other and from `WORKER_ID`, the trampoline's
  reads off both, the claims `Confined` and apart.
- `job_pool`, `job_poolFree`, `job_room`: the `Pool`'s bytes at `POOL`'s test are the loop's start's, so the pool is between two
  dispatches there (`PoolWayFreeNew`), with room for the job's tasks.
- `job_viewJob`: `ClaimRunIn.dispatch`'s `hJ` (`JobOk`, through `Opening.jobOk`) and `hInv` (`AppendInv`, `appendInv_agree`).

The `.drow` tables' (`DrowOpenJob`, `DrowDispatch`), the `SET` table's (`SetDispatchJob`) and the `KECCAK` table's (`KecDispatch`) take
them.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- **A byte that the table's loop, resize and copy may have taken**: the runtime's at the loop's start `σL`, unmapped at
`m0`, or in a block of the table or the parts. -/
@[expose] def DSrc (tb : Tbl) (C : CallG) (m0 : MachineData) (σL : RtState) (q : BitVec 64) : Prop :=
  σL.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions (C.sfBlk tb ++ C.Bp) q

/-- **The job's frame words**: the tasks' (`F + 64`, `F + 72`) and `dst`'s, the environment's and the rest (`F + 96` to `F + 152`). -/
@[expose] def JobFr (F q : BitVec 64) : Prop := InRange (slot F 64) 16 q ∨ InRange (slot F 96) 56 q

/-- They are in the frame's words from `F + 64` to `F + 152`. -/
theorem JobFr.wide {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hq : JobFr F q) : InRange (slot F 64) 88 q := by
  have hh := hF.hi
  have e64 := hF.slot_toNat (o := 64) (by omega)
  have e96 := hF.slot_toNat (o := 96) (by omega)
  unfold JobFr at hq
  rw [Sym.inRange_iff (by omega), Sym.inRange_iff (by omega)] at hq
  rw [Sym.inRange_iff (by omega)]
  omega

/-- They are in the frame's words from `F + 56` to `F + 152`. -/
theorem JobFr.wide56 {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hq : JobFr F q) : InRange (slot F 56) 96 q := by
  have hh := hF.hi
  have e64 := hF.slot_toNat (o := 64) (by omega)
  have e56 := hF.slot_toNat (o := 56) (by omega)
  have hq := hq.wide hF
  rw [Sym.inRange_iff (by omega)] at hq ⊢
  omega

/-- The rows below the job's end, which its claims write. -/
@[expose] def KRows (k : RowKind) (L : AppendLayout) (q : BitVec 64) : Prop :=
  ∃ i, L.pos 0 ≤ i ∧ i < L.pos L.n ∧ rowReg k L.chunkPtr i q

/-- **What a job's proofs take of its tasks' loop**: the loop from `m0` and `σL` (`LoopRt`), what the table's resize needs there
(`TabGap`), and with two threads or more `PoolWayNew` there for the lines `l`, none of them a block of the table or a later one. -/
structure JobLoop [Host] (tb : Tbl) (K : BitVec 64 → Prop) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σT : RtState)
    (dT : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat) : Prop where
  loop : LoopRt rt S m0 σL m0.dmem C.F (PartsBytes tb.H (C.Q tb)) (fun _ ↦ False) [] σT hv dT
  gap : TabGap tb S C m m0 σL K
  way : 2 ≤ C.T → PoolWayNew rt C m σL l m0.dmem ∧ LinesOff C l tb

theorem TLoopEndAt.jobLoop [Host] {tb : Tbl} {K : BitVec 64 → Prop} {rt : Runtime} {S : Nat} {C : CallG} {m : MachineData}
    {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv l) : JobLoop tb K rt S C m σT dT m0 σL hv l :=
  ⟨hE.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- A row's bytes. -/
theorem kind_size (k : RowKind) : k.size = 16 ∨ k.size = 24 ∨ k.size = 176 := by cases k <;> decide

/-- **A job's inline loop's context** (`tabCtxK`), its rows of the table's kind. -/
theorem jobCtx [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {tb : Tbl} (h : AppendCallPre rt S Sw Sd C m)
    {hv : VecHdr} {dp : BitVec 64} {cp : Nat → BitVec 64} {σ : RtState} {md : MachineData} (J : JobSt S C m tb hv dp cp σ md) :
    KCtx tb.kind (tLayout tb C hv dp cp) C.F md :=
  tabCtxK rfl (by cases tb.kind <;> decide) (by cases tb.kind <;> decide) h J

section
variable [Host] {tb : Tbl} {K : BitVec 64 → Prop} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  {σT σ σL : RtState} {d0 dJ : DataMem}
  {m0 : MachineData} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {l : Nat → BitVec 64 × Nat}

/-- **A byte `Fresh` at the table's resize's start is `DSrc`** (`LoopRt.ownL`, `LoopRt.none_entry`, the old buffer). -/
theorem src_of_fresh (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l) {q : BitVec 64}
    (hq : (tblCtx C tb σT d0).Fresh q) :
    DSrc tb C m0 σL q := by
  rcases hq with ho | hn | ⟨b, hb, hin⟩
  · exact (hE.loop.ownL q ho).elim .inl fun h ↦ .inr (.inl h)
  · have hn' : (d0.get? q).isNone := hn
    exact (hE.loop.none_entry hn').elim .inl fun h ↦ .inr (.inl h)
  · exact .inr (.inr ⟨b, List.mem_append_left _ (CallG.buf_sfBlk hb), hin⟩)

/-- **A `DSrc` byte is `Loose` at the entry**: `PoolWayNew.since` at `σL`, `m0`. -/
theorem tsrc_loose (hT : 2 ≤ C.T) (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l) {q : BitVec 64}
    (hq : DSrc tb C m0 σL q) :
    Loose C.σ C.T C.lines C.regs m.dmem q := by
  have w0 : PoolWayNew rt C m σL l m0.dmem := (hE.way hT).1
  rcases hq with ho | hn | ⟨b, hb, hin⟩
  · exact w0.since.own q ho
  · refine Classical.byContradiction fun hL ↦ ?_
    cases e : m.dmem.get? q with
    | none => exact hL (.inl (.inr (.inl (by rw [e]; rfl))))
    | some v => exact isSome_not_isNone (w0.since.kept q hL (by rw [e]; rfl)) hn
  · refine .inr ⟨b, ?_, hin⟩
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks hb)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb))

/-- **A byte `Loose` at the entry is none of the pool's bytes**, off the call's stack, the vtable's slot and the threads'
read-only words (`EntryOk`). -/
theorem src_apart (tb : Tbl) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64}
    (hq : Loose C.σ C.T C.lines C.regs m.dmem q) :
    ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧ ¬ scratchRet m (S + 224) q ∧
      ¬ InRange (Tbl.vt tb + BitVec.ofNat 64 vtableCall) 8 q ∧ ¬ ThreadRo q := by
  have hP := h.toAppendCallPre
  have E := h.entry hT tb
  have kinds : ∀ {X : Prop}, (C.σ.own q → X) → ((m.dmem.get? q).isNone → X) →
      (∀ w < C.T, InRange (lineBlock (C.lines w)).1 (lineBlock (C.lines w)).2 q → X) →
      (∀ r ∈ C.regs, InRange r.1 r.2 q → X) → X := fun ho hn hl hr ↦ by
    rcases hq with (h1 | h1 | ⟨w, hw, h1⟩) | ⟨r, hr', h1⟩
    · exact ho h1
    · exact hn h1
    · exact hl w hw h1
    · exact hr r hr' h1
  refine ⟨fun hp ↦ ?_, fun hs ↦ ?_, fun hv ↦ ?_, fun ht ↦ ?_⟩
  · have h' := E.shared.2.2.2.1 q hp
    exact kinds h'.2.1 (isSome_not_isNone (E.poolBytes_mapped hT hp))
      (fun w hw h1 ↦ h'.2.2.2 ⟨_, List.mem_append_left _
        (List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_of_mem _ List.mem_cons_self⟩), h1⟩)
      fun r hr h1 ↦ h'.2.2.2 ⟨r, List.mem_append_right _ hr, h1⟩
  · exact kinds (hP.pre.2.2.2.1 q hs) (isSome_not_isNone (BarFix.mapped hP.pre.1.2.2 hs))
      (fun w hw h1 ↦ E.scr q ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩ hs)
      fun r hr h1 ↦ (E.given q ⟨r, hr, h1⟩).1 hs
  · obtain ⟨h1, h2, -, h4⟩ := E.vt q hv
    exact kinds h2 (isSome_not_isNone h1)
      (fun w hw h1' ↦ h4 ⟨_, List.mem_append_left _
        (List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_of_mem _ List.mem_cons_self⟩), h1'⟩)
      fun r hr h1' ↦ h4 ⟨r, List.mem_append_right _ hr, h1'⟩
  · have h' := E.shared.2.2.2.2.1 hT q ht
    exact kinds h'.2.1 (isSome_not_isNone ((E.shared.2.2.2.2.2 hT).1 q (.inr ht)))
      (fun w hw h1 ↦ h'.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩)
      fun r hr h1 ↦ List.not_mem_nil (h'.2.2.2.2 r hr h1)

/-- A block of the table is live at the loop's start (`TabGap`). -/
theorem tabBlk_liveL (g : TabGap tb S C m m0 σL K)
    {b : BitVec 64 × Nat} (hb : b ∈ C.sfBlk tb) : b ∈ σL.live := by
  have hb' : b ∈ (C.hc0 tb).block 24 ++ (List.range (C.c0 tb)).map fun c ↦ (C.cp0 tb c, tb.cb) := hb
  rcases List.mem_append.mp hb' with hb' | hb'
  · exact g.bufLive b hb'
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb'
    exact g.chunks c (List.mem_range.mp hc)

/-- **A `DSrc` byte in a block live at `σ` is off the runtime's state and the scratches of the lines `l`** (`OffRt`). -/
theorem src_off (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hlo : LinesOff C l tb) {d : DataMem} (hrt : RtAt rt σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {q : BitVec 64} (hin : InRange b.1 b.2 q) (hq : DSrc tb C m0 σL q) : OffRt σ C.T C.tbs C.off l q := by
  have hP := h.toAppendCallPre
  have hl := hE.loop
  have g := hE.gap
  have w0 : PoolWayNew rt C m σL l m0.dmem := (hE.way hT).1
  have mb : ∀ {b' : BitVec 64 × Nat}, b' ∈ C.sfBlk tb ++ C.Bp → b' ∈ C.sfBlks ++ C.Bp := fun hb' ↦
    (List.mem_append.mp hb').elim (fun h1 ↦ List.mem_append_left _ (CallG.mem_sfBlks h1)) (List.mem_append_right _)
  refine ⟨fun ho ↦ ?_, GotApart.mono (hrt.2.2.2.1 _ hb) fun p hp ↦ by rw [eq_of_inRange_one hp]; exact hin,
    fun i hi hs ↦ ?_⟩
  · have := hrt.2.1.1 _ hb _ hin
    rw [addr_of_sub'] at this
    exact this ho
  · have t := w0.tls i hi
    rcases hs with hs | hs
    · obtain ⟨-, -, h3, -⟩ := hP.fixed q (.inr ⟨hT, i, hi, hs⟩)
      rcases hq with ho | hn | ⟨b', hb', hin'⟩
      · exact (t.2.2.2.1 q hs).1 ho
      · exact isSome_not_isNone (BarFix.mapped t.1.2.2.2.2.2.2.2.2.1 hs) hn
      · exact h3 ⟨b', hP.blk_live (mb hb'), hin'⟩
    · have hp : 0 < (l i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
        simp only [lineBlock, lineBytes, InRange, h0] at hs
        omega
      have hL := t.2.1 hp
      have hq0 : InLive σL q := ⟨_, hL, hs⟩
      rcases hq with ho | hn | ⟨b', hb', hin'⟩
      · exact InLive.not_own hl.laL hq0 ho
      · exact isSome_not_isNone (InLive.mapped hl.laL hq0) hn
      · rcases List.mem_append.mp hb' with hb' | hb'
        · exact inRange_live_apart hl.laL (tabBlk_liveL g hb') hL
            (fun e ↦ (hlo i hi hp).1 tb (Nat.le_refl _) (e ▸ hb')) hin' hs
        · exact inRange_live_apart hl.laL (g.parts b' hb').1 hL (fun e ↦ (hlo i hi hp).2 (e ▸ hb')) hin' hs

/-- **Where the trampoline's reads are** at `POOL`'s test (`JobSt` there): the frame's words (`JobFr`), or
a block live at `σ` whose bytes are `DSrc`. -/
theorem job_readsWhere (h : AppendCallPre rt S Sw Sd C m)
    (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hD : DstOk (tblCtx C tb σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m tb hv dp cp σ md)
    {q : BitVec 64} (hq : (tLayout tb C hv dp cp).Reads tb.kind q) :
    JobFr C.F q ∨ (InLive σ q ∧ DSrc tb C m0 σL q) := by
  have hF : FrameFit S C.F := h.frameFit
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  have fr : ∀ {o : Nat}, o + 8 ≤ 152 → (64 ≤ o ∧ o + 8 ≤ 80 ∨ 96 ≤ o) → InRange (slot C.F o) 8 q → JobFr C.F q := fun {o} h1 h2 hq ↦ by
    have hh := hF.hi
    have e64 := hF.slot_toNat (o := 64) (by omega)
    have e96 := hF.slot_toNat (o := 96) (by omega)
    have eo := hF.slot_toNat (o := o) (by omega)
    rw [Sym.inRange_iff (by omega)] at hq
    unfold JobFr
    rw [Sym.inRange_iff (by omega), Sym.inRange_iff (by omega)]
    omega
  -- A parts' block's byte: live at `σ`, in a block of `Bp`.
  have bp : ∀ {b : BitVec 64 × Nat} {a : BitVec 64} {n : Nat}, b ∈ C.Bp → InBlock b a n → InRange a n q →
      InLive σ q ∧ DSrc tb C m0 σL q :=
    fun {b a n} hb hB hin ↦ by
      have hl0 := (h.live b (List.mem_append_right _ hb)).1
      have hin' := inBlock_inRange hB (hla0.2.2 _ hl0).2.1 hin
      exact ⟨(J.parts b hb q hin').2, .inr (.inr ⟨b, List.mem_append_right _ hb, hin'⟩)⟩
  rcases hq with ⟨a, ha, hqa⟩ | ⟨t, ht, hq | hq⟩
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨c, hc, rfl⟩ | ⟨t, ht, ha⟩
    · exact .inl (fr (o := 96) (by omega) (by omega) hqa)
    · exact .inl (fr (o := 136) (by omega) (by omega) hqa)
    · refine .inl (fr (o := 144) (by omega) (by omega) ?_)
      have e : slot C.F 136 + 8#64 = slot C.F 144 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 64) (by omega) (by omega) ?_)
      have e : slot C.F 56 + 8#64 = slot C.F 64 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 72) (by omega) (by omega) ?_)
      have e : slot C.F 56 + 16#64 = slot C.F 72 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 112) (by omega) (by omega) ?_)
      have e : slot C.F 104 + 8#64 = slot C.F 112 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 120) (by omega) (by omega) ?_)
      have e : slot C.F 104 + 16#64 = slot C.F 120 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · -- `dst`'s chunk pointers: `dst`'s live block, `Fresh` at the resize's start.
      have hc' : c < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) := hc
      have hl := J.dlive (by omega)
      have hnw := (J.la.2.2 _ hl).2.1
      have h63 := (J.la.2.2 _ hl).2.2.2.1
      unfold NoWrap at hnw
      have hin : InRange dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) q :=
        inRange_of_add hqa (by omega) (by omega)
      exact .inr ⟨⟨_, hl, hin⟩, src_of_fresh hE (hD.fresh q hin)⟩
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q tb).task_of_lt ht
      have hidx := (C.Q tb).idx_lt_count hp hc
      have hcap : hv.cap.toNat ≠ 0 := by have := J.le; omega
      have hcap' : hv.cap ≠ 0 := fun e ↦ hcap (by rw [e]; rfl)
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hcap', ↓reduceIte, List.mem_singleton]
      obtain ⟨hl, -, hnw⟩ := J.tlive _ hmem
      have hlt := J.le
      have h63 := J.cap
      unfold NoWrap at hnw
      have task : ∀ {o : Nat}, o + 8 ≤ 32 → InRange (hv.ptr + BitVec.ofNat 64 (32 * (C.Q tb).idx p c + o)) 8 q →
          InLive σ q ∧ DSrc tb C m0 σL q := fun {o} ho hin ↦ by
        have hin' : InRange hv.ptr (32 * hv.cap.toNat) q := inRange_of_add hin (by omega) (by omega)
        exact ⟨⟨_, hl, hin'⟩, (hE.loop.freshT q ⟨_, hmem, hin'⟩).elim .inl fun hn ↦ .inr (.inl hn)⟩
      have te : ∀ {o : Nat}, (tLayout tb C hv dp cp).te ((C.Q tb).idx p c) + BitVec.ofNat 64 o =
          hv.ptr + BitVec.ofNat 64 (32 * (C.Q tb).idx p c + o) := by
        intro o
        show hv.ptr + BitVec.ofNat 64 (32 * (C.Q tb).idx p c) + BitVec.ofNat 64 o = _
        rw [add_ofNat_add_ofNat]
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr (task (o := 0) (by omega) (by rw [Nat.add_zero]; exact hqa))
      · exact .inr (task (o := 8) (by omega) (by rw [← te]; exact hqa))
      · exact .inr (task (o := 16) (by omega) (by rw [← te]; exact hqa))
      · exact .inr (task (o := 24) (by omega) (by rw [← te]; exact hqa))
      · obtain ⟨b, hb, hB⟩ := h.vecB tb p hp c hc
        have hqa' : InRange ((C.Q tb).vec p c + 8#64) 8 q := by simp only [tLayout, htk] at hqa; exact hqa
        exact .inr (bp hb hB (inRange_le hqa' (by omega)))
      · obtain ⟨b, hb, hB⟩ := h.vecB tb p hp c hc
        have hqa' : InRange ((C.Q tb).vec p c + 16#64) 8 q := by simp only [tLayout, htk] at hqa; exact hqa
        have hB' : InBlock b ((C.Q tb).vec p c + 8#64) 16 := hB
        unfold InBlock at hB'
        have hnw0 := (hla0.2.2 _ (h.live b (List.mem_append_right _ hb)).1).2.1
        unfold NoWrap at hnw0
        refine .inr (bp hb hB (inRange_of_add (o := 8) (n := 8) (N := 16) ?_ (by omega) (by omega)))
        have e : (C.Q tb).vec p c + 16#64 = (C.Q tb).vec p c + 8#64 + BitVec.ofNat 64 8 := by bv_omega
        rw [← e]; exact hqa'
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q tb).task_of_lt ht
    obtain ⟨b, hb, hB⟩ := h.srcB tb p hp c hc
    have hq' : InRange (C.src tb p c) (tb.kind.size * C.cl tb p c) q := by
      simp only [tLayout, htk, (C.Q tb).tlen_idx hp hc] at hq
      exact hq
    exact .inr (bp hb hB hq')
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q tb).task_of_lt ht
    obtain ⟨b, hb, hB⟩ := h.offsB tb p hp c hc
    have hq' : InRange (C.op p) (4 * C.ol p) q := by simp only [tLayout, htk] at hq; exact hq
    exact .inr (bp hb hB hq')

/-- **Where a row is** at `POOL`'s test: in a chunk, a block live at `σ` whose bytes are `DSrc` (an old chunk is a block of
the table; a new one is in the old buffer or `Fresh` at the resize's start). -/
theorem job_rowWhere (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m K (tblCtx C tb σT d0) σ hc cp (chunksOf (tblCtx C tb σT d0).E)
      (chunksOf (tblCtx C tb σT d0).E) dJ)
    {md : MachineData} (J : JobSt S C m tb hv dp cp σ md) {i : Nat}
    (hi : i < (tLayout tb C hv dp cp).pos (tLayout tb C hv dp cp).n) {q : BitVec 64} (hq : rowReg tb.kind cp i q) :
    InLive σ q ∧ DSrc tb C m0 σL q := by
  have hposn := (C.Q tb).tpos_idx0 (C.start tb) _ (Nat.le_refl _)
  have hi' : i < (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) := hi
  have hcN : i / 16384 < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) := by
    rw [hposn] at hi'
    unfold chunksOf
    omega
  have hcb : tb.cb = tb.kind.size * 16384 := tb.cb_kind
  have hl : (cp (i / 16384), tb.cb) ∈ σ.live := J.chunks _ hcN
  have hw := (J.la.2.2 _ hl).2.1
  have hin : InRange (cp (i / 16384)) tb.cb q := by
    rw [hcb] at hw ⊢
    exact inBlock_inRange (row_inBlock tb.kind cp i hw) hw hq
  refine ⟨⟨_, hl, hin⟩, ?_⟩
  by_cases hc0 : i / 16384 < C.c0 tb
  · have e : cp (i / 16384) = C.cp0 tb (i / 16384) := hA.old _ hc0
    rw [e] at hin
    exact .inr (.inr ⟨(C.cp0 tb (i / 16384), tb.cb), List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hc0, rfl⟩)), hin⟩)
  · by_cases hbT : (cp (i / 16384), tb.cb) ∈ σT.live
    · obtain ⟨b, hb, hin'⟩ := hA.new _ (by show C.c0 tb ≤ _; omega) hcN q hin ⟨_, hbT, hin⟩
      exact .inr (.inr ⟨b, List.mem_append_left _ (CallG.buf_sfBlk hb), hin'⟩)
    · exact src_of_fresh hE (hA.growR _ hl hbT q hin)

/-- **Where a job byte is** at `POOL`'s test: a frame word, or in a block live at `σ` whose bytes are `DSrc`. -/
theorem job_jWhere (h : AppendCallPre rt S Sw Sd C m) (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m K (tblCtx C tb σT d0) σ hc cp (chunksOf (tblCtx C tb σT d0).E)
      (chunksOf (tblCtx C tb σT d0).E) dJ)
    (hD : DstOk (tblCtx C tb σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m tb hv dp cp σ md)
    {q : BitVec 64} (hq : (tLayout tb C hv dp cp).J tb.kind q) :
    JobFr C.F q ∨ (InLive σ q ∧ DSrc tb C m0 σL q) := by
  rcases hq with hq | ⟨i, -, hi, hr⟩
  · exact job_readsWhere h hE hD J hq
  · exact .inr (job_rowWhere hE hA J hi hr)

end

section
variable [Host] {tb : Tbl} {K : BitVec 64 → Prop} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  {σT σ σL : RtState} {d0 dJ : DataMem}
  {m0 : MachineData} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {l : Nat → BitVec 64 × Nat}

/-- **The dispatcher's `WORKER_ID` is no `DSrc` byte**: such a byte is `Loose` at the entry, so none of the dispatch's reads. -/
theorem src_cell (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    {q : BitVec 64} (hc : InRange C.cell 8 q) (hq : DSrc tb C m0 σL q) : False :=
  (src_apart tb h hT (tsrc_loose hT hE hq)).1 (.inl (.inr (.inr (.inr (.inl hc)))))

/-- **The `Pool`'s bytes at `POOL`'s test are the tasks' loop's start's**, mapped there and not `Loose` at the entry: the loop, the
resize and the job's head write the call's stack, `IN_TASK`, the table's header and bytes `Loose` at the entry. `W`: what the job's head
writes, in the frame. -/
theorem job_pool {W : BitVec 64 → Prop} (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l) (hW : ∀ q, W q → low C.F S q) {md : MachineData}
    (r : JobMem tb K W rt S C m σT d0 σ hc cp dp dJ md) :
    ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → md.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧
      ¬ low C.F S q ∧ ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have w0 := (hE.way hT).1
  intro q hq
  have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl ⟨hT, .inl hq⟩)
  have nL : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := fun hL ↦ (src_apart tb h hT hL).1 hpb
  have hlo : ¬ low C.F S q := fun hl' ↦ (E.shared.2.2.2.1 q hpb).1 (hP.low_scr hl')
  have hm0 : (m0.dmem.get? q).isSome := w0.since.kept q nL (E.poolBytes_mapped hT hpb)
  have hoL : ¬ σL.own q := fun ho ↦ nL (w0.since.own q ho)
  have eT : d0.get? q = m0.dmem.get? q :=
    hE.loop.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim hoL (isSome_not_isNone hm0)
  have nF : ¬ (tblCtx C tb σT d0).Fresh q := fun hf ↦ nL (tsrc_loose hT hE (src_of_fresh hE hf))
  have eJ : dJ.get? q = d0.get? q := r.a.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim (fun hh ↦ ?_) nF
  · refine ⟨(r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (hW q h')) fun h' ↦ h'.elim (fun h' ↦ hlo (callSt_low hP.frameFit h'))
      fun hi ↦ nL (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hi⟩)).trans (eJ.trans eT), hm0, hlo, nL⟩
  · have hw' : InRange (C.sf + BitVec.ofNat 64 tb.H) 24 q := hh
    exact nL (.inr ⟨_, List.mem_cons_self, Tbl.hdr_rows hP.sfNw tb (inRange_le hw' (by omega))⟩)

/-- **The pool between two dispatches at `POOL`'s test** (`PoolWayFreeNew`), from the same at the tasks' loop's start and `PoolWayNew` for the
job's runtime. -/
theorem job_poolFree {W : BitVec 64 → Prop} (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l) (hW : ∀ q, W q → low C.F S q) {md : MachineData}
    (r : JobMem tb K W rt S C m σT d0 σ hc cp dp dJ md) (wf : PoolWayFreeNew rt C m σL l m0.dmem)
    (w : PoolWayNew rt C m σ l md.dmem) : PoolWayFreeNew rt C m σ l md.dmem :=
  wf.keep w fun q hq ↦ (job_pool h hT hE hW r q hq).1

/-- **The counter's room for a job's tasks**: at most `2 ^ 58` tasks (the tasks' `Vec`), fewer than `2 ^ 61` workers. -/
theorem job_room (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hle : (C.Q tb).idx (C.Q tb).P 0 ≤ hv.cap.toNat) : CounterRoom C.T ((C.Q tb).idx (C.Q tb).P 0) 0 := by
  have h2 := hE.loop.cap
  have h3 : 24 * C.T < 2 ^ 64 := mul24_lt (by
    have := (PoolAt.array (h.pool hT).pool).2; unfold NoWrap workerBytes at this; omega)
  refine ⟨Nat.zero_le _, ?_⟩
  simp only [Nat.max_def]
  split <;> omega

/-- **The job's rows are apart** (`RowsApart`): from each other (one chunk's rows by their offsets, distinct chunks by the
resize's `sep`) and from the dispatcher's `WORKER_ID` (`src_cell`). -/
theorem job_rowsApart (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m K (tblCtx C tb σT d0) σ hc cp (chunksOf (tblCtx C tb σT d0).E)
      (chunksOf (tblCtx C tb σT d0).E) dJ)
    {md : MachineData} (J : JobSt S C m tb hv dp cp σ md) :
    RowsApart tb.kind cp ((C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0)) C.cell := by
  have hla : LiveApart σ md.dmem := J.la
  have hposn := (C.Q tb).tpos_idx0 (C.start tb) _ (Nat.le_refl _)
  have hcN : ∀ {i}, i < (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) →
      i / 16384 < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) := fun {i} hi ↦ by
    rw [hposn] at hi
    unfold chunksOf
    omega
  have hcb : tb.cb = tb.kind.size * 16384 := tb.cb_kind
  have hlive : ∀ {i}, i < (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) →
      (cp (i / 16384), tb.cb) ∈ σ.live := fun hi ↦ J.chunks _ (hcN hi)
  -- A row's byte, as a number: in its chunk, at its offset.
  have rowNat : ∀ {i} {q : BitVec 64}, i < (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) →
      rowReg tb.kind cp i q → (cp (i / 16384)).toNat + tb.kind.size * (i % 16384) ≤ q.toNat ∧
        q.toNat < (cp (i / 16384)).toNat + tb.kind.size * (i % 16384) + tb.kind.size ∧ InRange (cp (i / 16384)) tb.cb q := by
    intro i q hi hq
    have hw := (hla.2.2 _ (hlive hi)).2.1
    have hin : InRange (cp (i / 16384)) tb.cb q := by
      rw [hcb] at hw ⊢
      exact inBlock_inRange (row_inBlock tb.kind cp i hw) hw hq
    have hw' : (cp (i / 16384)).toNat + tb.kind.size * 16384 ≤ 2 ^ 64 := by rw [hcb] at hw; exact hw
    have hlt : i % 16384 < 16384 := Nat.mod_lt _ (by decide)
    have hs := kind_size tb.kind
    have e : (rowAddr tb.kind cp i).toNat = (cp (i / 16384)).toNat + tb.kind.size * (i % 16384) := by
      simp only [rowAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
      rcases hs with hs | hs | hs <;> rw [hs] at hw' ⊢ <;> omega
    have hq' : InRange (rowAddr tb.kind cp i) tb.kind.size q := hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; rcases hs with hs | hs | hs <;> rw [hs] at hw' ⊢ <;> omega), e] at hq'
    exact ⟨hq'.1, hq'.2, hin⟩
  refine ⟨fun i i' hi hi' hne q hq hq' ↦ ?_, fun i hi j hj hq ↦ ?_⟩
  · obtain ⟨a1, a2, a3⟩ := rowNat hi hq
    obtain ⟨b1, b2, b3⟩ := rowNat hi' hq'
    by_cases hcc : i / 16384 = i' / 16384
    · rw [← hcc] at b1 b2
      have : i % 16384 = i' % 16384 := by
        rcases kind_size tb.kind with hs | hs | hs <;> rw [hs] at a1 a2 b1 b2 <;> omega
      exact hne (by rw [← Nat.div_add_mod i 16384, ← Nat.div_add_mod i' 16384, hcc, this])
    · exact (hA.sep _ (hcN hi) q a3).2 _ (hcN hi') (Ne.symm hcc) b3
  · exact src_cell h hT hE (inRange_off0 hj (by decide)) (job_rowWhere hE hA J hi hq).2

/-- **The trampoline's reads are off the rows and the dispatcher's `WORKER_ID`**: a frame word (no cell, a fixed byte, is
`low`) or a `DSrc` byte (`src_cell`). -/
theorem job_readsOff (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hD : DstOk (tblCtx C tb σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m tb hv dp cp σ md)
    {q : BitVec 64} (hq : (tLayout tb C hv dp cp).Reads tb.kind q) :
    (∀ i, (tLayout tb C hv dp cp).pos 0 ≤ i → i < (tLayout tb C hv dp cp).pos (tLayout tb C hv dp cp).n →
      ¬ rowReg tb.kind cp i q) ∧ ¬ InRange C.cell 8 q := by
  have hP := h.toAppendCallPre
  refine ⟨fun i h0 hi ↦ (jobCtx hP J).inv.apart q hq i h0 hi, fun hc ↦ ?_⟩
  rcases job_readsWhere hP hE hD J hq with hf | ⟨-, hm⟩
  · exact (hP.fixed q (.inl (.inr (.inr (.inr (.inl hc)))))).2.2.2.1 (frame_scr' hP (hf.wide hP.frameFit))
  · exact src_cell h hT hE hc hm

/-- **The job's claims are confined** to their tasks' rows and the trampoline's reads, none of them the dispatcher's
`WORKER_ID` (`XHead.confinedR` for the table). -/
theorem job_confinedR (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m K (tblCtx C tb σT d0) σ hc cp (chunksOf (tblCtx C tb σT d0).E)
      (chunksOf (tblCtx C tb σT d0).E) dJ)
    (hD : DstOk (tblCtx C tb σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m tb hv dp cp σ md) :
    Confined (appendEff tb.kind cp (C.bytes tb) (tLayout tb C hv dp cp).pos (tLayout tb C hv dp cp).len
        (tLayout tb C hv dp cp).n)
      (appendW tb.kind cp (tLayout tb C hv dp cp).pos (tLayout tb C hv dp cp).len (tLayout tb C hv dp cp).n)
      (fun _ ↦ (tLayout tb C hv dp cp).Reads tb.kind) C.cell := by
  obtain ⟨c1, c2, c3⟩ := regions_confined
    (((rows_taskRegions (job_rowsApart h hT hE hA J) (C.bytes tb)).ranges
      (jobCtx h.toAppendCallPre J).hc.disjoint) (tLayout tb C hv dp cp).n)
  exact ⟨c1, fun c d d' hdd p hw ↦ c2 c d d' (fun p hp ↦ hdd p (hp.elim False.elim .inr)) p hw,
    fun c i hi ↦ ⟨(c3 c i hi).1, fun hR ↦ (job_readsOff h hT hE hD J hR).2 (inRange_off0 hi (by decide))⟩⟩

/-- **`hap` for the job**: claims on ranges apart do not race (`XHead.hap` for the table). -/
theorem job_hap (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m K (tblCtx C tb σT d0) σ hc cp (chunksOf (tblCtx C tb σT d0).E)
      (chunksOf (tblCtx C tb σT d0).E) dJ)
    (hD : DstOk (tblCtx C tb σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m tb hv dp cp σ md) :
    ∀ c c', ClaimOf C.T (tLayout tb C hv dp cp).n c → ClaimOf C.T (tLayout tb C hv dp cp).n c' → RangesApart c c' →
      ∀ q, appendW tb.kind cp (tLayout tb C hv dp cp).pos (tLayout tb C hv dp cp).len (tLayout tb C hv dp cp).n c q →
        ¬ appendW tb.kind cp (tLayout tb C hv dp cp).pos (tLayout tb C hv dp cp).len (tLayout tb C hv dp cp).n c' q ∧
          ¬ (tLayout tb C hv dp cp).Reads tb.kind q := by
  have X := jobCtx h.toAppendCallPre J
  intro c c' _ _ hra q hw
  have ht := (rows_taskRegions (job_rowsApart h hT hE hA J) (C.bytes tb)).ranges X.hc.disjoint (tLayout tb C hv dp cp).n
  obtain ⟨t, h1, h2, htn, hr⟩ := hw
  refine ⟨fun ⟨t', h1', h2', htn', hr'⟩ ↦ ht.disjoint t t' htn htn' (fun e ↦ ?_) q hr hr', fun hR ↦ ?_⟩
  · subst e
    unfold RangesApart at hra
    omega
  · obtain ⟨e, he1, -, hen, hrr⟩ := hr
    exact (job_readsOff h hT hE hD J hR).1 e ((X.hc.pos_zero_le t).trans he1) hen hrr

end

/-- **The job at `drain`'s call**: `ClaimRunIn.dispatch`'s `hJ` and `hInv` for `L = tLayout tb C hv dp cp`,
`R c = L.Reads`, `W c = appendW`, at the view `md` of the pooled dispatch's call, the opening's `priv` none: from the job at `POOL`'s
test (`JobSt`), the tasks' loop (`JobLoop`), and the view (`hK`, `hag`, `hrsp`). -/
theorem job_viewJob [Host] {tb : Tbl} {K : BitVec 64 → Prop} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
    (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : JobLoop tb K rt S C m σT d0 m0 σL hv l)
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}
    (hA : AState rt S m K (tblCtx C tb σT d0) σ hc cp (chunksOf (tblCtx C tb σT d0).E) (chunksOf (tblCtx C tb σT d0).E) dJ)
    (hD : DstOk (tblCtx C tb σT d0) σ hc cp dp dJ) {st : MachineState} (J : JobSt S C m tb hv dp cp σ st.data)
    {md : MachineData} (hK : Kept st.data.dmem md.dmem)
    (hag : ∀ q, ¬ PoolMem C.p C.wp C.T m.dmem q → (¬ low C.F S q ∨ JobFr C.F q) →
      md.dmem.get? q = st.data.dmem.get? q)
    (hrsp : rspOf md = C.F - 8#64)
    {data : BitVec 64} {o : MachineState} {out : Int64} {J₀ I stop : MachineState → Prop} {sl : BitVec 64 → Prop}
    (O : Opening rt S Sd C tb data (tLayout tb C hv dp cp).n m σ l o md sl (fun _ ↦ False) out J₀ I stop) :
    (∀ stk mem, JobOk (dispOf rt Sd C.T C.tbs C.off (appendJob tb.kind data (Tbl.vt tb) (tLayout tb C hv dp cp).n) C.cell σ
      l 0 md sl (fun _ ↦ False) stop stk mem) ((tLayout tb C hv dp cp).J tb.kind) (fun _ ↦ (tLayout tb C hv dp cp).Reads tb.kind)
      (appendW tb.kind cp (tLayout tb C hv dp cp).pos (tLayout tb C hv dp cp).len (tLayout tb C hv dp cp).n)) ∧
    ∀ c d, ClaimOf C.T (tLayout tb C hv dp cp).n c →
      (∀ q, (tLayout tb C hv dp cp).Reads tb.kind q ∨
        appendW tb.kind cp (tLayout tb C hv dp cp).pos (tLayout tb C hv dp cp).len (tLayout tb C hv dp cp).n c q →
          d.get? q = md.dmem.get? q) →
      (∀ q, (tLayout tb C hv dp cp).J tb.kind q → (d.get? q).isSome) → AppendInv tb.kind (tLayout tb C hv dp cp) d := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hlo := (hE.way hT).2
  have X := jobCtx hP J
  have hw := fun {q} (hq : (tLayout tb C hv dp cp).J tb.kind q) ↦ job_jWhere hP hE hA hD J hq
  have src := fun {q} (hq : DSrc tb C m0 σL q) ↦ src_apart tb h hT (tsrc_loose hT hE hq)
  -- The trampoline's reads at the view: `POOL`'s test's (`hag`: a frame word, or a live byte off `low` and the pool).
  have hag' : ∀ q, (tLayout tb C hv dp cp).Reads tb.kind q → md.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    rcases job_readsWhere hP hE hD J hq with hf | ⟨hl, hm⟩
    · exact hag q (fun hp ↦ (E.shared.2.2.2.1 q (.inl (.inl hp))).1 (frame_scr' hP (hf.wide hF))) (.inr hf)
    · exact hag q (fun hp ↦ (src hm).1 (.inl (.inl hp))) (.inl fun hlo ↦ (J.lowOk q hlo).2 hl)
  have inv0 := X.inv
  have invMd : AppendInv tb.kind (tLayout tb C hv dp cp) md.dmem :=
    ⟨inv0.env.of_agree inv0.srcFit inv0.offsFit hag', fun i h0 hi j hj ↦ hK _ (inv0.mapped i h0 hi j hj),
      fun t ht j hj ↦ hK _ (inv0.srcMapped t ht j hj), inv0.srcFit, inv0.offsFit, inv0.fits, inv0.apart⟩
  have JB : JobBytes C tb Sd m σ l md sl (fun _ ↦ False) ((tLayout tb C hv dp cp).J tb.kind)
      (KRows tb.kind (tLayout tb C hv dp cp)) := by
    refine ⟨fun q hq ↦ ?_, fun q hq hs ↦ ?_, fun q hq hp ↦ ?_, fun q hq ↦ ?_, fun q _ hp ↦ hp,
      fun q ⟨i, h0, hi, hr⟩ ↦ ?_⟩
    · refine hK q ?_
      rcases hw hq with hf | ⟨⟨b, hb, hin⟩, -⟩
      · exact (J.lowOk q (slot_range_low hF (o := 64) (n := 88) (by omega) (hf.wide hF))).1
      · exact BarFix.mapped (J.la.2.2 b hb).1 hin
    · obtain ⟨h1, h2⟩ := drain_sub hP hrsp hs
      rcases hw hq with hf | ⟨-, hm⟩
      · exact h2 (hf.wide hF)
      · exact (src hm).2.1 h1
    · rcases hw hq with hf | ⟨-, hm⟩
      · exact (E.shared.2.2.2.1 q hp).1 (frame_scr' hP (hf.wide hF))
      · exact (src hm).1 hp
    · rcases hw hq with hf | ⟨⟨b, hb, hin⟩, hm⟩
      · exact (stack_since E O.way.since (frame_scr' hP (hf.wide hF))).2
      · exact src_off h hT hE hlo O.way.rt hb hin hm
    · obtain ⟨-, h3, h4, h5⟩ := src (job_rowWhere hE hA J hi hr).2
      exact ⟨.inr ⟨i, h0, hi, hr⟩, h4, fun hs ↦ h3 (O.site.slot q (.inl hs)).1, h5⟩
  have hW : ∀ c q, ClaimOf C.T (tLayout tb C hv dp cp).n c →
      appendW tb.kind cp (tLayout tb C hv dp cp).pos (tLayout tb C hv dp cp).len (tLayout tb C hv dp cp).n c q →
      KRows tb.kind (tLayout tb C hv dp cp) q := by
    rintro c q - ⟨t, -, -, -, e, he1, -, hen, hr⟩
    exact ⟨e, Nat.le_trans (X.hc.pos_zero_le t) he1, hen, hr⟩
  exact ⟨O.jobOk h hT JB (fun _ _ _ hq ↦ .inl (.inl hq)) hW, appendInv_agree invMd⟩

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tsrc_loose
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.src_apart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.src_off
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_readsWhere
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_rowWhere
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_rowsApart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_confinedR
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_hap
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_pool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_room
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_viewJob
