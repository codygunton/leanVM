module

public import ProverX64V3Clmul.Trace.Append.Body.SetClear
public import ProverX64V3Clmul.Trace.Append.Body.XJobBytes

/-!
# The `SET` job's `JobOk` and invariant at `drain`'s call (x86-64)

`set_viewJob`: the `SET` analogue of `drow_viewJob` (and of `XHead.viewJob`). At a view `md` of the pooled `SET` dispatch's call of
`drain`, for the job `L = tLayout .set C hv dp cp` (`.srow` rows) of `SPool`'s own witnesses (the runtime `σ`; `SJobAt`'s chunks
`cp`, `dst` at `dp`), the lines `l` of the tasks' loop's end (`SLoopEndAt`, whose `LinesOff C l .set` it uses),
`ClaimRunIn.dispatch`'s `hJ` (`JobOk`, through `Opening.jobOk`) and `hInv` (`AppendInv`, through `appendInv_agreeK`).

- `SSrc`: a byte that the `SET` table's loop, resize and copy may have taken: the runtime's at the loop's start `σL`, unmapped at
  `m0`, or in a block of the `SET` table or the parts. `ssrc_of_fresh`: so is a byte `Fresh` at the resize's start.
- `ssrc_loose`, `looseS_off`: such a byte is `Loose` at the entry (`PoolWay.since` at `σL`), so none of the pool's bytes, off the
  call's stack, the `SET` vtable's slot and the threads' read-only words (`EntryOk`).
- `ssrc_off`: in a block live at `σ`, such a byte is off the runtime's state and the scratches of the lines `l` (`OffRt`).
- `set_readsWhere`, `set_rowWhere`, `set_jWhere`: a job byte is a frame word (`F + 64` to `F + 152`) or in a block live at `σ` and
  `SSrc` (from `JobSt` at `POOL`'s test, `SRaw.jobSt`).
- `SPool.raw`: the job at `POOL`'s test (`SRaw`), from `SJobAt`'s and `SPubAt`'s witnesses (`hA` to `hSs`).
- `set_viewJob`: `JobBytes` at the view (`Kept` from `POOL`'s test, RSP `F - 8`), and the invariant at `POOL`'s test (`tabCtxK`
  for `.srow`) carried to the view by `hag`, which covers the frame's words and the bytes off `low`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- **A byte that the `SET` table's loop, resize and copy may have taken**: the runtime's at the loop's start `σL`, unmapped at
`m0`, or in a block of the `SET` table or the parts. -/
@[expose] def SSrc (C : CallG) (m0 : MachineData) (σL : RtState) (q : BitVec 64) : Prop :=
  σL.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions (C.sfBlk .set ++ C.Bp) q

/-- The `.srow` rows below `E`, which the claims write. -/
def SRows (L : AppendLayout) (q : BitVec 64) : Prop :=
  ∃ i, L.pos 0 ≤ i ∧ i < L.pos L.n ∧ rowReg .srow L.chunkPtr i q

/-- A frame word from `F + 64` to `F + 152` is one from `F + 56` to `F + 152`. -/
theorem frame64_56S {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hq : InRange (slot F 64) 88 q) :
    InRange (slot F 56) 96 q := by
  have hh := hF.hi
  have e64 := hF.slot_toNat (o := 64) (by omega)
  have e56 := hF.slot_toNat (o := 56) (by omega)
  rw [Sym.inRange_iff (by omega)] at hq ⊢
  omega

/-- **`ClaimRunIn.dispatch`'s `hInv`** from the job's invariant at the view, for rows of any kind `k` (`appendInv_agree` is the
`.drow` one): a memory that agrees with the view on what a claim reads and writes, and maps the job's bytes, holds it. -/
theorem appendInv_agreeK {k : RowKind} {L : AppendLayout} {d0 : DataMem} (hinv : AppendInv k L d0) {P : Claim → Prop} :
    ∀ c d, P c → (∀ q, L.Reads k q ∨ appendW k L.chunkPtr L.pos L.len L.n c q → d.get? q = d0.get? q) →
      (∀ q, L.J k q → (d.get? q).isSome) → AppendInv k L d := fun _ _ _ hag hJ ↦
  ⟨hinv.env.of_agree hinv.srcFit hinv.offsFit fun p hp ↦ hag p (.inl hp),
    fun i h0 hi _ hj ↦ hJ _ (.inr ⟨i, h0, hi, NativeRustcX64.Sym.Cfg.inRange_base_add hj⟩),
    fun t ht _ hj ↦ hJ _ (.inl (.inr ⟨t, ht, .inl (NativeRustcX64.Sym.Cfg.inRange_base_add hj)⟩)),
    hinv.srcFit, hinv.offsFit, hinv.fits, hinv.apart⟩

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {σT σ σL : RtState} {d0 dJ : DataMem}
  {m0 : MachineData} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {l : Nat → BitVec 64 × Nat}

/-- **A byte `Fresh` at the `SET` table's resize's start is `SSrc`** (`LoopRt.ownL`, `LoopRt.none_entry`, the old buffer). -/
theorem ssrc_of_fresh (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l) {q : BitVec 64} (hq : (tblCtx C .set σT d0).Fresh q) :
    SSrc C m0 σL q := by
  rcases hq with ho | hn | ⟨b, hb, hin⟩
  · exact (hE.1.ownL q ho).elim .inl fun h ↦ .inr (.inl h)
  · have hn' : (d0.get? q).isNone := hn
    exact (hE.1.none_entry hn').elim .inl fun h ↦ .inr (.inl h)
  · exact .inr (.inr ⟨b, List.mem_append_left _ (CallG.buf_sfBlk hb), hin⟩)

/-- **An `SSrc` byte is `Loose` at the entry**: `PoolWay.since` at `σL`, `m0`. -/
theorem ssrc_loose (hT : 2 ≤ C.T) (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l) {q : BitVec 64} (hq : SSrc C m0 σL q) :
    Loose C.σ C.T C.lines C.regs m.dmem q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hw0, -, -⟩ := id hE
  have w0 : PoolWay rt C m σL l m0.dmem := (hw0 hT).1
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

/-- **A byte `Loose` at the entry is none of the pool's bytes**, off the call's stack, the `SET` vtable's slot and the threads'
read-only words (`EntryOk`). -/
theorem looseS_off (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64}
    (hq : Loose C.σ C.T C.lines C.regs m.dmem q) :
    ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧ ¬ scratchRet m (S + 224) q ∧
      ¬ InRange (Tbl.vt .set + BitVec.ofNat 64 vtableCall) 8 q ∧ ¬ ThreadRo q := by
  have hP := h.toAppendCallPre
  have E := h.entry hT .set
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

/-- A block of the `SET` table is live at the loop's start (`TabGap`). -/
theorem sfSet_liveL {K : BitVec 64 → Prop} (g : TabGap .set S C m m0 σL K)
    {b : BitVec 64 × Nat} (hb : b ∈ C.sfBlk .set) : b ∈ σL.live := by
  have hb' : b ∈ (C.hc0 .set).block 24 ++ (List.range (C.c0 .set)).map fun c ↦ (C.cp0 .set c, Tbl.set.cb) := hb
  rcases List.mem_append.mp hb' with hb' | hb'
  · exact g.bufLive b hb'
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb'
    exact g.chunks c (List.mem_range.mp hc)

/-- **An `SSrc` byte in a block live at `σ` is off the runtime's state and the scratches of the lines `l`** (`OffRt`). -/
theorem ssrc_off (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hlo : LinesOff C l .set) {d : DataMem} (hrt : RtAt rt σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {q : BitVec 64} (hin : InRange b.1 b.2 q) (hq : SSrc C m0 σL q) : OffRt σ C.T C.tbs C.off l q := by
  have hP := h.toAppendCallPre
  obtain ⟨hl, -, -, -, -, g, -, -, -, -, -, -, -, -, hw0, -, -⟩ := id hE
  have w0 : PoolWay rt C m σL l m0.dmem := (hw0 hT).1
  have mb : ∀ {b' : BitVec 64 × Nat}, b' ∈ C.sfBlk .set ++ C.Bp → b' ∈ C.sfBlks ++ C.Bp := fun hb' ↦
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
        · exact inRange_live_apart hl.laL (sfSet_liveL g hb') hL
            (fun e ↦ (hlo i hi hp).1 .set (Nat.le_refl _) (e ▸ hb')) hin' hs
        · exact inRange_live_apart hl.laL (g.parts b' hb').1 hL (fun e ↦ (hlo i hi hp).2 (e ▸ hb')) hin' hs

/-- **Where the `SET` trampoline's reads are** at `POOL`'s test (`JobSt` there): the frame's words (`F + 64` to `F + 152`), or
a block live at `σ` whose bytes are `SSrc`. -/
theorem set_readsWhere (h : AppendCallPre rt S Sw Sd C m) (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hD : DstOk (tblCtx C .set σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m .set hv dp cp σ md)
    {q : BitVec 64} (hq : (tLayout .set C hv dp cp).Reads .srow q) :
    InRange (slot C.F 64) 88 q ∨ (InLive σ q ∧ SSrc C m0 σL q) := by
  have hF : FrameFit S C.F := h.frameFit
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  have fr : ∀ {o : Nat}, o + 8 ≤ 152 → 64 ≤ o → InRange (slot C.F o) 8 q → InRange (slot C.F 64) 88 q := fun h1 h2 hq ↦ by
    have := hF.hi
    unfold InRange slot at *
    bv_omega
  -- A parts' block's byte: live at `σ`, in a block of `Bp`.
  have bp : ∀ {b : BitVec 64 × Nat} {a : BitVec 64} {n : Nat}, b ∈ C.Bp → InBlock b a n → InRange a n q →
      InLive σ q ∧ SSrc C m0 σL q :=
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
      have hc' : c < chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) := hc
      have hl := J.dlive (by omega)
      have hnw := (J.la.2.2 _ hl).2.1
      have h63 := (J.la.2.2 _ hl).2.2.2.1
      unfold NoWrap at hnw
      have hin : InRange dp (8 * chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) q :=
        inRange_of_add hqa (by omega) (by omega)
      exact .inr ⟨⟨_, hl, hin⟩, ssrc_of_fresh hE (hD.fresh q hin)⟩
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q .set).task_of_lt ht
      have hidx := (C.Q .set).idx_lt_count hp hc
      have hcap : hv.cap.toNat ≠ 0 := by have := J.le; omega
      have hcap' : hv.cap ≠ 0 := fun e ↦ hcap (by rw [e]; rfl)
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hcap', ↓reduceIte, List.mem_singleton]
      obtain ⟨hl, -, hnw⟩ := J.tlive _ hmem
      have hlt := J.le
      have h63 := J.cap
      unfold NoWrap at hnw
      have task : ∀ {o : Nat}, o + 8 ≤ 32 → InRange (hv.ptr + BitVec.ofNat 64 (32 * (C.Q .set).idx p c + o)) 8 q →
          InLive σ q ∧ SSrc C m0 σL q := fun {o} ho hin ↦ by
        have hin' : InRange hv.ptr (32 * hv.cap.toNat) q := inRange_of_add hin (by omega) (by omega)
        exact ⟨⟨_, hl, hin'⟩, (hE.1.freshT q ⟨_, hmem, hin'⟩).elim .inl fun hn ↦ .inr (.inl hn)⟩
      have te : ∀ {o : Nat}, (tLayout .set C hv dp cp).te ((C.Q .set).idx p c) + BitVec.ofNat 64 o =
          hv.ptr + BitVec.ofNat 64 (32 * (C.Q .set).idx p c + o) := by
        intro o
        show hv.ptr + BitVec.ofNat 64 (32 * (C.Q .set).idx p c) + BitVec.ofNat 64 o = _
        rw [add_ofNat_add_ofNat]
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr (task (o := 0) (by omega) (by rw [Nat.add_zero]; exact hqa))
      · exact .inr (task (o := 8) (by omega) (by rw [← te]; exact hqa))
      · exact .inr (task (o := 16) (by omega) (by rw [← te]; exact hqa))
      · exact .inr (task (o := 24) (by omega) (by rw [← te]; exact hqa))
      · obtain ⟨b, hb, hB⟩ := h.vecB .set p hp c hc
        have hqa' : InRange ((C.Q .set).vec p c + 8#64) 8 q := by simp only [tLayout, htk] at hqa; exact hqa
        exact .inr (bp hb hB (inRange_le hqa' (by omega)))
      · obtain ⟨b, hb, hB⟩ := h.vecB .set p hp c hc
        have hqa' : InRange ((C.Q .set).vec p c + 16#64) 8 q := by simp only [tLayout, htk] at hqa; exact hqa
        have hB' : InBlock b ((C.Q .set).vec p c + 8#64) 16 := hB
        unfold InBlock at hB'
        have hnw0 := (hla0.2.2 _ (h.live b (List.mem_append_right _ hb)).1).2.1
        unfold NoWrap at hnw0
        refine .inr (bp hb hB (inRange_of_add (o := 8) (n := 8) (N := 16) ?_ (by omega) (by omega)))
        have e : (C.Q .set).vec p c + 16#64 = (C.Q .set).vec p c + 8#64 + BitVec.ofNat 64 8 := by bv_omega
        rw [← e]; exact hqa'
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q .set).task_of_lt ht
    obtain ⟨b, hb, hB⟩ := h.srcB .set p hp c hc
    have hq' : InRange (C.src .set p c) (RowKind.srow.size * C.cl .set p c) q := by
      simp only [tLayout, htk, (C.Q .set).tlen_idx hp hc] at hq
      exact hq
    exact .inr (bp hb hB hq')
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q .set).task_of_lt ht
    obtain ⟨b, hb, hB⟩ := h.offsB .set p hp c hc
    have hq' : InRange (C.op p) (4 * C.ol p) q := by simp only [tLayout, htk] at hq; exact hq
    exact .inr (bp hb hB hq')

/-- **Where a `SET` row is** at `POOL`'s test: in a chunk, a block live at `σ` whose bytes are `SSrc` (an old chunk is a block of
the `SET` table; a new one is in the old buffer or `Fresh` at the resize's start). -/
theorem set_rowWhere (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (setKr C m) (tblCtx C .set σT d0) σ hc cp (chunksOf (tblCtx C .set σT d0).E) (chunksOf (tblCtx C .set σT d0).E) dJ)
    {md : MachineData} (J : JobSt S C m .set hv dp cp σ md) {i : Nat}
    (hi : i < (tLayout .set C hv dp cp).pos (tLayout .set C hv dp cp).n) {q : BitVec 64} (hq : rowReg .srow cp i q) :
    InLive σ q ∧ SSrc C m0 σL q := by
  have hposn := (C.Q .set).tpos_idx0 (C.start .set) _ (Nat.le_refl _)
  have hi' : i < (C.Q .set).tpos (C.start .set) ((C.Q .set).idx (C.Q .set).P 0) := hi
  have hcN : i / 16384 < chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) := by
    rw [hposn] at hi'
    unfold chunksOf
    omega
  have hl : (cp (i / 16384), RowKind.srow.size * 16384) ∈ σ.live := J.chunks _ hcN
  have hw := (J.la.2.2 _ hl).2.1
  have hin := inBlock_inRange (row_inBlock .srow cp i hw) hw hq
  refine ⟨⟨_, hl, hin⟩, ?_⟩
  by_cases hc0 : i / 16384 < C.c0 .set
  · have e : cp (i / 16384) = C.cp0 .set (i / 16384) := hA.old _ hc0
    rw [e] at hin
    exact .inr (.inr ⟨(C.cp0 .set (i / 16384), Tbl.set.cb), List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hc0, rfl⟩)), hin⟩)
  · by_cases hbT : (cp (i / 16384), RowKind.srow.size * 16384) ∈ σT.live
    · obtain ⟨b, hb, hin'⟩ := hA.new _ (by show C.c0 .set ≤ _; omega) hcN q hin ⟨_, hbT, hin⟩
      exact .inr (.inr ⟨b, List.mem_append_left _ (CallG.buf_sfBlk hb), hin'⟩)
    · exact ssrc_of_fresh hE (hA.growR _ hl hbT q hin)

/-- **Where a `SET` job byte is** at `POOL`'s test: a frame word, or in a block live at `σ` whose bytes are `SSrc`. -/
theorem set_jWhere (h : AppendCallPre rt S Sw Sd C m) (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (setKr C m) (tblCtx C .set σT d0) σ hc cp (chunksOf (tblCtx C .set σT d0).E) (chunksOf (tblCtx C .set σT d0).E) dJ)
    (hD : DstOk (tblCtx C .set σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m .set hv dp cp σ md)
    {q : BitVec 64} (hq : (tLayout .set C hv dp cp).J .srow q) :
    InRange (slot C.F 64) 88 q ∨ (InLive σ q ∧ SSrc C m0 σL q) := by
  rcases hq with hq | ⟨i, -, hi, hr⟩
  · exact set_readsWhere h hE hD J hq
  · exact .inr (set_rowWhere hE hA J hi hr)

/-- **The `SET` job at `POOL`'s test** (`SRaw`), from `SPool`'s own job witnesses (`hA` to `hSs`). -/
theorem SPool.raw (h : AppendCallPre rt S Sw Sd C m) (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l) {K0 : Nat} {st s : MachineState}
    (hs : SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st)
    (hA : AState rt S m (setKr C m) (tblCtx C .set σT d0) σ hc cp (chunksOf (tblCtx C .set σT d0).E)
      (chunksOf (tblCtx C .set σT d0).E) dJ)
    (hD : DstOk (tblCtx C .set σT d0) σ hc cp dp dJ)
    (hKJ : Kept dJ s.data.dmem) (hSJ : SameOutside dJ s.data.dmem (fun q ↦ sJobW C.F q ∨ callSt C.F S q))
    (hXW : XWords C.F (chunksOf (tblCtx C .set σT d0).E) dp s.data.dmem)
    (hn24 : ∃ n, WordAt s.data.dmem (slot C.F 24) 8 n ∧ ∀ v, WordAt dJ (slot C.F 72) 8 v → n = v)
    (hKs : Kept s.data.dmem st.data.dmem) (hSs : SameOutside s.data.dmem st.data.dmem (InRange C.it 1)) :
    SRaw rt S C m σT d0 σ hc cp dp dJ st.data := by
  have hF : FrameFit S C.F := h.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (h.low_scr hl')
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hit1⟩ := hs
  have hwn := hE.2.2.2.1
  have ws : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt s.data.dmem (slot C.F o) 8 v → WordAt st.data.dmem (slot C.F o) 8 v :=
    fun {o _} ho hw' ↦ hw'.of_agree fun i hi ↦ hSs _ fun hin ↦ by
      have e : slot C.F o + BitVec.ofNat 64 i = C.it := eq_of_inRange_one hin
      exact itLow (e ▸ slot_range_low hF ho (inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)))
  obtain ⟨n0, hn0, hn0v⟩ := hn24
  have hn : n0 = (C.Q .set).idx (C.Q .set).P 0 := hn0v _ (hA.word hF (by omega) hwn)
  exact
    { a := hA
      dst := hD
      kept := fun p hp ↦ hKs p (hKJ p hp)
      same := fun q hq ↦ (hSs q fun hin ↦ hq (.inr (.inr hin))).trans
        (hSJ q fun h' ↦ hq (h'.elim .inl fun h' ↦ .inr (.inl h')))
      words := ⟨ws (by omega) hXW.data, ws (by omega) hXW.dcap, ws (by omega) hXW.dptr, ws (by omega) hXW.dlen,
        ws (by omega) hXW.tasks, ws (by omega) hXW.dst⟩
      it1 := hit1
      n24 := hn ▸ ws (by omega) hn0 }

end

/-- **The `SET` job at `drain`'s call**: `ClaimRunIn.dispatch`'s `hJ` and `hInv` for `L = tLayout .set C hv dp cp`,
`R c = L.Reads .srow`, `W c = appendW`, at a view `md` of the pooled `SET` dispatch's call, the opening's `priv` none: from
the job at `POOL`'s test (`SRaw`, `SPool.raw`), the tasks' loop's end (`hE`, its lines off the `SET` table's and the parts'
blocks), and the view (`hK`, `hag`, `hrsp`). -/
theorem set_viewJob [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
    (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : SLoopEndAt rt S C m σT dT m0 σL hv l)
    {σ : RtState} {st : MachineState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}
    (r : SRaw rt S C m σT dT σ hc cp dp dJ st.data)
    {md : MachineData} (hK : Kept st.data.dmem md.dmem)
    (hag : ∀ q, ¬ PoolMem C.p C.wp C.T m.dmem q → (¬ low C.F S q ∨ InRange (slot C.F 56) 96 q) →
      md.dmem.get? q = st.data.dmem.get? q)
    (hrsp : rspOf md = C.F - 8#64)
    {data : BitVec 64} {o : MachineState} {out : Int64} {J₀ I stop : MachineState → Prop} {sl : BitVec 64 → Prop}
    (O : Opening rt S Sd C .set data (tLayout .set C hv dp cp).n m σ l o md sl (fun _ ↦ False) out J₀ I stop) :
    (∀ stk mem, JobOk (dispOf rt Sd C.T C.tbs C.off (appendJob .srow data (Tbl.vt .set) (tLayout .set C hv dp cp).n) C.cell σ
      l 0 md sl (fun _ ↦ False) stop stk mem) ((tLayout .set C hv dp cp).J .srow) (fun _ ↦ (tLayout .set C hv dp cp).Reads .srow)
      (appendW .srow cp (tLayout .set C hv dp cp).pos (tLayout .set C hv dp cp).len (tLayout .set C hv dp cp).n)) ∧
    ∀ c d, ClaimOf C.T (tLayout .set C hv dp cp).n c →
      (∀ q, (tLayout .set C hv dp cp).Reads .srow q ∨
        appendW .srow cp (tLayout .set C hv dp cp).pos (tLayout .set C hv dp cp).len (tLayout .set C hv dp cp).n c q →
          d.get? q = md.dmem.get? q) →
      (∀ q, (tLayout .set C hv dp cp).J .srow q → (d.get? q).isSome) → AppendInv .srow (tLayout .set C hv dp cp) d := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  obtain ⟨hl, hle, hptr, hwn, hdone, g, hown, hit0, -, -, -, -, hhdrM, -, hw0, -, -⟩ := id hE
  have hlo : LinesOff C l .set := (hw0 hT).2
  have hA := r.a
  have hD := r.dst
  obtain ⟨J, -, -, -⟩ := r.jobSt hP hl hle hptr hwn hdone g hown hit0 hhdrM
  have X := tabCtxK (k := .srow) rfl (by decide) (by decide) hP J
  have hw := fun {q} (hq : (tLayout .set C hv dp cp).J .srow q) ↦ set_jWhere hP hE hA hD J hq
  have src := fun {q} (hq : SSrc C m0 σL q) ↦ looseS_off h hT (ssrc_loose hT hE hq)
  -- The trampoline's reads at the view: `POOL`'s test's (`hag`: a frame word, or a live byte off `low` and the pool).
  have hag' : ∀ q, (tLayout .set C hv dp cp).Reads .srow q → md.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    rcases set_readsWhere hP hE hD J hq with hf | ⟨hl, hm⟩
    · exact hag q (fun hp ↦ (E.shared.2.2.2.1 q (.inl (.inl hp))).1 (frame_scr' hP hf)) (.inr (frame64_56S hF hf))
    · exact hag q (fun hp ↦ (src hm).1 (.inl (.inl hp))) (.inl fun hlo ↦ (J.lowOk q hlo).2 hl)
  have inv0 := X.inv
  have invMd : AppendInv .srow (tLayout .set C hv dp cp) md.dmem :=
    ⟨inv0.env.of_agree inv0.srcFit inv0.offsFit hag', fun i h0 hi j hj ↦ hK _ (inv0.mapped i h0 hi j hj),
      fun t ht j hj ↦ hK _ (inv0.srcMapped t ht j hj), inv0.srcFit, inv0.offsFit, inv0.fits, inv0.apart⟩
  have JB : JobBytes C .set Sd m σ l md sl (fun _ ↦ False) ((tLayout .set C hv dp cp).J .srow)
      (SRows (tLayout .set C hv dp cp)) := by
    refine ⟨fun q hq ↦ ?_, fun q hq hs ↦ ?_, fun q hq hp ↦ ?_, fun q hq ↦ ?_, fun q _ hp ↦ hp,
      fun q ⟨i, h0, hi, hr⟩ ↦ ?_⟩
    · refine hK q ?_
      rcases hw hq with hf | ⟨⟨b, hb, hin⟩, -⟩
      · exact (J.lowOk q (slot_range_low hF (o := 64) (n := 88) (by omega) hf)).1
      · exact BarFix.mapped (J.la.2.2 b hb).1 hin
    · obtain ⟨h1, h2⟩ := drain_sub hP hrsp hs
      rcases hw hq with hf | ⟨-, hm⟩
      · exact h2 hf
      · exact (src hm).2.1 h1
    · rcases hw hq with hf | ⟨-, hm⟩
      · exact (E.shared.2.2.2.1 q hp).1 (frame_scr' hP hf)
      · exact (src hm).1 hp
    · rcases hw hq with hf | ⟨⟨b, hb, hin⟩, hm⟩
      · exact (stack_since E O.way.since (frame_scr' hP hf)).2
      · exact ssrc_off h hT hE hlo O.way.rt hb hin hm
    · obtain ⟨-, h3, h4, h5⟩ := src (set_rowWhere hE hA J hi hr).2
      exact ⟨.inr ⟨i, h0, hi, hr⟩, h4, fun hs ↦ h3 (O.site.slot q (.inl hs)).1, h5⟩
  have hW : ∀ c q, ClaimOf C.T (tLayout .set C hv dp cp).n c →
      appendW .srow cp (tLayout .set C hv dp cp).pos (tLayout .set C hv dp cp).len (tLayout .set C hv dp cp).n c q →
      SRows (tLayout .set C hv dp cp) q := by
    rintro c q - ⟨t, -, -, -, e, he1, -, hen, hr⟩
    exact ⟨e, Nat.le_trans (X.hc.pos_zero_le t) he1, hen, hr⟩
  exact ⟨fun stk mem ↦ O.jobOk h hT JB (fun _ _ _ hq ↦ .inl (.inl hq)) hW stk mem, appendInv_agreeK invMd⟩

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.frame64_56S
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.appendInv_agreeK
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.ssrc_of_fresh
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.ssrc_loose
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.looseS_off
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sfSet_liveL
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.ssrc_off
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_readsWhere
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_rowWhere
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_jWhere
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SPool.raw
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_viewJob
