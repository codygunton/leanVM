module

public import ProverX64V3Clmul.Trace.Append.Body.DrowSite

/-!
# A `.drow` table's `JobOk` and invariant at `drain`'s call (x86-64)

`drow_viewJob`: at the view `md` of the pooled dispatch's call of `drain`, for the job `L = tLayout D.t C hv dp cp` of
`MPubAt`'s own witnesses (the runtime `σ`, the chunks `cp`, `dst` at `dp`), the lines `l` of the tasks' loop's end
(`TLoopEndAt`), `ClaimRunIn.dispatch`'s `hJ` (`JobOk`, through `Opening.jobOk`) and `hInv` (`AppendInv`, through
`appendInv_agree`).

- `DSrc`: a byte that the table's loop, resize and copy may have taken: the runtime's at the loop's start `σL`, unmapped at `m0`,
  or in a block of the table or the parts. `dsrc_of_fresh`: so is a byte `Fresh` at the resize's start.
- `dsrc_loose`, `loose_off`: such a byte is `Loose` at the entry (`PoolWay.since` at `σL`), so none of the pool's bytes, off the
  call's stack, the table's vtable's slot and the threads' read-only words (`EntryOk`).
- `dsrc_off`: in a block live at `σ`, such a byte is off the runtime's state and the scratches of the lines `l` (`OffRt`).
- `drow_readsWhere`, `drow_rowWhere`, `drow_jWhere`: a job byte is a frame word (`F + 64` to `F + 152`) or in a block live at `σ`
  and `DSrc`.
- `drow_viewJob`: `JobBytes` at the view, and the invariant at `POOL`'s test (`tabCtx`) carried to the view by `hag`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- **A byte that the table's loop, resize and copy may have taken**: the runtime's at the loop's start `σL`, unmapped at
`m0`, or in a block of the table or the parts. -/
@[expose] def DSrc (tb : Tbl) (C : CallG) (m0 : MachineData) (σL : RtState) (q : BitVec 64) : Prop :=
  σL.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions (C.sfBlk tb ++ C.Bp) q

/-- A frame word from `F + 64` to `F + 152` is one from `F + 56` to `F + 152`. -/
theorem frame64_56 {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hq : InRange (slot F 64) 88 q) :
    InRange (slot F 56) 96 q := by
  have hh := hF.hi
  have e64 := hF.slot_toNat (o := 64) (by omega)
  have e56 := hF.slot_toNat (o := 56) (by omega)
  rw [Sym.inRange_iff (by omega)] at hq ⊢
  omega

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  {σT σ σL : RtState} {d0 dJ : DataMem}
  {m0 : MachineData} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {l : Nat → BitVec 64 × Nat}

/-- **A byte `Fresh` at the table's resize's start is `DSrc`** (`LoopRt.ownL`, `LoopRt.none_entry`, the old buffer). -/
theorem dsrc_of_fresh (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l) {q : BitVec 64}
    (hq : (tblCtx C D.t σT d0).Fresh q) :
    DSrc D.t C m0 σL q := by
  rcases hq with ho | hn | ⟨b, hb, hin⟩
  · exact (hE.1.ownL q ho).elim .inl fun h ↦ .inr (.inl h)
  · have hn' : (d0.get? q).isNone := hn
    exact (hE.1.none_entry hn').elim .inl fun h ↦ .inr (.inl h)
  · exact .inr (.inr ⟨b, List.mem_append_left _ (CallG.buf_sfBlk hb), hin⟩)

/-- **An `DSrc` byte is `Loose` at the entry**: `PoolWay.since` at `σL`, `m0`. -/
theorem dsrc_loose (hT : 2 ≤ C.T) (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l) {q : BitVec 64}
    (hq : DSrc D.t C m0 σL q) :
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

/-- **A byte `Loose` at the entry is none of the pool's bytes**, off the call's stack, the vtable's slot and the threads'
read-only words (`EntryOk`). -/
theorem loose_off (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64}
    (hq : Loose C.σ C.T C.lines C.regs m.dmem q) :
    ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧ ¬ scratchRet m (S + 224) q ∧
      ¬ InRange (Tbl.vt D.t + BitVec.ofNat 64 vtableCall) 8 q ∧ ¬ ThreadRo q := by
  have hP := h.toAppendCallPre
  have E := h.entry hT D.t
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
theorem sfBlk_liveL {K : BitVec 64 → Prop} (g : TabGap D.t S C m m0 σL K)
    {b : BitVec 64 × Nat} (hb : b ∈ C.sfBlk D.t) : b ∈ σL.live := by
  have hb' : b ∈ (C.hc0 D.t).block 24 ++ (List.range (C.c0 D.t)).map fun c ↦ (C.cp0 D.t c, D.t.cb) := hb
  rcases List.mem_append.mp hb' with hb' | hb'
  · exact g.bufLive b hb'
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb'
    exact g.chunks c (List.mem_range.mp hc)

/-- **An `DSrc` byte in a block live at `σ` is off the runtime's state and the scratches of the lines `l`** (`OffRt`). -/
theorem dsrc_off (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    (hlo : LinesOff C l D.t) {d : DataMem} (hrt : RtAt rt σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {q : BitVec 64} (hin : InRange b.1 b.2 q) (hq : DSrc D.t C m0 σL q) : OffRt σ C.T C.tbs C.off l q := by
  have hP := h.toAppendCallPre
  obtain ⟨hl, -, -, -, -, g, -, -, -, -, -, -, -, -, hw0, -, -⟩ := id hE
  have w0 : PoolWay rt C m σL l m0.dmem := (hw0 hT).1
  have mb : ∀ {b' : BitVec 64 × Nat}, b' ∈ C.sfBlk D.t ++ C.Bp → b' ∈ C.sfBlks ++ C.Bp := fun hb' ↦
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
        · exact inRange_live_apart hl.laL (sfBlk_liveL g hb') hL
            (fun e ↦ (hlo i hi hp).1 D.t (Nat.le_refl _) (e ▸ hb')) hin' hs
        · exact inRange_live_apart hl.laL (g.parts b' hb').1 hL (fun e ↦ (hlo i hi hp).2 (e ▸ hb')) hin' hs

/-- **Where the trampoline's reads are** at `POOL`'s test (`JobSt` there): the frame's words (`F + 64` to `F + 152`), or
a block live at `σ` whose bytes are `DSrc`. -/
theorem drow_readsWhere (hX : P.Ok) (h : AppendCallPre rt S Sw Sd C m)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    (hD : DstOk (tblCtx C D.t σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m D.t hv dp cp σ md)
    {q : BitVec 64} (hq : (tLayout D.t C hv dp cp).Reads .drow q) :
    InRange (slot C.F 64) 88 q ∨ (InLive σ q ∧ DSrc D.t C m0 σL q) := by
  have hF : FrameFit S C.F := h.frameFit
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  have fr : ∀ {o : Nat}, o + 8 ≤ 152 → 64 ≤ o → InRange (slot C.F o) 8 q → InRange (slot C.F 64) 88 q := fun h1 h2 hq ↦ by
    have := hF.hi
    unfold InRange slot at *
    bv_omega
  -- A parts' block's byte: live at `σ`, in a block of `Bp`.
  have bp : ∀ {b : BitVec 64 × Nat} {a : BitVec 64} {n : Nat}, b ∈ C.Bp → InBlock b a n → InRange a n q →
      InLive σ q ∧ DSrc D.t C m0 σL q :=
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
      have hc' : c < chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) := hc
      have hl := J.dlive (by omega)
      have hnw := (J.la.2.2 _ hl).2.1
      have h63 := (J.la.2.2 _ hl).2.2.2.1
      unfold NoWrap at hnw
      have hin : InRange dp (8 * chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)) q :=
        inRange_of_add hqa (by omega) (by omega)
      exact .inr ⟨⟨_, hl, hin⟩, dsrc_of_fresh hE (hD.fresh q hin)⟩
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q D.t).task_of_lt ht
      have hidx := (C.Q D.t).idx_lt_count hp hc
      have hcap : hv.cap.toNat ≠ 0 := by have := J.le; omega
      have hcap' : hv.cap ≠ 0 := fun e ↦ hcap (by rw [e]; rfl)
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hcap', ↓reduceIte, List.mem_singleton]
      obtain ⟨hl, -, hnw⟩ := J.tlive _ hmem
      have hlt := J.le
      have h63 := J.cap
      unfold NoWrap at hnw
      have task : ∀ {o : Nat}, o + 8 ≤ 32 → InRange (hv.ptr + BitVec.ofNat 64 (32 * (C.Q D.t).idx p c + o)) 8 q →
          InLive σ q ∧ DSrc D.t C m0 σL q := fun {o} ho hin ↦ by
        have hin' : InRange hv.ptr (32 * hv.cap.toNat) q := inRange_of_add hin (by omega) (by omega)
        exact ⟨⟨_, hl, hin'⟩, (hE.1.freshT q ⟨_, hmem, hin'⟩).elim .inl fun hn ↦ .inr (.inl hn)⟩
      have te : ∀ {o : Nat}, (tLayout D.t C hv dp cp).te ((C.Q D.t).idx p c) + BitVec.ofNat 64 o =
          hv.ptr + BitVec.ofNat 64 (32 * (C.Q D.t).idx p c + o) := by
        intro o
        show hv.ptr + BitVec.ofNat 64 (32 * (C.Q D.t).idx p c) + BitVec.ofNat 64 o = _
        rw [add_ofNat_add_ofNat]
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr (task (o := 0) (by omega) (by rw [Nat.add_zero]; exact hqa))
      · exact .inr (task (o := 8) (by omega) (by rw [← te]; exact hqa))
      · exact .inr (task (o := 16) (by omega) (by rw [← te]; exact hqa))
      · exact .inr (task (o := 24) (by omega) (by rw [← te]; exact hqa))
      · obtain ⟨b, hb, hB⟩ := h.vecB D.t p hp c hc
        have hqa' : InRange ((C.Q D.t).vec p c + 8#64) 8 q := by simp only [tLayout, htk] at hqa; exact hqa
        exact .inr (bp hb hB (inRange_le hqa' (by omega)))
      · obtain ⟨b, hb, hB⟩ := h.vecB D.t p hp c hc
        have hqa' : InRange ((C.Q D.t).vec p c + 16#64) 8 q := by simp only [tLayout, htk] at hqa; exact hqa
        have hB' : InBlock b ((C.Q D.t).vec p c + 8#64) 16 := hB
        unfold InBlock at hB'
        have hnw0 := (hla0.2.2 _ (h.live b (List.mem_append_right _ hb)).1).2.1
        unfold NoWrap at hnw0
        refine .inr (bp hb hB (inRange_of_add (o := 8) (n := 8) (N := 16) ?_ (by omega) (by omega)))
        have e : (C.Q D.t).vec p c + 16#64 = (C.Q D.t).vec p c + 8#64 + BitVec.ofNat 64 8 := by bv_omega
        rw [← e]; exact hqa'
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q D.t).task_of_lt ht
    obtain ⟨b, hb, hB⟩ := h.srcB D.t p hp c hc
    rw [hX.tab.kind] at hB
    have hq' : InRange (C.src D.t p c) (RowKind.drow.size * C.cl D.t p c) q := by
      simp only [tLayout, htk, (C.Q D.t).tlen_idx hp hc] at hq
      exact hq
    exact .inr (bp hb hB hq')
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q D.t).task_of_lt ht
    obtain ⟨b, hb, hB⟩ := h.offsB D.t p hp c hc
    have hq' : InRange (C.op p) (4 * C.ol p) q := by simp only [tLayout, htk] at hq; exact hq
    exact .inr (bp hb hB hq')

/-- **Where a row is** at `POOL`'s test: in a chunk, a block live at `σ` whose bytes are `DSrc` (an old chunk is a block of
the table; a new one is in the old buffer or `Fresh` at the resize's start). -/
theorem drow_rowWhere (hX : P.Ok) (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) σ hc cp (chunksOf (tblCtx C D.t σT d0).E)
      (chunksOf (tblCtx C D.t σT d0).E) dJ)
    {md : MachineData} (J : JobSt S C m D.t hv dp cp σ md) {i : Nat}
    (hi : i < (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).n) {q : BitVec 64} (hq : rowReg .drow cp i q) :
    InLive σ q ∧ DSrc D.t C m0 σL q := by
  have hposn := (C.Q D.t).tpos_idx0 (C.start D.t) _ (Nat.le_refl _)
  have hi' : i < (C.Q D.t).tpos (C.start D.t) ((C.Q D.t).idx (C.Q D.t).P 0) := hi
  have hcN : i / 16384 < chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) := by
    rw [hposn] at hi'
    unfold chunksOf
    omega
  have hcb : D.t.cb = RowKind.drow.size * 16384 := Tbl.cb_drow hX.tab.kind
  have hl : (cp (i / 16384), D.t.cb) ∈ σ.live := J.chunks _ hcN
  have hw := (J.la.2.2 _ hl).2.1
  have hin : InRange (cp (i / 16384)) D.t.cb q := by
    rw [hcb] at hw ⊢
    exact inBlock_inRange (row_inBlock .drow cp i hw) hw hq
  refine ⟨⟨_, hl, hin⟩, ?_⟩
  by_cases hc0 : i / 16384 < C.c0 D.t
  · have e : cp (i / 16384) = C.cp0 D.t (i / 16384) := hA.old _ hc0
    rw [e] at hin
    exact .inr (.inr ⟨(C.cp0 D.t (i / 16384), D.t.cb), List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hc0, rfl⟩)), hin⟩)
  · by_cases hbT : (cp (i / 16384), D.t.cb) ∈ σT.live
    · obtain ⟨b, hb, hin'⟩ := hA.new _ (by show C.c0 D.t ≤ _; omega) hcN q hin ⟨_, hbT, hin⟩
      exact .inr (.inr ⟨b, List.mem_append_left _ (CallG.buf_sfBlk hb), hin'⟩)
    · exact dsrc_of_fresh hE (hA.growR _ hl hbT q hin)

/-- **Where a job byte is** at `POOL`'s test: a frame word, or in a block live at `σ` whose bytes are `DSrc`. -/
theorem drow_jWhere (hX : P.Ok) (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) σ hc cp (chunksOf (tblCtx C D.t σT d0).E)
      (chunksOf (tblCtx C D.t σT d0).E) dJ)
    (hD : DstOk (tblCtx C D.t σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m D.t hv dp cp σ md)
    {q : BitVec 64} (hq : (tLayout D.t C hv dp cp).J .drow q) :
    InRange (slot C.F 64) 88 q ∨ (InLive σ q ∧ DSrc D.t C m0 σL q) := by
  rcases hq with hq | ⟨i, -, hi, hr⟩
  · exact drow_readsWhere hX h hE hD J hq
  · exact .inr (drow_rowWhere hX hE hA J hi hr)

end

/-- **The job at `drain`'s call**: `ClaimRunIn.dispatch`'s `hJ` and `hInv` for `L = tLayout D.t C hv dp cp`,
`R c = L.Reads .drow`, `W c = appendW`, at the view `md` of the pooled dispatch's call, the opening's `priv` none: from
`MPubAt`'s own witnesses at `POOL`'s test (`hA` to `hSs`), the tasks' loop's end (`hE`) and its lines off the table's and
the parts' blocks (`hlo`), and the view (`hK`, `hag`, `hrsp`). -/
theorem drow_viewJob [Host] {D : DrowTab} {P : DrowPool D} (hX : P.Ok) {rt : Runtime} {S Sw Sd : Nat} {C : CallG}
    {m : MachineData} {K0 : Nat}
    (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l) (hlo : LinesOff C l D.t)
    {st : MachineState} (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st)
    {s : MachineState} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}
    (hA : AState rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) σ hc cp (chunksOf (tblCtx C D.t σT d0).E)
      (chunksOf (tblCtx C D.t σT d0).E) dJ)
    (hD : DstOk (tblCtx C D.t σT d0) σ hc cp dp dJ)
    (hKJ : Kept dJ s.data.dmem) (hSJ : SameOutside dJ s.data.dmem (fun q ↦ jobW C.F q ∨ callSt C.F S q))
    (hXW : XWords C.F (chunksOf (tblCtx C D.t σT d0).E) dp s.data.dmem)
    (hKs : Kept s.data.dmem st.data.dmem) (hSs : SameOutside s.data.dmem st.data.dmem (InRange C.it 1))
    {md : MachineData} (hK : Kept st.data.dmem md.dmem)
    (hag : ∀ q, ¬ PoolMem C.p C.wp C.T m.dmem q → (¬ low C.F S q ∨ InRange (slot C.F 56) 96 q) →
      md.dmem.get? q = st.data.dmem.get? q)
    (hrsp : rspOf md = C.F - 8#64)
    {data : BitVec 64} {o : MachineState} {out : Int64} {J₀ I stop : MachineState → Prop} {sl : BitVec 64 → Prop}
    (O : Opening rt S Sd C D.t data (tLayout D.t C hv dp cp).n m σ l o md sl (fun _ ↦ False) out J₀ I stop) :
    (∀ stk mem, JobOk (dispOf rt Sd C.T C.tbs C.off (appendJob .drow data (Tbl.vt D.t) (tLayout D.t C hv dp cp).n) C.cell σ
      l 0 md sl (fun _ ↦ False) stop stk mem) ((tLayout D.t C hv dp cp).J .drow) (fun _ ↦ (tLayout D.t C hv dp cp).Reads .drow)
      (appendW .drow cp (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n)) ∧
    ∀ c d, ClaimOf C.T (tLayout D.t C hv dp cp).n c →
      (∀ q, (tLayout D.t C hv dp cp).Reads .drow q ∨
        appendW .drow cp (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n c q →
          d.get? q = md.dmem.get? q) →
      (∀ q, (tLayout D.t C hv dp cp).J .drow q → (d.get? q).isSome) → AppendInv .drow (tLayout D.t C hv dp cp) d := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have r := JRaw.of_job hP hE hs.2.2.2 hA hD hKJ hSJ hXW hKs hSs
  obtain ⟨J, -, -, -, -, -⟩ := r.jobSt hX.tab.kind hP hE
  have X := tabCtx hX.tab.kind hP J
  have hw := fun {q} (hq : (tLayout D.t C hv dp cp).J .drow q) ↦ drow_jWhere hX hP hE hA hD J hq
  have src := fun {q} (hq : DSrc D.t C m0 σL q) ↦ loose_off (D := D) h hT (dsrc_loose hT hE hq)
  -- The trampoline's reads at the view: `POOL`'s test's (`hag`: a frame word, or a live byte off `low` and the pool).
  have hag' : ∀ q, (tLayout D.t C hv dp cp).Reads .drow q → md.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    rcases drow_readsWhere hX hP hE hD J hq with hf | ⟨hl, hm⟩
    · exact hag q (fun hp ↦ (E.shared.2.2.2.1 q (.inl (.inl hp))).1 (frame_scr' hP hf)) (.inr (frame64_56 hF hf))
    · exact hag q (fun hp ↦ (src hm).1 (.inl (.inl hp))) (.inl fun hlo ↦ (J.lowOk q hlo).2 hl)
  have inv0 := X.inv
  have invMd : AppendInv .drow (tLayout D.t C hv dp cp) md.dmem :=
    ⟨inv0.env.of_agree inv0.srcFit inv0.offsFit hag', fun i h0 hi j hj ↦ hK _ (inv0.mapped i h0 hi j hj),
      fun t ht j hj ↦ hK _ (inv0.srcMapped t ht j hj), inv0.srcFit, inv0.offsFit, inv0.fits, inv0.apart⟩
  have JB : JobBytes C D.t Sd m σ l md sl (fun _ ↦ False) ((tLayout D.t C hv dp cp).J .drow)
      (XRows (tLayout D.t C hv dp cp)) := by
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
      · exact dsrc_off h hT hE hlo O.way.rt hb hin hm
    · obtain ⟨-, h3, h4, h5⟩ := src (drow_rowWhere hX hE hA J hi hr).2
      exact ⟨.inr ⟨i, h0, hi, hr⟩, h4, fun hs ↦ h3 (O.site.slot q (.inl hs)).1, h5⟩
  have hW : ∀ c q, ClaimOf C.T (tLayout D.t C hv dp cp).n c →
      appendW .drow cp (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n c q →
      XRows (tLayout D.t C hv dp cp) q := by
    rintro c q - ⟨t, -, -, -, e, he1, -, hen, hr⟩
    exact ⟨e, Nat.le_trans (X.hc.pos_zero_le t) he1, hen, hr⟩
  refine ⟨fun stk mem ↦ ?_, appendInv_agree invMd⟩
  have j := O.jobOk h hT JB (fun _ _ _ hq ↦ .inl (.inl hq)) hW stk mem
  rw [hX.tab.kind] at j
  exact j

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.frame64_56
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.dsrc_of_fresh
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.dsrc_loose
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.loose_off
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sfBlk_liveL
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.dsrc_off
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_readsWhere
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_rowWhere
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_jWhere
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_viewJob
