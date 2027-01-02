module

public import ProverX64V3Clmul.Trace.Append.Body.XClear

/-!
# The pool's way at the end of the `XOR` table's dispatch, from the inline path (x86-64)

`AtXCleared.way`: with two threads or more, what the code from the entry to a dispatch must keep for the pool (`PoolWayNew`) holds
at the end of the `XOR` table's dispatch on the inline path (`AtXCleared`), as at the head's end (`XHead.way`).

The writes since the head are the spill slot, the inline rows, `IN_TASK`, the chunks' lengths and the table's length. Each is on
the call's stack, the runtime's at the entry, unmapped at the entry, in the `RowSet`'s blocks, `IN_TASK` or the `XOR` table's
`RowSet` words (`XLoose`): none is a byte that `PoolWayNew` reads (`PoolWayNew.of_write`). A chunk or the chunks' buffer is an old block
of the `RowSet`, or a block that the resize made of bytes that the runtime owned, that were unmapped or that were the old buffer's
(`XHead.chunkLoose`, `XHead.bufLoose`).

`PoolWayNew.of_writeL` (for any lines; `of_writeG` its `C.lines` instance) is the proof for any table's bytes: each written byte on
the call's stack, `Loose` at the entry, `IN_TASK` or
the table's `RowSet` words; `PoolWayNew.of_write` (`XLoose`) is its `XOR` instance.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Kraken.Labels]

/-- **A byte that the `XOR` table's dispatch may write**, for the call entered at `m` on a stack of `S` bytes: on the call's
stack, the runtime's at the entry, unmapped at the entry, in a block of the `RowSet`, `IN_TASK` or the `XOR` table's `RowSet`
words. -/
def XLoose (S : Nat) (C : CallG) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m (S + 224) q ∨ C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q ∨ InRange C.it 1 q ∨
    C.Hdr .xor q

end

end

public section

/-- **The `RowSet`'s 192 bytes are the six tables' `RowSet` words.** -/
theorem rows_hdr {rows q : BitVec 64} (hnw : NoWrap rows 192) (hq : InRange rows 192 q) :
    ∃ tb : Tbl, InRange (rows + BitVec.ofNat 64 tb.H) 32 q := by
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw] at hq
  have key : ∀ tb : Tbl, tb.H ≤ q.toNat - rows.toNat → q.toNat - rows.toNat < tb.H + 32 →
      InRange (rows + BitVec.ofNat 64 tb.H) 32 q := fun tb h1 h2 ↦ by
    have hH := tb.H_le
    have e : (rows + BitVec.ofNat 64 tb.H).toNat = rows.toNat + tb.H := toNat_add_ofNat _ _ (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
    omega
  have e0 : Tbl.xor.H = 0 := rfl
  have e1 : Tbl.mul.H = 32 := rfl
  have e2 : Tbl.set.H = 64 := rfl
  have e3 : Tbl.deref.H = 96 := rfl
  have e4 : Tbl.jump.H = 128 := rfl
  have e5 : Tbl.kec.H = 160 := rfl
  rcases (show q.toNat - rows.toNat < 32 ∨ (32 ≤ q.toNat - rows.toNat ∧ q.toNat - rows.toNat < 64) ∨
      (64 ≤ q.toNat - rows.toNat ∧ q.toNat - rows.toNat < 96) ∨ (96 ≤ q.toNat - rows.toNat ∧ q.toNat - rows.toNat < 128) ∨
      (128 ≤ q.toNat - rows.toNat ∧ q.toNat - rows.toNat < 160) ∨ 160 ≤ q.toNat - rows.toNat by omega)
    with h | h | h | h | h | h
  · exact ⟨.xor, key .xor (by omega) (by omega)⟩
  · exact ⟨.mul, key .mul (by omega) (by omega)⟩
  · exact ⟨.set, key .set (by omega) (by omega)⟩
  · exact ⟨.deref, key .deref (by omega) (by omega)⟩
  · exact ⟨.jump, key .jump (by omega) (by omega)⟩
  · exact ⟨.kec, key .kec (by omega) (by omega)⟩

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`PoolWayNew` survives writes, for any lines `l`**: each written byte on the call's stack, `Loose` at the entry, `IN_TASK` or table
`tb`'s `RowSet` words; not the runtime's at `σ` and apart from the GOT slots; memory kept mapped. -/
theorem PoolWayNew.of_writeL (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (tb : Tbl) {σ : RtState} {l : Nat → BitVec 64 × Nat} {d d' : DataMem}
    {W : BitVec 64 → Prop} (w : PoolWayNew rt C m σ l d) (hk : Kept d d') (hs : SameOutside d d' W)
    (hW : ∀ q, W q → (scratchRet m (S + 224) q ∨ Loose C.σ C.T C.lines C.regs m.dmem q ∨ InRange C.it 1 q ∨ C.Hdr tb q) ∧
      ¬ σ.own q ∧ GotApart q 1) : PoolWayNew rt C m σ l d' := by
  have E := h.entry hT .xor
  have hla := h.la
  have lineL : ∀ i < C.T, 0 < (C.lines i).2 → lineBlock (C.lines i) ∈ C.σ.live := fun i hi hp ↦
    ((h.scratch hT) i hi).2.1 hp
  -- A byte the entry has mapped, not the runtime's, off the stack and in no region of the call nor a scratch: not written.
  have offR : ∀ q, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ scratchRet m (S + 224) q →
      ¬ InRegions ((⟨C.tbs, C.off, C.lines⟩ : ProverAsm.Statement.Commit.X64.Scratches).regions C.T ++ C.regs) q → ¬ W q :=
    fun q hm ho hr hn hw ↦ by
      rcases (hW q hw).1 with h1 | ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨r, hr, hin⟩) | h1 | h1
      · exact hr h1
      · exact ho h1
      · exact isSome_not_isNone hm h1
      · exact hn ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
      · exact hn ⟨r, List.mem_append_right _ hr, hin⟩
      · exact hn ⟨(C.it, 1), List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), h1⟩
      · exact hn ⟨(C.sf, 192), List.mem_append_right _ List.mem_cons_self, Tbl.hdr_rows h.sfNw tb h1⟩
  -- A byte the entry has mapped, not the runtime's, off the stack, in no live block, neither `IN_TASK` nor a `RowSet` word.
  have offF : ∀ q, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ scratchRet m (S + 224) q → ¬ InLive C.σ q →
      ¬ InRange C.it 1 q → (∀ t, ¬ C.Hdr t q) → ¬ W q := fun q hm ho hr hl hi hh hw ↦ by
    rcases (hW q hw).1 with h1 | ((h1 | h1 | ⟨i, hi', h1⟩) | ⟨r, hr, hin⟩) | h1 | h1
    · exact hr h1
    · exact ho h1
    · exact isSome_not_isNone hm h1
    · have hp : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
        simp only [lineBlock, lineBytes, InRange, h0] at h1
        omega
      exact hl ⟨_, lineL i hi' hp, h1⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨t, ht⟩ := rows_hdr h.sfNw hin
        exact hh t ht
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hi hin
      · exact hl ⟨r, h.blk_live hr, hin⟩
    · exact hi h1
    · exact hh tb h1
  have pool : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ W q := fun q hq ↦ by
    have h' := E.shared.2.2.2.1 q (.inl (.inl hq))
    exact offR q ((h.pool hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq) h'.2.1 h'.1 h'.2.2.2
  have inPool : ∀ {o}, o + 8 ≤ poolBytes → ∀ i < 8, PoolMem C.p C.wp C.T m.dmem (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ ⟨hT, .inl (BarFix.sub (inRange_ofLt hi) ho (by decide))⟩
  -- A worker's `WORKER_ID` is of the pool's threads' bytes, none that the writes touch.
  have ids : ∀ q, IdMem C.T σ.tls q → ¬ W q := fun q ⟨i, _, hi, hx⟩ ↦ by
    rw [w.since.threads.1, (E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
    have h' := E.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hx⟩))
    exact offR q (E.poolBytes_mapped hT (.inr (.inl ⟨i, hi, .inr hx⟩))) h'.2.1 h'.1 h'.2.2.2
  exact
    { since := w.since.trans (CallSince.write hk (PoolAt.array (h.pool hT).pool).2 (fun q hq ↦ hs q (pool q
        ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide) (by decide)))
          fun hq ↦ .inr (.inl hq)⟩)) fun q hq ↦ hs q (ids q hq))
      live := w.live
      new := w.new
      workers := w.workers.of_agree fun i hi ↦ hs _ (pool _ (inPool (by decide) i hi))
      len := w.len.of_agree fun i hi ↦ hs _ (pool _ (inPool (by decide) i hi))
      stat := fun q hq ↦ by
        have hF : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
            InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q :=
          hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ .inr (.inl hq)
        obtain ⟨h1, h2, h3, h4, -⟩ := h.fixed q (.inl (CallG.fixed_of hF))
        refine (hs q (offF q h1 h2 h4 h3 (fun hit ↦ ?_) fun t ↦ h.noHdr hF t)).trans (w.stat q hq)
        obtain rfl := eq_of_inRange_one hit
        have hii : InRange C.it 1 C.it := by simp [InRange]
        rcases hq with ⟨t, ht⟩ | hs | hc
        · have hv := h.vtIt t _ ht
          rw [addr_of_sub'] at hv
          exact hv hii
        · exact h.pub.itStatics hs
        · exact h.pub.itCell hc
      ro := fun q hq ↦ by
        have h' := E.shared.2.2.2.2.1 hT q hq
        refine (hs q (offR q ((E.shared.2.2.2.2.2 hT).1 q (.inr hq)) h'.2.1 h'.1 fun ⟨r, hr, hin⟩ ↦ ?_)).trans (w.ro q hq)
        rcases List.mem_append.mp hr with hr | hr
        · exact h'.2.2.2.1 ⟨r, hr, hin⟩
        · exact E.ro hT q hq ⟨r, hr, hin⟩
      rt := RtAt.of_same w.rt hk hs (fun q hq ↦ (hW q hq).2.1) fun l hl i hi hq ↦
        (hW _ hq).2.2 l hl i hi (by simp [InRange])
      tls := fun i hi ↦ by
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := w.tls i hi
        refine ⟨LocalJob.scratchAt_congr t1 (fun q hq ↦ hs q ?_) fun j hj ↦ hk _ (t1.2.2.2.2.2.2.2.1 j hj), t2, t3, t4, t5,
          fun q hq ↦ ⟨hk q (t6 q hq).1, (t6 q hq).2.1, (t6 q hq).2.2⟩, t7⟩
        obtain ⟨h1, h2, h3, h4, -⟩ := h.fixed q (.inr ⟨hT, i, hi, hq⟩)
        exact offF q h1 h2 h4 h3 (fun hit ↦ h.scrApart q ⟨hT, i, hi, .inl hq⟩ (.inr (.inr (.inl hit))))
          fun t hh ↦ h.scrApart q ⟨hT, i, hi, .inl hq⟩ (.inl ⟨t, .inl hh⟩) }

/-- **`PoolWayNew` survives writes** (`PoolWayNew.of_writeL` for the entry's lines `C.lines`). -/
theorem PoolWayNew.of_writeG (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (tb : Tbl) {σ : RtState} {d d' : DataMem}
    {W : BitVec 64 → Prop} (w : PoolWayNew rt C m σ C.lines d) (hk : Kept d d') (hs : SameOutside d d' W)
    (hW : ∀ q, W q → (scratchRet m (S + 224) q ∨ Loose C.σ C.T C.lines C.regs m.dmem q ∨ InRange C.it 1 q ∨ C.Hdr tb q) ∧
      ¬ σ.own q ∧ GotApart q 1) : PoolWayNew rt C m σ C.lines d' :=
  PoolWayNew.of_writeL h hT tb w hk hs hW

/-- **`PoolWayNew` survives writes to loose bytes** (`XLoose`) that are not the runtime's at `σ` and are apart from the GOT slots,
with memory kept mapped (`PoolWayNew.of_writeG` for the `XOR` table). -/
theorem PoolWayNew.of_write (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ : RtState} {d d' : DataMem}
    {W : BitVec 64 → Prop} (w : PoolWayNew rt C m σ C.lines d) (hk : Kept d d') (hs : SameOutside d d' W)
    (hW : ∀ q, W q → XLoose S C m q ∧ ¬ σ.own q ∧ GotApart q 1) : PoolWayNew rt C m σ C.lines d' :=
  PoolWayNew.of_writeG h hT .xor w hk hs fun q hq ↦ ⟨by
    rcases (hW q hq).1 with h1 | h1 | h1 | ⟨b, hb, hin⟩ | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (.inl (.inl h1)))
    · exact .inr (.inl (.inl (.inr (.inl h1))))
    · exact .inr (.inl (.inr ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb)), hin⟩))
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inr (.inr h1)), (hW q hq).2⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {md : MachineData}

/-- **A chunk's byte is loose**: an old chunk is a block of the `RowSet`; a new one, in a block live at the resize's start, is in
the old buffer, else in a block the resize made of bytes that the runtime owned, that were unmapped or the old buffer's. -/
theorem XHead.chunkLoose (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) {c : Nat}
    (hcN : c < chunksOf (rszCtx C m σT dT).E) {q : BitVec 64} (hq : InRange (cp c) Tbl.xor.cb q) :
    C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q := by
  have bufS : InRegions ((C.hc0 .xor).block 24) q → InRegions C.sfBlks q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, CallG.mem_sfBlks (CallG.buf_sfBlk hb), hin⟩
  by_cases hc0 : c < C.c0 .xor
  · refine .inr (.inr ⟨(C.cp0 .xor c, Tbl.xor.cb),
      CallG.mem_sfBlks (List.mem_append_right _ (List.mem_map.2 ⟨c, List.mem_range.2 hc0, rfl⟩)), ?_⟩)
    have e : cp c = C.cp0 .xor c := r.rsz.old c hc0
    show InRange (C.cp0 .xor c) Tbl.xor.cb q
    rw [← e]
    exact hq
  · by_cases hL : InLive σT q
    · exact .inr (.inr (bufS (r.rsz.new c (Nat.le_of_not_lt hc0) hcN q hq hL)))
    · have hnb : (cp c, Tbl.xor.cb) ∉ σT.live := fun hm ↦ hL ⟨_, hm, hq⟩
      rcases r.loop.fresh_entry (r.rsz.growR _ (r.rsz.chunks c hcN) hnb q hq) with ho | hn | hb
      · exact .inl ho
      · exact .inr (.inl hn)
      · exact .inr (.inr (bufS hb))

/-- **A byte of the chunks' buffer is loose**: the buffer is the old one, or a block the resize made of bytes that the runtime
owned, that were unmapped or the old buffer's. -/
theorem XHead.bufLoose (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) (hc0 : hc.cap ≠ 0) {q : BitVec 64}
    (hq : InRange hc.ptr (24 * hc.cap.toNat) q) : C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q := by
  have bufS : InRegions ((C.hc0 .xor).block 24) q → InRegions C.sfBlks q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, CallG.mem_sfBlks (CallG.buf_sfBlk hb), hin⟩
  have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
    simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
  by_cases hL : InLive σT q
  · by_cases hob : InRegions ((C.hc0 .xor).block 24) q
    · exact .inr (.inr (bufS hob))
    · exact absurd ⟨_, hmem, hq⟩ (r.rsz.fixed q hL hob).2.1
  · have hnb : (hc.ptr, 24 * hc.cap.toNat) ∉ σT.live := fun hm ↦ hL ⟨_, hm, hq⟩
    rcases r.loop.fresh_entry (r.rsz.growR _ (r.rsz.live _ hmem).1 hnb q hq) with ho | hn | hb
    · exact .inl ho
    · exact .inr (.inl hn)
    · exact .inr (.inr (bufS hb))

/-- **A byte of a live block at the head's end** is not the runtime's there and is apart from the GOT slots. -/
theorem XHead.liveW (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) {b : BitVec 64 × Nat} (hb : b ∈ σ'.live)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ σ'.own q ∧ GotApart q 1 := by
  refine ⟨fun ho ↦ ?_, GotApart.mono (r.rs.rt.2.2.2.1 _ hb) fun p hp ↦ by rw [eq_of_inRange_one hp]; exact hq⟩
  have := r.rs.rt.2.1.1 _ hb _ hq
  rw [addr_of_sub'] at this
  exact this ho

/-- **A fixed byte** (`CallG.Fixed`) is not the runtime's at the head's end and is apart from the GOT slots. -/
theorem XHead.fixedW (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    {q : BitVec 64} (hq : C.Fixed m.dmem q) : ¬ σ'.own q ∧ GotApart q 1 := by
  have hE : EntrySince rt S C .xor m σ' md.dmem :=
    ((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt
  have hfx := h.fixed q (.inl hq)
  refine ⟨fun ho ↦ ?_, hfx.2.2.2.2⟩
  rcases hE.own q ho with ho | hn | ⟨b, hb, hin⟩
  · exact hfx.2.1 ho
  · exact isSome_not_isNone hfx.1 hn
  · exact hfx.2.2.1 ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The pool's way at the end of the `XOR` table's dispatch, from the inline path** (x86-64): with two threads or more, for a
call with `AppendCallSite`, `PoolWayNew` holds at `AtXCleared`, for the runtime's state at the head's end. -/
theorem AtXCleared.way {st : MachineState} (hs : AtXCleared K0 rt S C m st) (h : AppendCallSite rt S Sw Sd C m)
    (hT : 2 ≤ C.T) : ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, d95, -, r, hk, hm, hx⟩ := hs
  obtain ⟨⟨-, -, -, -, hk2, hs2, -⟩, -⟩ := hx
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hla : LiveApart σ' m0.dmem := r.rs.rt.2.1
  have w0 : PoolWayNew rt C m σ' C.lines m0.dmem :=
    (((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt).way h hT
  have hcap : chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≤ hc.cap.toNat := r.rsz.capC
  -- From `m0` to `d95`: the spill slot and the inline rows.
  have w1 : PoolWayNew rt C m σ' C.lines d95 := by
    refine PoolWayNew.of_write h hT (W := fun q ↦ InRange (slot C.F 32) 16 q ∨ ¬ OffRows .drow (xLayout C hv dp cp) q)
      w0 hk (fun q hq ↦ ?_) fun q hq ↦ ?_
    · rw [hm q fun hsc ↦ hq (.inl (xSpillM_scratch.mp hsc))]
      exact doneTo_out (r.ctx hP).hc (Classical.not_not.mp fun h' ↦ hq (.inr h')) 0 _ 0 m0.dmem
    · rcases hq with hq | hq
      · have hlow := slot_range_low hF (by omega) hq
        exact ⟨.inl (hP.low_scr hlow), (r.rs.lowOk q hlow).2.1,
          GotApart.mono hP.got fun p hp ↦ by rw [eq_of_inRange_one hp]; exact inRange_le hlow (by omega)⟩
      · by_contra hP'
        refine hq fun i _ hi0 hr0 ↦ hP' ?_
        have hi : i < (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0) := hi0
        have hr : rowReg .drow cp i q := hr0
        have hposn := (C.Q .xor).tpos_idx0 (C.start .xor) _ (Nat.le_refl _)
        have hcN : i / 16384 < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) := by
          rw [hposn] at hi
          unfold chunksOf
          omega
        have hl : (cp (i / 16384), RowKind.drow.size * 16384) ∈ σ'.live := by
          rw [r.call.live, show RowKind.drow.size * 16384 = Tbl.xor.cb from rfl]
          exact r.rsz.chunks _ hcN
        have hin := inBlock_inRange (row_inBlock .drow cp i (hla.2.2 _ hl).2.1) (hla.2.2 _ hl).2.1 hr
        refine ⟨?_, r.liveW hl hin⟩
        rcases r.chunkLoose hcN hin with h1 | h1 | h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inl h1))
        · exact .inr (.inr (.inr (.inl h1)))
  -- From `d95` to the end: `IN_TASK`, the table's length and the chunks' lengths.
  refine ⟨σ', PoolWayNew.of_write h hT w1 hk2 hs2 fun q hq ↦ ?_⟩
  rcases hq with hq | hq | ⟨c, -, hcN, hq⟩
  · exact ⟨.inr (.inr (.inr (.inr (.inl hq)))), r.fixedW hP (.inr (.inr (.inl hq)))⟩
  · have hH : C.Hdr .xor q := by
      rw [← addr_of_sub' (C.sf + BitVec.ofNat 64 24) q]
      have hj : (q - (C.sf + BitVec.ofNat 64 24)).toNat < 8 := hq
      unfold CallG.Hdr
      rw [xorHb, add_ofNat_add_ofNat]
      exact inRange_off0 (by omega) (by decide)
    exact ⟨.inr (.inr (.inr (.inr (.inr hH)))), r.fixedW hP (.inl ⟨.xor, .inl hH⟩)⟩
  · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hcap; simp at hcap; omega
    have hb : (hc.ptr, 24 * hc.cap.toNat) ∈ σ'.live := by
      rw [r.call.live]
      exact (r.rsz.live _ (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])).1
    have h63 : 24 * hc.cap.toNat < 2 ^ 63 := Nat.lt_trans (hla.2.2 _ hb).2.2.2.1 (by decide)
    have hin : InRange hc.ptr (24 * hc.cap.toNat) q := by
      obtain ⟨j, hj, rfl⟩ : ∃ j, j < 8 ∧ q = centry hc.ptr c + 16#64 + BitVec.ofNat 64 j :=
        ⟨_, hq, (addr_of_sub' _ q).symm⟩
      unfold centry
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
      exact inRange_off0 (by omega) (by omega)
    refine ⟨?_, r.liveW hb hin⟩
    rcases r.bufLoose hc0 hin with h1 | h1 | h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inr (.inr (.inl h1)))

end

end

#guard_axioms rows_hdr
#guard_axioms PoolWayNew.of_writeL
#guard_axioms PoolWayNew.of_writeG
#guard_axioms PoolWayNew.of_write
#guard_axioms XHead.chunkLoose
#guard_axioms XHead.bufLoose
#guard_axioms AtXCleared.way

end ProverX64V3Clmul.Trace.Append.Body
