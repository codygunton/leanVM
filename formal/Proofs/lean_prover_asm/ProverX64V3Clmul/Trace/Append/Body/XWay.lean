module

public import ProverX64V3Clmul.Trace.Append.Body.XClear

/-!
# The pool's way at the end of the `XOR` table's dispatch, from the inline path (x86-64)

`AtXCleared.way`: with two threads or more, what the code from the entry to a dispatch must keep for the pool (`PoolWay`) holds
at the end of the `XOR` table's dispatch on the inline path (`AtXCleared`), as at the head's end (`XHead.way`).

The writes since the head are the spill slot, the inline rows, `IN_TASK`, the chunks' lengths and the table's length. Each is on
the call's stack, the runtime's at the entry, unmapped at the entry, in the `RowSet`'s blocks, `IN_TASK` or the `XOR` table's
`RowSet` words (`XLoose`): none is a byte that `PoolWay` reads (`PoolWay.of_write`). A chunk or the chunks' buffer is an old block
of the `RowSet`, or a block that the resize made of bytes that the runtime owned, that were unmapped or that were the old buffer's
(`XHead.chunkLoose`, `XHead.bufLoose`).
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

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`PoolWay` survives writes to loose bytes** (`XLoose`) that are not the runtime's at `σ` and are apart from the GOT slots,
with memory kept mapped. -/
theorem PoolWay.of_write (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ : RtState} {d d' : DataMem}
    {W : BitVec 64 → Prop} (w : PoolWay rt C m σ C.lines d) (hk : Kept d d') (hs : SameOutside d d' W)
    (hW : ∀ q, W q → XLoose S C m q ∧ ¬ σ.own q ∧ GotApart q 1) : PoolWay rt C m σ C.lines d' := by
  have E := h.entry hT .xor
  have hdrR : ∀ {q}, C.Hdr .xor q → InRegions C.regs q := fun hq ↦
    ⟨(C.sf, 192), List.mem_cons_self, Tbl.hdr_rows h.sfNw .xor hq⟩
  have itR : ∀ {q}, InRange C.it 1 q → InRegions C.regs q := fun hq ↦
    ⟨(C.it, 1), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  have blkR : ∀ {q}, InRegions C.sfBlks q → InRegions C.regs q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb)), hin⟩
  have blkL : ∀ {q}, InRegions C.sfBlks q → InLive C.σ q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, h.blk_live (List.mem_append_left _ hb), hin⟩
  -- A byte the entry has mapped, not the runtime's, off the stack and in no region of the call: not written.
  have offR : ∀ q, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ scratchRet m (S + 224) q → ¬ InRegions C.regs q → ¬ W q :=
    fun q hm ho hr hn hw ↦ by
      rcases (hW q hw).1 with h1 | h1 | h1 | h1 | h1 | h1
      · exact hr h1
      · exact ho h1
      · exact isSome_not_isNone hm h1
      · exact hn (blkR h1)
      · exact hn (itR h1)
      · exact hn (hdrR h1)
  -- A byte the entry has mapped, not the runtime's, off the stack, in no live block, neither `IN_TASK` nor the header's.
  have offF : ∀ q, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ scratchRet m (S + 224) q → ¬ InLive C.σ q →
      ¬ InRange C.it 1 q → ¬ C.Hdr .xor q → ¬ W q := fun q hm ho hr hl hi hh hw ↦ by
    rcases (hW q hw).1 with h1 | h1 | h1 | h1 | h1 | h1
    · exact hr h1
    · exact ho h1
    · exact isSome_not_isNone hm h1
    · exact hl (blkL h1)
    · exact hi h1
    · exact hh h1
  have pool : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ W q := fun q hq ↦ by
    have h' := E.shared.2.2.2.1 q (.inl (.inl hq))
    exact offR q ((h.pool hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq) h'.2.1 h'.1
      fun ⟨r, hr, hin⟩ ↦ h'.2.2.2 ⟨r, List.mem_append_right _ hr, hin⟩
  have inPool : ∀ {o}, o + 8 ≤ poolBytes → ∀ i < 8, PoolMem C.p C.wp C.T m.dmem (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ ⟨hT, .inl (BarFix.sub (inRange_ofLt hi) ho (by decide))⟩
  exact
    { since := w.since.trans (CallSince.write hk (PoolAt.array (h.pool hT).pool).2 fun q hq ↦ hs q (pool q
        ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide) (by decide)))
          fun hq ↦ .inr (.inl hq)⟩))
      live := w.live
      workers := w.workers.of_agree fun i hi ↦ hs _ (pool _ (inPool (by decide) i hi))
      len := w.len.of_agree fun i hi ↦ hs _ (pool _ (inPool (by decide) i hi))
      stat := fun q hq ↦ by
        have hF : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
            InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q :=
          hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ .inr (.inl hq)
        obtain ⟨h1, h2, h3, h4, -⟩ := h.fixed q (.inl (CallG.fixed_of hF))
        refine (hs q (offF q h1 h2 h4 h3 (fun hit ↦ ?_) (h.noHdr hF .xor))).trans (w.stat q hq)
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
        exact (hs q (offR q ((E.shared.2.2.2.2.2 hT).1 q (.inr hq)) h'.2.1 h'.1 (E.ro hT q hq))).trans (w.ro q hq)
      rt := RtAt.of_same w.rt hk hs (fun q hq ↦ (hW q hq).2.1) fun l hl i hi hq ↦
        (hW _ hq).2.2 l hl i hi (by simp [InRange])
      tls := fun i hi ↦ by
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := w.tls i hi
        refine ⟨LocalJob.scratchAt_congr t1 (fun q hq ↦ hs q ?_) fun j hj ↦ hk _ (t1.2.2.2.2.2.2.2.1 j hj), t2, t3, t4, t5,
          fun q hq ↦ ⟨hk q (t6 q hq).1, (t6 q hq).2.1, (t6 q hq).2.2⟩, t7⟩
        obtain ⟨h1, h2, h3, h4, -⟩ := h.fixed q (.inr ⟨hT, i, hi, hq⟩)
        exact offF q h1 h2 h4 h3 (fun hit ↦ h.scrApart q ⟨hT, i, hi, .inl hq⟩ (.inr (.inr (.inl hit))))
          fun hh ↦ h.scrApart q ⟨hT, i, hi, .inl hq⟩ (.inl ⟨.xor, .inl hh⟩) }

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
call with `AppendCallSite`, `PoolWay` holds at `AtXCleared`, for the runtime's state at the head's end. -/
theorem AtXCleared.way {st : MachineState} (hs : AtXCleared K0 rt S C m st) (h : AppendCallSite rt S Sw Sd C m)
    (hT : 2 ≤ C.T) : ∃ σ, PoolWay rt C m σ C.lines st.data.dmem := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, d95, -, r, hk, hm, hx⟩ := hs
  obtain ⟨⟨-, -, -, -, hk2, hs2, -⟩, -⟩ := hx
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hla : LiveApart σ' m0.dmem := r.rs.rt.2.1
  have w0 : PoolWay rt C m σ' C.lines m0.dmem :=
    (((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt).way h hT
  have hcap : chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≤ hc.cap.toNat := r.rsz.capC
  -- From `m0` to `d95`: the spill slot and the inline rows.
  have w1 : PoolWay rt C m σ' C.lines d95 := by
    refine PoolWay.of_write h hT (W := fun q ↦ InRange (slot C.F 32) 16 q ∨ ¬ OffRows .drow (xLayout C hv dp cp) q)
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
  refine ⟨σ', PoolWay.of_write h hT w1 hk2 hs2 fun q hq ↦ ?_⟩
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
    have h63 : 24 * hc.cap.toNat < 2 ^ 63 := (hla.2.2 _ hb).2.2.2.1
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

#guard_axioms PoolWay.of_write
#guard_axioms XHead.chunkLoose
#guard_axioms XHead.bufLoose
#guard_axioms AtXCleared.way

end ProverX64V3Clmul.Trace.Append.Body
