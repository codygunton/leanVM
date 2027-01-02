module

public import ProverX64V3Clmul.Trace.Append.Body.XDropWay

/-!
# From the end of the `XOR` table's dispatch through the frees (x86-64)

`append_xdrop`: from `AtXCleared` (the test before `dst`'s `free`), for a call with `AppendCallPre` and `free`'s contract
`FreeSpec` at the call's stack of `S` bytes, `RowSet::append` frees `dst` (unless its capacity, the chunks' count, is `0`), then
the tasks (unless their capacity is `0`), and reaches `.LBB507_105` (`AtXDropped`), where the next table's tasks' `Vec` is set up.

`AtXDropped` keeps the two frees apart: for each, the capacity `0` and nothing changed, or the block freed (`XFree`). The freed
blocks are `dst`'s `(dp, 8 · chunks)` and the tasks' `(hv.ptr, 32 · capacity)`, live at the head's end (`DstOk.live`,
`XHead.tlive`) and apart from each other.

What survives the frees, which may unmap the blocks:

- the `XOR` table's `RowSet` words, `IN_TASK`, its chunks' rows and its chunks' buffer (`XTab`): their bytes are as at the dispatch's
  end (in `AtXDropped`), so `IN_TASK` is still `0` (`AtXDropped.inTask`);
- the runtime's state (`RtAt`, in `AtXDropped`);
- with two threads or more, the way to a dispatch (`AtXDropped.way`): `PoolWayNew.of_free`, the blocks made of bytes that the runtime
  owned at the entry, that were unmapped there or that were the old chunks' buffer's (`DstOk.fresh`, `LoopRt.freshT`).

`XHead.endW` gathers the writes from the head's end to the dispatch's end: the spill slot, the inline rows, `IN_TASK`, the table's
length and the chunks' lengths (`XEW`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Kraken.Labels]

/-- **The bytes that the `XOR` table's dispatch writes after its head**: the spill slot, the inline rows, `IN_TASK`, the table's
length and the chunks' lengths from chunk `start / 2^14` on. -/
def XEW (C : CallG) (hv : VecHdr) (dp : BitVec 64) (cp : Nat → BitVec 64) (hc : VecHdr) (q : BitVec 64) : Prop :=
  InRange (slot C.F 32) 16 q ∨ ¬ OffRows .drow (xLayout C hv dp cp) q ∨ InRange C.it 1 q ∨
    InRange (C.sf + BitVec.ofNat 64 24) 8 q ∨
    ∃ c, C.start .xor / 16384 ≤ c ∧ c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ∧
      InRange (centry hc.ptr c + 16#64) 8 q

/-- **The `XOR` table's bytes**: `IN_TASK`, its `RowSet` words, its chunks' rows and its chunks' buffer. -/
def XTab (C : CallG) (hc : VecHdr) (cp : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  InRange C.it 1 q ∨ C.Hdr .xor q ∨
    (∃ c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0), InRange (cp c) Tbl.xor.cb q) ∨
    InRange hc.ptr (24 * hc.cap.toNat) q

end

section
variable [Host]

/-- **After the frees** (`.LBB507_105`, directive 13 of `xDropSeg`): the dispatch's end at `stE` (`AtXCleared`'s witnesses); `dst`
freed from the runtime at `σ'` to `σ1` and memory `d1`, or its capacity (the chunks' count) `0`; the tasks freed from there to
`σF` and the machine's memory, or their capacity `0`; RSP `F`, RBX the `RowSet`, R14 the parts' array; the runtime's state at
`σF`; the `XOR` table's bytes as at the dispatch's end. -/
def AtXDropped (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2 m0 d95 stE σ1 d1 σF,
    ((C.Q .xor).idx (C.Q .xor).P 0 < 2 ∨ C.T < 2) ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0 ∧
    Kept m0.dmem d95 ∧
    MemAt (xSpillM C.F m0) 16 (doneTo .drow (xLayout C hv dp cp) 0 ((C.Q .xor).idx (C.Q .xor).P 0) 0 m0.dmem) d95 ∧
    XJEnd (K0 + b119Offset) C.F C.sf hc.ptr C.it (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) (C.start .xor)
      (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) d95 (C.Q .xor).pp stE ∧
    ((chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) = 0 ∧ σ1 = σ' ∧ d1 = stE.data.dmem) ∨
      (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≠ 0 ∧
        XFree rt S C.F σ' stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)))) ∧
    ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ st.data.dmem = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF st.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
    st.pc = Host.addrOf (K0 + b129Offset) ∧ reg st.data .rsp = C.F ∧ st.data.df = false ∧ reg st.data .rbx = C.sf ∧
    reg st.data .r14 = (C.Q .xor).pp ∧ RtAt rt σF st.data.dmem ∧
    ∀ q, XTab C hc cp q → st.data.dmem.get? q = stE.data.dmem.get? q

end

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {F : BitVec 64} {σ σ' : RtState} {d d' : DataMem} {b : BitVec 64 × Nat}

/-- **A byte a free keeps**: mapped, not the runtime's, off the call's stack and none of the block's. -/
theorem XFree.keepAt (x : XFree rt S F σ d σ' d' b) {q : BitVec 64} (hm : (d.get? q).isSome) (ho : ¬ σ.own q)
    (hs : ¬ InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) q) (hb : ¬ InRange b.1 b.2 q) :
    d'.get? q = d.get? q ∧ (d'.get? q).isSome ∧ ¬ σ'.own q := by
  refine ⟨x.same q fun h' ↦ ?_, x.kept q (fun h' ↦ h'.elim ho hb) hm, fun h' ↦ ?_⟩
  · rcases h' with h' | h' | h' | h'
    · exact ho h'
    · exact hs h'
    · exact hb h'
    · exact isSome_not_isNone hm h'
  · rcases x.own q h' with h' | h' | h'
    · exact ho h'
    · exact isSome_not_isNone hm h'
    · exact hb h'

/-- **A frame's word from `F + 0` to `F + 168` survives a free** of a live block: it is off the call's stack and in no live block. -/
theorem XFree.frameWord {m0 : MachineData} {hb : BitVec 64} (x : XFree rt S F σ d σ' d' b) (hF : FrameFit S F)
    (hr : RsRt rt S m0 F (fun _ ↦ False) hb σ d) (hbl : b ∈ σ.live) {o v : Nat} (ho : o + 8 ≤ 168)
    (hw : WordAt d (slot F o) 8 v) : WordAt d' (slot F o) 8 v :=
  hw.of_agree fun i hi ↦ by
    have hlow : low F S (slot F o + BitVec.ofNat 64 i) := slot_range_low hF (o := o) (n := 8) (by omega) (inRange_off0 hi (by decide))
    obtain ⟨h1, h2, h3⟩ := hr.lowOk _ hlow
    refine (x.keepAt h1 h2 (fun hs ↦ ?_) fun hin ↦ h3 ⟨b, hbl, hin⟩).1
    have e2 := hF.slot_toNat (o := o) (by omega)
    have hl := hF.lowBase
    have hh := hF.hi
    have hlo := hF.lo
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hl]; omega), toNat_add_ofNat _ _ (by omega), hl, e2] at hs
    omega

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {m0 : MachineData}

/-- **The writes from the head's end to the dispatch's end** (`XEW`): memory kept mapped; each written byte loose (`XLoose`),
not the runtime's, apart from the GOT slots, and the spill slot's or off the frame and the stack below it. -/
theorem XHead.endW (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0)
    {d95 dE : DataMem} (hk : Kept m0.dmem d95)
    (hm : MemAt (xSpillM C.F m0) 16 (doneTo .drow (xLayout C hv dp cp) 0 ((C.Q .xor).idx (C.Q .xor).P 0) 0 m0.dmem) d95)
    (hk2 : Kept d95 dE)
    (hs2 : SameOutside d95 dE (fun q ↦ InRange C.it 1 q ∨ InRange (C.sf + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, C.start .xor / 16384 ≤ c ∧ c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ∧
        InRange (centry hc.ptr c + 16#64) 8 q)) :
    Kept m0.dmem dE ∧ SameOutside m0.dmem dE (XEW C hv dp cp hc) ∧
      ∀ q, XEW C hv dp cp hc q → XLoose S C m q ∧ ¬ σ'.own q ∧ GotApart q 1 ∧
        (InRange (slot C.F 32) 16 q ∨ ¬ low C.F S q) := by
  have hF : FrameFit S C.F := h.frameFit
  have hla : LiveApart σ' m0.dmem := r.rs.rt.2.1
  have hcap : chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≤ hc.cap.toNat := r.rsz.capC
  refine ⟨fun q hq ↦ hk2 q (hk q hq), fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [XEW, not_or] at hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    rw [hs2 q fun h' ↦ h'.elim h3 fun h' ↦ h'.elim h4 h5, hm q fun hsc ↦ h1 (xSpillM_scratch.mp hsc)]
    exact doneTo_out (r.ctx h).hc (Classical.not_not.mp h2) 0 _ 0 m0.dmem
  · rcases hq with hq | hq | hq | hq | ⟨c, -, hcN, hq⟩
    · have hlow := slot_range_low hF (by omega) hq
      exact ⟨.inl (h.low_scr hlow), (r.rs.lowOk q hlow).2.1,
        GotApart.mono h.got fun p hp ↦ by rw [eq_of_inRange_one hp]; exact inRange_le hlow (by omega), .inl hq⟩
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
      refine ⟨?_, (r.liveW hl hin).1, (r.liveW hl hin).2, .inr fun hlow ↦ (r.rs.lowOk q hlow).2.2 ⟨_, hl, hin⟩⟩
      rcases r.chunkLoose hcN hin with h1 | h1 | h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl h1))
      · exact .inr (.inr (.inr (.inl h1)))
    · have hfx := h.fixed q (.inl (.inr (.inr (.inl hq))))
      exact ⟨.inr (.inr (.inr (.inr (.inl hq)))), (r.fixedW h (.inr (.inr (.inl hq)))).1,
        (r.fixedW h (.inr (.inr (.inl hq)))).2, .inr fun hlow ↦ hfx.2.2.2.1 (h.low_scr hlow)⟩
    · have hH : C.Hdr .xor q := by
        rw [← addr_of_sub' (C.sf + BitVec.ofNat 64 24) q]
        have hj : (q - (C.sf + BitVec.ofNat 64 24)).toNat < 8 := hq
        unfold CallG.Hdr
        rw [xorHb, add_ofNat_add_ofNat]
        exact inRange_off0 (by omega) (by decide)
      have hfx := h.fixed q (.inl (.inl ⟨.xor, .inl hH⟩))
      exact ⟨.inr (.inr (.inr (.inr (.inr hH)))), (r.fixedW h (.inl ⟨.xor, .inl hH⟩)).1,
        (r.fixedW h (.inl ⟨.xor, .inl hH⟩)).2, .inr fun hlow ↦ hfx.2.2.2.1 (h.low_scr hlow)⟩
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
      refine ⟨?_, (r.liveW hb hin).1, (r.liveW hb hin).2, .inr fun hlow ↦ (r.rs.lowOk q hlow).2.2 ⟨_, hb, hin⟩⟩
      rcases r.bufLoose hc0 hin with h1 | h1 | h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl h1))
      · exact .inr (.inr (.inr (.inl h1)))

/-- **The tasks' block** (capacity not `0`): live at the head's end, its bytes live at the tasks' loop's end and in no block live
at the entry (`LoopRt.freshT`), and it is not `dst`'s block. -/
theorem XHead.tasksIn (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0)
    (hcap : hv.cap.toNat ≠ 0) :
    (hv.ptr, 32 * hv.cap.toNat) ∈ σ'.live ∧
      (∀ q, InRange hv.ptr (32 * hv.cap.toNat) q → InLive σT q ∧ ¬ InLive C.σ q) ∧
      (hv.ptr, 32 * hv.cap.toNat) ≠ (dp, 8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) := by
  have hc0 : hv.cap ≠ 0 := fun e ↦ hcap (by rw [e]; rfl)
  have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
    simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
  have hla := h.la
  have tin : ∀ q, InRange hv.ptr (32 * hv.cap.toNat) q → InLive σT q ∧ ¬ InLive C.σ q := fun q hq ↦
    ⟨⟨_, (r.loop.live _ hmem).1, hq⟩, fun hl ↦ (r.loop.freshT q ⟨_, hmem, hq⟩).elim (InLive.not_own hla hl)
      (isSome_not_isNone (InLive.mapped hla hl))⟩
  refine ⟨(r.tlive _ hmem).1, tin, fun e ↦ ?_⟩
  have hpos : 0 < 32 * hv.cap.toNat := by omega
  have h0 : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by unfold InRange; simp; omega
  obtain ⟨hT1, hT2⟩ := tin _ h0
  have hd : InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) hv.ptr := by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only at e1 e2
    rw [← e1, ← e2]
    exact h0
  refine (r.dst.off _ hd).2 ⟨hT1, fun ⟨b', hb', hin⟩ ↦ hT2 ⟨b', ?_, hin⟩⟩
  exact h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb')))

/-- **The `XOR` table's bytes at the dispatch's end** (`XTab`): mapped, not the runtime's, off the frame and the stack below it,
none of `dst`'s block's and none of the tasks'. -/
theorem XHead.tabOff (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0)
    {dE : DataMem} (hkE : Kept m0.dmem dE) {q : BitVec 64} (hq : XTab C hc cp q) :
    (dE.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ low C.F S q ∧
      ¬ InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) q ∧
      ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
  have hla : LiveApart σ' m0.dmem := r.rs.rt.2.1
  have hlaE := h.la
  have hE : EntrySince rt S C .xor m σ' m0.dmem :=
    ((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt
  have bufL : ∀ {q}, InRegions ((C.hc0 .xor).block 24) q → InLive C.σ q := fun ⟨b', hb', hin⟩ ↦
    ⟨b', h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb'))), hin⟩
  have dstL : ∀ {q}, InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) q → InLive σ' q :=
    fun {q} hq ↦ ⟨_, r.dst.live (show 0 < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) by
      unfold InRange at hq; omega), hq⟩
  have tasksL : ∀ {q}, InRange hv.ptr (32 * hv.cap.toNat) q → InLive σ' q ∧ InLive σT q ∧ ¬ InLive C.σ q := fun {q} hq ↦ by
    have hcap : hv.cap.toNat ≠ 0 := by unfold InRange at hq; omega
    obtain ⟨h1, h2, -⟩ := r.tasksIn h hcap
    exact ⟨⟨_, h1, hq⟩, h2 q hq⟩
  -- A fixed byte and a byte of a live block.
  have fixedT : C.Fixed m.dmem q → (dE.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ low C.F S q ∧
      ¬ InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) q ∧
      ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun hf ↦ by
    have hfx := h.fixed q (.inl hf)
    have hoff := r.fixedOff h hf
    exact ⟨hkE q (hE.kept q (fun hw ↦ hw.elim hfx.2.1 fun hb ↦ hfx.2.2.1 (bufL hb)) hfx.1), (r.fixedW h hf).1,
      fun hl ↦ hfx.2.2.2.1 (h.low_scr hl), fun hd ↦ hoff (dstL hd), fun ht ↦ hoff (tasksL ht).1⟩
  have liveT : InLive σ' q → (dE.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ low C.F S q := fun hl ↦
    ⟨hkE q (InLive.mapped hla hl), InLive.not_own hla hl, fun hlow ↦ (r.rs.lowOk q hlow).2.2 hl⟩
  rcases hq with hq | hq | ⟨c, hcN, hq⟩ | hq
  · exact fixedT (.inr (.inr (.inl hq)))
  · exact fixedT (.inl ⟨.xor, .inl hq⟩)
  · have hl : (cp c, Tbl.xor.cb) ∈ σ'.live := by rw [r.call.live]; exact r.rsz.chunks _ hcN
    obtain ⟨h1, h2, h3⟩ := liveT ⟨_, hl, hq⟩
    refine ⟨h1, h2, h3, fun hd ↦ r.dst.noChunk q hd c hcN hq, fun ht ↦ ?_⟩
    obtain ⟨-, hT1, hT2⟩ := tasksL ht
    by_cases hc0 : c < C.c0 .xor
    · have e : cp c = C.cp0 .xor c := r.rsz.old c hc0
      refine hT2 ⟨(C.cp0 .xor c, Tbl.xor.cb), h.blk_live (List.mem_append_left _
        (CallG.mem_sfBlks (List.mem_append_right _ (List.mem_map.2 ⟨c, List.mem_range.2 hc0, rfl⟩)))), ?_⟩
      show InRange (C.cp0 .xor c) Tbl.xor.cb q
      rw [← e]
      exact hq
    · exact hT2 (bufL (r.rsz.new c (Nat.le_of_not_lt hc0) hcN q hq hT1))
  · have hcap : chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≤ hc.cap.toNat := r.rsz.capC
    have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
    have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    have hb : (hc.ptr, 24 * hc.cap.toNat) ∈ σ'.live := by rw [r.call.live]; exact (r.rsz.live _ hmem).1
    obtain ⟨h1, h2, h3⟩ := liveT ⟨_, hb, hq⟩
    refine ⟨h1, h2, h3, fun hd ↦ (r.dst.off q hd).1 ⟨_, hmem, hq⟩, fun ht ↦ ?_⟩
    obtain ⟨-, hT1, hT2⟩ := tasksL ht
    by_cases hob : InRegions ((C.hc0 .xor).block 24) q
    · exact hT2 (bufL hob)
    · exact (r.rsz.fixed q hT1 hob).2.1 ⟨_, hmem, hq⟩

/-- **The frees** (x86-64): from the end of the `XOR` table's dispatch (`AtXCleared`), for a call with `AppendCallPre`, under
`free`'s contract `FreeSpec` at the call's stack, the pinned code, placed at `K0`, frees `dst` and the tasks (each unless its capacity
is `0`) and reaches `.LBB507_105` (`AtXDropped`). -/
theorem append_xdrop (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) (hfree : FreeSpec rt S) {st : MachineState}
    (hs : AtXCleared K0 rt S C m st) : Eventually (step1 Host.exe) (AtXDropped K0 rt S C m) st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, d95, hfew, r, hk, hm, hx⟩ := hs
  have hx' := hx
  obtain ⟨⟨hpc, hrsp, hdf, hrbx, hk2, hs2, -⟩, hr14⟩ := hx'
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨hkE, hsE, hW⟩ := r.endW h hk hm hk2 hs2
  have ht := (append_call_pre h).rtab .xor
  have hyy := (append_call_pre h).thyp .xor
  have hry : RHyp S C.F (fun _ ↦ False) (rszCtx C m σT dT).hb :=
    ⟨hyy.frame, hyy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hyy.keepLow q (hyy.zKeep q (ht.zHdr q hq)),
      fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  have hrE : RsRt rt S m C.F (fun _ ↦ False) (rszCtx C m σT dT).hb σ' st.data.dmem :=
    ⟨RtAt.of_same r.rs.rt hkE hsE (fun q hq ↦ (hW q hq).2.1)
      (fun l hl i hi hq ↦ (hW _ hq).2.2.1 l hl i hi (by simp [InRange])),
      fun q hq ↦ ⟨hkE q (r.rs.lowOk q hq).1, (r.rs.lowOk q hq).2⟩, fun q hq ↦ ⟨hkE q (r.rs.hdrOk q hq).1, (r.rs.hdrOk q hq).2⟩,
      fun _ h ↦ h.elim⟩
  -- The frame's words at the dispatch's end: as at the head's end.
  have fw : ∀ {o v : Nat}, 48 ≤ o → o + 8 ≤ 168 → WordAt m0.dmem (slot C.F o) 8 v → WordAt st.data.dmem (slot C.F o) 8 v :=
    fun {o v} ho1 ho2 hw ↦ hw.of_agree fun i hi ↦ hsE _ fun hq ↦ by
      have hlow : low C.F S (slot C.F o + BitVec.ofNat 64 i) :=
        slot_range_low hF (o := o) (n := 8) (by omega) (inRange_off0 hi (by decide))
      rcases (hW _ hq).2.2.2 with hs | hs
      · have e1 := hF.slot_toNat (o := 32) (by omega)
        have e2 := hF.slot_toNat (o := o) (by omega)
        have hh := hF.hi
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), e1, e2] at hs
        omega
      · exact hs hlow
  set Cn := chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) with hCn
  have hEn : C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0 < 2 ^ 62 := h.rowsLt .xor
  have hc64 : Cn < 2 ^ 64 := by rw [hCn]; unfold chunksOf; omega
  have hcw : WordAt st.data.dmem (slot C.F 104) 8 Cn := fw (by omega) (by omega) r.words.dcap
  have hpw : WordAt st.data.dmem (slot C.F 112) 8 dp.toNat := fw (by omega) (by omega) r.words.dptr
  have htc : WordAt st.data.dmem (slot C.F 56) 8 hv.cap.toNat := fw (by omega) (by omega) r.frame.cap
  have htp : WordAt st.data.dmem (slot C.F 64) 8 hv.ptr.toNat := fw (by omega) (by omega) r.frame.ptr
  have hl1 : Cn ≠ 0 → (dp, 8 * Cn) ∈ σ'.live := fun h0 ↦ r.dst.live (Nat.pos_of_ne_zero h0)
  have hp := xDropSeg_placed hcode
  have e44 : b119Offset + 44 = b125Offset + 2 := by decide
  have hpc' : st.pc = Host.addrOf (K0 + b125Offset + 2) := by rw [hpc, Nat.add_assoc, e44, ← Nat.add_assoc]
  have stkLow : ∀ {q}, ¬ low C.F S q → ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q :=
    fun hl hs ↦ hl (inRange_le hs (by omega))
  refine (xd_44 hp hfree hry hrE hpc' hrsp hdf hc64 hcw hpw hl1).bind fun st1 hst1 ↦ ?_
  obtain ⟨hpc1, hrsp1, hdf1, hrbx1, hr141, hcase1⟩ := hst1
  -- After `dst`'s free: the runtime at `σ1`.
  obtain ⟨σ1, hr1, hdst⟩ : ∃ σ1, RsRt rt S m C.F (fun _ ↦ False) (rszCtx C m σT dT).hb σ1 st1.data.dmem ∧
      ((Cn = 0 ∧ σ1 = σ' ∧ st1.data.dmem = st.data.dmem) ∨
        (Cn ≠ 0 ∧ XFree rt S C.F σ' st.data.dmem σ1 st1.data.dmem (dp, 8 * Cn))) := by
    rcases hcase1 with ⟨h0, hd⟩ | ⟨h0, σ1, x, hr1⟩
    · exact ⟨σ', hd ▸ hrE, .inl ⟨h0, rfl, hd⟩⟩
    · exact ⟨σ1, hr1, .inr ⟨h0, x⟩⟩
  have htc1 : WordAt st1.data.dmem (slot C.F 56) 8 hv.cap.toNat := by
    rcases hdst with ⟨-, -, hd⟩ | ⟨h0, x⟩
    · rw [hd]; exact htc
    · exact x.frameWord hF hrE (hl1 h0) (by omega) htc
  have htp1 : WordAt st1.data.dmem (slot C.F 64) 8 hv.ptr.toNat := by
    rcases hdst with ⟨-, -, hd⟩ | ⟨h0, x⟩
    · rw [hd]; exact htp
    · exact x.frameWord hF hrE (hl1 h0) (by omega) htp
  have hl2 : hv.cap.toNat ≠ 0 → (hv.ptr, 32 * hv.cap.toNat) ∈ σ1.live := fun h0 ↦ by
    obtain ⟨h1, -, h3⟩ := r.tasksIn h h0
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact h1
    · rw [x.live]; exact (List.mem_erase_of_ne h3).mpr h1
  -- The table's bytes after `dst`'s free.
  have tab1 : ∀ q, XTab C hc cp q → st1.data.dmem.get? q = st.data.dmem.get? q ∧ (st1.data.dmem.get? q).isSome ∧
      ¬ σ1.own q ∧ ¬ low C.F S q ∧ ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun q hq ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := r.tabOff h hkE hq
    rcases hdst with ⟨-, rfl, hd⟩ | ⟨-, x⟩
    · rw [hd]; exact ⟨rfl, h1, h2, h3, h5⟩
    · obtain ⟨e1, e2, e3⟩ := x.keepAt h1 h2 (stkLow h3) h4
      exact ⟨e1, e2, e3, h3, h5⟩
  refine (xd_103 hp hfree hry hr1 hpc1 hrsp1 hdf1 (hv.cap.isLt) htc1 htp1 hl2).mono
    fun st2 hst2 ↦ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hrbx2, hr142, hcase2⟩ := hst2
  have e13 : b125Offset + 13 = b129Offset := by decide
  obtain ⟨σF, hrtF, htask, tab2⟩ : ∃ σF, RtAt rt σF st2.data.dmem ∧
      ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ st2.data.dmem = st1.data.dmem) ∨
        (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 st1.data.dmem σF st2.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
      ∀ q, XTab C hc cp q → st2.data.dmem.get? q = st1.data.dmem.get? q := by
    rcases hcase2 with ⟨h0, hd⟩ | ⟨h0, σF, x, hrF⟩
    · exact ⟨σ1, hd ▸ hr1.rt, .inl ⟨h0, rfl, hd⟩, fun q _ ↦ by rw [hd]⟩
    · refine ⟨σF, x.rt, .inr ⟨h0, x⟩, fun q hq ↦ ?_⟩
      obtain ⟨-, h2, h3, h4, h5⟩ := tab1 q hq
      exact (x.keepAt h2 h3 (stkLow h4) h5).1
  refine ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, d95, st, σ1, st1.data.dmem, σF, hfew, r, hk, hm, hx, ?_, htask,
    ?_, hrsp2, hdf2, hrbx2.trans (hrbx1.trans hrbx), hr142.trans (hr141.trans hr14), hrtF, fun q hq ↦ (tab2 q hq).trans (tab1 q hq).1⟩
  · rcases hdst with ⟨h0, e, hd⟩ | ⟨h0, x⟩
    · exact .inl ⟨h0, e, hd⟩
    · exact .inr ⟨h0, x⟩
  · rw [hpc2, Nat.add_assoc, e13]

/-- **`IN_TASK` is still `0`** after the frees. -/
theorem AtXDropped.inTask {st : MachineState} (hs : AtXDropped K0 rt S C m st) : WordAt st.data.dmem C.it 1 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, stE, _, _, _, -, -, -, -, hx, -, -, -, -, -, -, -, -, htab⟩ := hs
  obtain ⟨⟨-, -, -, -, -, -, hit, -⟩, -⟩ := hx
  exact hit.of_agree fun i hi ↦ htab _ (.inl (inRange_off0 hi (by decide)))

/-- **The pool's way after the frees** (x86-64): with two threads or more, for a call with `AppendCallSite`, `PoolWayNew` holds at
`AtXDropped`, for the runtime's state after the frees. -/
theorem AtXDropped.way {st : MachineState} (hs : AtXDropped K0 rt S C m st) (h : AppendCallSite rt S Sw Sd C m)
    (hT : 2 ≤ C.T) : ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, d95, stE, σ1, d1, σF, -, r, hk, hm, hx, hdst, htask, -⟩ := hs
  obtain ⟨⟨-, -, -, -, hk2, hs2, -⟩, -⟩ := hx
  have hP := h.toAppendCallPre
  obtain ⟨hkE, hsE, hW⟩ := r.endW hP hk hm hk2 hs2
  have w0 : PoolWayNew rt C m σ' C.lines m0.dmem :=
    (((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt).way h hT
  have wE := PoolWayNew.of_write h hT w0 hkE hsE fun q hq ↦ ⟨(hW q hq).1, (hW q hq).2.1, (hW q hq).2.2.1⟩
  have w1 : PoolWayNew rt C m σ1 C.lines d1 := by
    rcases hdst with ⟨-, rfl, rfl⟩ | ⟨h0, x⟩
    · exact wE
    · exact PoolWayNew.of_free h hT wE x (r.dst.live (Nat.pos_of_ne_zero h0)) fun q hq ↦ r.loop.fresh_entry (r.dst.fresh q hq)
  rcases htask with ⟨-, rfl, hd⟩ | ⟨h0, x⟩
  · exact ⟨σF, by rw [hd]; exact w1⟩
  · obtain ⟨h1, -, h3⟩ := r.tasksIn hP h0
    have hl : (hv.ptr, 32 * hv.cap.toNat) ∈ σ1.live := by
      rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x1⟩
      · exact h1
      · rw [x1.live]; exact (List.mem_erase_of_ne h3).mpr h1
    have hc0 : hv.cap ≠ 0 := fun e ↦ h0 (by rw [e]; rfl)
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    exact ⟨σF, PoolWayNew.of_free h hT w1 x hl fun q hq ↦
      (r.loop.freshT q ⟨_, hmem, hq⟩).elim .inl fun h' ↦ .inr (.inl h')⟩

end

end

#guard_axioms XFree.keepAt
#guard_axioms XFree.frameWord
#guard_axioms XHead.endW
#guard_axioms XHead.tasksIn
#guard_axioms XHead.tabOff
#guard_axioms append_xdrop
#guard_axioms AtXDropped.inTask
#guard_axioms AtXDropped.way

end ProverX64V3Clmul.Trace.Append.Body
