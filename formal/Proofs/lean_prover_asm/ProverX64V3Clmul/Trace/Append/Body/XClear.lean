module

public import ProverX64V3Clmul.Trace.Append.Body.XFix

/-!
# The end of the `XOR` table's dispatch, from the inline path (x86-64)

`append_xclear`: from `.LBB507_95` after the inline tasks (`AtXEnd`) or with none (`AtXNone`), for a call with `AppendCallPre`,
`RowSet::append` clears `IN_TASK`, sets the `XOR` table's chunks' lengths, stores its length `E`, and reaches `AtXCleared`: the test
before `dst`'s `free` (`cmpq $0, 104(%rsp)`, directive 44 of `xEndSeg`, two directives after `.LBB507_101`). The frees and what
follows are not here.

What the end reads (`XCl`) is the head's state's (`XHead.cl`): the frame's words, the `RowSet`'s chunks' `Vec` (the resize's, kept by
the call of `__tls_get_addr` and the head: `XHead.hdrWords`) and the table's old length (the entry's: `XHead.lenWord`), and the
places of `IN_TASK` and of the chunks' entries; the inline rows change none of them (in no live block but the chunks, and off the
spill slot).

At `AtXCleared`: the memory `d95` at `.LBB507_95` (the head's `m0`, with the inline rows written outside the spill slot), but
`IN_TASK` is `0`, the chunks' lengths from chunk `start / 2^14` on are their rows (`xLen`), the table's length is `E`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **The `XOR` table's dispatch ended, from the inline path** (directive 44 of `xEndSeg`, before `dst`'s `free`): fewer than two
tasks or threads; the head's state at `m0`; the memory `d95` at `.LBB507_95`, `m0`'s with the inline rows written outside the
spill slot; from `d95`, `IN_TASK` `0`, the chunks' lengths and the table's length set, R14 the parts' array (`XJEnd`). -/
def AtXCleared (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2 m0 d95, ((C.Q .xor).idx (C.Q .xor).P 0 < 2 ∨ C.T < 2) ∧
    XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0 ∧ Kept m0.dmem d95 ∧
    MemAt (xSpillM C.F m0) 16 (doneTo .drow (xLayout C hv dp cp) 0 ((C.Q .xor).idx (C.Q .xor).P 0) 0 m0.dmem) d95 ∧
    XJEnd (K0 + b119Offset) C.F C.sf hc.ptr C.it (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) (C.start .xor)
      (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) d95 (C.Q .xor).pp st

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

variable {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
  {md : MachineData}

/-- A fixed byte (`CallG.Fixed`) is in no live block at the head's end. -/
theorem XHead.fixedOff (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    {q : BitVec 64} (hq : C.Fixed m.dmem q) : ¬ InLive σ' q := by
  have hE : EntrySince rt S C .xor m σ' md.dmem :=
    ((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt
  have hfx := h.fixed q (.inl hq)
  rintro ⟨b, hb, hin⟩
  by_cases hb0 : b ∈ C.σ.live
  · exact hfx.2.2.1 ⟨b, hb0, hin⟩
  · rcases hE.grow b hb hb0 q hin with ho | hn | ⟨b', hb', hin'⟩
    · exact hfx.2.1 ho
    · exact isSome_not_isNone hfx.1 hn
    · have hmem : b' ∈ C.sfBlks := List.mem_flatMap.mpr ⟨.xor, by simp [Tbl.all], List.mem_append_left _ hb'⟩
      exact hfx.2.2.1 ⟨b', (h.live b' (List.mem_append_left _ hmem)).1, hin'⟩

omit [Host] in
theorem xorHb (sf : BitVec 64) : sf + BitVec.ofNat 64 Tbl.xor.H = sf := add_ofNat_zero sf

/-- **The `XOR` table's chunks' `Vec` at the head's end**: the resize's pointer and count, kept by the call of `__tls_get_addr`
(the header is neither the runtime's nor on the frame) and by the head (neither `F + 8` nor `IN_TASK`). -/
theorem XHead.hdrWords (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) :
    WordAt md.dmem (C.sf + 8#64) 8 hc.ptr.toNat ∧
      WordAt md.dmem (C.sf + 16#64) 8 (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) := by
  have hF := h.frameFit
  have hk : ∀ q, hdr (C.sf + BitVec.ofNat 64 Tbl.xor.H) q → md.dmem.get? q = dJ.get? q := by
    intro q hq
    have hH : C.Hdr .xor q := inRange_le hq (by decide)
    have hfx := h.fixed q (.inl (.inl ⟨.xor, .inl hH⟩))
    have hnl : ¬ Body.low C.F S q := fun hl ↦ hfx.2.2.2.1 (h.low_scr hl)
    have hok := r.rsz.rs.hdrOk q hq
    refine (r.same q fun hw ↦ hw.elim (fun h8 ↦ hnl (slot_range_low hF (by omega) h8))
      fun hi ↦ (h.hdrApart .xor q hH).2.2.1 hi).trans ?_
    exact r.call.same q fun hw ↦ hw.elim (fun hj ↦ hnl (jobW_low hF hj)) fun hw ↦ hw.elim (fun hc ↦ hnl (callSt_low hF hc))
      fun hw ↦ hw.elim (fun ho ↦ hok.2.1 ho) fun hn ↦ isSome_not_isNone hok.1 hn
  have hv : WordAt dJ (C.sf + BitVec.ofNat 64 Tbl.xor.H + 8#64) 8 hc.ptr.toNat := r.rsz.vec.2
  have hl : WordAt dJ (C.sf + BitVec.ofNat 64 Tbl.xor.H + 16#64) 8
      (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) := r.rsz.len
  have hv' : WordAt md.dmem (C.sf + BitVec.ofNat 64 Tbl.xor.H + 8#64) 8 hc.ptr.toNat := hv.of_agree fun i hi ↦ hk _ (by
    show InRange _ 24 _
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide))
  have hl' : WordAt md.dmem (C.sf + BitVec.ofNat 64 Tbl.xor.H + 16#64) 8
      (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) := hl.of_agree fun i hi ↦ hk _ (by
    show InRange _ 24 _
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide))
  rw [xorHb] at hv' hl'
  exact ⟨hv', hl'⟩

/-- **The `XOR` table's old length at the head's end**: the entry's, kept by the tasks' loop (a fixed byte), the resize (not its
header's 24 bytes, not the runtime's, mapped, not the old buffer's), the call of `__tls_get_addr` and the head. -/
theorem XHead.lenWord (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) :
    WordAt md.dmem (C.sf + BitVec.ofNat 64 24) 8 (C.start .xor) := by
  have hF := h.frameFit
  have hnw := h.sfNw
  have hlen : WordAt m.dmem (C.sf + BitVec.ofNat 64 24) 8 (C.start .xor) := h.len .xor
  refine hlen.of_agree fun i hi ↦ ?_
  set q := C.sf + BitVec.ofNat 64 24 + BitVec.ofNat 64 i with hqdef
  have hq24 : InRange (C.sf + BitVec.ofNat 64 24) 8 q := inRange_off0 hi (by decide)
  have hH : C.Hdr .xor q := by
    unfold CallG.Hdr
    rw [xorHb]
    exact inRange_of_add hq24 (by omega) (by omega)
  have hfixed : C.Fixed m.dmem q := .inl ⟨.xor, .inl hH⟩
  have hfx := h.fixed q (.inl hfixed)
  have hnl : ¬ Body.low C.F S q := fun hl ↦ hfx.2.2.2.1 (h.low_scr hl)
  have hK : (C.ghost m.dmem).Kd .xor q := ⟨.xor, Nat.le_refl _, .inl hfixed⟩
  obtain ⟨hkeep, hnown, -⟩ := r.loop.keep q hK
  have hbuf : ¬ InRegions ((C.hc0 .xor).block 24) q := fun ⟨b, hb, hin⟩ ↦ by
    have hmem : b ∈ C.sfBlks := List.mem_flatMap.mpr ⟨.xor, by simp [Tbl.all], List.mem_append_left _ hb⟩
    exact hfx.2.2.1 ⟨b, (h.live b (List.mem_append_left _ hmem)).1, hin⟩
  have hTs : (dT.get? q).isSome := by rw [hkeep]; exact hfx.1
  have hfresh : ¬ (rszCtx C m σT dT).Fresh q := fun hw ↦ hw.elim hnown fun hw ↦ hw.elim (isSome_not_isNone hTs) hbuf
  have hnhdr : ¬ hdr (rszCtx C m σT dT).hb q := fun hh ↦ by
    have hh' : InRange (C.sf + BitVec.ofNat 64 Tbl.xor.H) 24 q := hh
    rw [xorHb] at hh'
    unfold NoWrap at hnw
    rw [Sym.inRange_iff (by omega)] at hh'
    rw [Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq24
    omega
  have hJs : (dJ.get? q).isSome := r.rsz.kept q (fun hw ↦ hw.elim hnown hbuf) hTs
  -- md ← d2 ← dJ ← dT ← m
  refine (r.same q fun hw ↦ hw.elim (fun h8 ↦ hnl (slot_range_low hF (by omega) h8))
    fun hit ↦ (h.hdrApart .xor q hH).2.2.1 hit).trans ((r.call.same q fun hw ↦ ?_).trans
      ((r.rsz.same q fun hw ↦ ?_).trans hkeep))
  · rcases hw with hj | hc | ho | hn
    · exact hnl (jobW_low hF hj)
    · exact hnl (callSt_low hF hc)
    · exact hfresh (r.rsz.ownR q ho)
    · exact isSome_not_isNone hJs hn
  · rcases hw with hl | hh | hf
    · exact hnl hl
    · exact hnhdr hh
    · exact hfresh hf

/-- **What the dispatch's end reads, at the head's end** (`XCl`). -/
theorem XHead.cl (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) :
    XCl C.F C.sf hc.ptr C.it (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) (C.start .xor)
      (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) md.dmem := by
  have hF := h.frameFit
  have hnw := h.sfNw
  have hla : LiveApart σ' md.dmem := r.rs.rt.2.1
  have hrf := r.frame
  obtain ⟨hPtr, hCn⟩ := r.hdrWords h
  have hLen := r.lenWord h
  have hEn := h.rowsLt .xor
  have hcap : chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≤ hc.cap.toNat := r.rsz.capC
  -- The chunks' buffer: a live block.
  have hbuf : 0 < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) →
      (hc.ptr, 24 * hc.cap.toNat) ∈ σ'.live := fun h0 ↦ by
    have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hcap; simp at hcap; omega
    rw [r.call.live]
    exact (r.rsz.live _ (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])).1
  have hent : ∀ c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0), ∀ i < 8,
      InLive σ' (centry hc.ptr c + 16#64 + BitVec.ofNat 64 i) ∧
        (md.dmem.get? (centry hc.ptr c + 16#64 + BitVec.ofNat 64 i)).isSome := fun c hc' i hi ↦ by
    have hb := hbuf (by omega)
    have hlm : Mapped md.dmem hc.ptr (24 * hc.cap.toNat) ∧ NoWrap hc.ptr (24 * hc.cap.toNat) ∧ hc.ptr ≠ 0 ∧
        24 * hc.cap.toNat < 2 ^ 63 ∧ 0 < 24 * hc.cap.toNat ∧ hc.ptr.toNat + 24 * hc.cap.toNat < 2 ^ 64 := hla.2.2 _ hb
    have e : centry hc.ptr c + 16#64 + BitVec.ofNat 64 i = hc.ptr + BitVec.ofNat 64 (24 * c + 16 + i) := by
      unfold centry
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
        Nat.add_assoc]
    rw [e]
    have hlt : 24 * c + 16 + i < 24 * hc.cap.toNat := by omega
    exact ⟨⟨_, hb, inRange_off0 hlt (by have := hlm.2.2.2.1; omega)⟩, hlm.1 _ hlt⟩
  have hentNw : hc.ptr.toNat + 24 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) < 2 ^ 64 := by
    by_cases h0 : chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) = 0
    · rw [h0]; have := hc.ptr.isLt; omega
    · have : hc.ptr.toNat + 24 * hc.cap.toNat < 2 ^ 64 := (hla.2.2 _ (hbuf (by omega))).2.2.2.2.2
      omega
  have hitOff : ∀ {q}, InRange C.it 1 q → ¬ InLive σ' q := fun hq ↦ (r.itOff h hq).1
  have hit0 : InRange C.it 1 C.it := by simp [InRange]
  have hfxIt := h.fixed C.it (.inl (.inr (.inr (.inl hit0))))
  refine
    { fIt := hrf.wtls
      fSf := hrf.wsf
      fE := hrf.wend
      hPtr := hPtr
      hCn := hCn
      hLen := hLen
      frameM := fun i hi ↦ (r.rs.lowOk _ (frame_low hF hi)).1
      frameNw := hF.noWrap
      hdrM := fun i hi ↦ ?_
      hdrNw := by unfold NoWrap at hnw ⊢; omega
      itM := r.inTask.1
      itNw := by unfold NoWrap; have := C.it.isLt; omega
      itFrame := apart_symm (apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ ?_)
      itHdr := apart_symm (apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ ?_)
      entM := fun c hc' i hi ↦ (hent c hc' i hi).2
      entNw := hentNw
      itEnt := fun c hc' ↦ apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hitOff hin (hent c hc' i hi).1
      lenEnt := fun c hc' ↦ apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
        have hH : C.Hdr .xor (centry hc.ptr c + 16#64 + BitVec.ofNat 64 i) := by
          unfold CallG.Hdr
          rw [xorHb]
          exact inRange_of_add hin (by omega) (by omega)
        exact r.fixedOff h (.inl ⟨.xor, .inl hH⟩) (hent c hc' i hi).1
      cn := rfl
      eLt := hEn
      start := Nat.le_add_right _ _ }
  · by_cases h24 : i < 24
    · have := (r.rs.hdrOk (C.sf + BitVec.ofNat 64 Tbl.xor.H + BitVec.ofNat 64 i) (inRange_off0 h24 (by decide))).1
      rwa [xorHb] at this
    · have := hLen.1 (i - 24) (by omega)
      rwa [add_ofNat_add_ofNat, show 24 + (i - 24) = i by omega] at this
  · obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero] at hin
    exact hfxIt.2.2.2.1 (h.frame_scr (inRange_le hin (by decide)))
  · obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero] at hin
    have hH : C.Hdr .xor C.it := by
      unfold CallG.Hdr
      rw [xorHb]
      exact inRange_le hin (by decide)
    exact (h.hdrApart .xor C.it hH).2.2.1 hit0

/-- **What the dispatch's end reads, after the inline rows**: the memory `d` is the head's `m0` with rows written outside the spill
slot; the rows are in live blocks, and the end reads none, nor the spill slot. -/
theorem XHead.clAfter (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) {t : Nat}
    {d : DataMem} (hk : Kept md.dmem d) (hm : MemAt (xSpillM C.F md) 16 (doneTo .drow (xLayout C hv dp cp) 0 t 0 md.dmem) d) :
    XCl C.F C.sf hc.ptr C.it (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) (C.start .xor)
      (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) d := by
  have hF := h.frameFit
  have c := r.cl h
  have hc := (r.ctx h).hc
  -- A byte in no live block and off the spill slot is `md`'s.
  have keep : ∀ q, ¬ InLive σ' q → ¬ InRange (slot C.F 32) 16 q → d.get? q = md.dmem.get? q := fun q hl hs ↦ by
    rw [hm q fun hsc ↦ hs (xSpillM_scratch.mp hsc)]
    exact doneTo_out hc (fun i _ hi hr ↦ hl (r.rowLive hi hr)) 0 t 0 md.dmem
  have frameW : ∀ {o v : Nat}, o + 8 ≤ 32 ∨ 48 ≤ o → o + 8 ≤ 168 → WordAt md.dmem (slot C.F o) 8 v →
      WordAt d (slot C.F o) 8 v := fun {o v} ho ho' hw ↦ hw.of_agree fun i hi ↦ by
    have hlow := slot_range_low hF (o := o) (n := 8) (by omega) (inRange_off0 hi (by decide))
    refine keep _ (r.rs.lowOk _ hlow).2.2 fun hs ↦ ?_
    have hh := hF.hi
    have e1 := hF.slot_toNat (o := 32) (by omega)
    have e2 := hF.slot_toNat (o := o) (by omega)
    rw [Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hs
    omega
  have hdrB : ∀ q, InRange C.sf 32 q → d.get? q = md.dmem.get? q := fun q hq ↦ by
    have hH : C.Hdr .xor q := by unfold CallG.Hdr; rw [xorHb]; exact hq
    have hfx := h.fixed q (.inl (.inl ⟨.xor, .inl hH⟩))
    refine keep q (r.fixedOff h (.inl ⟨.xor, .inl hH⟩)) fun hs ↦ hfx.2.2.2.1 (h.low_scr ?_)
    exact slot_range_low hF (o := 32) (n := 16) (by omega) hs
  have hdrW : ∀ {a : BitVec 64} {o v : Nat}, a = C.sf + BitVec.ofNat 64 o → o + 8 ≤ 32 → WordAt md.dmem a 8 v →
      WordAt d a 8 v := fun {a o v} ha ho hw ↦ hw.of_agree fun i hi ↦ hdrB _ (by
    rw [ha, add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide))
  exact
    { fIt := frameW (by omega) (by omega) c.fIt
      fSf := frameW (by omega) (by omega) c.fSf
      fE := frameW (by omega) (by omega) c.fE
      hPtr := hdrW rfl (by omega) c.hPtr
      hCn := hdrW rfl (by omega) c.hCn
      hLen := hdrW rfl (by omega) c.hLen
      frameM := fun i hi ↦ hk _ (c.frameM i hi)
      frameNw := c.frameNw
      hdrM := fun i hi ↦ hk _ (c.hdrM i hi)
      hdrNw := c.hdrNw
      itM := fun i hi ↦ hk _ (c.itM i hi)
      itNw := c.itNw
      itFrame := c.itFrame
      itHdr := c.itHdr
      entM := fun c' hc' i hi ↦ hk _ (c.entM c' hc' i hi)
      entNw := c.entNw
      itEnt := c.itEnt
      lenEnt := c.lenEnt
      cn := c.cn
      eLt := c.eLt
      start := c.start }

/-- **From `.LBB507_95`** with the head's state at `m0` and the memory `d95`, `m0`'s with the inline rows written: the dispatch's
end. -/
theorem xclear_of (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {m0 : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0)
    (hfew : (C.Q .xor).idx (C.Q .xor).P 0 < 2 ∨ C.T < 2) {st : MachineState}
    (hpc : st.pc = Kraken.label! ".LRowSetAppend_95") (hrsp : reg st.data .rsp = C.F) (hdf : st.data.df = false)
    (hk : Kept m0.dmem st.data.dmem)
    (hm : MemAt (xSpillM C.F m0) 16 (doneTo .drow (xLayout C hv dp cp) 0 ((C.Q .xor).idx (C.Q .xor).P 0) 0 m0.dmem)
      st.data.dmem) :
    Eventually (step1 Host.exe) (AtXCleared K0 rt S C m) st := by
  have hp := xEndSeg_placed hcode
  have hF := h.frameFit
  -- The parts' array at `F + 88`, as at the head's end: the inline rows and the spill slot are not the frame's word.
  have hpp : WordAt st.data.dmem (slot C.F 88) 8 (C.Q .xor).pp.toNat :=
    (r.frame.wpp (by decide)).of_agree fun i hi ↦ by
      have hlow := slot_range_low hF (o := 88) (n := 8) (by omega) (inRange_off0 hi (by decide))
      rw [hm _ fun hsc ↦ ?_]
      · exact doneTo_out (r.ctx h).hc (fun i' _ hi' hr ↦ (r.rs.lowOk _ hlow).2.2 (r.rowLive hi' hr)) 0 _ 0 m0.dmem
      · have hs := xSpillM_scratch.mp hsc
        have hh := hF.hi
        have e1 := hF.slot_toNat (o := 32) (by omega)
        have e2 := hF.slot_toNat (o := 88) (by omega)
        rw [Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hs
        omega
  exact (xf_run hp (x187Seg_placed hcode) (r.clAfter h hk hm) hpp (hpc.trans (hp.label rfl)) hrsp hdf).mono fun st' h' ↦
    ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, st.data.dmem, hfew, r, hk, hm, h'⟩

/-- **The end of the `XOR` table's dispatch, from the inline path** (x86-64): from `.LBB507_95` after the inline tasks
(`AtXEnd`) or with no task (`AtXNone`), for a call with `AppendCallPre`, the pinned code, placed at `K0`, clears `IN_TASK`, sets the
table's chunks' lengths and its length, and reaches the test before `dst`'s `free` (`AtXCleared`). No contract is called: it
takes no premise but the call's. -/
theorem append_xclear (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {st : MachineState}
    (hs : AtXEnd rt S C m st ∨ AtXNone rt S C m st) : Eventually (step1 Host.exe) (AtXCleared K0 rt S C m) st := by
  rcases hs with ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, hfew, -, r, hpc, hrsp, hdf, hk, hm⟩ |
    ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, hpc, hn0, r⟩
  · exact xclear_of hcode h r hfew hpc hrsp hdf hk hm
  · refine xclear_of hcode h r (.inl (by omega)) hpc r.frame.rsp r.frame.df (fun _ h ↦ h) fun q _ ↦ ?_
    rw [hn0]
    simp [doneTo]

/-- **R14 is the parts' array** at the dispatch's end. -/
theorem AtXCleared.r14 {st : MachineState} (hs : AtXCleared K0 rt S C m st) : reg st.data .r14 = (C.Q .xor).pp := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, h14⟩ := hs
  exact h14

/-- **`IN_TASK` is `0`** at the dispatch's end. -/
theorem AtXCleared.inTask {st : MachineState} (hs : AtXCleared K0 rt S C m st) : WordAt st.data.dmem C.it 1 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, hit, _⟩, _⟩ := hs
  exact hit

end

end

#guard_axioms XHead.fixedOff
#guard_axioms XHead.hdrWords
#guard_axioms XHead.lenWord
#guard_axioms XHead.cl
#guard_axioms XHead.clAfter
#guard_axioms append_xclear
#guard_axioms AtXCleared.inTask
#guard_axioms AtXCleared.r14

end ProverX64V3Clmul.Trace.Append.Body
