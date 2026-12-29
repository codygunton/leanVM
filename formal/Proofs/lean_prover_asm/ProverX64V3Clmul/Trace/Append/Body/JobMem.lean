module

public import ProverX64V3Clmul.Trace.Append.Body.TabDrop

/-!
# A table's job after `IN_TASK`'s set, for any table (x86-64)

`JobMem`: the job at a memory `md` after its head and `IN_TASK`'s set: the resize's and the copy's state (`AState`, `DstOk`) at their
memory `dJ`, what changed since (`W`, the frame's bytes that the table's job's head writes; the call's stack; `IN_TASK`), the job's
words, `IN_TASK` `1`. The tables' own records (`JRaw`, `SRaw`, `KRaw`) give it.

- `JobMem.frameW`: a frame's word that the head does not write is the tasks' loop's end's;
- `JobMem.jobSt`: the job's facts there (`JobSt`), a byte in no live block in no row, `IN_TASK` and the table's `RowSet` words in no
  live block: from the tasks' loop's end (`LoopRt`, the tasks' words and entries, `TabGap`) carried through the resize and the copy;
- `tabClG`: what the table's end reads (`XClG`, the header `tb.H` above the `RowSet`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **A table's job after `IN_TASK`'s set, at the memory `md`**: the resize's and the copy's state at their memory `dJ`
(`AState`, the runtime `σ`, the chunks' `Vec` `hc`, the chunks `cp`; `dst` at `dp`, `DstOk`), for the context `tblCtx C tb` at the
tasks' end; from `dJ` memory kept and changed only in `W`, the call's stack and `IN_TASK`; the job's words (`XWords`); `IN_TASK`
`1`. -/
structure JobMem (tb : Tbl) (K : BitVec 64 → Prop) (W : BitVec 64 → Prop) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData)
    (σT : RtState) (dT : DataMem) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem)
    (md : MachineData) : Prop where
  a : AState rt S m K (tblCtx C tb σT dT) σ hc cp (chunksOf (tblCtx C tb σT dT).E) (chunksOf (tblCtx C tb σT dT).E) dJ
  dst : DstOk (tblCtx C tb σT dT) σ hc cp dp dJ
  kept : Kept dJ md.dmem
  same : SameOutside dJ md.dmem (fun q ↦ W q ∨ callSt C.F S q ∨ InRange C.it 1 q)
  words : XWords C.F (chunksOf (tblCtx C tb σT dT).E) dp md.dmem
  it1 : WordAt md.dmem C.it 1 1

end

end

public section

/-- A table's chunk's bytes. -/
theorem _root_.ProverX64V3Clmul.Trace.Append.Tbl.cb_kind (tb : Tbl) : tb.cb = tb.kind.size * 16384 := by
  unfold Tbl.cb
  rw [Nat.mul_comm]

/-- A `.drow` table's chunk's bytes. -/
theorem _root_.ProverX64V3Clmul.Trace.Append.Tbl.cb_drow {tb : Tbl} (hk : tb.kind = .drow) :
    tb.cb = RowKind.drow.size * 16384 := hk ▸ tb.cb_kind

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {tb : Tbl} {K W : BitVec 64 → Prop}

/-- **What the table's end reads** (`XClG`, its header `tb.H` above the `RowSet`), in memory `d` after the job's state
`dJ` (`AState`, the chunks' `Vec` `hc`): the frame's words given; the chunks' `Vec` the resize's, kept since (a byte off `low` and
`IN_TASK` is `dJ`'s); the table's length the entry's, kept by the tasks' loop (`LoopRt.same`, the header not `σL`'s and mapped),
the resize (not its header's 24 bytes, not `Fresh`) and since; the entries in the buffer, a live block that neither `IN_TASK` nor
the header is in. -/
theorem tabClG (h : AppendCallPre rt S Sw Sd C m) {m0 : MachineData} {σL σT σ : RtState} {hv hc : VecHdr}
    {cp : Nat → BitVec 64} {dT dJ d : DataMem}
    (a : AState rt S m K (tblCtx C tb σT dT) σ hc cp (chunksOf (tblCtx C tb σT dT).E) (chunksOf (tblCtx C tb σT dT).E) dJ)
    (hl : LoopRt rt S m0 σL m0.dmem C.F (PartsBytes tb.H (C.Q tb)) (fun _ ↦ False) [] σT hv dT) (g : TabGap tb S C m m0 σL K)
    (hhdrM : ∀ q, C.Hdr tb q → m0.dmem.get? q = m.dmem.get? q) (hkst : Kept dJ d)
    (eqst : ∀ q, ¬ low C.F S q → ¬ InRange C.it 1 q → d.get? q = dJ.get? q) (hit1 : WordAt d C.it 1 1)
    (la : LiveApart σ d) (itNL : ¬ InLive σ C.it) (hdrNL : ∀ q, C.Hdr tb q → ¬ InLive σ q)
    (fIt : WordAt d (slot C.F 8) 8 C.it.toNat) (fSf : WordAt d (slot C.F 80) 8 C.sf.toNat)
    (fE : WordAt d (slot C.F 16) 8 (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) :
    XClG C.F C.sf (C.sf + BitVec.ofNat 64 tb.H) hc.ptr C.it tb.H (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)
      (C.start tb) (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) d := by
  have hF : FrameFit S C.F := h.frameFit
  have hnw : NoWrap C.sf 192 := h.sfNw
  have hH192 := tb.H_le
  have ehb : (C.sf + BitVec.ofNat 64 tb.H).toNat = C.sf.toNat + tb.H := by
    unfold NoWrap at hnw
    rw [toNat_add_ofNat _ _ (by omega)]
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have oldBlk : ∀ {b}, b ∈ (C.hc0 tb).block 24 → b ∈ C.σ.live := fun hb ↦
    h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
  -- The header's bytes.
  have hdrOf : ∀ {o i : Nat}, o + i < 32 →
      C.Hdr tb (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o i} hoi ↦ by
    show InRange (C.sf + BitVec.ofNat 64 tb.H) 32 _
    rw [add_ofNat_add_ofNat]
    exact inRange_off0 hoi (by decide)
  have lowH : ∀ {q}, C.Hdr tb q → ¬ low C.F S q := fun {q} hH hl' ↦
    (h.fixed q (.inl (.inl ⟨tb, .inl hH⟩))).2.2.2.1 (h.low_scr hl')
  have itH : ∀ {q}, C.Hdr tb q → ¬ InRange C.it 1 q := fun {q} hH ↦ (h.hdrApart tb q hH).2.2.1
  have hdrW : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt dJ (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o) 8 v →
      WordAt d (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o) 8 v :=
    fun {o _} ho hw ↦ hw.of_agree fun i hi ↦ eqst _ (lowH (hdrOf (by omega))) (itH (hdrOf (by omega)))
  have hPtr : WordAt d (C.sf + BitVec.ofNat 64 tb.H + 8#64) 8 hc.ptr.toNat := hdrW (o := 8) (by omega) a.vec.2
  have hCn : WordAt d (C.sf + BitVec.ofNat 64 tb.H + 16#64) 8 (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) :=
    hdrW (o := 16) (by omega) a.len
  -- The table's length: the entry's.
  have hLen : WordAt d (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24) 8 (C.start tb) := by
    have hlen : WordAt m.dmem (C.sf + BitVec.ofNat 64 (tb.H + 24)) 8 (C.start tb) := h.len tb
    rw [show C.sf + BitVec.ofNat 64 (tb.H + 24) = C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24 by
      rw [add_ofNat_add_ofNat]] at hlen
    refine hlen.of_agree fun i hi ↦ ?_
    have hH := hdrOf (o := 24) (i := i) (by omega)
    have fx := h.fixed _ (.inl (.inl ⟨tb, .inl hH⟩))
    have hm0 : (m0.dmem.get? (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24 + BitVec.ofNat 64 i)).isSome := by
      rw [hhdrM _ hH]; exact fx.1
    have hdT := hl.same _ fun h' ↦ h'.elim (lowH hH) fun h' ↦ h'.elim (g.hdrOff _ hH).1 (isSome_not_isNone hm0)
    refine (eqst _ (lowH hH) (itH hH)).trans ((a.same _ fun h' ↦ ?_).trans (hdT.trans (hhdrM _ hH)))
    rcases h' with h' | h' | h' | h' | ⟨b, hb, hin⟩
    · exact lowH hH h'
    · have hw : InRange (C.sf + BitVec.ofNat 64 tb.H) 24 (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24 + BitVec.ofNat 64 i) :=
        h'
      rw [add_ofNat_add_ofNat] at hw
      unfold NoWrap at hnw
      rw [Sym.inRange_iff (by omega), toNat_add_ofNat (C.sf + BitVec.ofNat 64 tb.H) _ (by omega)] at hw
      omega
    · exact (hl.ownL _ h').elim (g.hdrOff _ hH).1 (isSome_not_isNone hm0)
    · change (dT.get? _).isNone = true at h'
      rw [hdT] at h'
      exact isSome_not_isNone hm0 h'
    · exact fx.2.2.1 ⟨b, oldBlk hb, hin⟩
  -- The entries: in the buffer, a live block.
  have hcap : chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) ≤ hc.cap.toNat := a.capC
  have hbuf : 0 < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) →
      (hc.ptr, 24 * hc.cap.toNat) ∈ σ.live := fun h0 ↦ by
    have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hcap; simp at hcap; omega
    exact (a.live _ (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])).1
  have hent : ∀ c < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0), ∀ i < 8,
      InLive σ (centry hc.ptr c + 16#64 + BitVec.ofNat 64 i) ∧
        (d.get? (centry hc.ptr c + 16#64 + BitVec.ofNat 64 i)).isSome := fun c hc' i hi ↦ by
    have hb := hbuf (by omega)
    have hlm : Mapped d hc.ptr (24 * hc.cap.toNat) ∧ NoWrap hc.ptr (24 * hc.cap.toNat) ∧ hc.ptr ≠ 0 ∧
        24 * hc.cap.toNat < 2 ^ 63 ∧ 0 < 24 * hc.cap.toNat ∧ hc.ptr.toNat + 24 * hc.cap.toNat < 2 ^ 64 := la.2.2 _ hb
    have e : centry hc.ptr c + 16#64 + BitVec.ofNat 64 i = hc.ptr + BitVec.ofNat 64 (24 * c + 16 + i) := by
      unfold centry
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
        Nat.add_assoc]
    rw [e]
    have hlt : 24 * c + 16 + i < 24 * hc.cap.toNat := by omega
    exact ⟨⟨_, hb, inRange_off0 hlt (by have := hlm.2.2.2.1; omega)⟩, hlm.1 _ hlt⟩
  have hentNw : hc.ptr.toNat + 24 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) < 2 ^ 64 := by
    by_cases h0 : chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) = 0
    · rw [h0]; have := hc.ptr.isLt; omega
    · have : hc.ptr.toNat + 24 * hc.cap.toNat < 2 ^ 64 := (la.2.2 _ (hbuf (by omega))).2.2.2.2.2
      omega
  refine
    { fIt := fIt
      fSf := fSf
      fE := fE
      hPtr := hPtr
      hCn := hCn
      hLen := hLen
      frameM := fun i hi ↦ hkst _ (a.rs.lowOk _ (frame_low hF hi)).1
      frameNw := hF.noWrap
      hdrM := fun i hi ↦ ?_
      hdrNw := by unfold NoWrap at hnw ⊢; omega
      itM := hit1.1
      itNw := by unfold NoWrap; have := C.it.isLt; omega
      itFrame := apart_symm (apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ ?_)
      itHdr := apart_symm (apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ ?_)
      entM := fun c hc' i hi ↦ (hent c hc' i hi).2
      entNw := hentNw
      itEnt := fun c hc' ↦ apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        itNL (eq_of_inRange_one hin ▸ (hent c hc' i hi).1)
      lenEnt := fun c hc' ↦ apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        hdrNL _ (show InRange (C.sf + BitVec.ofNat 64 tb.H) 32 _ from inRange_of_add hin (by omega) (by omega))
          (hent c hc' i hi).1
      cn := rfl
      eLt := h.rowsLt tb
      start := Nat.le_add_right _ _
      hbE := rfl }
  · by_cases h24 : i < 24
    · exact hkst _ (a.rs.hdrOk (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i) (inRange_off0 h24 (by decide))).1
    · have := hLen.1 (i - 24) (by omega)
      rwa [add_ofNat_add_ofNat, show 24 + (i - 24) = i by omega] at this
  · obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero] at hin
    exact hfx.2.2.2.1 (h.frame_scr (inRange_le hin (by decide)))
  · obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero] at hin
    exact (h.hdrApart tb C.it hin).2.2.1 hii

/-- `IN_TASK`'s byte is not in the call's stack or frame. -/
theorem _root_.ProverX64V3Clmul.Trace.Append.AppendCallPre.itLow (h : AppendCallPre rt S Sw Sd C m) : ¬ low C.F S C.it := fun hl' ↦
  (h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl (show (C.it - C.it).toNat < 1 by
    rw [BitVec.sub_self]; decide))))))).2.2.2.1 (h.low_scr hl')

/-- **A frame's word that the job's head does not write** is the tasks' loop's end's. -/
theorem JobMem.frameW (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {σ : RtState} {hc : VecHdr}
    {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData}
    (r : JobMem tb K W rt S C m σT dT σ hc cp dp dJ md) {o v : Nat} (ho : o + 8 ≤ 168)
    (hoff : ∀ q, InRange (slot C.F o) 8 q → ¬ W q ∧ ¬ callSt C.F S q) (hw : WordAt dT (slot C.F o) 8 v) :
    WordAt md.dmem (slot C.F o) 8 v :=
  (r.a.word h.frameFit ho hw).of_agree fun i hi ↦ by
    have hq := inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)
    exact r.same _ fun h' ↦ h'.elim (hoff _ hq).1 fun h' ↦ h'.elim (hoff _ hq).2
      fun hin ↦ h.itLow (eq_of_inRange_one hin ▸ slot_range_low h.frameFit ho hq)

/-- **A table's job's facts after `IN_TASK`'s set** (`JobSt tb`, at the memory `md`), from the tasks' loop's end (`LoopRt`, the
tasks' words and entries, `TabGap`) carried through the resize and the copy (`AState`, `DstOk`), the job's words and `IN_TASK`'s
set: the tasks' entries by `AState.fixed` (their block was live at the loop's end, none of it the old buffer's), the parts by
`AState.same` and `AState.blk`; a chunk is an old one (a block of the entry, live at `σL`) or a new one (in the old buffer if it was
live before). Also a byte in no live block in no row; `IN_TASK` and the table's `RowSet` words in no live block. The job's head
writes `W`, in the frame, not the tasks' words at `F + 64` and `F + 72`. -/
theorem JobMem.jobSt (h : AppendCallPre rt S Sw Sd C m) (hW : ∀ q, W q → low C.F S q)
    (hWs : ∀ q, InRange (slot C.F 64) 16 q → ¬ W q ∧ ¬ callSt C.F S q) {σT : RtState} {dT : DataMem} {m0 : MachineData}
    {σL : RtState} {hv : VecHdr} (hl : LoopRt rt S m0 σL m0.dmem C.F (PartsBytes tb.H (C.Q tb)) (fun _ ↦ False) [] σT hv dT)
    (hle : (C.Q tb).idx (C.Q tb).P 0 ≤ hv.cap.toNat) (hptr : WordAt dT (slot C.F 64) 8 hv.ptr.toNat)
    (hwn : WordAt dT (slot C.F 72) 8 ((C.Q tb).idx (C.Q tb).P 0))
    (hdone : DoneAt dT hv.ptr (C.Q tb) (C.start tb) (C.Q tb).P 0) (g : TabGap tb S C m m0 σL K)
    (hown : ¬ σL.own C.it) (hit0 : (m0.dmem.get? C.it).isSome)
    (hhdrM : ∀ q, C.Hdr tb q → m0.dmem.get? q = m.dmem.get? q) {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64}
    {dp : BitVec 64} {dJ : DataMem} {md : MachineData} (r : JobMem tb K W rt S C m σT dT σ hc cp dp dJ md) :
    JobSt S C m tb hv dp cp σ md ∧
      (∀ q, ¬ InLive σ q → OffRows tb.kind (tLayout tb C hv dp cp) q) ∧ ¬ InLive σ C.it ∧
      (∀ q, C.Hdr tb q → ¬ InLive σ q) := by
  have a := r.a
  have hd := r.dst
  have hF : FrameFit S C.F := h.frameFit
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have itLow : ¬ low C.F S C.it := fun hl' ↦ hfx.2.2.2.1 (h.low_scr hl')
  have notIt : ∀ {q}, InRange C.it 1 q → ¬ low C.F S q := fun hq hl' ↦ itLow (eq_of_inRange_one hq ▸ hl')
  have oldBlk : ∀ {b}, b ∈ (C.hc0 tb).block 24 → b ∈ C.σ.live := fun hb ↦
    h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
  set N := chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) with hN
  have hNE : chunksOf (tblCtx C tb σT dT).E = N := rfl
  -- Memory at `md` from the copy's end `dJ`: changed only in the job's words, the call's stack (`low`) and `IN_TASK`.
  have hkst : Kept dJ md.dmem := r.kept
  have eqst : ∀ q, ¬ low C.F S q → ¬ InRange C.it 1 q → md.dmem.get? q = dJ.get? q := fun q hlo hit ↦
    r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (hW q h')) fun h' ↦ h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit
  -- The old buffer: mapped at `m0`, not the runtime's at `σL`.
  have oldMapped : ∀ q, InRegions ((C.hc0 tb).block 24) q → (m0.dmem.get? q).isSome ∧ ¬ σL.own q := fun q hq ↦ by
    obtain ⟨b, hb, hin⟩ := hq
    have hk := h.live_ok (oldBlk hb) hin
    obtain ⟨e, ho⟩ := g.buf q ⟨b, hb, hin⟩
    exact ⟨by rw [e]; exact hk.2.2, ho⟩
  have notOldT : ∀ q, InRegions (hv.block 32) q → ¬ InRegions ((C.hc0 tb).block 24) q := fun q hq ho ↦
    (hl.freshT q hq).elim (oldMapped q ho).2 (isSome_not_isNone (oldMapped q ho).1)
  -- `IN_TASK`: not fresh at the resize's start.
  have hitT : dT.get? C.it = m0.dmem.get? C.it :=
    hl.same _ fun h' ↦ h'.elim itLow fun h' ↦ h'.elim hown (isSome_not_isNone hit0)
  have notFreshIt : ¬ (tblCtx C tb σT dT).Fresh C.it := by
    rintro (ho | hn | ⟨b, hb, hin⟩)
    · exact (hl.ownL _ ho).elim hown (isSome_not_isNone hit0)
    · change (dT.get? C.it).isNone = true at hn
      rw [hitT] at hn
      exact isSome_not_isNone hit0 hn
    · exact hfx.2.2.1 ⟨b, oldBlk hb, hin⟩
  have itTask : ¬ InRegions (hv.block 32) C.it := fun hq ↦
    (hl.freshT _ hq).elim hown (isSome_not_isNone hit0)
  -- The live blocks.
  have laJ : LiveApart σ dJ := a.rs.rt.2.1
  have la : LiveApart σ md.dmem :=
    ⟨laJ.1, laJ.2.1, fun b hb ↦ ⟨fun i hi ↦ hkst _ ((laJ.2.2 b hb).1 i hi), (laJ.2.2 b hb).2⟩⟩
  -- The tasks.
  have taskEq : ∀ q, InRegions (hv.block 32) q → md.dmem.get? q = dT.get? q := fun q hq ↦ by
    have hlo : ¬ low C.F S q := fun hlo ↦ (hl.lowOk q hlo).2.2 hq
    rw [eqst q hlo fun hin ↦ itTask (eq_of_inRange_one hin ▸ hq)]
    exact (a.fixed q (inLive_of_block hl.live hq) (notOldT q hq)).2.2
  have tasks : DoneAt md.dmem hv.ptr (C.Q tb) (C.start tb) (C.Q tb).P 0 :=
    hdone.of_agree fun p' c' hc' hb j hj ↦
      taskEq _ (entry_inBlock (Nat.lt_of_lt_of_le ((C.Q tb).idx_lt_of_before hc' hb) hle) hj hl.cap)
  have tlive : BlocksLive σ md.dmem (hv.block 32) := fun b hb ↦ by
    obtain ⟨rfl, h0⟩ := mem_block hb
    have hbl : (hv.ptr, 32 * hv.cap.toNat) ∈ σ.live := a.blk _ (hl.live _ hb).1 fun hb' ↦ by
      have hin : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by
        have := cap_pos h0
        simp only [InRange, BitVec.sub_self, BitVec.toNat_ofNat]
        omega
      exact notOldT hv.ptr ⟨_, hb, hin⟩ ⟨_, hb', hin⟩
    exact ⟨hbl, (la.2.2 _ hbl).1, (hl.live _ hb).2.2⟩
  -- The parts.
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 tb.H) q → C.Hdr tb q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  have parts : ∀ b ∈ C.Bp, ∀ q, InRange b.1 b.2 q → md.dmem.get? q = m.dmem.get? q ∧ InLive σ q := by
    intro b hb q hq
    obtain ⟨bL, hbm⟩ := g.parts b hb
    have hb0 : b ∈ C.σ.live := h.blk_live (List.mem_append_right _ hb)
    have hq0 : InLive C.σ q := ⟨b, hb0, hq⟩
    have notOldB : b ∉ (C.hc0 tb).block 24 := fun h' ↦ h.bpOther b hb (CallG.mem_sfBlks (CallG.buf_sfBlk h'))
    have hlo : ¬ low C.F S q := fun hlo ↦ h.stackLive q (h.low_scr hlo) hq0
    have hnit : ¬ InRange C.it 1 q := fun hin ↦ hfx.2.2.1 (eq_of_inRange_one hin ▸ hq0)
    have hm0 : m0.dmem.get? q = m.dmem.get? q := hbm q hq
    have hmap0 : (m0.dmem.get? q).isSome := by rw [hm0]; exact hq0.mapped hla0
    have hσL : ¬ σL.own q := InLive.not_own hl.laL ⟨b, bL, hq⟩
    have hdT : dT.get? q = m0.dmem.get? q :=
      hl.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim hσL (isSome_not_isNone hmap0)
    refine ⟨(eqst q hlo hnit).trans ((a.same q fun h' ↦ ?_).trans (hdT.trans hm0)),
      b, a.blk b (hl.liveL b bL) notOldB, hq⟩
    rcases h' with h' | h' | h' | h' | ⟨b', hb', hq'⟩
    · exact hlo h'
    · exact (h.fixed q (.inl (.inl ⟨tb, .inl (hdr32 h')⟩))).2.2.1 hq0
    · exact (hl.ownL q h').elim hσL (isSome_not_isNone hmap0)
    · change (dT.get? q).isNone = true at h'
      rw [hdT] at h'
      exact isSome_not_isNone hmap0 h'
    · exact inRange_live_apart hla0 hb0 (oldBlk hb') (fun e ↦ notOldB (e ▸ hb')) hq hq'
  -- The chunks: an old one is a block of the entry, live at `σL`; a new one, if live before, in the old buffer.
  have chM : ∀ c < C.c0 tb, (C.cp0 tb c, tb.cb) ∈ C.sfBlks := fun c hc ↦
    CallG.mem_sfBlks (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))
  have rowOff : ∀ c < N, ∀ q, InRange (cp c) tb.cb q →
      ¬ InRegions (hv.block 32) q ∧ ∀ b ∈ C.Bp, ¬ InRange b.1 b.2 q := by
    intro c hc q hin
    by_cases hc0 : c < C.c0 tb
    · have e : cp c = C.cp0 tb c := a.old c hc0
      rw [e] at hin
      refine ⟨fun h1 ↦ ?_, fun b hb h1 ↦ ?_⟩
      · have hq : InLive σL q := ⟨_, g.chunks c hc0, hin⟩
        exact (hl.freshT q h1).elim (hq.not_own hl.laL) (isSome_not_isNone (hq.mapped hl.laL))
      · exact inRange_live_apart hla0 (h.blk_live (List.mem_append_right _ hb))
          (h.blk_live (List.mem_append_left _ (chM c hc0))) (fun e ↦ h.bpOther b hb (e ▸ chM c hc0)) h1 hin
    · have hc0' : (tblCtx C tb σT dT).c0 ≤ c := by show C.c0 tb ≤ c; omega
      refine ⟨fun h1 ↦ ?_, fun b hb h1 ↦ ?_⟩
      · have ho := a.new c hc0' hc q hin (inLive_of_block hl.live h1)
        exact (hl.freshT q h1).elim (oldMapped q ho).2 (isSome_not_isNone (oldMapped q ho).1)
      · obtain ⟨b', hb', hq'⟩ := a.new c hc0' hc q hin ⟨b, hl.liveL b (g.parts b hb).1, h1⟩
        exact inRange_live_apart hla0 (h.blk_live (List.mem_append_right _ hb)) (oldBlk hb')
          (fun e ↦ h.bpOther b hb (e ▸ CallG.mem_sfBlks (CallG.buf_sfBlk hb'))) h1 hq'
  -- A byte in no live block at `σ`: in no row (each row is in its chunk, a live block).
  have offOf : ∀ q, ¬ InLive σ q → OffRows tb.kind (tLayout tb C hv dp cp) q := by
    intro q hq i _ hi hr
    have hposn := (C.Q tb).tpos_idx0 (C.start tb) _ (Nat.le_refl _)
    have hc : i / 16384 < N := by
      have hi' : i < (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) := hi
      rw [hposn] at hi'
      rw [hN]
      unfold chunksOf
      omega
    have hcl : (cp (i / 16384), tb.kind.size * 16384) ∈ σ.live := Tbl.cb_kind tb ▸ a.chunks _ hc
    have hw := (la.2.2 _ hcl).2.1
    exact hq ⟨_, hcl, inBlock_inRange (row_inBlock tb.kind cp i hw) hw hr⟩
  -- A byte off `low`, neither the runtime's nor in a live block at `σL`, mapped at `m0` and not the old buffer's: in no live
  -- block at `σ` (a block live since `σT` is made of `Fresh` bytes; one live at `σT` but not at `σL`, of `σL`'s or unmapped
  -- bytes).
  have notLive : ∀ q, ¬ low C.F S q → ¬ σL.own q → ¬ InLive σL q → (m0.dmem.get? q).isSome →
      ¬ InRegions ((C.hc0 tb).block 24) q → ¬ InLive σ q := by
    rintro q hlo ho hnl hm hob ⟨b, hb, hin⟩
    by_cases hbT : b ∈ σT.live
    · by_cases hbL : b ∈ σL.live
      · exact hnl ⟨b, hbL, hin⟩
      · exact (hl.growL b hbT hbL q hin).elim ho (isSome_not_isNone hm)
    · rcases a.growR b hb hbT q hin with h' | h' | h'
      · exact (hl.ownL q h').elim ho (isSome_not_isNone hm)
      · change (dT.get? q).isNone = true at h'
        rw [hl.same q fun h'' ↦ h''.elim hlo fun h'' ↦ h''.elim ho (isSome_not_isNone hm)] at h'
        exact isSome_not_isNone hm h'
      · exact hob h'
  have itNL : ¬ InLive σ C.it :=
    notLive C.it itLow hown g.itOff hit0 fun ⟨b, hb, hin⟩ ↦ hfx.2.2.1 ⟨b, oldBlk hb, hin⟩
  -- The table's `RowSet` words: fixed at the entry, as at the entry at `m0`.
  have hdrNL : ∀ q, C.Hdr tb q → ¬ InLive σ q := fun q hH ↦ by
    have fx := h.fixed q (.inl (.inl ⟨tb, .inl hH⟩))
    exact notLive q (fun hl' ↦ fx.2.2.2.1 (h.low_scr hl')) (g.hdrOff q hH).1 (g.hdrOff q hH).2
      (by rw [hhdrM _ hH]; exact fx.1) fun ⟨b, hb, hin⟩ ↦ fx.2.2.1 ⟨b, oldBlk hb, hin⟩
  -- The job's words and `dst`'s pointers.
  have hs64 : ∀ q, InRange (slot C.F 64) 8 q → ¬ W q ∧ ¬ callSt C.F S q := fun q hq ↦ hWs q (inRange_le hq (by decide))
  have hs72 : ∀ q, InRange (slot C.F 72) 8 q → ¬ W q ∧ ¬ callSt C.F S q := fun q hq ↦ hWs q (by
    have e : slot C.F 72 = slot C.F 64 + BitVec.ofNat 64 8 := by unfold slot; rw [add_ofNat_add_ofNat]
    rw [e] at hq
    exact inRange_of_add hq (by omega) (by omega))
  refine ⟨⟨la, fun q hq ↦ ⟨hkst _ (a.rs.lowOk q hq).1, (a.rs.lowOk q hq).2.2⟩, parts, hle, hl.cap,
    r.frameW h (by omega) hs64 hptr, r.frameW h (by omega) hs72 hwn, tasks, tlive, a.chunks, r.words, hd.live, hd.noChunk,
    fun c hc ↦ ?_, rowOff⟩, offOf, itNL, hdrNL⟩
  refine (hd.copied c hc).of_agree fun i hi ↦ ?_
  have hdl := hd.live (by omega)
  have hsz := (laJ.2.2 _ hdl).2.2.2.1
  have hq : InRange dp (8 * N) (dp + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 i) :=
    inRange_of_add (inRange_off0 hi (by decide)) (by omega) (by omega)
  exact eqst _ (fun hlo ↦ (a.rs.lowOk _ hlo).2.2 ⟨_, hdl, hq⟩)
    (fun hin ↦ notFreshIt (eq_of_inRange_one hin ▸ hd.fresh _ hq))

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tabClG
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.JobMem.frameW
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.JobMem.jobSt
