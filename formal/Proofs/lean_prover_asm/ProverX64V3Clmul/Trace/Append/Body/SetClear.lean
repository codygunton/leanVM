module

public import ProverX64V3Clmul.Trace.Append.Body.SetInline

/-!
# The `SET` table's dispatch's end, from its inline path (x86-64)

`.LRowSetAppend_311` on is the `XOR` table's `.LBB507_95` on but for the header `64` and one directive (`setFixCode`,
`XFix.lean`).

- `setClG`: what the end reads (`XClG`, the header `64` above the `RowSet`) at the inline path's memory: `mulClG`'s proof for the
  `SET` table (`TabGap .set`, `setKr`).
- `set_inline_clear`: from `.LRowSetAppend_311` after the inline rows (`SDone`), with the job at the inline path (`SRaw`): what
  the end reads is still there (the rows are in live blocks; the frame's words, the table's `RowSet` words and `IN_TASK` are
  not), so `sf_run`: `IN_TASK` cleared, the chunks' lengths and the table's length set, to the test before `dst`'s `free`
  (directive 43 of `setEndSeg`, `AtSCleared`).
- `SInline.clear`: the inline path (`SInline`) from its entry to `AtSCleared`, for the loop's start `m0` and lines `l`.
- `set_end_clear`: from `SetEndAt`, all of it, to `AtSCleared`, or `POOL`'s test (`SPool`, an end cut), or a stop.

WHAT IS NOT HERE. From directive 43 on: `dst`'s and the tasks' frees. The frees' walks (`xd_44G`) are at the `XOR` and `MUL`
tables' directive 44; the `SET` table's are one directive earlier.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **The `SET` table's tasks' loop's end, for what follows the resize** (`TLoopEndAt` for the `SET` table, the bytes `setKr`
its resize keeps): with two threads or more `PoolWay` at `σL`, `m0` for the lines `l`, none of them a block of the `SET` table
or a later one. -/
abbrev SLoopEndAt (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σT : RtState) (dT : DataMem) (m0 : MachineData)
    (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat) : Prop :=
  TLoopEndAt .set (setKr C m) rt S C m σT dT m0 σL hv l

/-- **The `SET` table's dispatch ended, from the inline path** (directive 43 of `setEndSeg`, before `dst`'s `free`): the tasks'
loop's end (`SLoopEndAt`, from its start `m0`, the lines `l`); the job at the inline path's memory `md` (`SRaw`); the memory `d311` at
`.LRowSetAppend_311`, `md`'s with the inline rows written outside the spill slot; from `d311`, `IN_TASK` `0`, the chunks' lengths
and the table's length set, R14 the parts' array (`XJEndGC setFC`). -/
def AtSCleared (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (l : Nat → BitVec 64 × Nat)
    (st : MachineState) : Prop :=
  ∃ (σT : RtState) (dT : DataMem) (σL : RtState) (hv : VecHdr) (σ : RtState) (hc : VecHdr)
    (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (md : MachineData) (d311 : DataMem),
    SLoopEndAt rt S C m σT dT m0 σL hv l ∧ SRaw rt S C m σT dT σ hc cp dp dJ md ∧ Kept md.dmem d311 ∧
    MemAt (xSpillM C.F md) 16 (doneTo .srow (tLayout .set C hv dp cp) 0 (tLayout .set C hv dp cp).n 0 md.dmem) d311 ∧
    XJEndGC setFC (K0 + b381Offset) C.F C.sf (C.sf + BitVec.ofNat 64 64) hc.ptr C.it
      (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) (C.start .set)
      (chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) d311 (C.Q .set).pp st

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **What the `SET` table's end reads** (`XClG`, its header `64` above the `RowSet`), in memory `d` after the job's state
`dJ` (`AState`, the chunks' `Vec` `hc`): the frame's words given; the chunks' `Vec` the resize's, kept since (a byte off `low` and
`IN_TASK` is `dJ`'s); the table's length the entry's, kept by the tasks' loop (`LoopRt.same`, the header not `σL`'s and mapped),
the resize (not its header's 24 bytes, not `Fresh`) and since; the entries in the buffer, a live block that neither `IN_TASK` nor
the header is in. -/
theorem setClG (h : AppendCallPre rt S Sw Sd C m) {m0 : MachineData} {σL σT σ : RtState} {hv hc : VecHdr}
    {cp : Nat → BitVec 64} {dT dJ d : DataMem}
    (a : AState rt S m (setKr C m) (tblCtx C .set σT dT) σ hc cp (chunksOf (tblCtx C .set σT dT).E)
      (chunksOf (tblCtx C .set σT dT).E) dJ)
    (hl : LoopRt rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] σT hv dT) (g : TabGap .set S C m m0 σL (setKr C m))
    (hhdrM : ∀ q, C.Hdr .set q → m0.dmem.get? q = m.dmem.get? q) (hkst : Kept dJ d)
    (eqst : ∀ q, ¬ low C.F S q → ¬ InRange C.it 1 q → d.get? q = dJ.get? q) (hit1 : WordAt d C.it 1 1)
    (la : LiveApart σ d) (itNL : ¬ InLive σ C.it) (hdrNL : ∀ q, C.Hdr .set q → ¬ InLive σ q)
    (fIt : WordAt d (slot C.F 8) 8 C.it.toNat) (fSf : WordAt d (slot C.F 80) 8 C.sf.toNat)
    (fE : WordAt d (slot C.F 16) 8 (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) :
    XClG C.F C.sf (C.sf + BitVec.ofNat 64 64) hc.ptr C.it 64 (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)
      (C.start .set) (chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) d := by
  have hF : FrameFit S C.F := h.frameFit
  have hnw : NoWrap C.sf 192 := h.sfNw
  have ehb : (C.sf + BitVec.ofNat 64 64).toNat = C.sf.toNat + 64 := by
    unfold NoWrap at hnw
    rw [toNat_add_ofNat _ _ (by omega)]
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have oldBlk : ∀ {b}, b ∈ (C.hc0 .set).block 24 → b ∈ C.σ.live := fun hb ↦
    h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
  -- The header's bytes.
  have hdrOf : ∀ {o i : Nat}, o + i < 32 →
      C.Hdr .set (C.sf + BitVec.ofNat 64 64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o i} hoi ↦ by
    show InRange (C.sf + BitVec.ofNat 64 64) 32 _
    rw [add_ofNat_add_ofNat]
    exact inRange_off0 hoi (by decide)
  have lowH : ∀ {q}, C.Hdr .set q → ¬ low C.F S q := fun {q} hH hl' ↦
    (h.fixed q (.inl (.inl ⟨.set, .inl hH⟩))).2.2.2.1 (h.low_scr hl')
  have itH : ∀ {q}, C.Hdr .set q → ¬ InRange C.it 1 q := fun {q} hH ↦ (h.hdrApart .set q hH).2.2.1
  have hdrW : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt dJ (C.sf + BitVec.ofNat 64 64 + BitVec.ofNat 64 o) 8 v →
      WordAt d (C.sf + BitVec.ofNat 64 64 + BitVec.ofNat 64 o) 8 v :=
    fun {o _} ho hw ↦ hw.of_agree fun i hi ↦ eqst _ (lowH (hdrOf (by omega))) (itH (hdrOf (by omega)))
  have hPtr : WordAt d (C.sf + BitVec.ofNat 64 64 + 8#64) 8 hc.ptr.toNat := hdrW (o := 8) (by omega) a.vec.2
  have hCn : WordAt d (C.sf + BitVec.ofNat 64 64 + 16#64) 8 (chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) :=
    hdrW (o := 16) (by omega) a.len
  -- The table's length: the entry's.
  have hLen : WordAt d (C.sf + BitVec.ofNat 64 64 + BitVec.ofNat 64 24) 8 (C.start .set) := by
    have hlen : WordAt m.dmem (C.sf + BitVec.ofNat 64 (Tbl.set.H + 24)) 8 (C.start .set) := h.len .set
    rw [show C.sf + BitVec.ofNat 64 (Tbl.set.H + 24) = C.sf + BitVec.ofNat 64 64 + BitVec.ofNat 64 24 by
      rw [add_ofNat_add_ofNat]; rfl] at hlen
    refine hlen.of_agree fun i hi ↦ ?_
    have hH := hdrOf (o := 24) (i := i) (by omega)
    have fx := h.fixed _ (.inl (.inl ⟨.set, .inl hH⟩))
    have hm0 : (m0.dmem.get? (C.sf + BitVec.ofNat 64 64 + BitVec.ofNat 64 24 + BitVec.ofNat 64 i)).isSome := by
      rw [hhdrM _ hH]; exact fx.1
    have hdT := hl.same _ fun h' ↦ h'.elim (lowH hH) fun h' ↦ h'.elim (g.hdrOff _ hH).1 (isSome_not_isNone hm0)
    refine (eqst _ (lowH hH) (itH hH)).trans ((a.same _ fun h' ↦ ?_).trans (hdT.trans (hhdrM _ hH)))
    rcases h' with h' | h' | h' | h' | ⟨b, hb, hin⟩
    · exact lowH hH h'
    · have hw : InRange (C.sf + BitVec.ofNat 64 64) 24 (C.sf + BitVec.ofNat 64 64 + BitVec.ofNat 64 24 + BitVec.ofNat 64 i) :=
        h'
      rw [add_ofNat_add_ofNat] at hw
      unfold NoWrap at hnw
      rw [Sym.inRange_iff (by omega), toNat_add_ofNat (C.sf + BitVec.ofNat 64 64) _ (by omega)] at hw
      omega
    · exact (hl.ownL _ h').elim (g.hdrOff _ hH).1 (isSome_not_isNone hm0)
    · change (dT.get? _).isNone = true at h'
      rw [hdT] at h'
      exact isSome_not_isNone hm0 h'
    · exact fx.2.2.1 ⟨b, oldBlk hb, hin⟩
  -- The entries: in the buffer, a live block.
  have hcap : chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) ≤ hc.cap.toNat := a.capC
  have hbuf : 0 < chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) →
      (hc.ptr, 24 * hc.cap.toNat) ∈ σ.live := fun h0 ↦ by
    have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hcap; simp at hcap; omega
    exact (a.live _ (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])).1
  have hent : ∀ c < chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0), ∀ i < 8,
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
  have hentNw : hc.ptr.toNat + 24 * chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) < 2 ^ 64 := by
    by_cases h0 : chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) = 0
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
        hdrNL _ (show InRange (C.sf + BitVec.ofNat 64 64) 32 _ from inRange_of_add hin (by omega) (by omega))
          (hent c hc' i hi).1
      cn := rfl
      eLt := h.rowsLt .set
      start := Nat.le_add_right _ _
      hbE := rfl }
  · by_cases h24 : i < 24
    · exact hkst _ (a.rs.hdrOk (C.sf + BitVec.ofNat 64 64 + BitVec.ofNat 64 i) (inRange_off0 h24 (by decide))).1
    · have := hLen.1 (i - 24) (by omega)
      rwa [add_ofNat_add_ofNat, show 24 + (i - 24) = i by omega] at this
  · obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero] at hin
    exact hfx.2.2.2.1 (h.frame_scr (inRange_le hin (by decide)))
  · obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero] at hin
    exact (h.hdrApart .set C.it hin).2.2.1 hii

/-- **The `SET` table's dispatch's end, from `.LRowSetAppend_311`** (x86-64): after the inline rows (`SDone`, from the memory
`md`), with the job at `md` (`SRaw`), the code clears `IN_TASK`, sets the table's chunks' lengths and its length, and reaches the
test before `dst`'s `free` (`AtSCleared`). No contract is called. -/
theorem set_inline_clear (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem}
    {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : SLoopEndAt rt S C m σT dT m0 σL hv l) {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {dJ : DataMem} {md : MachineData} (r : SRaw rt S C m σT dT σ hc cp dp dJ md) {st : MachineState}
    (hs : SDone (tLayout .set C hv dp cp) C.F md st) :
    Eventually (step1 Host.exe) (AtSCleared K0 rt S C m m0 l) st := by
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨hl, hle, hptr, hwn, hdone, g, hown, hit0, hwtls, hwsf, hwend, hwpp, hhdrM, -, -, -, -⟩ := id hE
  obtain ⟨J, offOf, itNL, hdrNL⟩ := r.jobSt h hl hle hptr hwn hdone g hown hit0 hhdrM
  have a := r.a
  have hkst : Kept dJ md.dmem := r.kept
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have itLow : ¬ low C.F S C.it := fun hl' ↦ hfx.2.2.2.1 (h.low_scr hl')
  have notIt : ∀ {q}, InRange C.it 1 q → ¬ low C.F S q := fun hq hl' ↦ itLow (eq_of_inRange_one hq ▸ hl')
  have eqst : ∀ q, ¬ low C.F S q → ¬ InRange C.it 1 q → md.dmem.get? q = dJ.get? q := fun q hlo hit ↦
    r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (sJobW_low hF h')) fun h' ↦ h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit
  have wF : ∀ {o v : Nat}, o + 8 ≤ 24 ∨ (32 ≤ o ∧ o + 8 ≤ 96) → WordAt dT (slot C.F o) 8 v →
      WordAt md.dmem (slot C.F o) 8 v := fun {o _} hon hw' ↦ (a.word hF (by omega) hw').of_agree fun i hi ↦ by
    have hq := inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)
    have ho := slot_off_sjob hF (hon.elim .inl fun x ↦ .inr (.inl x)) hq
    exact r.same _ fun h' ↦ h'.elim ho.1 fun h' ↦ h'.elim ho.2 fun hin ↦ notIt hin (slot_range_low hF (by omega) hq)
  have laJ : LiveApart σ dJ := a.rs.rt.2.1
  have la : LiveApart σ md.dmem :=
    ⟨laJ.1, laJ.2.1, fun b hb ↦ ⟨fun i hi ↦ hkst _ ((laJ.2.2 b hb).1 i hi), (laJ.2.2 b hb).2⟩⟩
  have c := setClG h a hl g hhdrM hkst eqst r.it1 la itNL hdrNL (wF (.inl (by omega)) hwtls)
    (wF (.inr ⟨by omega, by omega⟩) hwsf) (wF (.inl (by omega)) hwend)
  have hpp : WordAt md.dmem (slot C.F 88) 8 (C.Q .set).pp.toNat := wF (.inr ⟨by omega, by omega⟩) hwpp
  have hcon := (tabCtxK (k := .srow) rfl (by decide) (by decide) h J).hc
  obtain ⟨hpc, hrsp, hdf, hk, hm⟩ := hs
  -- A byte in no live block and off the spill slot is `md`'s.
  have keep : ∀ q, ¬ InLive σ q → ¬ InRange (slot C.F 32) 16 q → st.data.dmem.get? q = md.dmem.get? q := fun q hl hs ↦ by
    rw [hm q fun hsc ↦ hs (xSpillM_scratch.mp hsc)]
    exact doneTo_out hcon (offOf q hl) 0 _ 0 md.dmem
  have frameW : ∀ {o v : Nat}, o + 8 ≤ 32 ∨ 48 ≤ o → o + 8 ≤ 168 → WordAt md.dmem (slot C.F o) 8 v →
      WordAt st.data.dmem (slot C.F o) 8 v := fun {o v} ho ho' hw ↦ hw.of_agree fun i hi ↦ by
    have hlow := slot_range_low hF (o := o) (n := 8) (by omega) (inRange_off0 hi (by decide))
    refine keep _ (J.lowOk _ hlow).2 fun hs ↦ ?_
    have hh := hF.hi
    have e1 := hF.slot_toNat (o := 32) (by omega)
    have e2 := hF.slot_toNat (o := o) (by omega)
    rw [Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hs
    omega
  have hdrB : ∀ q, C.Hdr .set q → st.data.dmem.get? q = md.dmem.get? q := fun q hH ↦
    keep q (hdrNL q hH) fun hs ↦ (h.fixed q (.inl (.inl ⟨.set, .inl hH⟩))).2.2.2.1
      (h.low_scr (slot_range_low hF (o := 32) (n := 16) (by omega) hs))
  have hdrW : ∀ {a : BitVec 64} {o v : Nat}, a = C.sf + BitVec.ofNat 64 64 + BitVec.ofNat 64 o → o + 8 ≤ 32 →
      WordAt md.dmem a 8 v → WordAt st.data.dmem a 8 v := fun {a o v} ha ho hw ↦ hw.of_agree fun i hi ↦ hdrB _ (by
    show InRange (C.sf + BitVec.ofNat 64 64) 32 _
    rw [ha, add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide))
  have c' : XClG C.F C.sf (C.sf + BitVec.ofNat 64 64) hc.ptr C.it 64
      (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) (C.start .set)
      (chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) st.data.dmem :=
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
      start := c.start
      hbE := c.hbE }
  have hp := setEndSeg_placed hcode
  exact (sf_run hp (set403Seg_placed hcode) c' (frameW (by omega) (by omega) hpp) (hpc.trans (hp.label rfl)) hrsp
    hdf).mono fun _ h' ↦ ⟨σT, dT, σL, hv, σ, hc, cp, dp, dJ, md, st.data.dmem, hE, r, hk, hm, h'⟩

/-- **The `SET` table's inline path and its dispatch's end** (x86-64): from `.LRowSetAppend_280` (`SInline`, fewer than two tasks
or threads), after the tasks' loop from its start `m0` for the lines `l` (`SLoopEndAt`), the pinned code, placed at `K0`, writes
every task's rows, clears `IN_TASK`, sets the chunks' lengths and the table's length, and reaches the test before `dst`'s `free`
(`AtSCleared` at `m0` and `l`). No contract is called. -/
theorem SInline.clear (hcode : Placed code K0) (hP : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem}
    {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : SLoopEndAt rt S C m σT dT m0 σL hv l)
    {T : Nat} {σ : RtState} {st : MachineState} (hs : SInline K0 rt S m (setKr C m) (tblCtx C .set σT dT) T σ st) :
    Eventually (step1 Host.exe) (AtSCleared K0 rt S C m m0 l) st := by
  have hF : FrameFit S C.F := hP.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (hP.low_scr hl')
  obtain ⟨hl, hle, hptr, hwn, hdone, g, hown, hit0, -, -, -, -, hhdr, -⟩ := id hE
  obtain ⟨hc, cp, dp, dJ, r⟩ := SInline.raw hP hwn hs
  obtain ⟨J, offOf, itNL, -⟩ := r.jobSt hP hl hle hptr hwn hdone g hown hit0 hhdr
  exact (set_inline_loop (X := tblCtx C .set σT dT) hcode hF itLow hs (r.ctx hP J offOf) (offOf _ itNL)).bind
    fun _ h2 ↦ set_inline_clear hcode hP hE r h2.1

/-- **`SLoopEndAt` from the `SET` table's tasks' end** (`SetEndAt`) and `set_end_pub`'s loop (`LoopRt`), frame (`TFrame`) and done
words (`DoneAt`), for the same lines `l`. -/
theorem SetEndAt.loopEnd {m0 : MachineData} {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState}
    (hE : SetEndAt K0 rt S C m m0 σL l st) {σT : RtState} {hv : VecHdr}
    (hl : LoopRt rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] σT hv st.data.dmem)
    (hfr : TFrame .set (C.Q .set) C.F C.it C.sf hv ((C.Q .set).idx (C.Q .set).P 0)
      (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) st.data)
    (hdone : DoneAt st.data.dmem hv.ptr (C.Q .set) (C.start .set) (C.Q .set).P 0) :
    SLoopEndAt rt S C m σT st.data.dmem m0 σL hv l := by
  obtain ⟨-, -, hhdr, hit0, hown, g, hw0, -⟩ := id hE
  have hm0 : (m0.dmem.get? C.it).isSome := by
    have := hit0.1 0 (by decide)
    rwa [add_ofNat_zero] at this
  exact ⟨hl, hfr.le, hfr.ptr, hfr.wn, hdone, g, hown, hm0, hfr.wtls, hfr.wsf, hfr.wend, hfr.wpp (by decide), hhdr, hfr.cap,
    hw0, hfr.last, hfr.wP⟩

/-- **From the `SET` table's tasks' end to its dispatch's end on the inline path** (x86-64): from `SetEndAt` for the lines `l`,
for a call with `AppendCallSite`, the pinned code placed at `K0`, under `malloc`'s and `do_reserve_and_handle`'s contracts: the
resize, the copy, the job's head, `IN_TASK`'s test and set, then with fewer than two tasks or threads every task's rows written,
`IN_TASK` cleared, the chunks' lengths and the table's length set, to the test before `dst`'s `free` (`AtSCleared`); or `POOL`'s
test (`SPool`, an end cut), with two threads or more `PoolWay` at the job's runtime; or a stop. -/
theorem set_end_clear (hcode : Placed code K0) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData}
    {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState} (hE : SetEndAt K0 rt S C m m0 σL l st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtSCleared K0 rt S C m m0 l st' ∨
      (∃ σT d0 σ, SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st' ∧
        (2 ≤ C.T → PoolWay rt C m σ l st'.data.dmem)) ∨ AtStop st') st := by
  obtain ⟨σT, hv, hl, hfr, hdone, hw⟩ := set_end_pub hcode hmal hres h hE
  refine hw.bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨σ, h1 | h1, hway⟩ | h1
  · exact (h1.clear hcode h.toAppendCallPre (hE.loopEnd hl hfr hdone)).mono fun _ h' ↦ .inl h'
  · exact .done _ (.inr (.inl ⟨σT, _, σ, h1, hway⟩))
  · exact .done _ (.inr (.inr h1))

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.setClG
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_inline_clear
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SInline.clear
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SetEndAt.loopEnd
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_end_clear
