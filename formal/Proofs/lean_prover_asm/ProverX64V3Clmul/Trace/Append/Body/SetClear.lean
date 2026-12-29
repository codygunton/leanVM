module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.SetInline

/-!
# The `SET` table's dispatch's end, from its inline path (x86-64)

`.LRowSetAppend_311` on is the `XOR` table's `.LBB507_95` on but for the header `64` and one directive (`setFixCode`,
`XFix.lean`).

- `setClG`: what the end reads (`XClG`, the header `64` above the `RowSet`) at the inline path's memory: `tabClG` for the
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

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **The `SET` table's tasks' loop's end, for what follows the resize** (`TLoopEndAt` for the `SET` table, the bytes `setKr`
its resize keeps): with two threads or more `PoolWayNew` at `σL`, `m0` for the lines `l`, none of them a block of the `SET` table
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
      (C.start .set) (chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) d :=
  tabClG (tb := .set) h a hl g hhdrM hkst eqst hit1 la itNL hdrNL fIt fSf fE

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
  have hpp : WordAt md.dmem (slot C.F 88) 8 (C.Q .set).pp.toNat := wF (.inr ⟨by omega, by omega⟩) (hwpp (by decide))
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
  exact ⟨hl, hfr.le, hfr.ptr, hfr.wn, hdone, g, hown, hm0, hfr.wtls, hfr.wsf, hfr.wend, hfr.wpp, hhdr, hfr.cap,
    hw0, hfr.last, hfr.wP⟩

/-- **From the `SET` table's tasks' end to its dispatch's end on the inline path** (x86-64): from `SetEndAt` for the lines `l`,
for a call with `AppendCallSite`, the pinned code placed at `K0`, under `malloc`'s and `do_reserve_and_handle`'s contracts: the
resize, the copy, the job's head, `IN_TASK`'s test and set, then with fewer than two tasks or threads every task's rows written,
`IN_TASK` cleared, the chunks' lengths and the table's length set, to the test before `dst`'s `free` (`AtSCleared`); or `POOL`'s
test (`SPool`, an end cut), with two threads or more `PoolWayNew` at the job's runtime; or a stop. -/
theorem set_end_clear {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData}
    {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState} (hE : SetEndAt K0 rt S C m m0 σL l st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtSCleared K0 rt S C m m0 l st' ∨
      (∃ σT d0 σ, SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st' ∧
        (2 ≤ C.T → PoolWayNew rt C m σ l st'.data.dmem)) ∨ Stp st') st := by
  obtain ⟨σT, hv, hl, hfr, hdone, hw⟩ := set_end_pub (Stp := Stp) hcode hmal hres h hE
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
