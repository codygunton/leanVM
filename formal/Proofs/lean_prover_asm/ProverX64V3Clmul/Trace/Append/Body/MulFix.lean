module

public import ProverX64V3Clmul.Trace.Append.Body.MulInline

/-!
# The `MUL` table's dispatch's end, from its inline path (x86-64)

`.LBB507_203` on (blocks 250 to 256, `mulEndSeg`, and `.LBB507_295`, blocks 352 and 353, `mul295Seg`) is the `XOR` table's
`.LBB507_95` on (`XFix.lean`) instruction for instruction but for the `RowSet`'s words it reads and writes (`40(%rbx)`,
`48(%rbx)`, `56(%rbx)`: the header `32` above the `RowSet`) and its labels. `XFix.lean` runs the `MUL` table's walks from its own code and
proves them the `XOR` walks with their labels moved (`mulFixCode`); the one proof of the end (`xf_runG`) is then `mf_run`.

- `mul_inline_clear`: from `.LBB507_203` after the inline rows (`XDoneL`), with the job at the inline path (`MRaw`, from
  `MInline.raw`; `MRaw.jobSt` gives what the end reads, `XClG`, and which bytes no row writes): what the end reads is still there
  (the rows are in live blocks; the frame's words, the table's `RowSet` words and `IN_TASK` are not), so `mf_run`: `IN_TASK`
  cleared, the chunks' lengths and the table's length set, to the test before `dst`'s `free` (directive 44 of `mulEndSeg`,
  `AtMCleared`).
- `MInline.clear`: the inline path (`MInline`) from its entry to `AtMCleared`, for the loop's start `m0` and lines `l`.
- `mul_xdropped_clear`: from `AtXDropped`, all of it, to `AtMCleared` for the entry's lines, or `POOL`'s test (`MPool`, an
  end cut), or a stop.

WHAT IS NOT HERE. From directive 44 on: `dst`'s and the tasks' frees (`.LBB507_211`, `.LBB507_213`), then the next table.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **The `MUL` table's dispatch ended, from the inline path** (directive 44 of `mulEndSeg`, before `dst`'s `free`): the tasks'
loop's end (`MLoopEndAt`, the runtime `σT` and memory `dT`, from its start `m0`, `σL`, the tasks' `Vec` `hv`), for the lines `l`;
the job at the inline path's memory `md` (`MRaw`: the resize's state at `dJ`, the runtime `σ`, the chunks' `Vec` `hc`, the
chunks `cp`, `dst` at `dp`);
the memory `d203` at `.LBB507_203`, `md`'s with the inline rows written outside the spill slot; from `d203`, `IN_TASK` `0`, the
chunks' lengths and the table's length set, R14 the parts' array (`XJEndG`). -/
def AtMCleared (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  ∃ (σT : RtState) (dT : DataMem) (σL : RtState) (hv : VecHdr) (σ : RtState) (hc : VecHdr)
    (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (md : MachineData) (d203 : DataMem),
    MLoopEndAt rt S C m σT dT m0 σL hv l ∧ MRaw rt S C m σT dT σ hc cp dp dJ md ∧ Kept md.dmem d203 ∧
    MemAt (xSpillM C.F md) 16 (doneTo .drow (tLayout .mul C hv dp cp) 0 (tLayout .mul C hv dp cp).n 0 md.dmem) d203 ∧
    XJEndG (K0 + b250Offset) C.F C.sf (C.sf + BitVec.ofNat 64 32) hc.ptr C.it
      (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) (C.start .mul)
      (chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) d203 (C.Q .mul).pp st

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `MUL` table's dispatch's end, from `.LBB507_203`** (x86-64): after the inline rows (`XDoneL`, from the memory `md`),
with the job at `md` (`MRaw`), the code clears `IN_TASK`, sets the table's chunks' lengths and its length, and reaches the test
before `dst`'s `free` (`AtMCleared`, for the loop's start `m0` and lines `l`). No contract is called. -/
theorem mul_inline_clear (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem}
    {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : MLoopEndAt rt S C m σT dT m0 σL hv l) {σ : RtState} {hc : VecHdr}
    {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData} (r : MRaw rt S C m σT dT σ hc cp dp dJ md)
    {st : MachineState} (hs : XDoneL ".LRowSetAppend_203" (tLayout .mul C hv dp cp) C.F md st) :
    Eventually (step1 Host.exe) (AtMCleared K0 rt S C m m0 l) st := by
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨J, offOf, -, hdrNL, c, hpp⟩ := r.jobSt h hE
  have hcon := (tabCtx rfl h J).hc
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
  have hdrB : ∀ q, C.Hdr .mul q → st.data.dmem.get? q = md.dmem.get? q := fun q hH ↦
    keep q (hdrNL q hH) fun hs ↦ (h.fixed q (.inl (.inl ⟨.mul, .inl hH⟩))).2.2.2.1
      (h.low_scr (slot_range_low hF (o := 32) (n := 16) (by omega) hs))
  have hdrW : ∀ {a : BitVec 64} {o v : Nat}, a = C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 o → o + 8 ≤ 32 →
      WordAt md.dmem a 8 v → WordAt st.data.dmem a 8 v := fun {a o v} ha ho hw ↦ hw.of_agree fun i hi ↦ hdrB _ (by
    show InRange (C.sf + BitVec.ofNat 64 32) 32 _
    rw [ha, add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide))
  have c' : XClG C.F C.sf (C.sf + BitVec.ofNat 64 32) hc.ptr C.it 32
      (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) (C.start .mul)
      (chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) st.data.dmem :=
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
  have hp := mulEndSeg_placed hcode
  exact (mf_run hp (mul295Seg_placed hcode) c' (frameW (by omega) (by omega) hpp) (hpc.trans (hp.label rfl)) hrsp
    hdf).mono fun _ h' ↦ ⟨σT, dT, σL, hv, σ, hc, cp, dp, dJ, md, st.data.dmem, hE, r, hk, hm, h'⟩

/-- **The `MUL` table's inline path and its dispatch's end** (x86-64): from `.LBB507_172` (`MInline`, fewer than two tasks or
threads), after the tasks' loop from its start `m0` for the lines `l` (`MLoopEndAt`), the pinned code, placed at `K0`, writes
every task's rows, clears `IN_TASK`, sets the chunks' lengths and the table's length, and reaches the test before `dst`'s `free`
(`AtMCleared` at `m0` and `l`). No contract is called. -/
theorem MInline.clear (hcode : Placed code K0) (hP : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem}
    {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : MLoopEndAt rt S C m σT dT m0 σL hv l)
    {T : Nat} {st : MachineState} (hs : MInline K0 rt S m (mulKr C m) (mulCtx C σT dT) T st) :
    Eventually (step1 Host.exe) (AtMCleared K0 rt S C m m0 l) st := by
  have hF : FrameFit S C.F := hP.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (hP.low_scr hl')
  obtain ⟨σ, hc, cp, dp, dJ, r⟩ := MInline.raw hP hE hs
  obtain ⟨J, offOf, itNL, -⟩ := r.jobSt hP hE
  exact (mul_inline_loop (X := mulCtx C σT dT) (L := tLayout .mul C hv dp cp) hcode hF itLow hs (tabCtx rfl hP J) rfl
    r.r15 (lt_of_wordAt J.wn) (offOf _ itNL)).bind fun _ h2 ↦ mul_inline_clear hcode hP hE r h2.1

/-- **From the `XOR` table's inline path through the `MUL` table's inline path and dispatch's end** (x86-64): from `.LBB507_105`
after the `XOR` table's inline dispatch and frees (`AtXDropped`), for a call with `AppendCallSite`, the pinned code, placed at
`K0`, under `grow_one`'s, `malloc`'s and `do_reserve_and_handle`'s contracts: the `MUL` table's tasks' loop, resize, copy, job's
words and `IN_TASK`'s test, then with fewer than two tasks or threads every task's rows written, `IN_TASK` cleared, the chunks'
lengths and the table's length set, to the test before `dst`'s `free` (`AtMCleared`, for the loop's start `st` and the
entry's lines); or `POOL`'s test (`MPool`, the pooled path's opening, an end cut); or a stop. -/
theorem mul_xdropped_clear (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m)
    {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtMCleared K0 rt S C m st.data C.lines st' ∨
      (∃ σT d0, MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st') ∨ AtStop st') st := by
  refine (append_mulStart_at hcode h hs).bind fun st0 ⟨σL, h0, hown⟩ ↦ ?_
  refine (mul_start_pub hcode hgrow hmal hres h h0 hown hs.inTask).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨σT, d0, hv, hE, h1 | h1⟩ | h1
  · exact (MInline.clear hcode h.toAppendCallPre hE h1).mono fun _ h' ↦ .inl h'
  · exact .done _ (.inr (.inl ⟨σT, d0, h1⟩))
  · exact .done _ (.inr (.inr h1))

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_inline_clear
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MInline.clear
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_xdropped_clear
