module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.MulInline

/-!
# The `MUL` table's dispatch's end, from its inline path (x86-64)

`.LBB507_203` on (blocks 250 to 256, `mulEndSeg`, and `.LBB507_295`, blocks 352 and 353, `mul295Seg`) is the `XOR` table's
`.LBB507_95` on (`XFix.lean`) instruction for instruction but for the `RowSet`'s words it reads and writes (`40(%rbx)`,
`48(%rbx)`, `56(%rbx)`: the header `32` above the `RowSet`) and its labels. `XFix.lean` runs the `MUL` table's walks from its own code and
proves them the `XOR` walks with their labels moved (`mulFixCode`); the one proof of the end (`xf_runG`) is then `mf_run`.

- `tab_inline_clear`: from the end's label after the inline rows (`XDoneL`), with the job at the inline path (`MRaw`, from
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

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **A `.drow` table's dispatch ended, from the inline path** (directive 44 of the end's code at `kE`, before `dst`'s `free`): the
tasks' loop's end (`TLoopEndAt`, the runtime `σT` and memory `dT`, from its start `m0`, `σL`, the tasks' `Vec` `hv`), for the lines
`l`; the job at the inline path's memory `md` (`JRaw`: the resize's state at `dJ`, the runtime `σ`, the chunks' `Vec` `hc`, the
chunks `cp`, `dst` at `dp`); the memory `d203` at the end's label, `md`'s with the inline rows written outside the spill slot; from
`d203`, `IN_TASK` `0`, the chunks' lengths and the table's length set, R14 the parts' array (`XJEndG`). -/
def AtJCleared (tb : Tbl) (K : BitVec 64 → Prop) (kE : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  ∃ (σT : RtState) (dT : DataMem) (σL : RtState) (hv : VecHdr) (σ : RtState) (hc : VecHdr)
    (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (md : MachineData) (d203 : DataMem),
    TLoopEndAt tb K rt S C m σT dT m0 σL hv l ∧ JRaw tb K rt S C m σT dT σ hc cp dp dJ md ∧ Kept md.dmem d203 ∧
    MemAt (xSpillM C.F md) 16 (doneTo .drow (tLayout tb C hv dp cp) 0 (tLayout tb C hv dp cp).n 0 md.dmem) d203 ∧
    XJEndG kE C.F C.sf (C.sf + BitVec.ofNat 64 tb.H) hc.ptr C.it
      (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) (C.start tb)
      (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) d203 (C.Q tb).pp st

/-- **The `MUL` table's dispatch ended, from the inline path**: `AtJCleared` with its end placed. -/
def AtMCleared (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  AtJCleared .mul (mulKr C m) (K0 + b250Offset) rt S C m m0 l st

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **A `.drow` table's dispatch's end** (x86-64): after the inline rows (`XDoneL`, from the memory `md`),
with the job at `md` (`JRaw`), the code (`XFixCode`) clears `IN_TASK`, sets the table's chunks' lengths and its length, and
reaches the test before `dst`'s `free` (`AtJCleared`, for the loop's start `m0` and lines `l`). No contract is called. -/
theorem tab_inline_clear {tb : Tbl} (hkd : tb.kind = .drow) {K : BitVec 64 → Prop} {seg seg' : List Directive} {f : Label → Label}
    (hX : XFixCode xFC seg seg' f tb.H) {kE kE' : Nat} (hp : Placed seg kE) (hp' : Placed seg' kE') {lE : Label}
    (hlE : seg[0]? = some (.label lE)) (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem}
    {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv l) {σ : RtState} {hc : VecHdr}
    {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData} (r : JRaw tb K rt S C m σT dT σ hc cp dp dJ md)
    {st : MachineState} (hs : XDoneL lE (tLayout tb C hv dp cp) C.F md st) :
    Eventually (step1 Host.exe) (AtJCleared tb K kE rt S C m m0 l) st := by
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨J, offOf, -, hdrNL, c, hpp⟩ := r.jobSt hkd h hE
  have hcon := (tabCtx hkd h J).hc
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
  have hdrB : ∀ q, C.Hdr tb q → st.data.dmem.get? q = md.dmem.get? q := fun q hH ↦
    keep q (hdrNL q hH) fun hs ↦ (h.fixed q (.inl (.inl ⟨tb, .inl hH⟩))).2.2.2.1
      (h.low_scr (slot_range_low hF (o := 32) (n := 16) (by omega) hs))
  have hdrW : ∀ {a : BitVec 64} {o v : Nat}, a = C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o → o + 8 ≤ 32 →
      WordAt md.dmem a 8 v → WordAt st.data.dmem a 8 v := fun {a o v} ha ho hw ↦ hw.of_agree fun i hi ↦ hdrB _ (by
    show InRange (C.sf + BitVec.ofNat 64 tb.H) 32 _
    rw [ha, add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide))
  have c' : XClG C.F C.sf (C.sf + BitVec.ofNat 64 tb.H) hc.ptr C.it tb.H
      (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) (C.start tb)
      (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) st.data.dmem :=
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
  exact (xf_runG hp hp' hX c' (frameW (by omega) (by omega) hpp) (hpc.trans (hp.label hlE)) hrsp
    hdf).mono fun _ h' ↦ ⟨σT, dT, σL, hv, σ, hc, cp, dp, dJ, md, st.data.dmem, hE, r, hk, hm, h'⟩

/-- **A `.drow` table's inline path and its dispatch's end** (x86-64): from `TabInline` (fewer than two tasks or threads), after the
tasks' loop from its start `m0` for the lines `l` (`TLoopEndAt`), the code writes every task's rows, clears `IN_TASK`, sets the
chunks' lengths and the table's length, and reaches the test before `dst`'s `free` (`AtJCleared` at `m0` and `l`). The code: the
inline path at `kI` (`segI`, its entry; `segL`), the end at `kE` (`seg`; `seg'` at `kE'`). No contract is called. -/
theorem tab_inline_end {tb : Tbl} (hkd : tb.kind = .drow) {K : BitVec 64 → Prop} {segI segL seg seg' : List Directive}
    {fM fL fE : Label → Label}
    (hW : run segI (jumpTable segI) [] 0 xinS = (run mulInSeg (jumpTable mulInSeg) [] 0 xinS).map (List.map (Leaf.relabel fM)))
    (hXL : XLoopCode segL fL) (hX : XFixCode xFC seg seg' fE tb.H) {lI lE : Label} (hf : fM ".LRowSetAppend_203" = lE)
    (hfL : fL ".LRowSetAppend_95" = lE) {kI kR kE kE' : Nat} (hpI : Placed segI kI) (hlI : segI[0]? = some (.label lI))
    (hpL : Placed segL kI) (hlH : segL[11]? = some (.label (fM ".LRowSetAppend_175"))) (hp : Placed seg kE)
    (hp' : Placed seg' kE') (hlE : seg[0]? = some (.label lE)) (hP : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem}
    {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv l)
    {T : Nat} {st : MachineState} (hs : TabInline lI kR rt S m K (tblCtx C tb σT dT) T st) :
    Eventually (step1 Host.exe) (AtJCleared tb K kE rt S C m m0 l) st := by
  have hF : FrameFit S C.F := hP.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (hP.low_scr hl')
  obtain ⟨σ, hc, cp, dp, dJ, r⟩ := JRaw.of_pub hP hE hs.2.2
  obtain ⟨J, offOf, itNL, -⟩ := r.jobSt hkd hP hE
  exact (tab_inline_loop hW hXL hf hfL hpI hlI hpL hlH (X := tblCtx C tb σT dT) (L := tLayout tb C hv dp cp) hF itLow hs
    (tabCtx hkd hP J) rfl r.r15 (lt_of_wordAt J.wn) (offOf _ itNL)).bind fun _ h2 ↦ tab_inline_clear hkd hX hp hp' hlE hP hE r h2.1

/-- **The `MUL` table's inline path and its dispatch's end** (x86-64): from `.LBB507_172` (`MInline`, fewer than two tasks or
threads), after the tasks' loop from its start `m0` for the lines `l` (`MLoopEndAt`), the pinned code, placed at `K0`, writes
every task's rows, clears `IN_TASK`, sets the chunks' lengths and the table's length, and reaches the test before `dst`'s `free`
(`AtMCleared` at `m0` and `l`). No contract is called. -/
theorem MInline.clear (hcode : Placed code K0) (hP : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem}
    {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : MLoopEndAt rt S C m σT dT m0 σL hv l)
    {T : Nat} {st : MachineState} (hs : MInline K0 rt S m (mulKr C m) (mulCtx C σT dT) T st) :
    Eventually (step1 Host.exe) (AtMCleared K0 rt S C m m0 l) st :=
  tab_inline_end rfl mulIn_walk mulLoopCode mulFixCode rfl mulRelabel_end (mulInSeg_placed hcode) rfl (mulLoopSeg_placed hcode) rfl
    (mulEndSeg_placed hcode) (mul295Seg_placed hcode) rfl hP hE hs

/-- **From the `XOR` table's inline path through the `MUL` table's inline path and dispatch's end** (x86-64): from `.LBB507_105`
after the `XOR` table's inline dispatch and frees (`AtXDropped`), for a call with `AppendCallSite`, the pinned code, placed at
`K0`, under `grow_one`'s, `malloc`'s and `do_reserve_and_handle`'s contracts: the `MUL` table's tasks' loop, resize, copy, job's
words and `IN_TASK`'s test, then with fewer than two tasks or threads every task's rows written, `IN_TASK` cleared, the chunks'
lengths and the table's length set, to the test before `dst`'s `free` (`AtMCleared`, for the loop's start `st` and the
entry's lines); or `POOL`'s test (`MPool`, the pooled path's opening, an end cut); or a stop. -/
theorem mul_xdropped_clear {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (h : AppendCallSite rt S Sw Sd C m)
    {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtMCleared K0 rt S C m st.data C.lines st' ∨
      (∃ σT d0, MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st') ∨ Stp st') st := by
  refine (append_mulStart_at hcode h hs).bind fun st0 ⟨σL, h0, hown⟩ ↦ ?_
  refine (mul_start_pub (Stp := Stp) hcode hgrow hmal hres h h0 hown hs.inTask).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨σT, d0, hv, hE, h1 | h1⟩ | h1
  · exact (MInline.clear hcode h.toAppendCallPre hE h1).mono fun _ h' ↦ .inl h'
  · exact .done _ (.inr (.inl ⟨σT, d0, h1⟩))
  · exact .done _ (.inr (.inr h1))

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_inline_clear
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_inline_end
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MInline.clear
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_xdropped_clear
