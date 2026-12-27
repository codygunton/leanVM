module

public import ProverX64V3Clmul.Trace.Append.Body.MulDrop

/-!
# The `SET` table's tasks, after the `MUL` table's inline dispatch (x86-64)

At `.LBB507_213` (`setSeg` directive 0, `AtMDropped`), the `SET` table's entry is the `MUL` table's but for the `RowSet`'s word
(`88(%rbx)`, `H = 64`) and the cuts (`set_entCode`): `tbl_entry` runs it to part `0`'s head (`TOut .set`) or, with no part, the
tasks' end (`TEnd .set`). From there `part_loop` with `set_loopCode` runs the loop to its end or a stop.

`set_start_of` is the one proof for every way of the `MUL` table's dispatch, from `SetIn`; `append_setStart_at` is it after the
inline path (`mdropped_setIn`), `AtMOpen.setStart` (`SetStart.lean`) after the pooled one. What the entry takes at `.LBB507_213`
(`SetIn`, `PoolWay` and the lines):

- what the runtime's state keeps at `σF` (`RsRt`) and the frame's words (`IN_TASK`'s address, the `RowSet`, the parts, their
  end and count);
- the `SET` table's `THyp`: its parts' words are fixed bytes the `MUL` table's resize keeps (`mulKr`) or bytes of a block that the
  `MUL` table's dispatch keeps live (`fpKr`); none is the `MUL` table's (`fpWr`), so it is a parts' block or a later table's,
  live at `σF` with its bytes as at the entry; its length word is a `RowSet` word of the `SET` table, among `mulKr`;
- `TabGap .set` (what the `SET` table's resize needs): its `RowSet` words and kept bytes (`Krd .set`, among `mulKr`) as at the
  entry, not the runtime's, in no live block; its old buffer, old chunks, the parts' blocks and the later tables' blocks live at
  `σF`, their bytes as at the entry; `IN_TASK` in no live block;
- `IN_TASK` `0`, not the runtime's; with two threads or more, `PoolWay` at `σF` (the loop's start: the baseline) for lines
  that are none of the `SET` table's blocks, a later table's or the parts'.

`SetStartAt` and `SetEndAt` are `MulStartAt` and `MulEndAt` for the `SET` table, with `IN_TASK` `0` at `m0` and not
the runtime's at `σL`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The bytes the `SET` table's resize keeps**: its resize's (`Krd .set`) but `IN_TASK`. -/
def setKr [Kraken.Labels] (C : CallG) (m : MachineData) (q : BitVec 64) : Prop :=
  (C.ghost m.dmem).Krd .set q ∧ ¬ InRange C.it 1 q

section
variable [Host]

/-- The `SET` table's loop's ghosts: its kept bytes, its parts' words. -/
abbrev setK (C : CallG) : BitVec 64 → Prop := PartsBytes Tbl.set.H (C.Q .set)

/-- **What the `SET` table's entry takes at `.LBB507_213`** beside the registers, `PoolWay` and the lines, the runtime at `σF`,
memory `d`: what the runtime's state keeps (`RsRt`); the bytes the `MUL` table's resize keeps (`mulKr`) as at the entry `m`, not
the runtime's, in no live block; the parts' blocks and the later tables' blocks live, their bytes as at the entry; `IN_TASK`
`0`, not the runtime's, in no live block; the frame's words that the table's loop keeps (`IN_TASK`'s address, the `RowSet`, the
parts, their end and count). -/
structure SetIn (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σF : RtState) (d : DataMem) : Prop where
  rs : RsRt rt S m C.F (fun _ ↦ False) (C.sf + BitVec.ofNat 64 Tbl.mul.H) σF d
  kr : ∀ q, mulKr C m q → d.get? q = m.dmem.get? q ∧ ¬ σF.own q ∧ ¬ InLive σF q
  later : ∀ b, (b ∈ C.Bp ∨ ∃ t, Tbl.mul.idx < t.idx ∧ b ∈ C.sfBlk t) →
    b ∈ σF.live ∧ ∀ q, InRange b.1 b.2 q → d.get? q = m.dmem.get? q
  it0 : WordAt d C.it 1 0
  itOwn : ¬ σF.own C.it
  itLive : ¬ InLive σF C.it
  wTls : WordAt d (slot C.F 8) 8 C.it.toNat
  wSf : WordAt d (slot C.F 80) 8 C.sf.toNat
  wPp : WordAt d (slot C.F 88) 8 (C.Q .mul).pp.toNat
  wLast : WordAt d (slot C.F 128) 8 ((C.Q .mul).ent (C.Q .mul).P).toNat
  wP : WordAt d (slot C.F 152) 8 (C.Q .mul).P

/-- **The `SET` table's tasks' loop's start**, at `TOut .set` part `0` or `TEnd .set` with no part, against the machine `m0` at
`.LBB507_213` and the runtime `σL` there: `THyp` at `m0`; the `SET` table's `RowSet` words as at the entry `m`; the frame's
word at `F + 8`, `IN_TASK`'s address, at `m0`; `IN_TASK` `0` at `m0`, not the runtime's at `σL`; what the table's resize needs
at `m0` and `σL` (`TabGap .set`, its kept bytes `setKr`); with two threads or more, `PoolWay` at `m0`. -/
def SetStartAt (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) :
    Prop :=
    THyp Tbl.set.H S m0 C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) ∧
    (TOut .set (K0 + b260Offset) rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) C.it C.sf 0
        st ∨
      TEnd .set (K0 + b260Offset) rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) C.it C.sf st) ∧
    (∀ q, C.Hdr .set q → m0.dmem.get? q = m.dmem.get? q) ∧ WordAt m0.dmem (slot C.F 8) 8 C.it.toNat ∧
    WordAt m0.dmem C.it 1 0 ∧ ¬ σL.own C.it ∧ TabGap .set S C m m0 σL (setKr C m) ∧
    (2 ≤ C.T → PoolWay rt C m σL l m0.dmem ∧ LinesOff C l .set)

/-- **The `SET` table's tasks' loop's end** (`TEnd .set`), as `SetStartAt` says it from `m0`, `TabGap .set` at `m0` and `σL`;
with two threads or more, `PoolWay` at `m0` (the loop's start) and at the machine's memory. -/
def SetEndAt (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) :
    Prop :=
    THyp Tbl.set.H S m0 C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) ∧
    TEnd .set (K0 + b260Offset) rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) C.it C.sf st ∧
    (∀ q, C.Hdr .set q → m0.dmem.get? q = m.dmem.get? q) ∧ WordAt m0.dmem C.it 1 0 ∧ ¬ σL.own C.it ∧
    TabGap .set S C m m0 σL (setKr C m) ∧
    (2 ≤ C.T → PoolWay rt C m σL l m0.dmem ∧ LinesOff C l .set) ∧ (2 ≤ C.T → ∃ σ, PoolWay rt C m σ l st.data.dmem)

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `SET` table's tasks' loop's start** (x86-64): from `.LBB507_213` after any way of the `MUL` table's dispatch and its
frees, with `SetIn` for the runtime `σF` there and, with two threads or more, `PoolWay` for the lines `l`, none of them the
`SET` table's blocks, a later table's or the parts': for a call with `AppendCallSite`, the pinned code, placed at `K0`, resets
the tasks' `Vec`, stores the `SET` table's length as `end` and reaches part `0`'s head (`TOut .set`) or, with no part, the
tasks' end (`TEnd .set`): `SetStartAt` at the machine `st.data`, for `σF` and `l`. No contract is called. -/
theorem set_start_of (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {σF : RtState}
    {l : Nat → BitVec 64 × Nat} (x : SetIn rt S C m σF st.data.dmem)
    (hway : 2 ≤ C.T → PoolWay rt C m σF l st.data.dmem ∧ LinesOff C l .set)
    (hpc : st.pc = Host.addrOf (K0 + b260Offset)) (hrsp : reg st.data .rsp = C.F) (hdf : st.data.df = false)
    (hrbx : reg st.data .rbx = C.sf) (hr14 : reg st.data .r14 = (C.Q .mul).pp) :
    Eventually (step1 Host.exe) (SetStartAt K0 rt S C m st.data σF l) st := by
  obtain ⟨hrF, hkr, hlat, hit0, hitO, hitF, w8, w80, w88, w128, w152⟩ := x
  have hP := h.toAppendCallPre
  have hA := append_call_pre hP
  have hF : FrameFit S C.F := hP.frameFit
  have hlaF : LiveApart σF st.data.dmem := hrF.rt.2.1
  -- A later block: live at `σF`, its bytes as at the entry and not the runtime's.
  have latB : ∀ b, (b ∈ C.Bp ∨ ∃ t, Tbl.mul.idx < t.idx ∧ b ∈ C.sfBlk t) → ∀ q, InRange b.1 b.2 q →
      st.data.dmem.get? q = m.dmem.get? q ∧ ¬ σF.own q := fun b hb q hq ↦
    ⟨(hlat b hb).2 q hq, InLive.not_own hlaF ⟨b, (hlat b hb).1, hq⟩⟩
  -- The `SET` table's `RowSet` words: fixed bytes the `MUL` table's resize keeps.
  have hdrK : ∀ q, C.Hdr .set q → mulKr C m q := fun q hH ↦ by
    refine ⟨⟨.mul, Nat.le_refl _, .inl ⟨.set, .inl hH⟩, fun t' ht' hH' ↦ ?_⟩, (hP.hdrApart .set q hH).2.2.1⟩
    have hne : Tbl.set ≠ t' := fun e ↦ by subst e; simp [Tbl.idx] at ht'
    exact hA.wrApart .set t' q hne (.inl hH) (.inl hH')
  -- The `SET` table's parts' words: as at the entry, not the runtime's.
  have hyS := hA.thyp .set
  have pk : ∀ q, PartsBytes Tbl.set.H (C.Q .set) q → st.data.dmem.get? q = m.dmem.get? q ∧ ¬ σF.own q := by
    intro q hq
    have hFP : C.FP .set q := .inl hq
    have hit := hA.fpIt .set q hFP
    rcases hA.fpKr .mul .set q (by decide) hFP with hK | ⟨b, hb, hin⟩
    · exact ⟨(hkr q ⟨hK, hit⟩).1, (hkr q ⟨hK, hit⟩).2.1⟩
    · obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hb
      have hle : Tbl.mul.idx ≤ t.idx := of_decide_eq_true (List.mem_filter.mp ht).2
      have hbt' : b ∈ C.sfBlk t ++ C.Bp := hbt
      rcases List.mem_append.mp hbt' with hbs | hbp
      · by_cases htm : t = .mul
        · subst htm
          refine absurd ?_ (hA.fpWr .mul .set q (by decide) hFP)
          rcases List.mem_append.mp hbs with hb' | hb'
          · exact .inr (.inl ⟨b, hb', hin⟩)
          · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hb'
            exact .inr (.inr ⟨c, List.mem_range.mp hc', hin⟩)
        · have hlt : Tbl.mul.idx < t.idx := by
            rcases t with _ | _ | _ | _ | _ | _ <;> simp [Tbl.idx] at hle htm ⊢
          exact latB b (.inr ⟨t, hlt, hbs⟩) q hin
      · exact latB b (.inl hbp) q hin
  have hy : THyp Tbl.set.H S st.data C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) :=
    ⟨hF, GotApart.mono hP.got fun p hp ↦ inRange_le hp (by omega),
      hyS.parts.of_agree fun q hq ↦ (pk q hq).1, hyS.fit, fun _ h ↦ h,
      fun q hq ↦ hyS.keepLow q (hyS.keepParts q hq),
      fun q hq ↦ by rw [(pk q hq).1]; exact hyS.keepMapped q (hyS.keepParts q hq), fun _ h ↦ h.elim,
      fun _ h ↦ absurd h List.not_mem_nil⟩
  -- The `SET` table's length word.
  have hdr88 : ∀ i < 8, C.Hdr .set (C.sf + BitVec.ofNat 64 (Tbl.set.H + 24) + BitVec.ofNat 64 i) := fun i hi ↦ by
    show InRange (C.sf + BitVec.ofNat 64 Tbl.set.H) 32 _
    rw [show C.sf + BitVec.ofNat 64 (Tbl.set.H + 24) + BitVec.ofNat 64 i =
      C.sf + BitVec.ofNat 64 Tbl.set.H + BitVec.ofNat 64 (24 + i) by
        rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat, Nat.add_assoc]]
    exact inRange_off0 (by omega) (by decide)
  have hlenF : WordAt st.data.dmem (C.sf + BitVec.ofNat 64 (Tbl.set.H + 24)) 8 (C.start .set) :=
    (hP.len .set).of_agree fun i hi ↦ (hkr _ (hdrK _ (hdr88 i hi))).1
  have hhdr : ∀ q, C.Hdr .set q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ (hkr q (hdrK q hq)).1
  -- What the `SET` table's resize needs.
  have hsetB : ∀ {b}, b ∈ C.sfBlk .set → b ∈ C.Bp ∨ ∃ t, Tbl.mul.idx < t.idx ∧ b ∈ C.sfBlk t := fun hb ↦
    .inr ⟨.set, by decide, hb⟩
  have gap : TabGap .set S C m st.data σF (setKr C m) :=
    { hdrOff := fun q hH ↦ ⟨(hkr q (hdrK q hH)).2.1, (hkr q (hdrK q hH)).2.2⟩
      buf := fun q ⟨b, hb, hin⟩ ↦ latB b (hsetB (List.mem_append_left _ hb)) q hin
      bufLive := fun b hb ↦ (hlat b (hsetB (List.mem_append_left _ hb))).1
      chunks := fun c hc ↦ (hlat _ (hsetB (List.mem_append_right _
        (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))).1
      keep := fun q hq ↦ by
        obtain ⟨⟨t, ht, hk⟩, hit⟩ := hq
        have hm' : mulKr C m q := ⟨⟨t, Nat.le_trans (by decide) ht, hk⟩, hit⟩
        obtain ⟨e, o, l⟩ := hkr q hm'
        exact ⟨e, (hP.fixed q (.inl hk.1)).1, o, l⟩
      keepLow := fun q hq hlo ↦ by
        obtain ⟨⟨t, -, hfx, -⟩, -⟩ := hq
        exact (hP.fixed q (.inl hfx)).2.2.2.1 (hP.low_scr hlo)
      keepHdr := fun q hq hh ↦ by
        obtain ⟨⟨t, ht, -, hnh⟩, -⟩ := hq
        refine hnh .set ht (show InRange _ 32 q from ?_)
        have hw : InRange _ 24 q := hh
        unfold InRange at hw ⊢
        exact Nat.lt_trans hw (by decide)
      parts := fun b hb ↦ hlat b (.inl hb)
      itOff := hitF
      later := fun t' ht' b hb ↦ hlat b (.inr ⟨t', by
        have : Tbl.set.idx = 2 := rfl
        have : Tbl.mul.idx = 1 := rfl
        omega, hb⟩) }
  refine (tbl_entry (setSeg_placed hcode) set_entCode hP hrF hy (fun q hq ↦ (pk q hq).2) hlenF
    (fun i hi hl ↦ (hP.fixed _ (.inl (.inl ⟨.set, .inl (hdr88 i hi)⟩))).2.2.2.1 (hP.low_scr hl)) w8 w80 w88 w128 w152
    hpc hrsp hdf hrbx hr14 rfl).mono fun _ h' ↦ ⟨hy, h', hhdr, w8, hit0, hitO, gap, hway⟩

/-- **What the `SET` table's entry takes after the `MUL` table's inline path and frees** (`AtTDropped .mul`, for any lines `l`),
with the machine's registers and `PoolWay` for two threads or more. -/
theorem mdropped_setIn {l : Nat → BitVec 64 × Nat} {kE kF : Nat} {st : MachineState}
    (hs : AtTDropped xFC kE kF .mul (mulKr C m) rt S C m l st) :
    ∃ σF, SetIn rt S C m σF st.data.dmem ∧ (2 ≤ C.T → PoolWay rt C m σF l st.data.dmem) ∧ st.pc = Host.addrOf kF ∧
      reg st.data .rsp = C.F ∧ st.data.df = false ∧ reg st.data .rbx = C.sf ∧ reg st.data .r14 = (C.Q .mul).pp := by
  obtain ⟨m0, σT, dT, σL, hv, σ, hc, cp, dp, dJ, md, d203, stE, σ1, d1, σF, -, -, -, -, hx, -, -, hpc, hrsp, hdf, hrbx,
    hr14, hrF, htab, hkr, hitF, hlat, w8, w80, w88, w128, w152, hway⟩ := hs
  obtain ⟨⟨-, -, -, -, -, -, hit, -⟩, -⟩ := hx
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  exact ⟨σF, ⟨hrF, hkr, hlat, hit.of_agree fun i hi ↦ (htab _ (.inl (inRange_off0 hi (by decide)))).1,
    (htab C.it (.inl hii)).2, hitF, w8, w80, w88, w128, w152⟩, hway, hpc, hrsp, hdf, hrbx, hr14⟩

/-- **The `SET` table's tasks' loop's start** (x86-64): from `.LBB507_213` after the `MUL` table's inline dispatch and frees
(`AtMDropped`, the tasks' loop's start `m0` and the lines `l`), `set_start_of`: `SetStartAt` at the machine `st.data` there, for a
runtime state `σL` and the lines `l`. No contract is called. -/
theorem append_setStart_at (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    {m0 : MachineData} {l : Nat → BitVec 64 × Nat} (hs : AtMDropped K0 rt S C m m0 l st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σL, SetStartAt K0 rt S C m st.data σL l st') st := by
  obtain ⟨σF, x, hway, hpc, hrsp, hdf, hrbx, hr14⟩ := mdropped_setIn ⟨m0, hs⟩
  exact (set_start_of hcode h x (fun hT ↦ ⟨hway hT, hs.linesOff hT⟩) hpc hrsp hdf hrbx hr14).mono fun _ h' ↦ ⟨σF, h'⟩

/-- **The `SET` table's tasks' loop** (x86-64): from `SetStartAt` at `m0` and `σL`, under `grow_one`'s contract, `part_loop` with
`set_loopCode` runs the loop to its end (`SetEndAt` at the same `m0` and `σL`, with `PoolWay` for two threads or more) or a stop
entry (`AtStop`). -/
theorem append_setTasks_at (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData} {σL : RtState} {st : MachineState}
    {l : Nat → BitVec 64 × Nat} (hs : SetStartAt K0 rt S C m m0 σL l st) :
    Eventually (step1 Host.exe) (fun st' ↦ SetEndAt K0 rt S C m m0 σL l st' ∨ AtStop st') st := by
  obtain ⟨hy, hcut, hhdr, -, hit, hown, g, hw⟩ := hs
  have fin : ∀ st', TEnd .set (K0 + b260Offset) rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] (C.Q .set)
      (C.start .set) C.it C.sf st' → SetEndAt K0 rt S C m m0 σL l st' := fun st' ht ↦
    ⟨hy, ht, hhdr, hit, hown, g, hw, fun hT ↦ by
      obtain ⟨-, σ, hv, hl, -⟩ := ht
      exact ⟨σ, PoolWay.of_loop h hT (hw hT).1 hl⟩⟩
  rcases hcut with hcut | hcut
  · exact (part_loop set_loopCode (setSeg_placed hcode) hy hgrow _ 0 rfl st hcut).mono fun st' h' ↦ h'.imp_left (fin st')
  · exact .done _ (.inl (fin st hcut))

/-- **From the `XOR` table's inline path to the `SET` table's tasks' end** (x86-64): from `.LBB507_105` after the `XOR` table's
inline dispatch and frees (`AtXDropped`), for a call with `AppendCallSite`, the pinned code, placed at `K0`, under `grow_one`'s,
`malloc`'s, `do_reserve_and_handle`'s and `free`'s contracts: with fewer than two `MUL` tasks or threads, the `MUL` table's inline
dispatch and frees, then the `SET` table's entry and tasks' loop, to its end (`SetEndAt`, before the `SET` table's resize); or
`POOL`'s test for the `MUL` table (`MPool`, an end cut); or a stop. -/
theorem mul_xdropped_setTasks (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (hfree : FreeSpec rt S)
    (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ m0 σL, SetEndAt K0 rt S C m m0 σL C.lines st') ∨
      (∃ σT d0, MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st') ∨ AtStop st') st := by
  refine (mul_xdropped_drop hcode hgrow hmal hres hfree h hs).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · refine (append_setStart_at hcode h h1).bind fun st2 ⟨σL, h2⟩ ↦ ?_
    exact (append_setTasks_at hcode hgrow h h2).mono fun _ h' ↦
      h'.elim (fun h3 ↦ .inl ⟨_, σL, h3⟩) fun h3 ↦ .inr (.inr h3)
  · exact .done _ (.inr (.inl h1))
  · exact .done _ (.inr (.inr h1))

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_start_of
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mdropped_setIn
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.append_setStart_at
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.append_setTasks_at
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_xdropped_setTasks
