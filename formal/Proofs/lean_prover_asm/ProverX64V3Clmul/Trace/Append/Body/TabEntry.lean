module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.TblEnt
public import ProverX64V3Clmul.Trace.Append.Body.TabNext

/-!
# A table's entry and tasks' loop, from the table before (x86-64)

For any table `nx` after a table `tb`, whose code's entry and loop are `EntCode` and `LoopCode`:

- `tab_start_of`: from `NextAt tb nx` (the frees' end of `tb`, by either path) to the tasks' loop's start (`TabStartAt nx`);
  `tab_start_in` is its proof, from `TabIn tb` and the registers, without the pool.
  What the entry takes there: `THyp` (the parts' words are fixed bytes that `tb`'s resize keeps, or bytes of a block it keeps
  live, none of them `tb`'s), the length word, and `TabGap nx` (what `nx`'s resize needs).
- `tab_tasks_at`: the loop, under `grow_one`'s contract, to its end (`TabEndAt`) or a stop.
- `TabEndAt.loopOf`, `TabEndAt.loopEnd`: what follows the resize takes of the loop's end (`TLoopEndAt`).

The code is placed at `kT`, the address of the table's entry.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The bytes a table's resize keeps** (`Krd`) but `IN_TASK`; `mulKr` and `setKr` are its instances. -/
def tabKr [Kraken.Labels] (t : Tbl) (C : CallG) (m : MachineData) (q : BitVec 64) : Prop :=
  (C.ghost m.dmem).Krd t q ∧ ¬ InRange C.it 1 q

section
variable [Host]

/-- **A table's tasks' loop's start**, at `TOut` part `0` or `TEnd` with no part, against the machine `m0` at the table's entry
and the runtime `σL` there: `THyp` at `m0`; the table's `RowSet` words as at the entry `m`; the frame's word at `F + 8`, `IN_TASK`'s
address; `IN_TASK` `0`, not the runtime's; what the table's resize needs (`TabGap`, its kept bytes `tabKr`); with two threads or
more the pool between two dispatches (`PoolWayFreeNew`) for the lines `l`, none of them a block of the table or a later one. -/
def TabStartAt (t : Tbl) (kT : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  THyp t.H S m0 C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] (C.Q t) (C.start t) ∧
    (TOut t kT rt S m0 σL m0.dmem C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] (C.Q t) (C.start t) C.it C.sf 0 st ∨
      TEnd t kT rt S m0 σL m0.dmem C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] (C.Q t) (C.start t) C.it C.sf st) ∧
    (∀ q, C.Hdr t q → m0.dmem.get? q = m.dmem.get? q) ∧ WordAt m0.dmem (slot C.F 8) 8 C.it.toNat ∧
    WordAt m0.dmem C.it 1 0 ∧ ¬ σL.own C.it ∧ TabGap t S C m m0 σL (tabKr t C m) ∧
    (2 ≤ C.T → PoolWayFreeNew rt C m σL l m0.dmem ∧ LinesOff C l t)

/-- **A table's tasks' loop's end** (`TEnd`), as `TabStartAt` says it from `m0` and `σL`. -/
def TabEndAt (t : Tbl) (kT : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  THyp t.H S m0 C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] (C.Q t) (C.start t) ∧
    TEnd t kT rt S m0 σL m0.dmem C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] (C.Q t) (C.start t) C.it C.sf st ∧
    (∀ q, C.Hdr t q → m0.dmem.get? q = m.dmem.get? q) ∧ WordAt m0.dmem C.it 1 0 ∧ ¬ σL.own C.it ∧
    TabGap t S C m m0 σL (tabKr t C m) ∧ (2 ≤ C.T → PoolWayFreeNew rt C m σL l m0.dmem ∧ LinesOff C l t)

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A table's tasks' loop's start, from what the table before leaves** (`TabIn tb`) at the entry `kT` of `nx` (x86-64): for a
call with `AppendCallSite`, `nx`'s code `seg` (`EntCode`), placed at `kT`, resets the tasks' `Vec`, stores the table's length as
`end` and reaches part `0`'s head or, with no part, the tasks' end: `TabStartAt nx` but its last part, the pool. No contract is
called. -/
theorem tab_start_in (h : AppendCallSite rt S Sw Sd C m) {tb nx : Tbl} (hnx : nx.idx = tb.idx + 1) {seg : List Directive}
    {kT : Nat} (hp : Placed seg kT) (hX : EntCode nx seg) (hrp : nx.rPart = .r14) {st : MachineState} {σF : RtState}
    (x : TabIn tb rt S C m σF st.data.dmem) (hpc : st.pc = Host.addrOf kT) (hrsp : reg st.data .rsp = C.F)
    (hdf : st.data.df = false) (hrbx : reg st.data .rbx = C.sf) (hr14 : reg st.data .r14 = (C.Q tb).pp) :
    Eventually (step1 Host.exe) (fun st' ↦
      THyp nx.H S st.data C.F (PartsBytes nx.H (C.Q nx)) (fun _ ↦ False) [] (C.Q nx) (C.start nx) ∧
      (TOut nx kT rt S st.data σF st.data.dmem C.F (PartsBytes nx.H (C.Q nx)) (fun _ ↦ False) [] (C.Q nx) (C.start nx) C.it
          C.sf 0 st' ∨
        TEnd nx kT rt S st.data σF st.data.dmem C.F (PartsBytes nx.H (C.Q nx)) (fun _ ↦ False) [] (C.Q nx) (C.start nx) C.it
          C.sf st') ∧
      (∀ q, C.Hdr nx q → st.data.dmem.get? q = m.dmem.get? q) ∧ WordAt st.data.dmem (slot C.F 8) 8 C.it.toNat ∧
      WordAt st.data.dmem C.it 1 0 ∧ ¬ σF.own C.it ∧ TabGap nx S C m st.data σF (tabKr nx C m)) st := by
  obtain ⟨hrF, hkr, hlat, hit0, hitO, hitF, w8, w80, w88, w128, w152, hsv⟩ := x
  have hlt : tb.idx < nx.idx := by omega
  have hP := h.toAppendCallPre
  have hA := append_call_pre hP
  have hF : FrameFit S C.F := hP.frameFit
  have hlaF : LiveApart σF st.data.dmem := hrF.rt.2.1
  -- A later block: live at `σF`, its bytes as at the entry and not the runtime's.
  have latB : ∀ b, (b ∈ C.Bp ∨ ∃ t, tb.idx < t.idx ∧ b ∈ C.sfBlk t) → ∀ q, InRange b.1 b.2 q →
      st.data.dmem.get? q = m.dmem.get? q ∧ ¬ σF.own q := fun b hb q hq ↦
    ⟨(hlat b hb).2 q hq, InLive.not_own hlaF ⟨b, (hlat b hb).1, hq⟩⟩
  -- The next table's `RowSet` words: fixed bytes the resize of `tb` keeps.
  have hdrK : ∀ q, C.Hdr nx q → tabKr tb C m q := fun q hH ↦ by
    refine ⟨⟨tb, Nat.le_refl _, .inl ⟨nx, .inl hH⟩, fun t' ht' hH' ↦ ?_⟩, (hP.hdrApart nx q hH).2.2.1⟩
    have hne : nx ≠ t' := fun e ↦ by subst e; omega
    exact hA.wrApart nx t' q hne (.inl hH) (.inl hH')
  -- The next table's parts' words: as at the entry, not the runtime's.
  have hyS := hA.thyp nx
  have pk : ∀ q, PartsBytes nx.H (C.Q nx) q → st.data.dmem.get? q = m.dmem.get? q ∧ ¬ σF.own q := by
    intro q hq
    have hFP : C.FP nx q := .inl hq
    have hit := hA.fpIt nx q hFP
    rcases hA.fpKr tb nx q hlt hFP with hK | ⟨b, hb, hin⟩
    · exact ⟨(hkr q ⟨hK, hit⟩).1, (hkr q ⟨hK, hit⟩).2.1⟩
    · obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hb
      have hle : tb.idx ≤ t.idx := of_decide_eq_true (List.mem_filter.mp ht).2
      have hbt' : b ∈ C.sfBlk t ++ C.Bp := hbt
      rcases List.mem_append.mp hbt' with hbs | hbp
      · by_cases htm : t = tb
        · subst htm
          refine absurd ?_ (hA.fpWr t nx q hlt hFP)
          rcases List.mem_append.mp hbs with hb' | hb'
          · exact .inr (.inl ⟨b, hb', hin⟩)
          · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hb'
            exact .inr (.inr ⟨c, List.mem_range.mp hc', hin⟩)
        · exact latB b (.inr ⟨t, Nat.lt_of_le_of_ne hle fun e ↦ htm (Tbl.idx_inj e).symm, hbs⟩) q hin
      · exact latB b (.inl hbp) q hin
  have hy : THyp nx.H S st.data C.F (PartsBytes nx.H (C.Q nx)) (fun _ ↦ False) [] (C.Q nx) (C.start nx) :=
    ⟨hF, GotApart.mono hP.got fun p hp ↦ inRange_le hp (by omega),
      hyS.parts.of_agree fun q hq ↦ (pk q hq).1, hyS.fit, fun _ h ↦ h,
      fun q hq ↦ hyS.keepLow q (hyS.keepParts q hq),
      fun q hq ↦ by rw [(pk q hq).1]; exact hyS.keepMapped q (hyS.keepParts q hq), fun _ h ↦ h.elim,
      fun _ h ↦ absurd h List.not_mem_nil⟩
  -- The next table's length word.
  have hdrLen : ∀ i < 8, C.Hdr nx (C.sf + BitVec.ofNat 64 (nx.H + 24) + BitVec.ofNat 64 i) := fun i hi ↦ by
    show InRange (C.sf + BitVec.ofNat 64 nx.H) 32 _
    rw [show C.sf + BitVec.ofNat 64 (nx.H + 24) + BitVec.ofNat 64 i =
      C.sf + BitVec.ofNat 64 nx.H + BitVec.ofNat 64 (24 + i) by
        rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat, Nat.add_assoc]]
    exact inRange_off0 (by omega) (by decide)
  have hlenF : WordAt st.data.dmem (C.sf + BitVec.ofNat 64 (nx.H + 24)) 8 (C.start nx) :=
    (hP.len nx).of_agree fun i hi ↦ (hkr _ (hdrK _ (hdrLen i hi))).1
  have hhdr : ∀ q, C.Hdr nx q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ (hkr q (hdrK q hq)).1
  -- What the next table's resize needs.
  have hsetB : ∀ {b}, b ∈ C.sfBlk nx → b ∈ C.Bp ∨ ∃ t, tb.idx < t.idx ∧ b ∈ C.sfBlk t := fun hb ↦
    .inr ⟨nx, hlt, hb⟩
  have gap : TabGap nx S C m st.data σF (tabKr nx C m) :=
    { hdrOff := fun q hH ↦ ⟨(hkr q (hdrK q hH)).2.1, (hkr q (hdrK q hH)).2.2⟩
      buf := fun q ⟨b, hb, hin⟩ ↦ latB b (hsetB (List.mem_append_left _ hb)) q hin
      bufLive := fun b hb ↦ (hlat b (hsetB (List.mem_append_left _ hb))).1
      chunks := fun c hc ↦ (hlat _ (hsetB (List.mem_append_right _
        (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))).1
      chunksM := fun c hc q hq ↦ (latB _ (hsetB (List.mem_append_right _
        (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))) q hq).1
      keep := fun q hq ↦ by
        obtain ⟨⟨t, ht, hk⟩, hit⟩ := hq
        have hm' : tabKr tb C m q := ⟨⟨t, Nat.le_trans (Nat.le_of_lt hlt) ht, hk⟩, hit⟩
        obtain ⟨e, o, l⟩ := hkr q hm'
        exact ⟨e, (hP.fixed q (.inl hk.1)).1, o, l⟩
      keepLow := fun q hq hlo ↦ by
        obtain ⟨⟨t, -, hfx, -⟩, -⟩ := hq
        exact (hP.fixed q (.inl hfx)).2.2.2.1 (hP.low_scr hlo)
      keepHdr := fun q hq hh ↦ by
        obtain ⟨⟨t, ht, -, hnh⟩, -⟩ := hq
        refine hnh nx ht (show InRange _ 32 q from ?_)
        have hw : InRange _ 24 q := hh
        unfold InRange at hw ⊢
        exact Nat.lt_trans hw (by decide)
      parts := fun b hb ↦ hlat b (.inl hb)
      itOff := hitF
      later := fun t' ht' b hb ↦ hlat b (.inr ⟨t', Nat.lt_trans hlt ht', hb⟩)
      saved := hnx ▸ hsv }
  refine (tbl_entry hp hX hP hrF hy (fun q hq ↦ (pk q hq).2) hlenF
    (fun i hi hl ↦ (hP.fixed _ (.inl (.inl ⟨nx, .inl (hdrLen i hi)⟩))).2.2.2.1 (hP.low_scr hl)) w8 w80 w88 w128 w152
    hpc hrsp hdf hrbx hr14 hrp).mono fun _ h' ↦ ⟨hy, h', hhdr, w8, hit0, hitO, gap⟩

/-- **A table's tasks' loop's start, from the table before** (x86-64): from the entry `kT` of `nx` after `tb` (`NextAt tb nx`),
`tab_start_in`: `TabStartAt nx` from the machine `st.data`, for the same runtime `σF` and lines `l`. -/
theorem tab_start_of (h : AppendCallSite rt S Sw Sd C m) {tb nx : Tbl} (hnx : nx.idx = tb.idx + 1) {seg : List Directive}
    {kT : Nat} (hp : Placed seg kT) (hX : EntCode nx seg) (hrp : nx.rPart = .r14) {st : MachineState} {σF : RtState}
    {l : Nat → BitVec 64 × Nat} (hs : NextAt tb nx kT rt S C m σF l st) :
    Eventually (step1 Host.exe) (TabStartAt nx kT rt S C m st.data σF l) st :=
  (tab_start_in h hnx hp hX hrp hs.tin hs.pc hs.rsp hs.df hs.rbx hs.r14).mono
    fun _ ⟨hy, h', hhdr, w8, hit0, hitO, gap⟩ ↦ ⟨hy, h', hhdr, w8, hit0, hitO, gap, hs.way⟩

/-- **A table's tasks' loop** (x86-64): from `TabStartAt` at `m0` and `σL`, under `grow_one`'s contract, `part_loop` with the
table's `LoopCode` runs the loop to its end (`TabEndAt` at the same `m0`, `σL` and `l`) or an allocation failure's entry (`Stp`). -/
theorem tab_tasks_at {Stp : MachineState → Prop} [AllocEnds Stp] {t : Tbl} {seg : List Directive} {kT : Nat} (hp : Placed seg kT) (hX : LoopCode t seg)
    (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) {m0 : MachineData} {σL : RtState} {l : Nat → BitVec 64 × Nat}
    {st : MachineState} (hs : TabStartAt t kT rt S C m m0 σL l st) :
    Eventually (step1 Host.exe) (fun st' ↦ TabEndAt t kT rt S C m m0 σL l st' ∨ Stp st') st := by
  obtain ⟨hy, hcut, hhdr, -, hit, hown, g, hw⟩ := hs
  rcases hcut with hcut | hcut
  · exact (part_loop (Stp := Stp) hX hp hy hgrow _ 0 rfl st hcut).mono fun st' h' ↦
      h'.imp_left fun ht ↦ ⟨hy, ht, hhdr, hit, hown, g, hw⟩
  · exact .done _ (.inl ⟨hy, hcut, hhdr, hit, hown, g, hw⟩)

/-- **What follows a table's resize takes of its tasks' loop's end** (`TLoopEndAt`), for the loop's facts given. -/
theorem TabEndAt.loopOf {t : Tbl} {kT : Nat} {m0 : MachineData} {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState}
    (hE : TabEndAt t kT rt S C m m0 σL l st) {σT : RtState} {hv : VecHdr}
    (hl : LoopRt rt S m0 σL m0.dmem C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] σT hv st.data.dmem)
    (hfr : TFrame t (C.Q t) C.F C.it C.sf hv ((C.Q t).idx (C.Q t).P 0) (C.start t + (C.Q t).rowsBefore (C.Q t).P 0) st.data)
    (hdone : DoneAt st.data.dmem hv.ptr (C.Q t) (C.start t) (C.Q t).P 0) :
    TLoopEndAt t (tabKr t C m) rt S C m σT st.data.dmem m0 σL hv l := by
  obtain ⟨-, -, hhdr, hit0, hown, g, hw⟩ := hE
  have hm0 : (m0.dmem.get? C.it).isSome := by
    have := hit0.1 0 (by decide)
    rwa [add_ofNat_zero] at this
  exact ⟨hl, hfr.le, hfr.ptr, hfr.wn, hdone, g, hown, hm0, hfr.wtls, hfr.wsf, hfr.wend, hfr.wpp, hhdr, hfr.cap,
    fun hT ↦ ⟨(hw hT).1.way, (hw hT).2⟩, hfr.last, hfr.wP⟩

/-- `TLoopEndAt` at a table's tasks' loop's end, for some witnesses. -/
theorem TabEndAt.loopEnd {t : Tbl} {kT : Nat} {m0 : MachineData} {σL : RtState}
    {l : Nat → BitVec 64 × Nat} {st : MachineState} (hE : TabEndAt t kT rt S C m m0 σL l st) :
    ∃ (σT : RtState) (hv : VecHdr), TLoopEndAt t (tabKr t C m) rt S C m σT st.data.dmem m0 σL hv l := by
  obtain ⟨-, ⟨-, σT, hv, hl, hfr, hdone⟩, -⟩ := id hE
  exact ⟨σT, hv, hE.loopOf hl hfr hdone⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_start_in
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_start_of
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_tasks_at
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TabEndAt.loopEnd
