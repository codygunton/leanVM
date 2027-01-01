module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.ResizeXor
public import ProverX64V3Clmul.Runtime.EntryLater
-- `PartsBytes` is not exposed.
import all ProverX64V3Clmul.Trace.Append.Tasks

/-!
# The `XOR` table's resize, from the tasks' end (x86-64)

`append_resize`: from `AtTasksEnd`, the end of the `XOR` table's tasks' loop, `RowSet::append` reaches `AtResized`: the table has
`end`'s chunks, and the code is where it starts to copy their pointers (directive 47 of `xorRsz`), or with no chunk at the job
(195). Or an allocation fails, and it reaches a stop entry.

The resize is the first code of the body that gives back a block that the CALLER gave: the table's old chunks' buffer, which
`do_reserve_and_handle` may move, so that `realloc` or `free` may unmap it. `EntrySince` says what is left of the entry after
that, and `EntrySince.way` that it is enough for the pool (`PoolWayNew`): the old buffer is one of the regions (`CallG.regs`) that
the pool's contract lets the call give back. It is the first block of `CallG.sfBlk .xor`, `((hc0 .xor).ptr, 24 * capacity)`,
through `CallG.sfBlks`; with capacity `0` there is none.

`Resized.new_off` and `Resized.new_pool` say where the resize's new blocks (the new chunks, and the buffer) are not: in no byte
that a later table keeps, in no worker's scratch, and in none of the pool's bytes and its threads'.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The `XOR` table's resize's context**, for the caller's values `C` at the entry `m`: the runtime `σ0` and the memory `d0`
at its start, the tasks' end. -/
def rszCtx (C : CallG) (m : MachineData) (σ0 : RtState) (d0 : DataMem) : RCtx where
  F := C.F
  sf := C.sf
  hb := C.sf + BitVec.ofNat 64 Tbl.xor.H
  cb := Tbl.xor.cb
  tls := tls0 C.F m
  E := C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0
  c0 := C.c0 .xor
  cp0 := C.cp0 .xor
  σ0 := σ0
  d0 := d0
  hc0 := C.hc0 .xor

section
variable [Kraken.Labels]

/-- **What is left of the entry `m` once table `tb`'s resize may have given back its old chunks' buffer**, the runtime at `σ`,
memory `d`: a byte is as at the entry unless it was the runtime's, unmapped, on the call's stack, in the table's header, in the
old buffer or `IN_TASK` (which the `XOR` table's publication sets); a byte is still mapped unless it was the runtime's or in the old buffer; the runtime owns only bytes that it owned,
that were unmapped or that were the old buffer's, and a new block is made of such bytes; every other live block is live; the
threads are the same. -/
structure EntrySince (rt : Runtime) (S : Nat) (C : CallG) (tb : Tbl) (m : MachineData) (σ : RtState) (d : DataMem) : Prop where
  rt : RtAt rt σ d
  same : ∀ q, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ scratchRet m (S + 224) q → ¬ C.Hdr tb q →
    ¬ InRegions ((C.hc0 tb).block 24) q → ¬ InRange C.it 1 q → d.get? q = m.dmem.get? q
  kept : KeptOff (fun q ↦ C.σ.own q ∨ InRegions ((C.hc0 tb).block 24) q) m.dmem d
  own : ∀ q, σ.own q → C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 tb).block 24) q
  live : ∀ b ∈ C.σ.live, b ∉ (C.hc0 tb).block 24 → b ∈ σ.live
  grow : ∀ b ∈ σ.live, b ∉ C.σ.live → ∀ q, InRange b.1 b.2 q →
    C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 tb).block 24) q
  threads : SameThreads C.σ σ

end

section
variable [Host]

/-- **The `XOR` table resized**, for the caller's values `C` at `RowSet::append`'s entry `m`, the function placed at `K0`:
- `start`, `loop`: the tasks' loop ran from a memory `dS`, which differs from the entry's only in the frame, to the runtime's
  state `σT` and the memory `dT`, the resize's start, with the tasks' `Vec` `hv` (`LoopRt`);
- `rsz`: from there the resize kept `AState`, for the runtime's state `σ` and the machine's own memory at the end: the chunks'
  `Vec` `hc`, holding the chunks `cp`, as many as `end`'s rows fill, the new ones live blocks from `malloc`. What stays mapped
  is only what `AState.kept` (`KeptOff`) says; the old buffer may be gone;
- `frame`, `tasks`, `tlive`, `saved`: the frame's words, the tasks and their live block, the entry's callee-saved registers and
  return address, all in the machine's own memory;
- `cut`: with a chunk, the copy of the chunks' pointers is next (directive 47), RBP the buffer, R13 the chunks' count; with none,
  the job (195). -/
structure Resized (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (dS : DataMem) (σT : RtState) (hv : VecHdr)
    (dT : DataMem) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (st : MachineState) : Prop where
  start : SameOutside m.dmem dS (InRange (C.F - 8#64) 232)
  loop : LoopRt rt S m C.σ dS C.F ((C.ghost m.dmem).Kd .xor) ((C.ghost m.dmem).Zd .xor) ((C.ghost m.dmem).Bd .xor) σT hv dT
  rsz : AState rt S m ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT) σ hc cp (chunksOf (rszCtx C m σT dT).E)
    (chunksOf (rszCtx C m σT dT).E) st.data.dmem
  frame : TFrame .xor (C.Q .xor) C.F (tls0 C.F m) C.sf hv ((C.Q .xor).idx (C.Q .xor).P 0) (rszCtx C m σT dT).E st.data
  tasks : DoneAt st.data.dmem hv.ptr (C.Q .xor) (C.start .xor) (C.Q .xor).P 0
  tlive : BlocksLive σ st.data.dmem (hv.block 32)
  saved : PSaved C.F m st.data.dmem
  cut : (st.pc = Host.addrOf (K0 + b11Offset + 47) ∧ 0 < chunksOf (rszCtx C m σT dT).E ∧ reg st.data .rbp = hc.ptr ∧
      reg st.data .r13 = BitVec.ofNat 64 (chunksOf (rszCtx C m σT dT).E)) ∨
    (st.pc = Host.addrOf (K0 + b11Offset + 195) ∧ chunksOf (rszCtx C m σT dT).E = 0 ∧
      reg st.data .rax = BitVec.ofNat 64 8 ∧ reg st.data .r13 = BitVec.ofNat 64 0)

/-- **The `XOR` table resized** (`Resized`), for some values of the run. -/
def AtResized (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp, Resized K0 rt S C m dS σT hv dT σ hc cp st

end

end

public section

theorem chunksOf_mono {E E' : Nat} (h : E ≤ E') : chunksOf E ≤ chunksOf E' := Nat.div_le_div_right (by omega)

/-! ## The resize's start -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The resize's hypotheses at the tasks' end.** -/
theorem rsz_start (h : AppendCallPre rt S Sw Sd C m) {dS dT : DataMem} {σT : RtState} {hv : VecHdr}
    (hl : LoopRt rt S m C.σ dS C.F ((C.ghost m.dmem).Kd .xor) ((C.ghost m.dmem).Zd .xor) ((C.ghost m.dmem).Bd .xor) σT hv dT)
    {tls sf : BitVec 64} {d : MachineData} (hd : d.dmem = dT) (hsf : sf = C.sf) (htls : tls = tls0 C.F m)
    (hfr : TFrame .xor (C.Q .xor) C.F tls sf hv ((C.Q .xor).idx (C.Q .xor).P 0) (rszCtx C m σT dT).E d) :
    RHyp S C.F ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT).hb ∧ RFacts xorTab (rszCtx C m σT dT) ∧
      RInit rt S m ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT) dT := by
  subst hd hsf htls
  have hy := (append_call_pre h).thyp .xor
  have ht := (append_call_pre h).rtab .xor
  have hzK := hy.zKeep
  have hkeep : ∀ q, (C.ghost m.dmem).Zd .xor q → d.dmem.get? q = m.dmem.get? q ∧ (m.dmem.get? q).isSome ∧
      ¬ σT.own q ∧ ¬ InLive σT q := fun q hq ↦
    ⟨(hl.keep q (hzK q hq)).1, hy.keepMapped q (hzK q hq), (hl.keep q (hzK q hq)).2.1, hl.zLive q hq⟩
  have hkw : ∀ {a : BitVec 64} {v : Nat}, (∀ i < 8, (C.ghost m.dmem).Kd .xor (a + BitVec.ofNat 64 i)) →
      WordAt m.dmem a 8 v → WordAt d.dmem a 8 v := fun ha hw ↦ hw.of_agree fun i hi ↦ (hl.keep _ (ha i hi)).1
  have hhdr : ∀ {o : Nat}, o + 8 ≤ 24 → ∀ i < 8, (C.ghost m.dmem).Kd .xor
      (C.sf + BitVec.ofNat 64 Tbl.xor.H + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o} ho i hi ↦ by
    refine hzK _ (ht.zHdr _ ?_)
    rw [add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide)
  have hbuf : ∀ {q : BitVec 64}, InRegions ((C.hc0 .xor).block 24) q → (C.ghost m.dmem).Kd .xor q := fun {q} ⟨b, hb, hin⟩ ↦ by
    have := (hy.bKeep b (ht.bBuf b hb)).2 _ hin
    rwa [← addr_of_sub] at this
  have hlm := hl.rt.2.1.2.2
  refine ⟨⟨hy.frame, hy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hy.keepLow q (hzK q (ht.zHdr q hq)),
      fun q hq ↦ hy.keepLow q (hzK q (ht.zKr q hq)), ht.keepHdr⟩,
    ⟨hfr.wend, hfr.wsf, hfr.wtls, Nat.le_trans ht.c0le (chunksOf_mono (Nat.le_add_right _ _)), rfl, rfl⟩,
    ⟨hl.rt, fun q hq ↦ ⟨(hl.lowOk q hq).1, (hl.lowOk q hq).2.1, hl.lowLive q hq⟩, fun q hq ↦ ?_,
      fun q hq ↦ hkeep q (ht.zKr q hq)⟩, ⟨?_, ?_⟩, ?_, ht.c0cap, ht.cap63,
    fun b hb ↦ ⟨hl.bLive b (ht.bBuf b hb), (hlm b (hl.bLive b (ht.bBuf b hb))).1,
      (hlm b (hl.bLive b (ht.bBuf b hb))).2.1⟩, fun c hc ↦ ?_, fun c hc ↦ hl.bLive _ (ht.bChunks c hc), ht.chunkNe, ht.chunkInj⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hkeep q (ht.zHdr q hq)
    exact ⟨by rw [h1]; exact h2, h3, h4⟩
  · have := hkw (hhdr (o := 0) (by omega)) (by rw [add_ofNat_zero]; exact ht.vec.1)
    rwa [add_ofNat_zero] at this
  · exact hkw (hhdr (o := 8) (by omega)) ht.vec.2
  · exact hkw (hhdr (o := 16) (by omega)) ht.len
  · have hc' : c < C.c0 .xor := hc
    refine hkw (fun i hi ↦ hbuf ?_) (ht.ptrs c hc')
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by have := h.c0cap .xor; omega) (by omega) ht.cap63

/-! ## What is left of the entry -/

/-- A byte unmapped at a cut of the tasks' loop was the runtime's or unmapped at the entry. -/
theorem LoopRt.none_entry {σL σ : RtState} {hv : VecHdr} {dS d : DataMem} {F : BitVec 64} {K Z : BitVec 64 → Prop}
    {B : List (BitVec 64 × Nat)} (l : LoopRt rt S m σL dS F K Z B σ hv d) {q : BitVec 64} (hn : (d.get? q).isNone) :
    σL.own q ∨ (m.dmem.get? q).isNone := by
  refine Classical.or_iff_not_imp_left.mpr fun ho ↦ ?_
  cases e : m.dmem.get? q with
  | none => rfl
  | some v => exact absurd hn (isSome_not_isNone (l.kept q ho (by rw [e]; rfl)))

/-- What is `Fresh` at the resize's start, in the entry's terms. -/
theorem LoopRt.fresh_entry {σT : RtState} {hv : VecHdr} {dS dT : DataMem} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)}
    (l : LoopRt rt S m C.σ dS C.F K Z B σT hv dT) {q : BitVec 64} (hq : (rszCtx C m σT dT).Fresh q) :
    C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q := by
  rcases hq with hq | hq | hq
  · exact (l.ownL q hq).imp_right .inl
  · exact (l.none_entry hq).imp_right .inl
  · exact .inr (.inr hq)

/-- **What is left of the entry after the loop and the resize.** -/
theorem EntrySince.of_resize (h : AppendCallPre rt S Sw Sd C m) {dS dT d : DataMem} {σT σ : RtState} {hv hc : VecHdr}
    {cp : Nat → BitVec 64} {j len : Nat} {K Z Kr : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)}
    (hs : SameOutside m.dmem dS (InRange (C.F - 8#64) 232)) (l : LoopRt rt S m C.σ dS C.F K Z B σT hv dT)
    (a : AState rt S m Kr (rszCtx C m σT dT) σ hc cp j len d) : EntrySince rt S C .xor m σ d := by
  have fresh := fun q ↦ l.fresh_entry (q := q)
  have hnone : ∀ {q}, (m.dmem.get? q).isSome → ¬ (m.dmem.get? q).isNone := isSome_not_isNone
  refine ⟨a.rs.rt, fun q hm ho hr hh hb _ ↦ ?_, fun q hn hm ↦ ?_, fun q hq ↦ fresh q (a.ownR q hq),
    fun b hb hn ↦ a.blk b (l.liveL b hb) hn, fun b hb hb0 q hq ↦ ?_,
    ⟨a.threads.1.trans l.threads.1, a.threads.2.trans l.threads.2⟩⟩
  · refine (a.same q fun hw ↦ ?_).trans ((l.same q fun hw ↦ ?_).trans (hs q fun hw ↦ hr (h.frame_scr hw)))
    · rcases hw with hw | hw | hw
      · exact hr (h.low_scr hw)
      · exact hh (show InRange _ 32 q by have hw : InRange _ 24 q := hw; unfold InRange at hw ⊢; exact Nat.lt_trans hw (by decide))
      · rcases fresh q hw with hw | hw | hw
        · exact ho hw
        · exact hnone hm hw
        · exact hb hw
    · rcases hw with hw | hw | hw
      · exact hr (h.low_scr hw)
      · exact ho hw
      · exact hnone hm hw
  · refine a.kept q (fun hw ↦ hw.elim (fun hw ↦ ?_) fun hw ↦ hn (.inr hw)) (l.kept q (fun ho ↦ hn (.inl ho)) hm)
    exact (l.ownL q hw).elim (fun ho ↦ hn (.inl ho)) (hnone hm)
  · by_cases hbT : b ∈ σT.live
    · exact (l.growL b hbT hb0 q hq).imp_right .inl
    · exact fresh q (a.growR b hb hbT q hq)

/-- **The way to a cut after a table's resize.** The old buffer that the resize gave back is one of `CallG.regs`, and no byte that
the pool uses is in it, in the table's header or on the call's stack. -/
theorem EntrySince.way (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {tb : Tbl} {σ : RtState} {d : DataMem}
    (e : EntrySince rt S C tb m σ d) : PoolWayNew rt C m σ C.lines d := by
  have E := h.entry hT .xor
  -- The old buffer and the header are regions that the call may give back or write.
  have regB : ∀ {b}, b ∈ (C.hc0 tb).block 24 → b ∈ C.regs := fun hb ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))))
  have bufR : ∀ {q}, InRegions ((C.hc0 tb).block 24) q → InRegions C.regs q := fun ⟨b, hb, hin⟩ ↦ ⟨b, regB hb, hin⟩
  have hdrR : ∀ {q}, C.Hdr tb q → InRegions C.regs q := fun hq ↦
    ⟨(C.sf, 192), List.mem_cons_self, Tbl.hdr_rows h.sfNw tb hq⟩
  have itR : ∀ {q}, InRange C.it 1 q → InRegions C.regs q := fun hq ↦
    ⟨(C.it, 1), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  -- The old buffer is live at the entry.
  have bufL : ∀ {q}, InRegions ((C.hc0 tb).block 24) q → InLive C.σ q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
  have pool : ∀ q, PoolMem C.p C.wp C.T m.dmem q → d.get? q = m.dmem.get? q := fun q hq ↦ by
    have h' := E.shared.2.2.2.1 q (.inl (.inl hq))
    have hn : ¬ InRegions C.regs q := fun ⟨r, hr, hin⟩ ↦ h'.2.2.2 ⟨r, List.mem_append_right _ hr, hin⟩
    exact e.same q ((h.pool hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq) h'.2.1 h'.1 (fun hq ↦ hn (hdrR hq)) (fun hq ↦ hn (bufR hq))
      fun hq ↦ hn (itR hq)
  -- A worker's `WORKER_ID` is of the pool's threads' bytes, none that the call writes.
  have ids : ∀ q, IdMem C.T C.σ.tls q → d.get? q = m.dmem.get? q := fun q ⟨i, _, hi, hx⟩ ↦ by
    rw [(E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
    have h' := E.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hx⟩))
    have hn : ¬ InRegions C.regs q := fun ⟨r, hr, hin⟩ ↦ h'.2.2.2 ⟨r, List.mem_append_right _ hr, hin⟩
    exact e.same q (E.poolBytes_mapped hT (.inr (.inl ⟨i, hi, .inr hx⟩))) h'.2.1 h'.1 (fun hq ↦ hn (hdrR hq))
      (fun hq ↦ hn (bufR hq)) fun hq ↦ hn (itR hq)
  have inPool : ∀ {o}, o + 8 ≤ poolBytes → ∀ i < 8, PoolMem C.p C.wp C.T m.dmem (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ ⟨hT, .inl (BarFix.sub (inRange_ofLt hi) ho (by decide))⟩
  have notNone : ∀ {q}, (m.dmem.get? q).isSome → ¬ (m.dmem.get? q).isNone := isSome_not_isNone
  -- A byte that the entry has mapped, not the runtime's and in no live block, is not taken later.
  have notOwn : ∀ {q}, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ InLive C.σ q → ¬ σ.own q := fun hm ho hl hq ↦
    (e.own _ hq).elim ho fun hw ↦ hw.elim (notNone hm) fun hb ↦ hl (bufL hb)
  have notNew : ∀ {q}, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ InLive C.σ q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q :=
    fun hm ho hl b hb hq ↦ by
      by_cases hb' : b ∈ C.σ.live
      · exact hl ⟨b, hb', hq⟩
      · exact (e.grow b hb hb' _ hq).elim ho fun hw ↦ hw.elim (notNone hm) fun hb ↦ hl (bufL hb)
  exact
    { since := .of_agree
        (fun q hn hm ↦ e.kept q (fun hw ↦ hw.elim (fun ho ↦ hn (.inl (.inl ho))) fun hb ↦ hn (.inr (bufR hb))) hm)
        (fun q hq ↦ (e.own q hq).elim (fun ho ↦ .inl (.inl ho)) fun hw ↦
          hw.elim (fun hn ↦ .inl (.inr (.inl hn))) fun hb ↦ .inr (bufR hb))
        (fun w hw _ hq ↦ .inl (.inr (.inr ⟨w, hw, hq⟩))) e.threads (PoolAt.array (h.pool hT).pool).2
        (fun q hq ↦ pool q ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide) (by decide)))
          fun hq ↦ .inr (.inl hq)⟩) ids
      live := fun b hb _ hn ↦ e.live b hb fun hb' ↦ hn (regB hb')
      new := fun b hb hn q hq ↦ (e.grow b hb hn q hq).elim (fun ho ↦ .inl (.inl ho)) fun hw ↦
        hw.elim (fun hn ↦ .inl (.inr (.inl hn))) fun hb ↦ .inr (bufR hb)
      workers := (h.pool hT).pool.2.2.2.2.2.2.2.1.of_agree fun i hi ↦ pool _ (inPool (by decide) i hi)
      len := (h.pool hT).pool.2.2.2.2.2.2.2.2.1.of_agree fun i hi ↦ pool _ (inPool (by decide) i hi)
      stat := fun q hq ↦ by
        have hF : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
            InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q :=
          hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ .inr (.inl hq)
        obtain ⟨h1, h2, h3, h4, -⟩ := h.fixed q (.inl (CallG.fixed_of hF))
        refine e.same q h1 h2 h4 (h.noHdr hF tb) (fun hb ↦ h3 (bufL hb)) fun hit ↦ ?_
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
        have hn := E.ro hT q hq
        exact e.same q ((E.shared.2.2.2.2.2 hT).1 q (.inr hq)) h'.2.1 h'.1 (fun hq ↦ hn (hdrR hq)) (fun hq ↦ hn (bufR hq))
          fun hq ↦ hn (itR hq)
      rt := e.rt
      tls := fun i hi ↦ by
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h.scratch hT i hi
        have cell : ∀ q, InRange (scratchCell (C.tbs i) C.off) scratchCellBytes q →
            (m.dmem.get? q).isSome ∧ ¬ C.σ.own q ∧ ¬ InLive C.σ q ∧ ¬ scratchRet m (S + 224) q := fun q hq ↦ by
          obtain ⟨h1, h2, h3, h4, -⟩ := h.fixed q (.inr ⟨hT, i, hi, hq⟩)
          exact ⟨h1, h2, h3, h4⟩
        have noLive : ∀ q, ThreadWord C.tbs i q → ¬ InLive C.σ q := fun q hq ⟨b, hb, hin⟩ ↦ t7 q (.inr hq) b hb hin
        have line : 0 < (C.lines i).2 → lineBlock (C.lines i) ∈ σ.live := fun hp ↦ e.live _ (t2 hp) fun hb ↦
          h.linesB hT i hi (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
        refine ⟨LocalJob.scratchAt_congr t1 (fun q hq ↦ ?_) fun j hj ↦ ?_, line, t3,
          fun q hq ↦ ⟨notOwn (cell q hq).1 (cell q hq).2.1 (cell q hq).2.2.1, (t4 q hq).2⟩, by rw [e.threads.1]; exact t5,
          fun q hq ↦ ⟨?_, notOwn (t6 q hq).1 (t6 q hq).2.1 (noLive q hq), (t6 q hq).2.2⟩, fun q hq ↦ ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := cell q hq
          exact e.same q h1 h2 h4 (fun hh ↦ h.scrApart q ⟨hT, i, hi, .inl hq⟩ (.inl ⟨tb, .inl hh⟩)) (fun hb ↦ h3 (bufL hb))
            fun hit ↦ h.scrApart q ⟨hT, i, hi, .inl hq⟩ (.inr (.inr (.inl hit)))
        · have hp : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hj; simp at hj
          exact (e.rt.2.1.2.2 _ (line hp)).1 j hj
        · exact e.kept q (fun hw ↦ hw.elim (t6 q hq).2.1 fun hb ↦ noLive q hq (bufL hb)) (t6 q hq).1
        · rcases hq with hq | hq
          · exact notNew (cell q hq).1 (cell q hq).2.1 (cell q hq).2.2.1
          · exact notNew (t6 q hq).1 (t6 q hq).2.1 (noLive q hq) }

/-! ## Where the new blocks are not -/

/-- **A byte that the runtime may hand out after the resize is none that a later table keeps** (`TG.K`: its footprint `CallG.FP`,
its blocks, the parts' blocks, the fixed bytes, the pool's memory) **and in no worker's scratch.** -/
theorem fresh_off (h : AppendCallPre rt S Sw Sd C m) {q : BitVec 64}
    (hq : C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q) :
    (∀ t, t ≠ .xor → ¬ ((C.ghost m.dmem).g t).K q) ∧ ¬ C.Scr q := by
  have off : (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ InRegions ((C.hc0 .xor).block 24) q → False := fun hm ho hb ↦
    hq.elim ho fun hq ↦ hq.elim (isSome_not_isNone hm) hb
  refine ⟨fun t ht hk ↦ ?_, fun ⟨hT, i, hi, hs⟩ ↦ ?_⟩
  · have hk' := h.k_ok hk
    exact off hk'.2.2 hk'.2.1 ((append_call_pre h).kBuf .xor t q (by cases t <;> first | exact absurd rfl ht | decide) hk)
  · rcases hs with hs | hs
    · obtain ⟨h1, h2, h3, -⟩ := h.fixed q (.inr ⟨hT, i, hi, hs⟩)
      exact off h1 h2 fun ⟨b, hb, hin⟩ ↦
        h3 ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
    · have hp : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
        simp only [lineBlock, lineBytes, InRange, h0] at hs
        omega
      have hl := (h.scratch hT i hi).2.1 hp
      have hk := h.live_ok hl hs
      refine off hk.2.2 hk.2.1 fun ⟨b, hb, hin⟩ ↦ ?_
      have hb' := List.mem_append_left C.Bp (CallG.mem_sfBlks (CallG.buf_sfBlk hb))
      exact inRange_live_apart h.la hl (h.blk_live hb') (fun e ↦ h.linesB hT i hi (e ▸ hb')) hs hin

/-- **Nor is it one of the pool's bytes or its threads'** at the entry (`PoolBytes`). -/
theorem fresh_pool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64}
    (hq : C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q) :
    ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := fun hp ↦ by
  have E := h.entry hT .xor
  have h' := E.shared.2.2.2.1 q hp
  rcases hq with hq | hq | ⟨b, hb, hin⟩
  · exact h'.2.1 hq
  · exact isSome_not_isNone (E.poolBytes_mapped hT hp) hq
  · exact h'.2.2.2 ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))))), hin⟩

end

/-! ## The run -/

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The resize's end, from its state**: the tasks and the frame's words are still there. -/
theorem resized_of (h : AppendCallPre rt S Sw Sd C m) {dS : DataMem} {st0 st : MachineState}
    (hso : SameOutside m.dmem dS (InRange (C.F - 8#64) 232)) (hsv : PSaved C.F m st0.data.dmem) {σT : RtState} {hv : VecHdr}
    (hl : LoopRt rt S m C.σ dS C.F ((C.ghost m.dmem).Kd .xor) ((C.ghost m.dmem).Zd .xor) ((C.ghost m.dmem).Bd .xor) σT hv
      st0.data.dmem)
    (hfr : TFrame .xor (C.Q .xor) C.F (tls0 C.F m) C.sf hv ((C.Q .xor).idx (C.Q .xor).P 0)
      (rszCtx C m σT st0.data.dmem).E st0.data)
    (hdone : DoneAt st0.data.dmem hv.ptr (C.Q .xor) (C.start .xor) (C.Q .xor).P 0)
    (he : XRszEnd (K0 + b11Offset) rt S m ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT st0.data.dmem) st) :
    AtResized K0 rt S C m st := by
  obtain ⟨σ, hc, cp, a, hrsp, hdf, hcut⟩ := he
  have hF : FrameFit S C.F := h.frameFit
  have word : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt st0.data.dmem (slot C.F o) 8 v → WordAt st.data.dmem (slot C.F o) 8 v :=
    fun ho hw ↦ a.word hF ho hw
  -- The tasks' block is the loop's own, so no byte of it is in the old chunks' buffer.
  have notOld : ∀ q, InRegions (hv.block 32) q → ¬ InRegions ((C.hc0 .xor).block 24) q := fun q hq ⟨b, hb, hin⟩ ↦ by
    have hk := h.live_ok (h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))) hin
    exact (hl.freshT q hq).elim hk.2.1 (isSome_not_isNone hk.2.2)
  have task : ∀ q, InRegions (hv.block 32) q → st.data.dmem.get? q = st0.data.dmem.get? q := fun q hq ↦
    (a.fixed q (inLive_of_block hl.live hq) (notOld q hq)).2.2
  refine ⟨dS, σT, hv, st0.data.dmem, σ, hc, cp, hso, hl, a, ⟨hrsp, hdf, word (by omega) hfr.cap, word (by omega) hfr.ptr,
    word (by omega) hfr.wn, word (by omega) hfr.wend, word (by omega) hfr.last, word (by omega) hfr.wtls,
    word (by omega) hfr.wsf, hfr.le, fun hk ↦ word (by omega) (hfr.wpp hk), word (by omega) hfr.wP⟩, ?_, fun b hb ↦ ?_,
    hsv.of_same fun q hq ↦ ?_, hcut⟩
  · refine hdone.of_agree fun p' c' hc' hb j hj ↦ task _ (entry_inBlock ?_ hj hl.cap)
    exact Nat.lt_of_lt_of_le ((C.Q .xor).idx_lt_of_before hc' hb) hfr.le
  · obtain ⟨rfl, h0⟩ := mem_block hb
    have hbl : (hv.ptr, 32 * hv.cap.toNat) ∈ σ.live := a.blk _ (hl.live _ hb).1 fun hb' ↦ by
      have hin : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by
        have := cap_pos h0
        simp only [InRange, BitVec.sub_self, BitVec.toNat_ofNat]
        omega
      exact notOld hv.ptr ⟨_, hb, hin⟩ ⟨_, hb', hin⟩
    exact ⟨hbl, (a.rs.rt.2.1.2.2 _ hbl).1, (hl.live _ hb).2.2⟩
  · -- The saved registers: on the call's stack, above what the resize writes.
    have hscr := h.upper_scr hq
    have hm := BarFix.mapped h.pre.1.2.2 hscr
    have ho := h.pre.2.2.2.1 q hscr
    refine a.same q fun hw ↦ ?_
    rcases hw with hw | hw | hw | hw | hw
    · have h1 := (upper_nums h.frameHi hq).1
      have h2 := (low_nums h.frameFit hw).2
      omega
    · have hh : C.Hdr .xor q := show InRange _ 32 q by
        have hw : InRange _ 24 q := hw
        unfold InRange at hw ⊢
        exact Nat.lt_trans hw (by decide)
      exact (h.fixed q (.inl (.inl ⟨.xor, .inl hh⟩))).2.2.2.1 hscr
    · exact (hl.ownL q hw).elim ho (isSome_not_isNone hm)
    · exact (hl.none_entry hw).elim ho (isSome_not_isNone hm)
    · obtain ⟨b, hb, hin⟩ := hw
      exact h.stackLive q hscr ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩

section
variable {dS dT : DataMem} {σT σ : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {st : MachineState} {q : BitVec 64}

/-- A byte of a new chunk or of the chunks' buffer, in the entry's terms: the runtime's there, unmapped there, or the old
buffer's. Each new chunk is a live block at the end (`AState.chunks`), and no two chunks share a byte (`AState.sep`). -/
theorem Resized.new_fresh (r : Resized K0 rt S C m dS σT hv dT σ hc cp st)
    (hq : (∃ c, C.c0 .xor ≤ c ∧ c < chunksOf (rszCtx C m σT dT).E ∧ InRange (cp c) Tbl.xor.cb q) ∨ InRegions (hc.block 24) q) :
    C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q := by
  refine r.loop.fresh_entry ?_
  rcases hq with ⟨c, h0, hc', hin⟩ | hq
  · exact r.rsz.new_w ⟨_, r.rsz.chunks c hc', hin⟩ fun hn ↦ hn.2 (r.rsz.new c h0 hc' q hin hn.1)
  · exact r.rsz.buf_w hq

/-- **The new chunks and the buffer are off what the later tables keep and off the workers' scratches.** -/
theorem Resized.new_off (r : Resized K0 rt S C m dS σT hv dT σ hc cp st) (h : AppendCallPre rt S Sw Sd C m)
    (hq : (∃ c, C.c0 .xor ≤ c ∧ c < chunksOf (rszCtx C m σT dT).E ∧ InRange (cp c) Tbl.xor.cb q) ∨ InRegions (hc.block 24) q) :
    (∀ t, t ≠ .xor → ¬ ((C.ghost m.dmem).g t).K q) ∧ ¬ C.Scr q := fresh_off h (r.new_fresh hq)

/-- **The new chunks and the buffer are off the pool's bytes and its threads'**, with two threads or more. -/
theorem Resized.new_pool (r : Resized K0 rt S C m dS σT hv dT σ hc cp st) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hq : (∃ c, C.c0 .xor ≤ c ∧ c < chunksOf (rszCtx C m σT dT).E ∧ InRange (cp c) Tbl.xor.cb q) ∨ InRegions (hc.block 24) q) :
    ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := fresh_pool h hT (r.new_fresh hq)

end

/-- **`RowSet::append` resizes the `XOR` table** (x86-64): from the end of the table's tasks' loop (`AtTasksEnd`), for a call with
`AppendCallPre`, the pinned code, placed at `K0`, reaches the point where it copies the chunks' pointers, or with no chunk the job
(`AtResized`); or an allocation failure's entry (`Stp`: an allocation fails).

- `hmal`: `malloc`'s contract, assumed of the C library, on the call's stack `S`;
- `hres`: the contract of the `do_reserve_and_handle` that the resize calls. `Reserve.reserve_core_spec` proves it from the
  placements of the pinned copy and of its `finish_grow` and from `malloc`'s and `realloc`'s contracts at `Sr` bytes of stack,
  `Sr + 128 ≤ S`. -/
theorem append_resize {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S)
    (h : AppendCallPre rt S Sw Sd C m) {st : MachineState} (hs : AtTasksEnd K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtResized K0 rt S C m st' ∨ Stp st') st := by
  obtain ⟨dS, hso, ⟨hpc, σT, hv, hl, hfr, hdone⟩, hsv⟩ := hs
  obtain ⟨hy, hx, hi⟩ := rsz_start h hl (d := st.data) rfl rfl rfl hfr
  have hT := xorTab_at hcode
  -- The tasks' end and the resize's start are one label.
  have hpc' : st.pc = Host.addrOf (K0 + b11Offset + 0) :=
    hpc.trans (((xorTSeg_placed hcode).label (j := Tbl.xor.iEnd) rfl).symm.trans (hT.seg.label (j := 0) rfl))
  exact (xresize_spec (Stp := Stp) hT.seg hT.fail hT.rsv hmal hres hy hx hi ⟨hpc', hfr.rsp, hfr.df, rfl⟩).mono fun _ h' ↦
    h'.imp_left (resized_of h hso hsv hl hfr hdone)

/-- With two threads or more, what the pool's contract needs of the way from the entry holds at the resize's end. -/
theorem AtResized.way {st : MachineState} (h : AtResized K0 rt S C m st) (hc : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨dS, σT, hv, dT, σ, hc', cp, r⟩ := h
  exact ⟨σ, (EntrySince.of_resize hc.toAppendCallPre r.start r.loop r.rsz).way hc hT⟩

end

end

#guard_axioms append_resize
#guard_axioms AtResized.way
#guard_axioms Resized.new_off
#guard_axioms Resized.new_pool

end ProverX64V3Clmul.Trace.Append.Body
