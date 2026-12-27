module

public import ProverX64V3Clmul.Trace.Append.Body.MulFix

/-!
# The frees after the `MUL` table's dispatch, from its inline path (x86-64)

After the `MUL` table's dispatch (`AtMCleared`, directive 44 of `mulEndSeg`, directive 2 of `mulDropSeg`: `cmpq $0, 104(%rsp)`),
`RowSet::append` frees `dst` and the tasks' `Vec` (blocks 256 to 260, `mulDropSeg`) as after the `XOR` table's: the code is the
same (`mulDropCode`), so `xd_44G` and `xd_103G` run it with `free`'s contract `FreeSpec`.

What the frees need is carried from what the chain has. At the job's memory (`MRaw`, the resize's state `AState` at `dJ`):

- `MRaw.rtAt`: the runtime's state at the inline path (`RtAt`), from the resize's, the job's words and `IN_TASK` written since;
- `MRaw.way`: with two threads or more, `PoolWay` there, from the tasks' loop's start through the loop (`PoolWay.of_loop`), the
  resize (`PoolWay.of_resize`) and the writes (`PoolWay.of_writeG`);
- `MRaw.keepK`: the bytes the resize keeps (`mulKr`: the later tables' fixed bytes but `IN_TASK`) as at the entry, not the
  runtime's, in no live block;
- `MRaw.loose`: with two threads or more, the bytes of the chunks, of the chunks' buffer, of `dst` and of the tasks' block are
  `Loose` at the entry: an old block of the `RowSet` or made of bytes that were the runtime's or unmapped;
- `PoolWay.liveE`: a block live at the entry and none of the `RowSet`'s is live where `PoolWay` holds (the parts' blocks too),
  so it is neither `dst` nor the tasks' block (`Fresh` bytes).

`append_mdrop`: from `AtMCleared` to `.LBB507_213` (`AtMDropped`), each free unless its capacity is `0`; the table's bytes
(`MTab`: `IN_TASK`, `0`, its `RowSet` words, its chunks, their buffer) as at the dispatch's end; the later tables' fixed bytes
(`mulKr`) as at the entry, not the runtime's, in no live block; the parts' blocks and the later tables' blocks (from
`TabGap.later`) live, their bytes as at the entry (each free's block is neither: `XFree.live` erases only it); what the
runtime's state keeps; the frame's words the next table reads; with two threads or more, `PoolWay`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A block live at the entry and none of the `RowSet`'s is live** where `PoolWay` holds, at `σ'`, if the parts' blocks are:
a worker's line is live there (`TlsScratch`); the `RowSet`'s words and `IN_TASK` are in no live block at the entry. -/
theorem PoolWay.liveE (h : AppendCallSite rt S Sw Sd C m) {σ' : RtState} {d' : DataMem}
    (w : PoolWay rt C m σ' C.lines d') (hBp : ∀ b ∈ C.Bp, b ∈ σ'.live) :
    ∀ bk ∈ C.σ.live, bk ∉ C.sfBlks → bk ∈ σ'.live := by
  intro bk hb0 hns
  have hla := h.la
  have hpos : 0 < bk.2 := (hla.2.2 _ hb0).2.2.2.2.1
  have self : InRange bk.1 bk.2 bk.1 := by unfold InRange; simp; omega
  by_cases hline : ∃ i < C.T, bk = lineBlock (C.lines i)
  · obtain ⟨i, hi, rfl⟩ := hline
    refine (w.tls i hi).2.1 (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    simp only [lineBlock, h0, Nat.mul_zero] at hpos
    omega
  by_cases hreg : bk ∈ C.regs
  · rcases List.mem_cons.mp hreg with rfl | hreg
    · have hH : C.Hdr .xor C.sf := by
        show InRange (C.sf + BitVec.ofNat 64 Tbl.xor.H) 32 C.sf
        rw [show C.sf + BitVec.ofNat 64 Tbl.xor.H = C.sf from add_ofNat_zero C.sf]
        unfold InRange; simp
      exact absurd ⟨_, hb0, self⟩ (h.fixed C.sf (.inl (.inl ⟨.xor, .inl hH⟩))).2.2.1
    rcases List.mem_cons.mp hreg with rfl | hreg
    · exact absurd ⟨_, hb0, self⟩ (h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl self)))))).2.2.1
    rcases List.mem_append.mp hreg with hreg | hreg
    · exact absurd hreg hns
    · exact hBp bk hreg
  · exact w.live bk hb0 (fun i hi e ↦ hline ⟨i, hi, e⟩) hreg

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {σT : RtState} {dT : DataMem}
  {m0 : MachineData} {σL : RtState} {hv : VecHdr} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
  {dJ : DataMem} {md : MachineData} {ln : Nat → BitVec 64 × Nat}

/-- **Not `Fresh` at the `MUL` table's resize's start**: a byte off `low`, not the runtime's at `σL`, mapped at `m0` and none of
the old buffer's. -/
theorem MLoopEndAt.notFresh (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln) {q : BitVec 64} (hlo : ¬ low C.F S q)
    (ho : ¬ σL.own q) (hm : (m0.dmem.get? q).isSome) (hb : ¬ InRegions ((C.hc0 .mul).block 24) q) :
    ¬ (mulCtx C σT dT).Fresh q := by
  rintro (h1 | h1 | h1)
  · exact (hE.1.ownL q h1).elim ho (isSome_not_isNone hm)
  · change (dT.get? q).isNone = true at h1
    rw [hE.1.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim ho (isSome_not_isNone hm)] at h1
    exact isSome_not_isNone hm h1
  · exact hb h1

/-- **`IN_TASK` and the `MUL` table's `RowSet` words at the job**: not the runtime's, in no live block, apart from the GOT
slots, off `low`. -/
theorem MRaw.fixedOff (h : AppendCallPre rt S Sw Sd C m) (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln)
    (r : MRaw rt S C m σT dT σ hc cp dp dJ md) {q : BitVec 64} (hq : C.Hdr .mul q ∨ InRange C.it 1 q) :
    ¬ σ.own q ∧ ¬ InLive σ q ∧ GotApart q 1 ∧ ¬ low C.F S q := by
  obtain ⟨-, -, -, -, -, g, hown, hit0, -, -, -, -, hhdrM, -, -⟩ := id hE
  obtain ⟨-, -, itNL, hdrNL, -⟩ := r.jobSt h hE
  have oldBlk : ∀ {b}, b ∈ (C.hc0 .mul).block 24 → b ∈ C.σ.live := fun hb ↦
    h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
  rcases hq with hH | hit
  · have fx := h.fixed q (.inl (.inl ⟨.mul, .inl hH⟩))
    have hlo : ¬ low C.F S q := fun hl ↦ fx.2.2.2.1 (h.low_scr hl)
    refine ⟨fun ho ↦ hE.notFresh hlo (g.hdrOff q hH).1 (by rw [hhdrM q hH]; exact fx.1)
      (fun ⟨b, hb, hin⟩ ↦ fx.2.2.1 ⟨b, oldBlk hb, hin⟩) (r.a.ownR q ho), hdrNL q hH, fx.2.2.2.2, hlo⟩
  · obtain rfl := eq_of_inRange_one hit
    have fx := h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hit)))))
    have hlo : ¬ low C.F S C.it := fun hl ↦ fx.2.2.2.1 (h.low_scr hl)
    exact ⟨fun ho ↦ hE.notFresh hlo hown hit0 (fun ⟨b, hb, hin⟩ ↦ fx.2.2.1 ⟨b, oldBlk hb, hin⟩) (r.a.ownR _ ho), itNL,
      fx.2.2.2.2, hlo⟩

/-- **The writes from the job's state to the inline path** (the job's words, the call's stack, `IN_TASK`): not the runtime's,
apart from the GOT slots, `low` or `IN_TASK`. -/
theorem MRaw.w1 (h : AppendCallPre rt S Sw Sd C m) (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln)
    (r : MRaw rt S C m σT dT σ hc cp dp dJ md) {q : BitVec 64} (hq : jobW C.F q ∨ callSt C.F S q ∨ InRange C.it 1 q) :
    ¬ σ.own q ∧ GotApart q 1 ∧ (low C.F S q ∨ InRange C.it 1 q) := by
  have hF : FrameFit S C.F := h.frameFit
  have lowW : ∀ {q}, low C.F S q → ¬ σ.own q ∧ GotApart q 1 ∧ (low C.F S q ∨ InRange C.it 1 q) := fun {q} hlow ↦
    ⟨(r.a.rs.lowOk q hlow).2.1, GotApart.mono h.got fun p hp ↦ by rw [eq_of_inRange_one hp]; exact inRange_le hlow (by omega),
      .inl hlow⟩
  rcases hq with hq | hq | hq
  · exact lowW (jobW_low hF hq)
  · exact lowW (callSt_low hF hq)
  · have := r.fixedOff h hE (.inr hq)
    exact ⟨this.1, this.2.2.1, .inr hq⟩

/-- **The runtime's state at the `MUL` table's inline path** (`RtAt`), from the resize's. -/
theorem MRaw.rtAt (h : AppendCallPre rt S Sw Sd C m) (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln)
    (r : MRaw rt S C m σT dT σ hc cp dp dJ md) : RtAt rt σ md.dmem :=
  RtAt.of_same r.a.rs.rt r.kept r.same (fun q hq ↦ (r.w1 h hE hq).1) fun l hl i hi hq ↦
    (r.w1 h hE hq).2.1 l hl i hi (by simp [InRange])

/-- **`PoolWay` at the `MUL` table's inline path**, with two threads or more: from the tasks' loop's start (`MLoopEndAt`)
through the loop, the resize and the writes since. -/
theorem MRaw.way (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln)
    (r : MRaw rt S C m σT dT σ hc cp dp dJ md) : PoolWay rt C m σ ln md.dmem := by
  have hP := h.toAppendCallPre
  obtain ⟨hl, -, -, -, -, g, -, -, -, -, -, -, -, -, hw, -, -⟩ := id hE
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 Tbl.mul.H) q → C.Hdr .mul q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  have wJ : PoolWay rt C m σ ln dJ :=
    PoolWay.of_resizeL h hT (X := mulCtx C σT dT) (PoolWay.of_loop h hT (hw hT).1 hl)
      (fun _ hi hp _ hb ↦ (hw hT).2.buf (t' := .mul) (Nat.le_refl _) hi hp hb) r.a rfl
      (fun b hb ↦ CallG.mem_sfBlks (CallG.buf_sfBlk hb)) (fun b hb ↦ hl.liveL b (g.bufLive b hb)) fun q hq ↦ ⟨.mul, hdr32 hq⟩
  refine PoolWay.of_writeL h hT .mul wJ r.kept r.same fun q hq ↦ ?_
  obtain ⟨h1, h2, h3⟩ := r.w1 hP hE hq
  exact ⟨h3.elim (fun hl' ↦ .inl (hP.low_scr hl')) fun hi ↦ .inr (.inr (.inl hi)), h1, h2⟩

/-- **The bytes the `MUL` table's resize keeps** (`mulKr`: the later tables' fixed bytes but `IN_TASK`) at the inline path: as at
the entry, mapped there, not the runtime's, in no live block. -/
theorem MRaw.keepK (h : AppendCallPre rt S Sw Sd C m) (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln)
    (r : MRaw rt S C m σT dT σ hc cp dp dJ md) {q : BitVec 64} (hq : mulKr C m q) :
    md.dmem.get? q = m.dmem.get? q ∧ (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q := by
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨e, hm, ho, hl⟩ := r.a.rs.keep q hq
  have hlo : ¬ low C.F S q := hE.2.2.2.2.2.1.keepLow q hq
  refine ⟨(r.same q fun h' ↦ ?_).trans e, hm, ho, hl⟩
  rcases h' with h' | h' | h'
  · exact hlo (jobW_low hF h')
  · exact hlo (callSt_low hF h')
  · exact hq.2 h'

/-- **The `MUL` table's blocks are loose at the entry**, with two threads or more: a `Fresh` byte of the resize; a chunk's (an
old chunk of the `RowSet`, the old buffer's, or a block made of `Fresh` bytes); the chunks' buffer's; `dst`'s (`Fresh`); the
tasks' (the runtime's at `σL` or unmapped at `m0`). -/
theorem MRaw.loose (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT dT m0 σL hv C.lines)
    (r : MRaw rt S C m σT dT σ hc cp dp dJ md) :
    (∀ q, (mulCtx C σT dT).Fresh q → Loose C.σ C.T C.lines C.regs m.dmem q) ∧
    (∀ c < chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0), ∀ q, InRange (cp c) Tbl.mul.cb q →
      Loose C.σ C.T C.lines C.regs m.dmem q) ∧
    (∀ q, InRange hc.ptr (24 * hc.cap.toNat) q → Loose C.σ C.T C.lines C.regs m.dmem q) ∧
    (∀ q, InRange dp (8 * chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) q →
      Loose C.σ C.T C.lines C.regs m.dmem q) ∧
    (∀ q, InRange hv.ptr (32 * hv.cap.toNat) q → Loose C.σ C.T C.lines C.regs m.dmem q) := by
  obtain ⟨hl, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, -, -⟩ := id hE
  have wT := PoolWay.of_loop h hT (hw hT).1 hl
  have wL := (hw hT).1
  have regsOf : ∀ {b q}, b ∈ C.sfBlks → InRange b.1 b.2 q → Loose C.σ C.T C.lines C.regs m.dmem q := fun hb hin ↦
    .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb)), hin⟩
  have oldL : ∀ {q}, InRegions ((C.hc0 .mul).block 24) q → Loose C.σ C.T C.lines C.regs m.dmem q := fun ⟨b, hb, hin⟩ ↦
    regsOf (CallG.mem_sfBlks (CallG.buf_sfBlk hb)) hin
  -- Unmapped at a memory that `PoolWay` relates to the entry.
  have unm : ∀ {σ' : RtState} {d' : DataMem} {q}, PoolWay rt C m σ' C.lines d' → (d'.get? q).isNone →
      Loose C.σ C.T C.lines C.regs m.dmem q := fun {σ' d' q} w hn ↦ by
    by_cases hm : (m.dmem.get? q).isSome
    · by_contra hL
      exact isSome_not_isNone (w.since.kept q hL hm) hn
    · exact .inl (.inr (.inl (by cases hx : m.dmem.get? q <;> simp_all)))
  have fr : ∀ q, (mulCtx C σT dT).Fresh q → Loose C.σ C.T C.lines C.regs m.dmem q := fun q hq ↦ by
    rcases hq with h1 | h1 | h1
    · exact wT.since.own q h1
    · exact unm wT h1
    · exact oldL h1
  have a := r.a
  refine ⟨fr, fun c hc q hin ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ fr q (r.dst.fresh q hq), fun q hq ↦ ?_⟩
  · by_cases hc0 : c < C.c0 .mul
    · rw [a.old c hc0] at hin
      exact regsOf (CallG.mem_sfBlks (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc0, rfl⟩))) hin
    · by_cases hL : InLive σT q
      · exact oldL (a.new c (by show C.c0 .mul ≤ c; omega) hc q hin hL)
      · exact fr q (a.growR _ (a.chunks c hc) (fun hb ↦ hL ⟨_, hb, hin⟩) q hin)
  · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
    have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    by_cases hbT : (hc.ptr, 24 * hc.cap.toNat) ∈ σT.live
    · by_cases hold : InRegions ((C.hc0 .mul).block 24) q
      · exact oldL hold
      · exact absurd ⟨_, hmem, hq⟩ (a.fixed q ⟨_, hbT, hq⟩ hold).2.1
    · exact fr q (a.growR _ (a.live _ hmem).1 hbT q hq)
  · have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    rcases hl.freshT q ⟨_, hmem, hq⟩ with h1 | h1
    · exact wL.since.own q h1
    · exact unm wL h1

/-- **A frame word off the job's words at the tasks' loop's end** (below `F + 96`, at `F + 128` or `F + 152`) is the inline
path's: the resize keeps the frame, the job's words and the call's stack are apart from it, `IN_TASK` is not in it. -/
theorem MRaw.frameW (h : AppendCallPre rt S Sw Sd C m) (r : MRaw rt S C m σT dT σ hc cp dp dJ md) {o v : Nat}
    (hon : o + 8 ≤ 96 ∨ (128 ≤ o ∧ o + 8 ≤ 136) ∨ (152 ≤ o ∧ o + 8 ≤ 168)) (hw : WordAt dT (slot C.F o) 8 v) :
    WordAt md.dmem (slot C.F o) 8 v := by
  have hF : FrameFit S C.F := h.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (h.low_scr hl')
  refine (r.a.word hF (by omega) hw).of_agree fun i hi ↦ ?_
  have hq := inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)
  refine r.same _ fun h' ↦ h'.elim (slot_off_job hF (by omega) hq).1 fun h' ↦ h'.elim (slot_off_job hF (by omega) hq).2
    fun hin ↦ ?_
  have e : slot C.F o + BitVec.ofNat 64 i = C.it := eq_of_inRange_one hin
  exact itLow (e ▸ slot_range_low hF (by omega) hq)

end

end

@[expose] public section

section
variable [Kraken.Labels]

/-- **The `MUL` table's bytes**: `IN_TASK`, its `RowSet` words, its chunks' rows and its chunks' buffer. -/
def MTab (C : CallG) (hc : VecHdr) (cp : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  InRange C.it 1 q ∨ C.Hdr .mul q ∨
    (∃ c < chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0), InRange (cp c) Tbl.mul.cb q) ∨
    InRange hc.ptr (24 * hc.cap.toNat) q

end

section
variable [Host]

/-- **After the `MUL` table's frees** (`.LBB507_213`, directive 13 of `mulDropSeg`, the next table's entry): the dispatch's end at
`stE` (`AtMCleared`'s witnesses); `dst` freed from the runtime at `σ` to `σ1` and memory `d1`, or its capacity (the chunks' count)
`0`; the tasks freed from there to `σF` and the machine's memory, or their capacity `0`; RSP `F`, RBX the `RowSet`, R14 the parts'
array; what the runtime's state keeps at `σF` (`RsRt`); the `MUL` table's bytes (`MTab`) as at the dispatch's end, not the
runtime's; the bytes the resize keeps (`mulKr`: the later tables' fixed bytes but `IN_TASK`) as at the entry, not the runtime's,
in no live block; `IN_TASK` in no live block; the parts' blocks and the later tables' blocks live, their bytes as at the entry;
the frame's words the next table reads (`IN_TASK`'s address, the `RowSet`, the parts, their end and count); with two threads or
more, `PoolWay` at `σF`. -/
def AtMDropped (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ (σT : RtState) (dT : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (σ : RtState) (hc : VecHdr)
    (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (md : MachineData) (d203 : DataMem) (stE : MachineState)
    (σ1 : RtState) (d1 : DataMem) (σF : RtState),
    MLoopEndAt rt S C m σT dT m0 σL hv C.lines ∧ MRaw rt S C m σT dT σ hc cp dp dJ md ∧ Kept md.dmem d203 ∧
    MemAt (xSpillM C.F md) 16 (doneTo .drow (tLayout .mul C hv dp cp) 0 (tLayout .mul C hv dp cp).n 0 md.dmem) d203 ∧
    XJEndG (K0 + b250Offset) C.F C.sf (C.sf + BitVec.ofNat 64 32) hc.ptr C.it
      (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) (C.start .mul)
      (chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) d203 (C.Q .mul).pp stE ∧
    ((chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) = 0 ∧ σ1 = σ ∧ d1 = stE.data.dmem) ∨
      (chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) ≠ 0 ∧
        XFree rt S C.F σ stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)))) ∧
    ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ st.data.dmem = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF st.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
    st.pc = Host.addrOf (K0 + b260Offset) ∧ reg st.data .rsp = C.F ∧ st.data.df = false ∧ reg st.data .rbx = C.sf ∧
    reg st.data .r14 = (C.Q .mul).pp ∧ RsRt rt S m C.F (fun _ ↦ False) (mulCtx C σT dT).hb σF st.data.dmem ∧
    (∀ q, MTab C hc cp q → st.data.dmem.get? q = stE.data.dmem.get? q ∧ ¬ σF.own q) ∧
    (∀ q, mulKr C m q → st.data.dmem.get? q = m.dmem.get? q ∧ ¬ σF.own q ∧ ¬ InLive σF q) ∧ ¬ InLive σF C.it ∧
    (∀ b, (b ∈ C.Bp ∨ ∃ t, Tbl.mul.idx < t.idx ∧ b ∈ C.sfBlk t) →
      b ∈ σF.live ∧ ∀ q, InRange b.1 b.2 q → st.data.dmem.get? q = m.dmem.get? q) ∧
    WordAt st.data.dmem (slot C.F 8) 8 C.it.toNat ∧ WordAt st.data.dmem (slot C.F 80) 8 C.sf.toNat ∧
    WordAt st.data.dmem (slot C.F 88) 8 (C.Q .mul).pp.toNat ∧
    WordAt st.data.dmem (slot C.F 128) 8 ((C.Q .mul).ent (C.Q .mul).P).toNat ∧
    WordAt st.data.dmem (slot C.F 152) 8 (C.Q .mul).P ∧
    (2 ≤ C.T → PoolWay rt C m σF C.lines st.data.dmem)

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `MUL` table's frees** (x86-64): from the end of its dispatch on the inline path (`AtMCleared`), for a call with
`AppendCallSite`, under `free`'s contract `FreeSpec` at the call's stack, the pinned code, placed at `K0`, frees `dst` and the
tasks (each unless its capacity is `0`; the `XOR` table's code, `mulDropCode`) and reaches `.LBB507_213` (`AtMDropped`). -/
theorem append_mdrop (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S)
    {st : MachineState} (hs : AtMCleared K0 rt S C m st) : Eventually (step1 Host.exe) (AtMDropped K0 rt S C m) st := by
  obtain ⟨σT, dT, m0, σL, hv, σ, hc, cp, dp, dJ, md, d203, hE, r, hk, hm, hx⟩ := hs
  have hx' := hx
  obtain ⟨⟨hpc, hrsp, hdf, hrbx, hk2, hs2, -⟩, hr14⟩ := hx'
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hla0 := hP.pre.2.2.1
  obtain ⟨J, offOf, itNL, hdrNL, cl, -⟩ := r.jobSt hP hE
  obtain ⟨hl, -, -, -, -, g, -, -, hwtlsT, hwsfT, -, hwppT, -, hcapT, hw, hlastT, hPT⟩ := id hE
  have hcon := (tabCtx rfl hP J).hc
  have la : LiveApart σ md.dmem := J.la
  have rtM : RtAt rt σ md.dmem := r.rtAt hP hE
  have a := r.a
  set N := chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) with hN
  have hcap : N ≤ hc.cap.toNat := a.capC
  have oldBlk : ∀ {b}, b ∈ (C.hc0 .mul).block 24 → b ∈ C.σ.live := fun hb ↦
    hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
  -- A byte of a live block at `σ`: not the runtime's, apart from the GOT slots, off `low`.
  have liveW : ∀ {b : BitVec 64 × Nat}, b ∈ σ.live → ∀ {q}, InRange b.1 b.2 q →
      ¬ σ.own q ∧ GotApart q 1 ∧ ¬ low C.F S q := fun {b} hb {q} hq ↦
    ⟨InLive.not_own la ⟨b, hb, hq⟩, GotApart.mono (rtM.2.2.2.1 _ hb) fun p hp ↦ by rw [eq_of_inRange_one hp]; exact hq,
      fun hlow ↦ (J.lowOk q hlow).2 ⟨b, hb, hq⟩⟩
  have hbufM : 0 < hc.cap.toNat → (hc.ptr, 24 * hc.cap.toNat) ∈ σ.live := fun h0 ↦ by
    have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at h0; simp at h0
    exact (a.live _ (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])).1
  -- The writes from the inline path to the dispatch's end.
  have hkE : Kept md.dmem st.data.dmem := fun q hq ↦ hk2 q (hk q hq)
  have hsE : SameOutside md.dmem st.data.dmem (fun q ↦ InRange (slot C.F 32) 16 q ∨
      ¬ OffRows .drow (tLayout .mul C hv dp cp) q ∨ InRange C.it 1 q ∨
      InRange (C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, C.start .mul / 16384 ≤ c ∧ c < N ∧ InRange (centry hc.ptr c + 16#64) 8 q) := fun q hq ↦ by
    rw [hs2 q fun h' ↦ hq (.inr (.inr h')), hm q fun hsc ↦ hq (.inl (xSpillM_scratch.mp hsc))]
    exact doneTo_out hcon (Classical.not_not.mp fun h' ↦ hq (.inr (.inl h'))) 0 _ 0 md.dmem
  have wr2 : ∀ q, (InRange (slot C.F 32) 16 q ∨ ¬ OffRows .drow (tLayout .mul C hv dp cp) q ∨ InRange C.it 1 q ∨
      InRange (C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, C.start .mul / 16384 ≤ c ∧ c < N ∧ InRange (centry hc.ptr c + 16#64) 8 q) →
      ¬ σ.own q ∧ GotApart q 1 ∧ (InRange (slot C.F 32) 16 q ∨ ¬ low C.F S q) ∧
      (low C.F S q ∨ (∃ c < N, InRange (cp c) Tbl.mul.cb q) ∨ InRange C.it 1 q ∨ C.Hdr .mul q ∨
        InRange hc.ptr (24 * hc.cap.toNat) q) := by
    intro q hq
    rcases hq with hq | hq | hq | hq | ⟨c, -, hcN, hq⟩
    · have hlow := slot_range_low hF (by omega) hq
      exact ⟨(a.rs.lowOk q hlow).2.1,
        GotApart.mono hP.got fun p hp ↦ by rw [eq_of_inRange_one hp]; exact inRange_le hlow (by omega), .inl hq, .inl hlow⟩
    · by_contra hP'
      refine hq fun i _ hi0 hr0 ↦ hP' ?_
      have hi : i < (C.Q .mul).tpos (C.start .mul) ((C.Q .mul).idx (C.Q .mul).P 0) := hi0
      have hr : rowReg .drow cp i q := hr0
      have hposn := (C.Q .mul).tpos_idx0 (C.start .mul) _ (Nat.le_refl _)
      have hcN : i / 16384 < N := by
        rw [hposn] at hi
        rw [hN]
        unfold chunksOf
        omega
      have hlv : (cp (i / 16384), RowKind.drow.size * 16384) ∈ σ.live := a.chunks _ hcN
      have hin := inBlock_inRange (row_inBlock .drow cp i (la.2.2 _ hlv).2.1) (la.2.2 _ hlv).2.1 hr
      obtain ⟨w1, w2, w3⟩ := liveW hlv hin
      exact ⟨w1, w2, .inr w3, .inr (.inl ⟨_, hcN, hin⟩)⟩
    · obtain ⟨f1, -, f3, f4⟩ := r.fixedOff hP hE (.inr hq)
      exact ⟨f1, f3, .inr f4, .inr (.inr (.inl hq))⟩
    · have hH : C.Hdr .mul q := show InRange (C.sf + BitVec.ofNat 64 32) 32 q from inRange_of_add hq (by omega) (by omega)
      obtain ⟨f1, -, f3, f4⟩ := r.fixedOff hP hE (.inl hH)
      exact ⟨f1, f3, .inr f4, .inr (.inr (.inr (.inl hH)))⟩
    · have hb := hbufM (by omega)
      have h63 : 24 * hc.cap.toNat < 2 ^ 63 := (la.2.2 _ hb).2.2.2.1
      have hin : InRange hc.ptr (24 * hc.cap.toNat) q := by
        obtain ⟨j, hj, rfl⟩ : ∃ j, j < 8 ∧ q = centry hc.ptr c + 16#64 + BitVec.ofNat 64 j :=
          ⟨_, hq, (addr_of_sub' _ q).symm⟩
        unfold centry
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
        exact inRange_off0 (by omega) (by omega)
      obtain ⟨w1, w2, w3⟩ := liveW hb hin
      exact ⟨w1, w2, .inr w3, .inr (.inr (.inr (.inr hin)))⟩
  have rtE : RtAt rt σ st.data.dmem :=
    RtAt.of_same rtM hkE hsE (fun q hq ↦ (wr2 q hq).1) fun l hl' i hi hq ↦ (wr2 _ hq).2.1 l hl' i hi (by simp [InRange])
  have ht := (append_call_pre hP).rtab .mul
  have hyy := (append_call_pre hP).thyp .mul
  have hry : RHyp S C.F (fun _ ↦ False) (mulCtx C σT dT).hb :=
    ⟨hyy.frame, hyy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hyy.keepLow q (hyy.zKeep q (ht.zHdr q hq)),
      fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  have hrE : RsRt rt S m C.F (fun _ ↦ False) (mulCtx C σT dT).hb σ st.data.dmem :=
    ⟨rtE, fun q hq ↦ ⟨hkE q (r.kept q (a.rs.lowOk q hq).1), (a.rs.lowOk q hq).2⟩,
      fun q hq ↦ ⟨hkE q (r.kept q (a.rs.hdrOk q hq).1), (a.rs.hdrOk q hq).2⟩, fun _ h ↦ h.elim⟩
  -- The frame's words at the dispatch's end: as at the inline path.
  have fw : ∀ {o v : Nat}, o + 8 ≤ 32 ∨ 48 ≤ o → o + 8 ≤ 168 → WordAt md.dmem (slot C.F o) 8 v →
      WordAt st.data.dmem (slot C.F o) 8 v := fun {o v} ho1 ho2 hw' ↦ hw'.of_agree fun i hi ↦ hsE _ fun hq ↦ by
    have hlow : low C.F S (slot C.F o + BitVec.ofNat 64 i) :=
      slot_range_low hF (o := o) (n := 8) (by omega) (inRange_off0 hi (by decide))
    rcases (wr2 _ hq).2.2.1 with hs | hs
    · have e1 := hF.slot_toNat (o := 32) (by omega)
      have e2 := hF.slot_toNat (o := o) (by omega)
      have hh := hF.hi
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), e1, e2] at hs
      omega
    · exact hs hlow
  have hEn : C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0 < 2 ^ 62 := hP.rowsLt .mul
  have hc64 : N < 2 ^ 64 := by rw [hN]; unfold chunksOf; omega
  have hcw : WordAt st.data.dmem (slot C.F 104) 8 N := fw (by omega) (by omega) r.words.dcap
  have hpw : WordAt st.data.dmem (slot C.F 112) 8 dp.toNat := fw (by omega) (by omega) r.words.dptr
  have htc : WordAt st.data.dmem (slot C.F 56) 8 hv.cap.toNat := fw (by omega) (by omega) (r.frameW hP (.inl (by omega)) hcapT)
  have htp : WordAt st.data.dmem (slot C.F 64) 8 hv.ptr.toNat := fw (by omega) (by omega) J.ptr
  have hl1 : N ≠ 0 → (dp, 8 * N) ∈ σ.live := fun h0 ↦ r.dst.live (Nat.pos_of_ne_zero h0)
  -- The tasks' block.
  have tasksB : ∀ {q}, InRange hv.ptr (32 * hv.cap.toNat) q → (hv.ptr, 32 * hv.cap.toNat) ∈ σ.live ∧ InLive σT q ∧
      ¬ InRegions ((C.hc0 .mul).block 24) q := fun {q} hq ↦ by
    have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    refine ⟨(J.tlive _ hmem).1, ⟨_, (hl.live _ hmem).1, hq⟩, fun ⟨b, hb, hin⟩ ↦ ?_⟩
    obtain ⟨e, ho⟩ := g.buf q ⟨b, hb, hin⟩
    have hk0 := hP.live_ok (oldBlk hb) hin
    exact (hl.freshT q ⟨_, hmem, hq⟩).elim ho (isSome_not_isNone (by rw [e]; exact hk0.2.2))
  have tneD : hv.cap.toNat ≠ 0 → (hv.ptr, 32 * hv.cap.toNat) ≠ (dp, 8 * N) := fun h0 e ↦ by
    have h0' : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by unfold InRange; simp; omega
    obtain ⟨-, hT1, hT2⟩ := tasksB h0'
    have hd : InRange dp (8 * N) hv.ptr := by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      rw [← e1, ← e2]
      exact h0'
    exact (r.dst.off _ hd).2 ⟨hT1, hT2⟩
  -- The table's bytes and the kept bytes at the dispatch's end: mapped, not the runtime's, off `low`, none of `dst`'s nor
  -- the tasks'.
  have dstL : ∀ {q}, InRange dp (8 * N) q → InLive σ q := fun {q} hq ↦
    ⟨_, r.dst.live (show 0 < N by unfold InRange at hq; omega), hq⟩
  have tabOff : ∀ q, MTab C hc cp q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ low C.F S q ∧
      ¬ InRange dp (8 * N) q ∧ ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
    intro q hq
    rcases hq with hq | hq | ⟨c, hcN, hq⟩ | hq
    · obtain ⟨f1, f2, -, f4⟩ := r.fixedOff hP hE (.inr hq)
      obtain rfl := eq_of_inRange_one hq
      have hm1 := r.it1.1 0 (by decide)
      rw [add_ofNat_zero] at hm1
      exact ⟨hkE _ hm1, f1, f4, fun hd ↦ f2 (dstL hd), fun ht' ↦ f2 ⟨_, (tasksB ht').1, ht'⟩⟩
    · obtain ⟨f1, f2, -, f4⟩ := r.fixedOff hP hE (.inl hq)
      have hm1 := cl.hdrM (q - (C.sf + BitVec.ofNat 64 32)).toNat hq
      rw [addr_of_sub'] at hm1
      exact ⟨hkE _ hm1, f1, f4, fun hd ↦ f2 (dstL hd), fun ht' ↦ f2 ⟨_, (tasksB ht').1, ht'⟩⟩
    · have hlv : (cp c, Tbl.mul.cb) ∈ σ.live := a.chunks c hcN
      obtain ⟨w1, -, w3⟩ := liveW hlv hq
      refine ⟨hkE _ (InLive.mapped la ⟨_, hlv, hq⟩), w1, w3, fun hd ↦ r.dst.noChunk q hd c hcN hq, fun ht' ↦ ?_⟩
      have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at ht'; unfold InRange at ht'; simp at ht'
      exact (J.rowOff c hcN q hq).1 ⟨(hv.ptr, 32 * hv.cap.toNat),
        by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton], ht'⟩
    · have hb := hbufM (by unfold InRange at hq; omega)
      have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
      have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      obtain ⟨w1, -, w3⟩ := liveW hb hq
      refine ⟨hkE _ (InLive.mapped la ⟨_, hb, hq⟩), w1, w3, fun hd ↦ (r.dst.off q hd).1 ⟨_, hmem, hq⟩, fun ht' ↦ ?_⟩
      obtain ⟨-, hT1, hT2⟩ := tasksB ht'
      exact (a.fixed q hT1 hT2).2.1 ⟨_, hmem, hq⟩
  have keepE : ∀ q, mulKr C m q → st.data.dmem.get? q = m.dmem.get? q ∧ (st.data.dmem.get? q).isSome ∧
      ¬ σ.own q ∧ ¬ low C.F S q ∧ ¬ InRange dp (8 * N) q ∧ ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
    intro q hq
    obtain ⟨e, hm0, ho, hnl⟩ := r.keepK hP hE hq
    have hlo : ¬ low C.F S q := g.keepLow q hq
    have hnH : ¬ C.Hdr .mul q := by
      obtain ⟨⟨t, ht', -, hnh⟩, -⟩ := hq
      exact hnh .mul ht'
    have e2 : st.data.dmem.get? q = md.dmem.get? q := hsE q fun h' ↦ by
      rcases h' with h' | h' | h' | h' | ⟨c, hs0, hcN, h'⟩
      · exact hlo (slot_range_low hF (by omega) h')
      · exact h' (offOf q hnl)
      · exact hq.2 h'
      · exact hnH (show InRange (C.sf + BitVec.ofNat 64 32) 32 q from inRange_of_add h' (by omega) (by omega))
      · exact (wr2 q (.inr (.inr (.inr (.inr ⟨c, hs0, hcN, h'⟩))))).2.2.2.elim hlo fun h'' ↦ by
          rcases h'' with ⟨c', hc', hin⟩ | h'' | h'' | hin
          · exact hnl ⟨_, a.chunks c' hc', hin⟩
          · exact hq.2 h''
          · exact hnH h''
          · exact hnl ⟨_, hbufM (by unfold InRange at hin; omega), hin⟩
    refine ⟨e2.trans e, hkE q (by rw [e]; exact hm0), ho, hlo, fun hd ↦ hnl (dstL hd), fun ht' ↦ hnl ⟨_, (tasksB ht').1, ht'⟩⟩
  -- The parts' blocks and the later tables' blocks: live since `σL`, none of the `MUL` table's places, their bytes as at the
  -- entry at the dispatch's end.
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have fxIt := hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have selfB : ∀ {b : BitVec 64 × Nat}, 0 < b.2 → InRange b.1 b.2 b.1 := fun {b} h0 ↦ by unfold InRange; simp; omega
  have laterB : ∀ b, (b ∈ C.Bp ∨ ∃ t, Tbl.mul.idx < t.idx ∧ b ∈ C.sfBlk t) →
      b ∈ C.σ.live ∧ b ∈ σL.live ∧ b ∈ σT.live ∧ b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q →
        ¬ InRegions ((C.hc0 .mul).block 24) q ∧ (∀ c < C.c0 .mul, ¬ InRange (C.cp0 .mul c) Tbl.mul.cb q) ∧
        st.data.dmem.get? q = m.dmem.get? q ∧ (m.dmem.get? q).isSome := by
    intro b hb
    obtain ⟨hbL, hbm⟩ : b ∈ σL.live ∧ ∀ q, InRange b.1 b.2 q → m0.dmem.get? q = m.dmem.get? q := by
      rcases hb with hb | ⟨t', ht', hb⟩
      · exact g.parts b hb
      · exact g.later t' ht' b hb
    have hb0 : b ∈ C.σ.live := by
      rcases hb with hb | ⟨t', -, hb⟩
      · exact hP.blk_live (List.mem_append_right _ hb)
      · exact hP.blk_live (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t', by cases t' <;> simp [Tbl.all], hb⟩))
    -- None of the `MUL` table's old buffer and old chunks.
    have notW : ∀ q, InRange b.1 b.2 q → ¬ InRegions ((C.hc0 .mul).block 24) q ∧
        ∀ c < C.c0 .mul, ¬ InRange (C.cp0 .mul c) Tbl.mul.cb q := by
      intro q hq
      rcases hb with hb | ⟨t', ht', hb⟩
      · refine ⟨fun ⟨b', hb', hin⟩ ↦ inRange_live_apart hla0 hb0 (oldBlk hb')
          (fun e ↦ hP.bpOther b hb (e ▸ CallG.mem_sfBlks (CallG.buf_sfBlk hb'))) hq hin, fun c hc hin ↦ ?_⟩
        have hcm : (C.cp0 .mul c, Tbl.mul.cb) ∈ C.sfBlks := CallG.mem_sfBlks (List.mem_append_right _
          (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))
        exact inRange_live_apart hla0 hb0 (hP.blk_live (List.mem_append_left _ hcm))
          (fun e ↦ hP.bpOther b hb (e ▸ hcm)) hq hin
      · have hne : t' ≠ .mul := fun e ↦ by subst e; simp at ht'
        have wrT : TG.Wr t' C.sf ((C.ghost m.dmem).g t') q := by
          rcases List.mem_append.mp hb with hb' | hb'
          · exact .inr (.inl ⟨b, hb', hq⟩)
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb'
            exact .inr (.inr ⟨c, List.mem_range.mp hc, hq⟩)
        have wr := (append_call_pre hP).wrApart t' .mul q hne wrT
        exact ⟨fun h' ↦ wr (.inr (.inl h')), fun c hc h' ↦ wr (.inr (.inr ⟨c, hc, h'⟩))⟩
    have hpos : 0 < b.2 := (hla0.2.2 _ hb0).2.2.2.2.1
    have hbT := hl.liveL b hbL
    have hbJ : b ∈ σ.live := a.blk b hbT fun hbo ↦ (notW _ (selfB hpos)).1 ⟨b, hbo, selfB hpos⟩
    refine ⟨hb0, hbL, hbT, hbJ, fun q hq ↦ ⟨(notW q hq).1, (notW q hq).2, ?_, (hP.live_ok hb0 hq).2.2⟩⟩
    have hqL : InLive σL q := ⟨b, hbL, hq⟩
    have hm0 := InLive.mapped hl.laL hqL
    have hlo : ¬ low C.F S q := fun hlw ↦ hP.stackLive q (hP.low_scr hlw) ⟨b, hb0, hq⟩
    have hit' : ¬ InRange C.it 1 q := fun hin ↦ by
      have e := eq_of_inRange_one hin
      subst e
      exact fxIt.2.2.1 ⟨b, hb0, hq⟩
    have hdT : dT.get? q = m0.dmem.get? q :=
      hl.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim (InLive.not_own hl.laL hqL) (isSome_not_isNone hm0)
    have hJ : dJ.get? q = dT.get? q := (a.fixed q ⟨b, hbT, hq⟩ (notW q hq).1).2.2
    have hmd : md.dmem.get? q = dJ.get? q :=
      r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (jobW_low hF h')) fun h' ↦ h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit'
    have hE' : st.data.dmem.get? q = md.dmem.get? q := hsE q fun hW ↦ by
      rcases (wr2 q hW).2.2.2 with w | ⟨c, hcN, hin⟩ | w | w | w
      · exact hlo w
      · by_cases hc0 : c < C.c0 .mul
        · rw [a.old c hc0] at hin
          exact (notW q hq).2 c hc0 hin
        · exact (notW q hq).1 (a.new c (by show C.c0 .mul ≤ c; omega) hcN q hin ⟨b, hbT, hq⟩)
      · exact fxIt.2.2.1 (by have e := eq_of_inRange_one w; subst e; exact ⟨b, hb0, hq⟩)
      · exact (hP.fixed q (.inl (.inl ⟨.mul, .inl w⟩))).2.2.1 ⟨b, hb0, hq⟩
      · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at w; unfold InRange at w; simp at w
        exact (a.fixed q ⟨b, hbT, hq⟩ (notW q hq).1).2.1
          ⟨(hc.ptr, 24 * hc.cap.toNat), by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton], w⟩
    exact hE'.trans (hmd.trans (hJ.trans (hdT.trans (hbm q hq))))
  have hp := mulDropSeg_placed hcode
  have e44 : b250Offset + xFC.iEnd = b256Offset + 2 := by decide
  have hpc' : st.pc = Host.addrOf (K0 + b256Offset + 2) := by rw [hpc, Nat.add_assoc, e44, ← Nat.add_assoc]
  have stkLow : ∀ {q}, ¬ low C.F S q → ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q :=
    fun hl' hs ↦ hl' (inRange_le hs (by omega))
  refine (xd_44G mulDropCode hp hfree hry hrE hpc' hrsp hdf hc64 hcw hpw hl1).bind fun st1 hst1 ↦ ?_
  obtain ⟨hpc1, hrsp1, hdf1, hrbx1, hr141, hcase1⟩ := hst1
  -- After `dst`'s free: the runtime at `σ1`.
  obtain ⟨σ1, hr1, hdst⟩ : ∃ σ1, RsRt rt S m C.F (fun _ ↦ False) (mulCtx C σT dT).hb σ1 st1.data.dmem ∧
      ((N = 0 ∧ σ1 = σ ∧ st1.data.dmem = st.data.dmem) ∨
        (N ≠ 0 ∧ XFree rt S C.F σ st.data.dmem σ1 st1.data.dmem (dp, 8 * N))) := by
    rcases hcase1 with ⟨h0, hd⟩ | ⟨h0, σ1, x, hr1⟩
    · exact ⟨σ, hd ▸ hrE, .inl ⟨h0, rfl, hd⟩⟩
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
    have h0' : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by unfold InRange; simp; omega
    have h1 := (tasksB h0').1
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact h1
    · rw [x.live]; exact (List.mem_erase_of_ne (tneD h0)).mpr h1
  -- The table's bytes and the kept bytes after `dst`'s free.
  have keep1 : ∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q → ¬ low C.F S q → ¬ InRange dp (8 * N) q →
      st1.data.dmem.get? q = st.data.dmem.get? q ∧ (st1.data.dmem.get? q).isSome ∧ ¬ σ1.own q := fun q h1 h2 h3 h4 ↦ by
    rcases hdst with ⟨-, rfl, hd⟩ | ⟨-, x⟩
    · rw [hd]; exact ⟨rfl, h1, h2⟩
    · exact x.keepAt h1 h2 (stkLow h3) h4
  refine (xd_103G mulDropCode hp hfree hry hr1 hpc1 hrsp1 hdf1 (hv.cap.isLt) htc1 htp1 hl2).mono fun st2 hst2 ↦ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hrbx2, hr142, hcase2⟩ := hst2
  have e13 : b256Offset + 13 = b260Offset := by decide
  obtain ⟨σF, hrF, htask, keep2⟩ : ∃ σF, RsRt rt S m C.F (fun _ ↦ False) (mulCtx C σT dT).hb σF st2.data.dmem ∧
      ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ st2.data.dmem = st1.data.dmem) ∨
        (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 st1.data.dmem σF st2.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
      ∀ q, (st1.data.dmem.get? q).isSome → ¬ σ1.own q → ¬ low C.F S q → ¬ InRange hv.ptr (32 * hv.cap.toNat) q →
        st2.data.dmem.get? q = st1.data.dmem.get? q ∧ ¬ σF.own q := by
    rcases hcase2 with ⟨h0, hd⟩ | ⟨h0, σF, x, hrF⟩
    · exact ⟨σ1, hd ▸ hr1, .inl ⟨h0, rfl, hd⟩, fun q _ ho _ _ ↦ ⟨by rw [hd], ho⟩⟩
    · exact ⟨σF, hrF, .inr ⟨h0, x⟩, fun q h1 h2 h3 h4 ↦
        ⟨(x.keepAt h1 h2 (stkLow h3) h4).1, (x.keepAt h1 h2 (stkLow h3) h4).2.2⟩⟩
  -- The live blocks after the frees: `σ`'s but the freed ones.
  have sub1 : ∀ b ∈ σ1.live, b ∈ σ.live := fun b hb ↦ by
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact hb
    · rw [x.live] at hb; exact List.mem_of_mem_erase hb
  have subF : ∀ b ∈ σF.live, b ∈ σ.live := fun b hb ↦ by
    rcases htask with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact sub1 b hb
    · rw [x.live] at hb; exact sub1 b (List.mem_of_mem_erase hb)
  have notLiveF : ∀ q, ¬ InLive σ q → ¬ InLive σF q := fun q hn ⟨b, hb, hin⟩ ↦ hn ⟨b, subF b hb, hin⟩
  -- A frame's word at the inline path: at the frees' end.
  have fin : ∀ {o v : Nat}, o + 8 ≤ 32 ∨ 48 ≤ o → o + 8 ≤ 168 → WordAt md.dmem (slot C.F o) 8 v →
      WordAt st2.data.dmem (slot C.F o) 8 v := fun {o v} ho1 ho2 hw' ↦ by
    have hwE := fw ho1 ho2 hw'
    have hw1 : WordAt st1.data.dmem (slot C.F o) 8 v := by
      rcases hdst with ⟨-, -, hd⟩ | ⟨h0, x⟩
      · rw [hd]; exact hwE
      · exact x.frameWord hF hrE (hl1 h0) ho2 hwE
    rcases hcase2 with ⟨-, hd⟩ | ⟨h0, σF', x, -⟩
    · rw [hd]; exact hw1
    · exact x.frameWord hF hr1 (hl2 h0) ho2 hw1
  refine ⟨σT, dT, m0, σL, hv, σ, hc, cp, dp, dJ, md, d203, st, σ1, st1.data.dmem, σF, hE, r, hk, hm, hx, ?_, htask,
    by rw [hpc2, Nat.add_assoc, e13], hrsp2, hdf2, hrbx2.trans (hrbx1.trans hrbx), hr142.trans (hr141.trans hr14), hrF,
    fun q hq ↦ ?_, fun q hq ↦ ?_, notLiveF _ (r.fixedOff hP hE (.inr hii)).2.1, fun b hb ↦ ?_,
    fin (by omega) (by omega) (r.frameW hP (by omega) hwtlsT), fin (by omega) (by omega) (r.frameW hP (by omega) hwsfT),
    fin (by omega) (by omega) (r.frameW hP (by omega) hwppT), fin (by omega) (by omega) (r.frameW hP (by omega) hlastT),
    fin (by omega) (by omega) (r.frameW hP (by omega) hPT), fun hT ↦ ?_⟩
  · rcases hdst with ⟨h0, e, hd⟩ | ⟨h0, x⟩
    · exact .inl ⟨h0, e, hd⟩
    · exact .inr ⟨h0, x⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := tabOff q hq
    obtain ⟨e1, e2, e3⟩ := keep1 q h1 h2 h3 h4
    exact ⟨(keep2 q e2 e3 h3 h5).1.trans e1, (keep2 q e2 e3 h3 h5).2⟩
  · obtain ⟨e0, h1, h2, h3, h4, h5⟩ := keepE q hq
    obtain ⟨e1, e2, e3⟩ := keep1 q h1 h2 h3 h4
    obtain ⟨e4, e5⟩ := keep2 q e2 e3 h3 h5
    exact ⟨e4.trans (e1.trans e0), e5, notLiveF q (r.keepK hP hE hq).2.2.2⟩
  · -- A later block: live at `σ`, neither `dst`'s nor the tasks' block; its bytes kept by the frees.
    obtain ⟨-, hbL, hbT, hbJ, hbq⟩ := laterB b hb
    have offD : ∀ q, InRange b.1 b.2 q → ¬ InRange dp (8 * N) q := fun q hq hd ↦
      (r.dst.off q hd).2 ⟨⟨b, hbT, hq⟩, (hbq q hq).1⟩
    have offT : ∀ q, InRange b.1 b.2 q → ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun q hq ht' ↦ by
      have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at ht'; unfold InRange at ht'; simp at ht'
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      exact (hl.freshT q ⟨_, hmem, ht'⟩).elim (InLive.not_own hl.laL ⟨b, hbL, hq⟩)
        (isSome_not_isNone (InLive.mapped hl.laL ⟨b, hbL, hq⟩))
    have hpos : 0 < b.2 := (hla0.2.2 _ (laterB b hb).1).2.2.2.2.1
    have kb : ∀ q, InRange b.1 b.2 q → st2.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
      have h1 : (st.data.dmem.get? q).isSome := by rw [(hbq q hq).2.2.1]; exact (hbq q hq).2.2.2
      have h2 : ¬ σ.own q := InLive.not_own la ⟨b, hbJ, hq⟩
      have h3 : ¬ low C.F S q := fun hlw ↦ (J.lowOk q hlw).2 ⟨b, hbJ, hq⟩
      obtain ⟨e1, e2, e3⟩ := keep1 q h1 h2 h3 (offD q hq)
      exact ((keep2 q e2 e3 h3 (offT q hq)).1.trans e1).trans (hbq q hq).2.2.1
    have hb1 : b ∈ σ1.live := by
      rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
      · exact hbJ
      · rw [x.live]
        exact (List.mem_erase_of_ne fun e ↦ offD b.1 (selfB hpos) (by rw [e]; exact selfB (by rw [← e]; exact hpos))).mpr hbJ
    refine ⟨?_, kb⟩
    rcases htask with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact hb1
    · rw [x.live]
      exact (List.mem_erase_of_ne fun e ↦ offT b.1 (selfB hpos) (by rw [e]; exact selfB (by rw [← e]; exact hpos))).mpr hb1
  · -- The pool's way: the writes since the inline path, then each free.
    obtain ⟨-, lch, lbf, lds, ltk⟩ := r.loose h hT hE
    have wT := PoolWay.of_loop h hT (hw hT).1 hl
    have wL := (hw hT).1
    have wE : PoolWay rt C m σ C.lines st.data.dmem :=
      PoolWay.of_writeG h hT .mul (r.way h hT hE) hkE hsE fun q hq ↦ by
        obtain ⟨w1, w2, -, w4⟩ := wr2 q hq
        refine ⟨?_, w1, w2⟩
        rcases w4 with w4 | ⟨c, hc', hin⟩ | w4 | w4 | w4
        · exact .inl (hP.low_scr w4)
        · exact .inr (.inl (lch c hc' q hin))
        · exact .inr (.inr (.inl w4))
        · exact .inr (.inr (.inr w4))
        · exact .inr (.inl (lbf q w4))
    have self : ∀ {b : BitVec 64 × Nat}, 0 < b.2 → InRange b.1 b.2 b.1 := fun {b} h0 ↦ by unfold InRange; simp; omega
    have w1 : PoolWay rt C m σ1 C.lines st1.data.dmem := by
      rcases hdst with ⟨-, rfl, hd⟩ | ⟨h0, x⟩
      · rw [hd]; exact wE
      · refine PoolWay.of_freeG h hT wE x (hl1 h0) lds fun bk hbk hns e ↦ ?_
        have hbT := PoolWay.liveE h wT (fun b hb ↦ hl.liveL b (g.parts b hb).1) bk hbk hns
        have hq0 := self (hla0.2.2 _ hbk).2.2.2.2.1
        subst e
        have hlT : InLive σT dp := ⟨_, hbT, hq0⟩
        rcases r.dst.fresh dp hq0 with h1 | h1 | ⟨b', hb', hin'⟩
        · exact InLive.not_own hl.rt.2.1 hlT h1
        · exact isSome_not_isNone (InLive.mapped hl.rt.2.1 hlT) h1
        · exact inRange_live_apart hla0 hbk (oldBlk hb')
            (fun e' ↦ hns (e' ▸ CallG.mem_sfBlks (CallG.buf_sfBlk hb'))) hq0 hin'
    rcases htask with ⟨-, rfl, hd⟩ | ⟨h0, x⟩
    · rw [hd]; exact w1
    · refine PoolWay.of_freeG h hT w1 x (hl2 h0) ltk fun bk hbk hns e ↦ ?_
      have hbL := PoolWay.liveE h wL (fun b hb ↦ (g.parts b hb).1) bk hbk hns
      have hq0 := self (hla0.2.2 _ hbk).2.2.2.2.1
      subst e
      have hc0 : hv.cap ≠ 0 := fun e' ↦ h0 (by rw [e']; rfl)
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      rcases hl.freshT _ ⟨_, hmem, hq0⟩ with h1 | h1
      · exact InLive.not_own hl.laL ⟨_, hbL, hq0⟩ h1
      · exact isSome_not_isNone (InLive.mapped hl.laL ⟨_, hbL, hq0⟩) h1

/-- **From the `XOR` table's inline path through the `MUL` table's inline path, dispatch's end and frees** (x86-64): from
`.LBB507_105` after the `XOR` table's inline dispatch and frees (`AtXDropped`), for a call with `AppendCallSite`, the pinned code,
placed at `K0`, under `grow_one`'s, `malloc`'s, `do_reserve_and_handle`'s and `free`'s contracts: with fewer than two tasks or
threads, to `.LBB507_213` (`AtMDropped`, the next table's entry); or `POOL`'s test (`MPool`, an end cut); or a stop. -/
theorem mul_xdropped_drop (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (hfree : FreeSpec rt S)
    (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtMDropped K0 rt S C m st' ∨
      (∃ σT d0, MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st') ∨ AtStop st') st := by
  refine (mul_xdropped_clear hcode hgrow hmal hres h hs).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · exact (append_mdrop hcode h hfree h1).mono fun _ h' ↦ .inl h'
  · exact .done _ (.inr (.inl h1))
  · exact .done _ (.inr (.inr h1))

/-- **`IN_TASK` is `0`** after the `MUL` table's frees. -/
theorem AtMDropped.inTask {st : MachineState} (hs : AtMDropped K0 rt S C m st) : WordAt st.data.dmem C.it 1 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, stE, _, _, _, -, -, -, -, hx, -, -, -, -, -, -, -, -, htab, -⟩ := hs
  obtain ⟨⟨-, -, -, -, -, -, hit, -⟩, -⟩ := hx
  exact hit.of_agree fun i hi ↦ (htab _ (.inl (inRange_off0 hi (by decide)))).1

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PoolWay.liveE
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MLoopEndAt.notFresh
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MRaw.fixedOff
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MRaw.w1
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MRaw.rtAt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MRaw.way
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MRaw.keepK
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MRaw.loose
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MRaw.frameW
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.append_mdrop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_xdropped_drop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMDropped.inTask
