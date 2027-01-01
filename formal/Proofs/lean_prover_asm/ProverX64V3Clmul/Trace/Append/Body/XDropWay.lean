module

public import ProverX64V3Clmul.Trace.Append.Body.XDrop

/-!
# The pool's way across a free (x86-64)

`PoolWayNew.of_free`: what the code from the entry to a dispatch must keep for the pool (`PoolWayNew`) survives a call of `free`
(`XFree`) of a block live at the call and made of bytes that the runtime owned at the entry, that were unmapped there or that were
the `XOR` table's old chunks' buffer's (`CallG.regs`). The block may be unmapped: no byte that `PoolWayNew` reads is in it. A byte of
the pool, a static the pool reads, an image's word the pool's threads read or a `SCRATCH` cell was mapped at the entry, not the
runtime's, not on the stack and in no region of the call; a worker's line is a live block at the entry other than the `RowSet`'s,
so the freed block is none of them.

`PoolWayNew.of_freeL` (for any lines, none the block; `of_freeG` its `C.lines` instance) takes the block's bytes `Loose` at the
entry and no block live at the entry but the `RowSet`'s the block;
`PoolWayNew.of_free` is its `XOR` instance. `CallSince.trans'` joins two `CallSince` whose regions differ, the second's loose at
the first's start.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

public section

section
variable [Kraken.Labels] {T : Nat} {pool wp : BitVec 64} {rs rs' : List (BitVec 64 × Nat)} {σ σ1 σ2 : RtState}
  {l l1 l2 : Nat → BitVec 64 × Nat} {d d1 d2 : DataMem}

/-- **`CallSince.trans` for a second step on more regions `rs'`**, each loose at the first's start. -/
theorem CallSince.trans' (h : CallSince T pool wp rs σ l d σ1 l1 d1) (h' : CallSince T pool wp rs' σ1 l1 d1 σ2 l2 d2)
    (hrs : ∀ q, InRegions rs' q → Loose σ T l rs d q) : CallSince T pool wp rs σ l d σ2 l2 d2 := by
  have loose : ∀ {q}, Loose σ1 T l1 rs' d1 q → Loose σ T l rs d q := fun hq ↦
    hq.elim (fun h1 ↦ h.loose (.inl h1)) (hrs _)
  exact
    { kept := fun q hn hm ↦ h'.kept q (fun hq ↦ hn (loose hq)) (h.kept q hn hm)
      own := fun q hq ↦ loose (h'.own q hq)
      lines := fun w hw q hq ↦ loose (h'.lines w hw q hq)
      threads := ⟨h'.threads.1.trans h.threads.1, h'.threads.2.trans h.threads.2⟩
      workers := h'.workers.trans h.workers
      started := fun i hi hs ↦ by
        rcases h'.started i hi hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases h.started i hi h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact .inl ⟨h3, h2.trans h4⟩
          · exact .inr ⟨h3, h2.trans h4⟩
        · exact .inr ⟨h1, h2.trans (congrFun h.threads.2 i)⟩
      ids := fun hw ↦ h.threads.1 ▸ h'.ids (h.threads.1 ▸ h.ids hw) }

end

section
variable [Kraken.Labels] {rt : Runtime} {T S off : Nat} {tbs : Nat → BitVec 64} {σ σ2 : RtState}
  {l : Nat → BitVec 64 × Nat} {d d2 : DataMem} {F : BitVec 64}

/-- **The workers' scratches survive a call that gives back live blocks** that are none of their lines, their cells off the call's
stack. -/
theorem tls_frees {bl : List (BitVec 64 × Nat)} (t : TlsScratch σ T tbs off l d) (hla : LiveApart σ d)
    (x : XFrees rt S F σ d σ2 d2 bl)
    (hbl : ∀ b ∈ bl, b ∈ σ.live) (hlb : ∀ i < T, 0 < (l i).2 → lineBlock (l i) ∉ bl)
    (hcs : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q →
      ¬ InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) q) : TlsScratch σ2 T tbs off l d2 := by
  intro i hi
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := t i hi
  have cellM : ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → (d.get? q).isSome := fun q hq ↦ by
    have := t1.2.2.2.2.2.2.2.2.1 (q - scratchCell (tbs i) off).toNat hq
    rwa [addr_of_sub'] at this
  refine ⟨LocalJob.scratchAt_congr t1 (fun q hq ↦ ?_) fun j hj ↦ ?_, fun hp ↦ ?_, t3, fun q hq ↦ ⟨fun ho ↦ ?_, (t4 q hq).2⟩,
    by rw [x.threads.1]; exact t5, fun q hq ↦ ⟨?_, fun ho ↦ ?_, (t6 q hq).2.2⟩,
    fun q hq b' hb' ↦ t7 q hq b' ((x.live b').mp hb').1⟩
  · refine x.same q fun h' ↦ ?_
    rcases h' with h' | h' | h' | h'
    · exact (t4 q hq).1 h'
    · exact hcs i hi q hq h'
    · obtain ⟨b, hb, h'⟩ := h'
      exact t7 q (.inl hq) b (hbl b hb) h'
    · exact isSome_not_isNone (cellM q hq) h'
  · have hp : 0 < (l i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hj
      simp at hj
    have hl := t2 hp
    have hin : InRange (lineBlock (l i)).1 (lineBlock (l i)).2
        ((l i).1 + BitVec.ofNat 64 j) := by
      rw [show (lineBlock (l i)).1 = (l i).1 from rfl]
      exact inRange_off0 hj (by have := (hla.2.2 _ hl).2.2.2.1; omega)
    exact x.kept _ (fun h' ↦ h'.elim (InLive.not_own hla ⟨_, hl, hin⟩) fun ⟨b, hb, hb'⟩ ↦
      inRange_live_apart hla hl (hbl b hb) (fun e ↦ hlb i hi hp (e ▸ hb)) hin hb') (t1.2.2.2.2.2.2.2.1 j hj)
  · exact (x.live _).mpr ⟨t2 hp, hlb i hi hp⟩
  · rcases x.own q ho with h1 | h1 | h1
    · exact (t4 q hq).1 h1
    · exact isSome_not_isNone (cellM q hq) h1
    · obtain ⟨b, hb, h1⟩ := h1
      exact t7 q (.inl hq) b (hbl b hb) h1
  · exact x.kept q (fun h' ↦ h'.elim (t6 q hq).2.1 (fun ⟨b, hb, h'⟩ ↦ t7 q (.inr hq) b (hbl b hb) h')) (t6 q hq).1
  · rcases x.own q ho with h1 | h1 | h1
    · exact (t6 q hq).2.1 h1
    · exact isSome_not_isNone (t6 q hq).1 h1
    · obtain ⟨b, hb, h1⟩ := h1
      exact t7 q (.inr hq) b (hbl b hb) h1

end

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`PoolWayNew` survives a free, for any lines `l`** (`XFree` of a block `b` live at `σ`, its bytes `Loose` at the entry, none of
the blocks live at the entry that `PoolWayNew` keeps live (`PoolWayNew.live`: none of the entry's lines or regions), and no line of
`l`). -/
theorem PoolWayNew.of_freeW (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ σ2 : RtState} {l : Nat → BitVec 64 × Nat}
    {d d2 : DataMem} {b : BitVec 64 × Nat} (w : PoolWayNew rt C m σ l d) (x : XFree rt S C.F σ d σ2 d2 b) (hbl : b ∈ σ.live)
    (hbL : ∀ q, InRange b.1 b.2 q → Loose C.σ C.T C.lines C.regs m.dmem q)
    (hne : ∀ b0 ∈ C.σ.live, (∀ i < C.T, b0 ≠ lineBlock (C.lines i)) → b0 ∉ C.regs → b0 ≠ b)
    (hlb : ∀ i < C.T, 0 < (l i).2 → lineBlock (l i) ≠ b) : PoolWayNew rt C m σ2 l d2 := by
  have E := h.entry hT .xor
  have hla := h.la
  have hla' : LiveApart σ d := w.rt.2.1
  -- A byte that is not loose at the entry is mapped at `d` and not the runtime's at `σ`.
  have since := w.since
  have notOwn : ∀ {q}, ¬ Loose C.σ C.T C.lines C.regs m.dmem q → ¬ σ.own q := fun hn ho ↦ hn (since.own _ ho)
  -- The bytes the free keeps.
  have keep : ∀ q, (d.get? q).isSome → ¬ σ.own q → ¬ scratchRet m (S + 224) q → ¬ InRange b.1 b.2 q →
      d2.get? q = d.get? q := fun q hm ho hr hin ↦
    x.same q fun h' ↦ by
      rcases h' with h' | h' | h' | h'
      · exact ho h'
      · exact hr (h.low_scr (inRange_le h' (by omega)))
      · exact hin h'
      · exact isSome_not_isNone hm h'
  -- A byte none of the call's regions nor the scratches', mapped at the entry and not the runtime's there.
  have offR : ∀ q, (m.dmem.get? q).isSome → ¬ C.σ.own q →
      ¬ InRegions ((⟨C.tbs, C.off, C.lines⟩ : ProverAsm.Statement.Commit.X64.Scratches).regions C.T ++ C.regs) q →
      ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
    rintro q hm ho hn ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨r, hr, hin⟩)
    · exact ho h1
    · exact isSome_not_isNone hm h1
    · exact hn ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact hn ⟨r, List.mem_append_right _ hr, hin⟩
  -- The pool's bytes.
  have pool : ∀ q, PoolMem C.p C.wp C.T m.dmem q → d2.get? q = d.get? q := fun q hq ↦ by
    have h' := E.shared.2.2.2.1 q (.inl (.inl hq))
    have hm := (h.pool hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    have hn := offR q hm h'.2.1 h'.2.2.2
    refine keep q (since.kept q hn hm) (notOwn hn) h'.1 fun hin ↦ hn (hbL q hin)
  -- A worker's `WORKER_ID`: of the pool's threads' bytes, as the pool's.
  have ids : ∀ q, IdMem C.T σ.tls q → d2.get? q = d.get? q := fun q ⟨i, _, hi, hx⟩ ↦ by
    rw [since.threads.1, (E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
    have h' := E.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hx⟩))
    have hm := E.poolBytes_mapped hT (.inr (.inl ⟨i, hi, .inr hx⟩))
    have hn := offR q hm h'.2.1 h'.2.2.2
    exact keep q (since.kept q hn hm) (notOwn hn) h'.1 fun hin ↦ hn (hbL q hin)
  have inPool : ∀ {o}, o + 8 ≤ poolBytes → ∀ i < 8, PoolMem C.p C.wp C.T m.dmem (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ ⟨hT, .inl (BarFix.sub (inRange_ofLt hi) ho (by decide))⟩
  -- A worker's line is a live block at the entry, none of the `RowSet`'s.
  have lineL : ∀ i < C.T, 0 < (C.lines i).2 → lineBlock (C.lines i) ∈ C.σ.live ∧ lineBlock (C.lines i) ∉ C.sfBlks :=
    fun i hi hp ↦ ⟨((h.scratch hT) i hi).2.1 hp, fun hm ↦ h.linesB hT i hi (List.mem_append_left _ hm)⟩
  exact
    { since := CallSince.trans' (rs' := C.regs ++ [b]) since
        (CallSince.of_agree
          (fun q hn hm ↦ x.kept q (fun h' ↦ hn (h'.elim (fun ho ↦ .inl (.inl ho))
            fun hin ↦ .inr ⟨b, List.mem_append_right _ (List.mem_singleton_self _), hin⟩)) hm)
          (fun q hq ↦ by
            rcases x.own q hq with h1 | h1 | h1
            · exact .inl (.inl h1)
            · exact .inl (.inr (.inl h1))
            · exact .inr ⟨b, List.mem_append_right _ (List.mem_singleton_self _), h1⟩)
          (fun w hw _ h' ↦ .inl (.inr (.inr ⟨w, hw, h'⟩))) x.threads (PoolAt.array (h.pool hT).pool).2
          (fun q hq ↦ pool q ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide)
            (by decide))) fun hq ↦ .inr (.inl hq)⟩) ids)
        fun q ⟨r, hr, hin⟩ ↦ by
          rcases List.mem_append.mp hr with hr | hr
          · exact .inr ⟨r, hr, hin⟩
          · rw [List.mem_singleton] at hr
            subst hr
            exact hbL q hin
      live := fun b0 hb0 hnl hnr ↦ by
        rw [x.live]
        exact (List.mem_erase_of_ne fun e ↦ hne b0 hb0 hnl hnr e).mpr (w.live b0 hb0 hnl hnr)
      new := fun b0 hb0 hn ↦ w.new b0 (List.mem_of_mem_erase (x.live ▸ hb0)) hn
      workers := w.workers.of_agree fun i hi ↦ pool _ (inPool (by decide) i hi)
      len := w.len.of_agree fun i hi ↦ pool _ (inPool (by decide) i hi)
      stat := fun q hq ↦ by
        have hF : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
            InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q :=
          hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ .inr (.inl hq)
        obtain ⟨h1, h2, h3, h4, -⟩ := h.fixed q (.inl (CallG.fixed_of hF))
        have hit : ¬ InRange C.it 1 q := fun hit ↦ by
          obtain rfl := eq_of_inRange_one hit
          have hii : InRange C.it 1 C.it := by simp [InRange]
          rcases hq with ⟨t, ht⟩ | hs | hc
          · have hv := h.vtIt t _ ht
            rw [addr_of_sub'] at hv
            exact hv hii
          · exact h.pub.itStatics hs
          · exact h.pub.itCell hc
        have hn : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
          rintro ((h5 | h5 | ⟨i, hi, h5⟩) | ⟨r, hr, hin⟩)
          · exact h2 h5
          · exact isSome_not_isNone h1 h5
          · have hp : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
              simp only [lineBlock, lineBytes, InRange, h0] at h5
              omega
            exact h3 ⟨_, (lineL i hi hp).1, h5⟩
          · rcases List.mem_cons.mp hr with rfl | hr
            · obtain ⟨tb, htb⟩ := rows_hdr h.sfNw hin
              exact h.noHdr hF tb htb
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hit hin
            · exact h3 ⟨r, h.blk_live hr, hin⟩
        have hmd : (d.get? q).isSome := by rw [w.stat q hq]; exact h1
        refine (keep q hmd (notOwn hn) h4 fun hin ↦ hn (hbL q hin)).trans (w.stat q hq)
      ro := fun q hq ↦ by
        have h' := E.shared.2.2.2.2.1 hT q hq
        have hm := (E.shared.2.2.2.2.2 hT).1 q (.inr hq)
        have hn : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := offR q hm h'.2.1 fun ⟨r, hr, hin⟩ ↦ by
          rcases List.mem_append.mp hr with hr | hr
          · exact h'.2.2.2.1 ⟨r, hr, hin⟩
          · exact E.ro hT q hq ⟨r, hr, hin⟩
        have hmd : (d.get? q).isSome := by rw [w.ro q hq]; exact hm
        exact (keep q hmd (notOwn hn) h'.1 fun hin ↦ hn (hbL q hin)).trans (w.ro q hq)
      rt := x.rt
      tls := tls_frees w.tls hla' (x.frees hla') (fun b' h ↦ List.mem_singleton.mp h ▸ hbl)
        (fun i hi hp h ↦ hlb i hi hp (List.mem_singleton.mp h)) fun i hi q hq hs ↦
        (h.fixed q (.inr ⟨hT, i, hi, hq⟩)).2.2.2.1 (h.low_scr (inRange_le hs (by omega))) }

/-- **`PoolWayNew` survives a free, for any lines `l`** (`PoolWayNew.of_freeW`), no block live at the entry but the `RowSet`'s. -/
theorem PoolWayNew.of_freeL (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ σ2 : RtState} {l : Nat → BitVec 64 × Nat}
    {d d2 : DataMem} {b : BitVec 64 × Nat} (w : PoolWayNew rt C m σ l d) (x : XFree rt S C.F σ d σ2 d2 b) (hbl : b ∈ σ.live)
    (hbL : ∀ q, InRange b.1 b.2 q → Loose C.σ C.T C.lines C.regs m.dmem q)
    (hne : ∀ b0 ∈ C.σ.live, b0 ∉ C.sfBlks → b0 ≠ b)
    (hlb : ∀ i < C.T, 0 < (l i).2 → lineBlock (l i) ≠ b) : PoolWayNew rt C m σ2 l d2 :=
  PoolWayNew.of_freeW h hT w x hbl hbL (fun b0 hb0 _ hnr ↦
    hne b0 hb0 fun hm ↦ hnr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))) hlb

/-- **`PoolWayNew` survives a free** (`PoolWayNew.of_freeL` for the entry's lines `C.lines`: a worker's line is a block live at the
entry, none of the `RowSet`'s, so not `b`). -/
theorem PoolWayNew.of_freeG (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ σ2 : RtState} {d d2 : DataMem}
    {b : BitVec 64 × Nat} (w : PoolWayNew rt C m σ C.lines d) (x : XFree rt S C.F σ d σ2 d2 b) (hbl : b ∈ σ.live)
    (hbL : ∀ q, InRange b.1 b.2 q → Loose C.σ C.T C.lines C.regs m.dmem q)
    (hne : ∀ b0 ∈ C.σ.live, b0 ∉ C.sfBlks → b0 ≠ b) : PoolWayNew rt C m σ2 C.lines d2 := by
  refine PoolWayNew.of_freeL h hT w x hbl hbL hne fun i hi hp e ↦ ?_
  exact hne _ (((h.scratch hT) i hi).2.1 hp) (fun hm ↦ h.linesB hT i hi (List.mem_append_left _ hm)) e

/-- **`PoolWayNew` survives a free** (`XFree`, the frame at `C.F`, a stack of `S` bytes) of a block `b` live at the call and made of
bytes that the runtime owned at the entry, that were unmapped there or that were the `XOR` table's old chunks' buffer's. -/
theorem PoolWayNew.of_free (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ σ2 : RtState} {d d2 : DataMem}
    {b : BitVec 64 × Nat} (w : PoolWayNew rt C m σ C.lines d) (x : XFree rt S C.F σ d σ2 d2 b) (hbl : b ∈ σ.live)
    (hb : ∀ q, InRange b.1 b.2 q → C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q) :
    PoolWayNew rt C m σ2 C.lines d2 := by
  have hla := h.la
  refine PoolWayNew.of_freeG h hT w x hbl (fun q hq ↦ ?_) fun b0 hb0 hn e ↦ ?_
  · rcases hb q hq with h1 | h1 | ⟨b', hb', hin⟩
    · exact .inl (.inl h1)
    · exact .inl (.inr (.inl h1))
    · exact .inr ⟨b', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (CallG.mem_sfBlks (CallG.buf_sfBlk hb')))), hin⟩
  · subst e
    have hpos : 0 < b0.2 := (hla.2.2 _ hb0).2.2.2.2.1
    have hq : InRange b0.1 b0.2 b0.1 := by unfold InRange; simp; omega
    rcases hb _ hq with h1 | h1 | ⟨b', hb', hin'⟩
    · exact (InLive.not_own hla ⟨b0, hb0, hq⟩) h1
    · exact isSome_not_isNone (InLive.mapped hla ⟨b0, hb0, hq⟩) h1
    · have hb's := CallG.mem_sfBlks (CallG.buf_sfBlk hb')
      exact inRange_live_apart hla hb0 (h.blk_live (List.mem_append_left _ hb's)) (fun e ↦ hn (e ▸ hb's)) hq hin'

end

end

#guard_axioms PoolWayNew.of_freeW
#guard_axioms PoolWayNew.of_freeL
#guard_axioms PoolWayNew.of_freeG
#guard_axioms PoolWayNew.of_free

end ProverX64V3Clmul.Trace.Append.Body
