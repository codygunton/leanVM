module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.Out
public import ProverX64V3Clmul.Trace.Append.Body.MulLoop
public import ProverX64V3Clmul.Trace.Append.Body.TblEnt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.MulLoop

/-!
# The `MUL` table's tasks, after the `XOR` table's inline dispatch (x86-64)

At `.LBB507_105` (`mulTSeg` directive 0, `AtXDropped`), `RowSet::append` resets the tasks' `Vec` (`F + 56` to `F + 72`: `0`, `8`,
`0`), stores the `MUL` table's length (the `RowSet`'s word at `+ 56`) at `F + 16` as `end`, and tests the parts' count at `F + 152`:
with none, to the tasks' end (`TEnd .mul`, directive 56), else to part `0`'s head (`TOut .mul`, directive 17), R14 the parts'
array, RAX the tasks' pointer `8`, RBP `0` (`append_mulStart`: `tbl_entry` at `mul_entCode`, `TblEnt.lean`). From there
`part_loop` with `mul_loopCode` runs the `MUL` table's tasks' loop to its end or a stop (`append_mulTasks`).

`TOut` and `TEnd` are taken against the machine at `.LBB507_105` (`m0`, the runtime at `σL`): the loop's kept bytes are the `MUL`
table's parts' words (`PartsBytes`), none in no live block, no block kept live. `THyp` holds there: the parts' words are the
entry's (`XHead.safeKeep`: a byte that the entry mapped, not the runtime's, off the stack, none of the `XOR` table's `RowSet` words,
old buffer or old chunks, not `IN_TASK`, is as at the entry after the `XOR` table's dispatch and its frees).

`MulStart` also carries the `MUL` table's `RowSet` words (as at the entry), `MulGap` (what the table's resize needs at
`.LBB507_105`, `mulGap_of`: from the `XOR` table's head's `EntrySince`, the two frees, the freed blocks' freshness and
`XHead.safeKeep`) and, with two threads or more, `PoolWayNew` at `.LBB507_105`; `MulEnd` carries `MulGap` and `PoolWayNew` at the loop's
end (`PoolWayNew.of_loop`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The bytes the `MUL` table's resize keeps**: its resize's (`Krd .mul`: the fixed bytes but the `RowSet` words of the `XOR`
and `MUL` tables) but `IN_TASK`, which the `XOR` table's publication writes. -/
def mulKr [Kraken.Labels] (C : CallG) (m : MachineData) (q : BitVec 64) : Prop :=
  (C.ghost m.dmem).Krd .mul q ∧ ¬ InRange C.it 1 q

/-- **What the `MUL` table's resize needs at `.LBB507_105`** (the machine `m0`, the runtime `σL`) and `MulStart` does not
carry, against the entry `m`, the bytes `K` that the resize keeps; and the parts' blocks, live at `σL`, their bytes as at the
entry (what the `MUL` table's job reads of the parts); and what the tables before have left (`OutAtOff`): the entry's saved registers
and return address, the bytes that the call does not touch, and those tables finished. -/
structure TabGap [Kraken.Labels] (t : Tbl) (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState)
    (K : BitVec 64 → Prop) : Prop where
  hdrOff : ∀ q, C.Hdr t q → ¬ σL.own q ∧ ¬ InLive σL q
  buf : ∀ q, InRegions ((C.hc0 t).block 24) q → m0.dmem.get? q = m.dmem.get? q ∧ ¬ σL.own q
  bufLive : ∀ b ∈ (C.hc0 t).block 24, b ∈ σL.live
  chunks : ∀ c < C.c0 t, (C.cp0 t c, t.cb) ∈ σL.live
  chunksM : ∀ c < C.c0 t, ∀ q, InRange (C.cp0 t c) t.cb q → m0.dmem.get? q = m.dmem.get? q
  keep : ∀ q, K q → m0.dmem.get? q = m.dmem.get? q ∧ (m.dmem.get? q).isSome ∧ ¬ σL.own q ∧ ¬ InLive σL q
  keepLow : ∀ q, K q → ¬ low C.F S q
  keepHdr : ∀ q, K q → ¬ hdr (C.sf + BitVec.ofNat 64 t.H) q
  parts : ∀ b ∈ C.Bp, b ∈ σL.live ∧ ∀ q, InRange b.1 b.2 q → m0.dmem.get? q = m.dmem.get? q
  itOff : ¬ InLive σL C.it
  later : ∀ t' : Tbl, t.idx < t'.idx → ∀ b ∈ C.sfBlk t', b ∈ σL.live ∧
    ∀ q, InRange b.1 b.2 q → m0.dmem.get? q = m.dmem.get? q
  saved : OutAtOff t.idx S C m σL m0.dmem

/-- `TabGap` for the `MUL` table. -/
abbrev MulGap [Kraken.Labels] (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState) (K : BitVec 64 → Prop) : Prop :=
  TabGap .mul S C m m0 σL K

/-- **The workers' lines `l` are none of the blocks of the tables from `t` on**, for `C`'s threads: what the resize of table
`t` and later ones need of the lines that `PoolWayNew` holds at (`C.lines` at the entry, `linesOff_entry`; the pool's returned lines
after an earlier table's dispatch, which may reuse that table's freed blocks, `XHead.linesOff`). -/
def LinesOff (C : CallG) (l : Nat → BitVec 64 × Nat) (t : Tbl) : Prop :=
  ∀ i < C.T, 0 < (l i).2 → (∀ t', t.idx ≤ t'.idx → lineBlock (l i) ∉ C.sfBlk t') ∧ lineBlock (l i) ∉ C.Bp

section
variable [Host]

/-- The `MUL` table's loop's ghosts: its kept bytes, its parts' words. -/
abbrev mulK (C : CallG) : BitVec 64 → Prop := PartsBytes Tbl.mul.H (C.Q .mul)

/-- **The `MUL` table's tasks' loop's start**, at `TOut .mul` part `0` or `TEnd .mul` with no part, against the machine `m0` at
`.LBB507_105` and the runtime `σL` there: `THyp` at `m0`; the `MUL` table's `RowSet` words as at the entry `m`; the frame's word at
`F + 8`, `IN_TASK`'s address, at `m0`; what the table's resize needs at `m0` and `σL` (`MulGap`, its kept bytes `mulKr`); with two
threads or more, `PoolWayNew` at `m0` for the workers' lines `l`, none of them the `RowSet`'s blocks. `MulStartAt`: at the given
`m0`, `σL` and `l`; `MulStart`: the entry's lines `C.lines`. -/
def MulStartAt (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) :
    Prop :=
    THyp Tbl.mul.H S m0 C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) ∧
    (TOut .mul (K0 + b129Offset) rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) C.it C.sf 0 st ∨
      TEnd .mul (K0 + b129Offset) rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) C.it C.sf st) ∧
    (∀ q, C.Hdr .mul q → m0.dmem.get? q = m.dmem.get? q) ∧ WordAt m0.dmem (slot C.F 8) 8 C.it.toNat ∧
    MulGap S C m m0 σL (mulKr C m) ∧ (2 ≤ C.T → PoolWayNew rt C m σL l m0.dmem ∧ LinesOff C l .mul)

@[inherit_doc MulStartAt]
def MulStart (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ (m0 : MachineData) (σL : RtState), MulStartAt K0 rt S C m m0 σL C.lines st

/-- **The `MUL` table's tasks' loop's end** (`TEnd .mul`), as `MulStart` says it from `m0`, `MulGap` at `m0` and `σL`; with two
threads or more, `PoolWayNew` at the machine's memory for the lines `l`. `MulEndAt`: at the given `m0`, `σL` and `l`. -/
def MulEndAt (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) :
    Prop :=
    THyp Tbl.mul.H S m0 C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) ∧
    TEnd .mul (K0 + b129Offset) rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) C.it C.sf st ∧
    (∀ q, C.Hdr .mul q → m0.dmem.get? q = m.dmem.get? q) ∧ MulGap S C m m0 σL (mulKr C m) ∧
    (2 ≤ C.T → ∃ σ, PoolWayNew rt C m σ l st.data.dmem)

@[inherit_doc MulEndAt]
def MulEnd (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ (m0 : MachineData) (σL : RtState), MulEndAt K0 rt S C m m0 σL C.lines st

end

end

set_option Elab.async false


public section

/-! ## Arithmetic -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- The call's stack at the entry is the frame and the stack below it (`low`) and the frame up to the return address. -/
theorem AppendCallPre.scr_split (h : AppendCallPre rt S Sw Sd C m) {q : BitVec 64} (hq : scratchRet m (S + 224) q) :
    low C.F S q ∨ InRange (C.F - 8#64) 232 q := by
  have hF := h.frameFit
  have hlo := h.frameLo
  have hhi := h.frameHi
  have hlb := hF.lowBase
  have hfb := hF.fb
  have hs : (slot C.F 216).toNat = C.F.toNat + 216 := by unfold slot; exact toNat_add_ofNat _ _ (by omega)
  have hb : (slot C.F 216 - BitVec.ofNat 64 (S + 224)).toNat = C.F.toNat - (S + 8) := by
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    omega
  unfold scratchRet at hq
  rw [show rspOf m = slot C.F 216 from h.rsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb]; omega), hb] at hq
  by_cases hl : q.toNat < C.F.toNat - (S + 8) + (S + 176)
  · left
    show InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 176) q
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hlb]; omega), hlb]
    omega
  · right
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfb]; omega), hfb]
    omega

end

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- The entry's lines are none of the `RowSet`'s blocks. -/
theorem linesOff_entry (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {t : Tbl} : LinesOff C C.lines t :=
  fun i hi _ ↦ ⟨fun _ _ hm ↦ h.linesB hT i hi (List.mem_append_left _ (CallG.mem_sfBlks hm)),
    fun hm ↦ h.linesB hT i hi (List.mem_append_right _ hm)⟩

omit [Kraken.Labels] in
/-- Lines off the tables from `t` on are not the old buffer of such a table. -/
theorem LinesOff.buf {l : Nat → BitVec 64 × Nat} {t t' : Tbl} (hl : LinesOff C l t) (ht : t.idx ≤ t'.idx) {i : Nat}
    (hi : i < C.T) (hp : 0 < (l i).2) {b : BitVec 64 × Nat} (hb : b ∈ (C.hc0 t').block 24) : lineBlock (l i) ≠ b :=
  fun e ↦ (hl i hi hp).1 t' ht (e ▸ CallG.buf_sfBlk hb)

/-- **`PoolWayNew` survives a tasks' loop** (`LoopRt`) whose start is the machine `m0` with `PoolWayNew` at the runtime `σL`, for any
lines `ln`. -/
theorem PoolWayNew.of_loop (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σL σ : RtState} {m0 : MachineData}
    {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {hv : VecHdr} {d : DataMem} {ln : Nat → BitVec 64 × Nat}
    (w : PoolWayNew rt C m σL ln m0.dmem) (l : LoopRt rt S m0 σL m0.dmem C.F K Z B σ hv d) :
    PoolWayNew rt C m σ ln d := by
  have E := h.entry hT .xor
  have hla := h.la
  have hla0 : LiveApart σL m0.dmem := w.rt.2.1
  have since := w.since
  have notOwn : ∀ {q}, ¬ Loose C.σ C.T C.lines C.regs m.dmem q → ¬ σL.own q := fun hn ho ↦ hn (since.own _ ho)
  -- The bytes the loop keeps: mapped at its start, not the runtime's there, off the frame and the stack below it.
  have keep : ∀ q, (m0.dmem.get? q).isSome → ¬ σL.own q → ¬ scratchRet m (S + 224) q → d.get? q = m0.dmem.get? q :=
    fun q hm ho hr ↦ l.same q fun h' ↦ by
      rcases h' with h' | h' | h'
      · exact hr (h.low_scr h')
      · exact ho h'
      · exact isSome_not_isNone hm h'
  have offR : ∀ q, (m.dmem.get? q).isSome → ¬ C.σ.own q →
      ¬ InRegions ((⟨C.tbs, C.off, C.lines⟩ : ProverAsm.Statement.Commit.X64.Scratches).regions C.T ++ C.regs) q →
      ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
    rintro q hm ho hn ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨r, hr, hin⟩)
    · exact ho h1
    · exact isSome_not_isNone hm h1
    · exact hn ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact hn ⟨r, List.mem_append_right _ hr, hin⟩
  have pool : ∀ q, PoolMem C.p C.wp C.T m.dmem q → d.get? q = m0.dmem.get? q := fun q hq ↦ by
    have h' := E.shared.2.2.2.1 q (.inl (.inl hq))
    have hm := (h.pool hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    have hn := offR q hm h'.2.1 h'.2.2.2
    exact keep q (since.kept q hn hm) (notOwn hn) h'.1
  -- A worker's `WORKER_ID`: of the pool's threads' bytes, as the pool's.
  have ids : ∀ q, IdMem C.T σL.tls q → d.get? q = m0.dmem.get? q := fun q ⟨i, _, hi, hx⟩ ↦ by
    rw [since.threads.1, (E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
    have h' := E.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hx⟩))
    have hm := E.poolBytes_mapped hT (.inr (.inl ⟨i, hi, .inr hx⟩))
    have hn := offR q hm h'.2.1 h'.2.2.2
    exact keep q (since.kept q hn hm) (notOwn hn) h'.1
  have inPool : ∀ {o}, o + 8 ≤ poolBytes → ∀ i < 8, PoolMem C.p C.wp C.T m.dmem (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ ⟨hT, .inl (BarFix.sub (inRange_ofLt hi) ho (by decide))⟩
  have lineL : ∀ i < C.T, 0 < (C.lines i).2 → lineBlock (C.lines i) ∈ C.σ.live := fun i hi hp ↦
    ((h.scratch hT) i hi).2.1 hp
  exact
    { since := CallSince.trans since
        (CallSince.of_agree (fun q hn hm ↦ l.kept q (fun ho ↦ hn (.inl (.inl ho))) hm)
          (fun q hq ↦ (l.ownL q hq).elim (fun h1 ↦ .inl (.inl h1)) fun h1 ↦ .inl (.inr (.inl h1)))
          (fun w hw _ h' ↦ .inl (.inr (.inr ⟨w, hw, h'⟩))) l.threads (PoolAt.array (h.pool hT).pool).2
          (fun q hq ↦ pool q ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide)
            (by decide))) fun hq ↦ .inr (.inl hq)⟩) ids)
      live := fun b0 hb0 hnl hnr ↦ l.liveL b0 (w.live b0 hb0 hnl hnr)
      new := fun b hb hn q hq ↦ by
        by_cases hb' : b ∈ σL.live
        · exact w.new b hb' hn q hq
        · exact since.loose (.inl ((l.growL b hb hb' q hq).imp_right .inl))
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
            exact h3 ⟨_, lineL i hi hp, h5⟩
          · rcases List.mem_cons.mp hr with rfl | hr
            · obtain ⟨tb, htb⟩ := rows_hdr h.sfNw hin
              exact h.noHdr hF tb htb
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hit hin
            · exact h3 ⟨r, h.blk_live hr, hin⟩
        have hmd : (m0.dmem.get? q).isSome := by rw [w.stat q hq]; exact h1
        exact (keep q hmd (notOwn hn) h4).trans (w.stat q hq)
      ro := fun q hq ↦ by
        have h' := E.shared.2.2.2.2.1 hT q hq
        have hm := (E.shared.2.2.2.2.2 hT).1 q (.inr hq)
        have hn : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := offR q hm h'.2.1 fun ⟨r, hr, hin⟩ ↦ by
          rcases List.mem_append.mp hr with hr | hr
          · exact h'.2.2.2.1 ⟨r, hr, hin⟩
          · exact E.ro hT q hq ⟨r, hr, hin⟩
        have hmd : (m0.dmem.get? q).isSome := by rw [w.ro q hq]; exact hm
        exact (keep q hmd (notOwn hn) h'.1).trans (w.ro q hq)
      rt := l.rt
      tls := fun i hi ↦ by
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := w.tls i hi
        have cellM : ∀ q, InRange (scratchCell (C.tbs i) C.off) scratchCellBytes q → (m0.dmem.get? q).isSome := fun q hq ↦ by
          have := t1.2.2.2.2.2.2.2.2.1 (q - scratchCell (C.tbs i) C.off).toNat hq
          rwa [addr_of_sub'] at this
        -- A byte of a block live at `σ` but not at `σL` was the runtime's or unmapped at the loop's start.
        have notNew : ∀ q, (m0.dmem.get? q).isSome → ¬ σL.own q → (∀ b ∈ σL.live, ¬ InRange b.1 b.2 q) →
            ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun q hm ho hl b hb hin ↦ by
          by_cases hb' : b ∈ σL.live
          · exact hl b hb' hin
          · exact (l.growL b hb hb' q hin).elim ho (isSome_not_isNone hm)
        refine ⟨LocalJob.scratchAt_congr t1 (fun q hq ↦ ?_) fun j hj ↦ ?_, fun hp ↦ l.liveL _ (t2 hp), t3,
          fun q hq ↦ ⟨fun ho ↦ ?_, (t4 q hq).2⟩, by rw [l.threads.1]; exact t5, fun q hq ↦ ⟨?_, fun ho ↦ ?_, (t6 q hq).2.2⟩,
          fun q hq ↦ ?_⟩
        · obtain ⟨-, -, -, h4, -⟩ := h.fixed q (.inr ⟨hT, i, hi, hq⟩)
          exact keep q (cellM q hq) (t4 q hq).1 h4
        · have hp : 0 < (ln i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0] at hj
            simp at hj
          have hl := t2 hp
          have hin : InRange (lineBlock (ln i)).1 (lineBlock (ln i)).2 ((ln i).1 + BitVec.ofNat 64 j) := by
            rw [show (lineBlock (ln i)).1 = (ln i).1 from rfl]
            exact inRange_off0 hj (by have := (hla0.2.2 _ hl).2.2.2.1; omega)
          exact l.kept _ (InLive.not_own hla0 ⟨_, hl, hin⟩) (t1.2.2.2.2.2.2.2.1 j hj)
        · exact (l.ownL q ho).elim (t4 q hq).1 (isSome_not_isNone (cellM q hq))
        · exact l.kept q (t6 q hq).2.1 (t6 q hq).1
        · exact (l.ownL q ho).elim (t6 q hq).2.1 (isSome_not_isNone (t6 q hq).1)
        · rcases hq with hq | hq
          · exact notNew q (cellM q hq) (t4 q hq).1 (t7 q (.inl hq))
          · exact notNew q (t6 q hq).1 (t6 q hq).2.1 (t7 q (.inr hq)) }

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {m0 : MachineData}

/-- **A byte the `XOR` table's dispatch and its frees keep**: mapped at the entry, not the runtime's there, off the call's stack,
none of the `XOR` table's `RowSet` words, old buffer or old chunks, not `IN_TASK`. -/
structure XSafe (S : Nat) (C : CallG) (m : MachineData) (q : BitVec 64) : Prop where
  mapped : (m.dmem.get? q).isSome
  notOwn : ¬ C.σ.own q
  notScr : ¬ scratchRet m (S + 224) q
  notHdr : ¬ C.Hdr .xor q
  notBuf : ¬ InRegions ((C.hc0 .xor).block 24) q
  notChunk : ∀ c < C.c0 .xor, ¬ InRange (C.cp0 .xor c) Tbl.xor.cb q
  notIt : ¬ InRange C.it 1 q

/-- **A byte the `XOR` table's dispatch and its frees do not write**: as `XSafe`, but off the frame's words and the stack below
them (`low`) only. A safe byte (`XSafe.off`), and a saved register's (`xoff_upper`). -/
structure XOff (S : Nat) (C : CallG) (m : MachineData) (q : BitVec 64) : Prop where
  mapped : (m.dmem.get? q).isSome
  notOwn : ¬ C.σ.own q
  notLow : ¬ low C.F S q
  notHdr : ¬ C.Hdr .xor q
  notBuf : ¬ InRegions ((C.hc0 .xor).block 24) q
  notChunk : ∀ c < C.c0 .xor, ¬ InRange (C.cp0 .xor c) Tbl.xor.cb q
  notIt : ¬ InRange C.it 1 q

theorem XSafe.off (h : AppendCallPre rt S Sw Sd C m) {q : BitVec 64} (hq : XSafe S C m q) : XOff S C m q :=
  ⟨hq.mapped, hq.notOwn, fun hl ↦ hq.notScr (h.low_scr hl), hq.notHdr, hq.notBuf, hq.notChunk, hq.notIt⟩

/-- A byte of the saved registers: the call's stack, so data memory, not the runtime's and in no block live at the entry. -/
theorem xoff_upper (h : AppendCallPre rt S Sw Sd C m) {q : BitVec 64} (hq : upper C.F q) : XOff S C m q := by
  have hs := h.upper_scr hq
  obtain ⟨hlo, hH, hit⟩ := upper_off h hq
  exact ⟨BarFix.mapped h.pre.1.2.2 hs, h.pre.2.2.2.1 q hs, hlo, hH .xor,
    fun ⟨b, hb, hin⟩ ↦ h.stackLive q hs ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩,
    fun c hc hin ↦ h.stackLive q hs ⟨_, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (List.mem_append_right _
      (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))), hin⟩, hit⟩

/-- **A byte not written, at the frees' end** (`AtXDropped`'s parts): as at the head's memory `m0`, mapped, not the runtime's. -/
theorem XHead.offKeep (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0)
    {d95 dE d1 dF : DataMem} {σ1 σF : RtState} (hk : Kept m0.dmem d95)
    (hm : MemAt (xSpillM C.F m0) 16 (doneTo .drow (xLayout C hv dp cp) 0 ((C.Q .xor).idx (C.Q .xor).P 0) 0 m0.dmem) d95)
    (hk2 : Kept d95 dE)
    (hs2 : SameOutside d95 dE (fun q ↦ InRange C.it 1 q ∨ InRange (C.sf + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, C.start .xor / 16384 ≤ c ∧ c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ∧
        InRange (centry hc.ptr c + 16#64) 8 q))
    (hdst : (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) = 0 ∧ σ1 = σ' ∧ d1 = dE) ∨
      (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≠ 0 ∧
        XFree rt S C.F σ' dE σ1 d1 (dp, 8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0))))
    (htask : (hv.cap.toNat = 0 ∧ σF = σ1 ∧ dF = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF dF (hv.ptr, 32 * hv.cap.toNat)))
    {q : BitVec 64} (hq : XOff S C m q) :
    dF.get? q = m0.dmem.get? q ∧ (dF.get? q).isSome ∧ ¬ σF.own q := by
  have hE : EntrySince rt S C .xor m σ' m0.dmem :=
    ((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt
  have hla : LiveApart σ' m0.dmem := r.rs.rt.2.1
  have hlaE := h.la
  obtain ⟨hkE, hsE, -⟩ := r.endW h hk hm hk2 hs2
  -- A fresh byte (the runtime's at the entry, unmapped there or the old buffer's) is not `q`.
  have notFresh : ¬ (C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q) := fun h' ↦
    h'.elim hq.notOwn fun h' ↦ h'.elim (isSome_not_isNone hq.mapped) hq.notBuf
  have hmap0 : (m0.dmem.get? q).isSome := hE.kept q (fun h' ↦ h'.elim hq.notOwn hq.notBuf) hq.mapped
  have hown' : ¬ σ'.own q := fun ho ↦ notFresh (hE.own q ho)
  -- `q` is in no chunk of the `XOR` table that the run writes, nor in its chunks' buffer.
  have notChunk : ∀ c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0), ¬ InRange (cp c) Tbl.xor.cb q := by
    intro c hcN hin
    by_cases hc0 : c < C.c0 .xor
    · have e : cp c = C.cp0 .xor c := r.rsz.old c hc0
      exact hq.notChunk c hc0 (by rw [← e]; exact hin)
    · by_cases hL : InLive σT q
      · exact hq.notBuf (r.rsz.new c (Nat.le_of_not_lt hc0) hcN q hin hL)
      · have hnb : (cp c, Tbl.xor.cb) ∉ σT.live := fun hm' ↦ hL ⟨_, hm', hin⟩
        exact notFresh (r.loop.fresh_entry (r.rsz.growR _ (r.rsz.chunks c hcN) hnb q hin))
  have notBufN : ¬ InRegions (hc.block 24) q := fun ⟨b, hb, hin⟩ ↦ by
    by_cases hL : InLive σT q
    · by_cases hob : InRegions ((C.hc0 .xor).block 24) q
      · exact hq.notBuf hob
      · exact (r.rsz.fixed q hL hob).2.1 ⟨b, hb, hin⟩
    · have hnb : b ∉ σT.live := fun hm' ↦ hL ⟨_, hm', hin⟩
      exact notFresh (r.loop.fresh_entry (r.rsz.growR _ (r.rsz.live _ hb).1 hnb q hin))
  have hE' : dE.get? q = m0.dmem.get? q := hsE q fun hw ↦ by
    rcases hw with hw | hw | hw | hw | ⟨c, -, hcN, hw⟩
    · exact hq.notLow (slot_range_low h.frameFit (by omega) hw)
    · refine hw fun i _ hi0 hr0 ↦ ?_
      have hi : i < (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0) := hi0
      have hr : rowReg .drow cp i q := hr0
      have hposn := (C.Q .xor).tpos_idx0 (C.start .xor) _ (Nat.le_refl _)
      have hcN : i / 16384 < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) := by
        rw [hposn] at hi
        unfold chunksOf
        omega
      have hl : (cp (i / 16384), RowKind.drow.size * 16384) ∈ σ'.live := by
        rw [r.call.live, show RowKind.drow.size * 16384 = Tbl.xor.cb from rfl]
        exact r.rsz.chunks _ hcN
      exact notChunk _ hcN (inBlock_inRange (row_inBlock .drow cp i (hla.2.2 _ hl).2.1) (hla.2.2 _ hl).2.1 hr)
    · exact hq.notIt hw
    · refine hq.notHdr ?_
      rw [← addr_of_sub' (C.sf + BitVec.ofNat 64 24) q]
      have hj : (q - (C.sf + BitVec.ofNat 64 24)).toNat < 8 := hw
      unfold CallG.Hdr
      rw [xorHb, add_ofNat_add_ofNat]
      exact inRange_off0 (by omega) (by decide)
    · have hcap : chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≤ hc.cap.toNat := r.rsz.capC
      have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hcap; simp at hcap; omega
      have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      have hb : (hc.ptr, 24 * hc.cap.toNat) ∈ σ'.live := by rw [r.call.live]; exact (r.rsz.live _ hmem).1
      have h63 : 24 * hc.cap.toNat < 2 ^ 63 := Nat.lt_trans (hla.2.2 _ hb).2.2.2.1 (by decide)
      refine notBufN ⟨_, hmem, ?_⟩
      obtain ⟨j, hj, rfl⟩ : ∃ j, j < 8 ∧ q = centry hc.ptr c + 16#64 + BitVec.ofNat 64 j :=
        ⟨_, hw, (addr_of_sub' _ q).symm⟩
      unfold centry
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
      exact inRange_off0 (by omega) (by omega)
  have hmapE : (dE.get? q).isSome := by rw [hE']; exact hmap0
  have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun hs ↦ hq.notLow (inRange_le hs (by omega))
  -- Through the frees.
  obtain ⟨e1, m1, o1⟩ : d1.get? q = dE.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q := by
    rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x⟩
    · exact ⟨rfl, hmapE, hown'⟩
    · exact x.keepAt hmapE hown' stk fun hin ↦ notFresh (r.loop.fresh_entry (r.dst.fresh q hin))
  have hc0' : ∀ hin : InRange hv.ptr (32 * hv.cap.toNat) q, False := fun hin ↦ by
    have hcap : hv.cap ≠ 0 := fun e ↦ by rw [e] at hin; unfold InRange at hin; simp at hin
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]
    exact notFresh ((r.loop.freshT q ⟨_, hmem, hin⟩).elim .inl fun h' ↦ .inr (.inl h'))
  obtain ⟨e2, m2, o2⟩ : dF.get? q = d1.get? q ∧ (dF.get? q).isSome ∧ ¬ σF.own q := by
    rcases htask with ⟨-, rfl, rfl⟩ | ⟨-, x⟩
    · exact ⟨rfl, m1, o1⟩
    · exact x.keepAt m1 o1 stk hc0'
  exact ⟨e2.trans (e1.trans hE'), m2, o2⟩

/-- **A safe byte at the frees' end** (`XHead.offKeep`): as at the entry, mapped, not the runtime's. -/
theorem XHead.safeKeep (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0)
    {dF : DataMem} {σF : RtState} {q : BitVec 64} (hq : XSafe S C m q)
    (ho : dF.get? q = m0.dmem.get? q ∧ (dF.get? q).isSome ∧ ¬ σF.own q) :
    dF.get? q = m.dmem.get? q ∧ (dF.get? q).isSome ∧ ¬ σF.own q :=
  ⟨ho.1.trans ((((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt).same q
    hq.mapped hq.notOwn hq.notScr hq.notHdr hq.notBuf hq.notIt), ho.2⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `MUL` table's parts' words are safe** for the `XOR` table's dispatch and its frees (`XSafe`). -/
theorem xsafe_parts (hP : AppendCallPre rt S Sw Sd C m) {q : BitVec 64} (hq : PartsBytes Tbl.mul.H (C.Q .mul) q) :
    XSafe S C m q := by
  have hA := append_call_pre hP
  have hFP : C.FP .mul q := .inl hq
  have hKd : (C.ghost m.dmem).Kd .xor q := ⟨.mul, by decide, hA.fpK .mul q hFP⟩
  have hk' := hA.pro.keep q hKd
  have hnw := hA.fpWr .xor .mul q (by decide) hFP
  refine ⟨(hA.thyp .xor).keepMapped q hKd, hk'.2, fun hs ↦ ?_, fun h' ↦ hnw (.inl h'), fun h' ↦ hnw (.inr (.inl h')),
    fun c hc hin ↦ hnw (.inr (.inr ⟨c, hc, hin⟩)), hA.fpIt .mul q hFP⟩
  rcases AppendCallPre.scr_split hP hs with h' | h'
  · exact (hA.thyp .xor).keepLow q hKd h'
  · exact hk'.1 h'

/-- **The `MUL` table's `RowSet` words are safe** for the `XOR` table's dispatch and its frees (`XSafe`). -/
theorem xsafe_hdr (hP : AppendCallPre rt S Sw Sd C m) {q : BitVec 64} (hq : C.Hdr .mul q) : XSafe S C m q := by
  have hA := append_call_pre hP
  have hfx := hP.fixed q (.inl (.inl ⟨.mul, .inl hq⟩))
  have hnw := hA.wrApart .mul .xor q (by decide) (.inl hq)
  exact ⟨hfx.1, hfx.2.1, hfx.2.2.2.1, fun h' ↦ hnw (.inl h'), fun h' ↦ hnw (.inr (.inl h')),
    fun c hc hin ↦ hnw (.inr (.inr ⟨c, hc, hin⟩)), (hP.hdrApart .mul q hq).2.2.1⟩

/-! ## The `XOR` table finished -/

section
variable {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
  {m0 : MachineData}

/-- An `Idle` byte is a safe one: the `XOR` table's old buffer and chunks are live at the entry. -/
theorem Idle.safe (h : AppendCallPre rt S Sw Sd C m) {q : BitVec 64} (hq : Idle S C m q) : XSafe S C m q :=
  ⟨hq.mapped, hq.notOwn, hq.notScr, hq.notHdr .xor,
    fun ⟨b, hb, hin⟩ ↦ hq.notLive ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩,
    fun c hc hin ↦ hq.notLive ⟨_, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (List.mem_append_right _
      (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))), hin⟩, hq.notIt⟩

/-- A byte of an `Outside` block is a safe one. -/
theorem Outside.safe (h : AppendCallPre rt S Sw Sd C m) {b : BitVec 64 × Nat} (fb : Outside C b) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : XSafe S C m q := by
  have lk := h.live_ok fb.live hq
  have sf : ∀ b' ∈ C.sfBlk .xor, ¬ InRange b'.1 b'.2 q := fun b' hb' ↦ inRange_live_apart h.la fb.live
    (h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb'))) (fun e ↦ fb.notSf (e ▸ CallG.mem_sfBlks hb')) hq
  exact ⟨lk.2.2, lk.2.1, lk.1, fun hh ↦ (h.fixed q (.inl (.inl ⟨.xor, .inl hh⟩))).2.2.1 ⟨b, fb.live, hq⟩,
    fun ⟨b', hb', hin⟩ ↦ sf b' (CallG.buf_sfBlk hb') hin, fun c hc hin ↦ sf _ (List.mem_append_right _
      (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)) hin,
    fun hi ↦ (h.fixed q (.inl (CallG.fixed_of (.inr (.inr (.inl hi)))))).2.2.1 ⟨b, fb.live, hq⟩⟩

/-- **The `XOR` table's blocks at its head's end**: live, made of bytes the runtime's at the entry, unmapped there or of the table's
old blocks, and none of `dst`'s or the tasks'. -/
theorem XHead.outBlks (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0)
    {b : BitVec 64 × Nat} (hb : b ∈ outBlk .xor C hc cp) : b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q →
      (C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (C.sfBlk .xor) q) ∧
      ¬ InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) q ∧
      ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
  have fr : ∀ {q}, C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q →
      C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (C.sfBlk .xor) q := fun {q} h' ↦
    h'.imp_right (Or.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, CallG.buf_sfBlk hb, hin⟩)
  have bufL : ∀ {q}, InRegions ((C.hc0 .xor).block 24) q → InLive C.σ q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
  have task : ∀ {q}, InRange hv.ptr (32 * hv.cap.toNat) q → InLive σT q ∧ ¬ InLive C.σ q := fun {q} ht ↦
    (r.tasksIn h fun h0 ↦ by rw [h0] at ht; unfold InRange at ht; simp at ht).2.1 q ht
  rw [r.call.live]
  rcases mem_outBlk.mp hb with hb | ⟨c, hcN, rfl⟩
  · refine ⟨(r.rsz.live b hb).1, fun q hq ↦ ⟨?_, fun hd ↦ (r.dst.off q hd).1 ⟨b, hb, hq⟩, fun ht ↦ ?_⟩⟩
    · by_cases hbT : b ∈ σT.live
      · by_cases hob : InRegions ((C.hc0 .xor).block 24) q
        · exact fr (.inr (.inr hob))
        · exact absurd ⟨b, hb, hq⟩ (r.rsz.fixed q ⟨b, hbT, hq⟩ hob).2.1
      · exact fr (r.loop.fresh_entry (r.rsz.growR b (r.rsz.live b hb).1 hbT q hq))
    · exact (r.rsz.fixed q (task ht).1 fun h' ↦ (task ht).2 (bufL h')).2.1 ⟨b, hb, hq⟩
  · have hlv : (cp c, Tbl.xor.cb) ∈ σ.live := r.rsz.chunks c hcN
    by_cases hc0 : c < C.c0 .xor
    · have e : cp c = C.cp0 .xor c := r.rsz.old c hc0
      have hsf : (C.cp0 .xor c, Tbl.xor.cb) ∈ C.sfBlk .xor :=
        List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc0, rfl⟩)
      refine ⟨hlv, fun q hq ↦ ⟨.inr (.inr ⟨_, hsf, e ▸ hq⟩), fun hd ↦ r.dst.noChunk q hd c hcN hq, fun ht ↦
        (task ht).2 ⟨_, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hsf)), e ▸ hq⟩⟩⟩
    · refine ⟨hlv, fun q hq ↦ ⟨?_, fun hd ↦ r.dst.noChunk q hd c hcN hq, fun ht ↦
        (task ht).2 (bufL (r.rsz.new c (Nat.le_of_not_lt hc0) hcN q hq (task ht).1))⟩⟩
      by_cases hL : InLive σT q
      · exact fr (.inr (.inr (r.rsz.new c (Nat.le_of_not_lt hc0) hcN q hq hL)))
      · exact fr (r.loop.fresh_entry (r.rsz.growR _ hlv (fun hm' ↦ hL ⟨_, hm', hq⟩) q hq))

/-- **The `XOR` table's bytes at its head's end**: mapped, not the runtime's, off the frame's words, `IN_TASK`, `dst` and the tasks,
and as at the resize's end. -/
theorem XHead.outOff (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0)
    {q : BitVec 64} (hq : OutB .xor C hc cp q) : (m0.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ low C.F S q ∧ ¬ InRange C.it 1 q ∧
      ¬ InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) q ∧
      ¬ InRange hv.ptr (32 * hv.cap.toNat) q ∧ m0.dmem.get? q = dJ.get? q := by
  have hF : FrameFit S C.F := h.frameFit
  have hE1 : EntrySince rt S C .xor m σ dJ := EntrySince.of_resize h r.start r.loop r.rsz
  have hE : EntrySince rt S C .xor m σ' m0.dmem := (hE1.tls h r.call r.rt2).head h r.kept r.same r.rs.rt
  have bufL : ∀ {q}, InRegions ((C.hc0 .xor).block 24) q → InLive C.σ q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
  -- The head's writes since the resize.
  have same : (dJ.get? q).isSome → ¬ σ.own q → ¬ low C.F S q → ¬ InRange C.it 1 q → m0.dmem.get? q = dJ.get? q :=
    fun hm ho hlo hit ↦ (r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (slot_range_low hF (by omega) h')) hit).trans
      (r.call.same q fun h' ↦ h'.elim (fun h' ↦ hlo (jobW_low hF h')) fun h' ↦ h'.elim (fun h' ↦ hlo (callSt_low hF h'))
        fun h' ↦ h'.elim ho (isSome_not_isNone hm))
  rcases hq.blk with hH | ⟨b, hb, hin⟩
  · have fx := h.fixed q (.inl (.inl ⟨.xor, .inl hH⟩))
    have hlo : ¬ low C.F S q := fun hl ↦ fx.2.2.2.1 (h.low_scr hl)
    have hit := (h.hdrApart .xor q hH).2.2.1
    have nb : ¬ InRegions ((C.hc0 .xor).block 24) q := fun h' ↦ fx.2.2.1 (bufL h')
    have nl : ¬ InLive σ' q := fun ⟨b, hb, hin⟩ ↦ by
      by_cases hb0 : b ∈ C.σ.live
      · exact fx.2.2.1 ⟨b, hb0, hin⟩
      · exact (hE.grow b hb hb0 q hin).elim fx.2.1 fun h' ↦ h'.elim (isSome_not_isNone fx.1) nb
    refine ⟨hE.kept q (fun h' ↦ h'.elim fx.2.1 nb) fx.1, fun ho ↦ (hE.own q ho).elim fx.2.1 fun h' ↦
      h'.elim (isSome_not_isNone fx.1) nb, hlo, hit, fun hd ↦ nl ⟨_, r.dst.live (Nat.pos_of_ne_zero fun h0 ↦ ?_), hd⟩,
      fun ht ↦ nl ⟨_, (r.tasksIn h fun h0 ↦ ?_).1, ht⟩, same (hE1.kept q (fun h' ↦ h'.elim fx.2.1 nb) fx.1)
      (fun ho ↦ (hE1.own q ho).elim fx.2.1 fun h' ↦ h'.elim (isSome_not_isNone fx.1) nb) hlo hit⟩
    · change chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) = 0 at h0
      rw [h0] at hd
      unfold InRange at hd
      omega
    · rw [h0] at ht
      unfold InRange at ht
      omega
  · obtain ⟨hlv, hs⟩ := r.outBlks h hb
    have hL : InLive σ' q := ⟨b, hlv, hin⟩
    have hL1 : InLive σ q := by rw [r.call.live] at hlv; exact ⟨b, hlv, hin⟩
    have la := r.rs.rt.2.1
    have la1 := r.rsz.rs.rt.2.1
    have hlo : ¬ low C.F S q := fun hl ↦ (r.rs.lowOk q hl).2.2 hL
    have hit : ¬ InRange C.it 1 q := fun hi ↦ by
      have fx := h.fixed q (.inl (CallG.fixed_of (.inr (.inr (.inl hi)))))
      by_cases hb0 : b ∈ C.σ.live
      · exact fx.2.2.1 ⟨b, hb0, hin⟩
      · exact (hE.grow b hlv hb0 q hin).elim fx.2.1 fun h' ↦ h'.elim (isSome_not_isNone fx.1) fun h' ↦ fx.2.2.1 (bufL h')
    exact ⟨hL.mapped la, hL.not_own la, hlo, hit, (hs q hin).2.1, (hs q hin).2.2,
      same (hL1.mapped la1) (hL1.not_own la1) hlo hit⟩

/-- **What the `XOR` table holds after its dispatch and frees** (`TabOut`), by either path: `dM` the memory before the rows, which has
the table's bytes as at the head's end; `d1` after them; `stE` after the lengths; `d` with the table's bytes as `stE`. -/
theorem XHead.tabOut (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0)
    {dM d1 d : DataMem} (hM : ∀ q, OutB .xor C hc cp q → dM.get? q = m0.dmem.get? q)
    (hD : ∀ q, OutB .xor C hc cp q →
      d1.get? q = (doneTo .drow (xLayout C hv dp cp) 0 (xLayout C hv dp cp).n 0 dM).get? q)
    {k : Nat} {pp : BitVec 64} {stE : MachineState}
    (hx : XJEnd k C.F C.sf hc.ptr C.it (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) (C.start .xor)
      (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) d1 pp stE)
    (hF : ∀ q, XTab C hc cp q → d.get? q = stE.data.dmem.get? q) : TabOutSep .xor C m hc cp d := by
  obtain ⟨⟨-, -, -, -, -, hs, -, hl, hls⟩, -⟩ := hx
  have hE : EntrySince rt S C .xor m σ' m0.dmem :=
    ((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt
  have keep : ∀ b ∈ C.sfBlk .xor, ∀ q, InRange b.1 b.2 q → dT.get? q = m.dmem.get? q := fun b hb q hq ↦
    (r.loop.keep q ⟨.xor, Nat.le_refl _, .inr (.inl ⟨b, List.mem_append_left _ hb, hq⟩)⟩).1
  have chB : ∀ c < C.c0 .xor, (C.cp0 .xor c, Tbl.xor.cb) ∈ C.sfBlk .xor := fun c hc' ↦
    List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc', rfl⟩)
  have lv : ∀ {b}, b ∈ C.sfBlk .xor → b ∈ C.σ.live := fun hb ↦ h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb))
  refine tabOut_of (X := rszCtx C m σT dT) (hv := hv) (dp := dp) (dM := dM) (d1 := d1) (dE := stE.data.dmem) h rfl rfl rfl rfl
    rfl rfl r.rsz (fun q ⟨b, hb, hq⟩ ↦ keep b (CallG.buf_sfBlk hb) q hq) (fun c hc' q hq ↦
      ⟨⟨_, r.loop.liveL _ (lv (chB c hc')), hq⟩, fun ⟨b, hb, hin⟩ ↦ ?_, keep _ (chB c hc') q hq⟩) (fun q hH ⟨b, hb, hin⟩ ↦ ?_)
    (fun q hq ↦ (r.outOff h hq).2.2.2.1) (fun q hq ↦ (hM q hq).trans (r.outOff h hq).2.2.2.2.2.2) hD
    (by rw [xorHb]; exact hs) (by rw [xorHb]; exact hl) hls fun q hq ↦ hF q (.inr hq)
  · refine inRange_live_apart h.la (lv (chB c hc')) (lv (CallG.buf_sfBlk hb)) (fun e ↦ h.chunkNe .xor c hc' (e.trans ?_)) hq hin
    unfold VecHdr.block at hb
    split at hb
    · exact absurd hb List.not_mem_nil
    · exact List.mem_singleton.mp hb
  · have fx := h.fixed q (.inl (.inl ⟨.xor, .inl hH⟩))
    rw [← r.call.live] at hb
    by_cases hb0 : b ∈ C.σ.live
    · exact fx.2.2.1 ⟨b, hb0, hin⟩
    · exact (hE.grow b hb hb0 q hin).elim fx.2.1 fun h' ↦ h'.elim (isSome_not_isNone fx.1) fun ⟨b', hb', hin'⟩ ↦
        fx.2.2.1 ⟨b', lv (CallG.buf_sfBlk hb'), hin'⟩

end

/-- **`MulGap` at `.LBB507_105`** from the runtime `σ'` before the two frees (`hgrow`: a block live there and not at the entry is
made of bytes the runtime's at the entry, unmapped there or in a block live there; `hlive`: a block of the `RowSet` or the
parts live at the entry, not the `XOR` table's old buffer, is live there; the entry's threads), the two frees (or their no-free cases), the freed
blocks' freshness, the keep of the safe bytes that are fixed or in a block of the `RowSet` or the parts, the saved registers
(`hsv`, `hup`), the bytes that the call does not touch (`hidle`), and the `XOR` table finished: what it holds (`hout`), its words
and its blocks (`hhO`, `hob`), none of them a line (`hln`), and the blocks that the call does not own (`hfk`, `hfl`). -/
theorem mulGap_of (h : AppendCallPre rt S Sw Sd C m) {σ' σ1 σF : RtState} {dE d1 : DataMem} {mF : MachineData}
    {n : Nat} {dp : BitVec 64} {hv : VecHdr}
    (hgrow : ∀ b ∈ σ'.live, b ∉ C.σ.live → ∀ q, InRange b.1 b.2 q →
      C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InLive C.σ q)
    (hlive : ∀ b ∈ C.σ.live, b ∈ C.sfBlks ++ C.Bp ∨ Outside C b → b ∉ (C.hc0 .xor).block 24 → b ∈ σ'.live)
    (hthr : SameThreads C.σ σ')
    (hdst : (n = 0 ∧ σ1 = σ' ∧ d1 = dE) ∨ (n ≠ 0 ∧ XFree rt S C.F σ' dE σ1 d1 (dp, 8 * n)))
    (htask : (hv.cap.toNat = 0 ∧ σF = σ1 ∧ mF.dmem = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF mF.dmem (hv.ptr, 32 * hv.cap.toNat)))
    (hdF : ∀ q, InRange dp (8 * n) q →
      C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q)
    (htF : ∀ q, InRegions (hv.block 32) q → C.σ.own q ∨ (m.dmem.get? q).isNone)
    (hkeep : ∀ q, XSafe S C m q → C.Fixed m.dmem q ∨ InRegions (C.sfBlks ++ C.Bp) q →
      mF.dmem.get? q = m.dmem.get? q ∧ (mF.dmem.get? q).isSome ∧ ¬ σF.own q)
    (hsv : PSaved C.F m mF.dmem) (hup : ∀ q, upper C.F q → (mF.dmem.get? q).isSome ∧ ¬ σF.own q)
    (hidle : ∀ q, Idle S C m q → mF.dmem.get? q = m.dmem.get? q ∧ ¬ σF.own q) {hc : VecHdr} {cp : Nat → BitVec 64}
    (hout : TabOutSep .xor C m hc cp mF.dmem) (hhO : ∀ q, C.Hdr .xor q → ¬ σF.own q)
    (hob : ∀ b ∈ outBlk .xor C hc cp, b ∈ σF.live ∧ ∀ q, InRange b.1 b.2 q →
      C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (C.sfBlk .xor) q)
    (hln : 2 ≤ C.T → ∀ l, TlsScratch σF C.T C.tbs C.off l mF.dmem → ∀ b ∈ outBlk .xor C hc cp, ∀ i < C.T, 0 < (l i).2 →
      lineBlock (l i) ≠ b)
    (hfk : ∀ b, Outside C b → ∀ q, InRange b.1 b.2 q → OffPool C m q → mF.dmem.get? q = m.dmem.get? q)
    (hfl : 2 ≤ C.T → ∀ l, TlsScratch σF C.T C.tbs C.off l mF.dmem → ∀ b, Outside C b → ∀ i < C.T, 0 < (l i).2 →
      lineBlock (l i) ≠ b) :
    MulGap S C m mF σF (mulKr C m) := by
  have hA := append_call_pre h
  -- The `XOR` table's old buffer and chunks: live at the entry.
  have xbufL : ∀ {q}, InRegions ((C.hc0 .xor).block 24) q → InLive C.σ q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
  have xchL : ∀ {q}, ∀ c < C.c0 .xor, InRange (C.cp0 .xor c) Tbl.xor.cb q → InLive C.σ q := fun c hc hin ↦
    ⟨_, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (List.mem_append_right _
      (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))), hin⟩
  -- The frees only take blocks away.
  have sub1 : ∀ b ∈ σ1.live, b ∈ σ'.live := fun b hb ↦ by
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact hb
    · rw [x.live] at hb
      exact List.mem_of_mem_erase hb
  have subF : ∀ b ∈ σF.live, b ∈ σ1.live := fun b hb ↦ by
    rcases htask with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact hb
    · rw [x.live] at hb
      exact List.mem_of_mem_erase hb
  -- A byte mapped at the entry, not the runtime's and in no live block there is in no live block at `σF`.
  have notLiveF : ∀ {q}, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ InLive C.σ q → ¬ InLive σF q :=
    fun {q} hm ho hl ⟨b, hb, hin⟩ ↦ by
      have hb' := sub1 b (subF b hb)
      by_cases hb0 : b ∈ C.σ.live
      · exact hl ⟨b, hb0, hin⟩
      · rcases hgrow b hb' hb0 q hin with h1 | h1 | h1
        · exact ho h1
        · exact isSome_not_isNone hm h1
        · exact hl h1
  -- A block live at the entry, not the `XOR` table's old buffer, with a byte mapped there, not the runtime's and not the old
  -- buffer's, is live at `σF`.
  have liveF' : ∀ {b : BitVec 64 × Nat} {q}, b ∈ C.σ.live → b ∈ C.sfBlks ++ C.Bp ∨ Outside C b → InRange b.1 b.2 q →
      (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ InRegions ((C.hc0 .xor).block 24) q → b ∈ σF.live :=
      fun {b q} hb hbs hin hm ho hx ↦ by
    have h' : b ∈ σ'.live := hlive b hb hbs fun hbx ↦ hx ⟨b, hbx, hin⟩
    have h1 : b ∈ σ1.live := by
      rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
      · exact h'
      · rw [x.live]
        refine (List.mem_erase_of_ne fun e ↦ ?_).mpr h'
        subst e
        rcases hdF q hin with h2 | h2 | h2
        · exact ho h2
        · exact isSome_not_isNone hm h2
        · exact hx h2
    rcases htask with ⟨-, rfl, -⟩ | ⟨h0, x⟩
    · exact h1
    · rw [x.live]
      refine (List.mem_erase_of_ne fun e ↦ ?_).mpr h1
      subst e
      have hc0 : hv.cap ≠ 0 := fun e ↦ h0 (by rw [e]; rfl)
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      rcases htF q ⟨_, hmem, hin⟩ with h2 | h2
      · exact ho h2
      · exact isSome_not_isNone hm h2
  have liveF := fun {b : BitVec 64 × Nat} {q} (hb : b ∈ C.σ.live) (hbs : b ∈ C.sfBlks ++ C.Bp) ↦ liveF' (q := q) hb (.inl hbs)
  have self : ∀ {b : BitVec 64 × Nat}, 0 < b.2 → InRange b.1 b.2 b.1 := fun {b} h0 ↦ by
    show (b.1 - b.1).toNat < b.2
    rw [BitVec.sub_self]
    exact h0
  -- A byte of the `MUL` table's old buffer: safe.
  have bufSafe : ∀ {b : BitVec 64 × Nat} {q}, b ∈ (C.hc0 .mul).block 24 → InRange b.1 b.2 q →
      b ∈ C.σ.live ∧ XSafe S C m q := fun {b q} hb hin ↦ by
    have hbl := h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
    have lk := h.live_ok hbl hin
    have wr := hA.wrApart .mul .xor q (by decide) (.inr (.inl ⟨b, hb, hin⟩))
    exact ⟨hbl, ⟨lk.2.2, lk.2.1, lk.1, fun h' ↦ wr (.inl h'), fun h' ↦ wr (.inr (.inl h')),
      fun c hc h' ↦ wr (.inr (.inr ⟨c, hc, h'⟩)),
      fun hit ↦ (h.fixed q (.inl (CallG.fixed_of (.inr (.inr (.inl hit)))))).2.2.1 ⟨b, hbl, hin⟩⟩⟩
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 Tbl.mul.H) q → C.Hdr .mul q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  -- A byte of a parts' block: safe.
  have partSafe : ∀ {b : BitVec 64 × Nat} {q}, b ∈ C.Bp → InRange b.1 b.2 q → b ∈ C.σ.live ∧ XSafe S C m q :=
    fun {b q} hb hq ↦ by
      have hl0 := (h.live b (List.mem_append_right _ hb)).1
      have hq0 : InLive C.σ q := ⟨b, hl0, hq⟩
      have hsfX : ∀ b' ∈ C.sfBlk .xor, b' ∈ C.sfBlks := fun b' hb' ↦
        List.mem_flatMap.mpr ⟨.xor, by simp [Tbl.all], hb'⟩
      refine ⟨hl0, hq0.mapped hla0, hq0.not_own hla0, fun hs ↦ h.stackLive q hs hq0,
        fun hh ↦ (h.fixed q (.inl (.inl ⟨.xor, .inl hh⟩))).2.2.1 hq0, fun ⟨b', hb', hq'⟩ ↦ ?_, fun c hc hq' ↦ ?_,
        fun hi ↦ (h.fixed q (.inl (.inr (.inr (.inl hi))))).2.2.1 hq0⟩
      · have hmem := hsfX b' (List.mem_append_left _ hb')
        exact inRange_live_apart hla0 hl0 (h.live b' (List.mem_append_left _ hmem)).1
          (fun e ↦ h.bpOther b hb (e ▸ hmem)) hq hq'
      · have hmem := hsfX _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))
        exact inRange_live_apart hla0 hl0 (h.live _ (List.mem_append_left _ hmem)).1
          (fun e ↦ h.bpOther b hb (e ▸ hmem)) hq hq'
  refine ⟨fun q hq ↦ ?_, fun q ⟨b, hb, hin⟩ ↦ ?_, fun b hb ↦ ?_, fun c hc ↦ ?_, fun c hc q hin ↦ ?_, fun q hq ↦ ?_,
    fun q hq hlo ↦ ?_, fun q hq hh ↦ ?_, fun b hb ↦ ?_, ?_, fun t' ht' b hb ↦ ?_,
    .first ⟨hsv, fun q hq ↦ ⟨(hup q hq).1, (hup q hq).2,
      have xo := xoff_upper h hq
      notLiveF xo.mapped xo.notOwn (h.stackLive q (h.upper_scr hq))⟩⟩ (hthr.trans (frees_threads hdst htask))
      (fun q hq ↦ ⟨(hidle q hq).1, (hidle q hq).2, notLiveF hq.mapped hq.notOwn hq.notLive⟩)
      (fun b fb ↦
        have hpos : 0 < b.2 := (hla0.2.2 _ fb.live).2.2.2.2.1
        have xs := fb.safe h (self hpos)
        ⟨liveF' fb.live (.inr fb) (self hpos) xs.mapped xs.notOwn xs.notBuf, hfk b fb, fun hT l hl ↦ hfl hT l hl b fb⟩)
      { out := hout.toTabOut
        bufSep := hout.bufSep
        hdr := fun q hq ↦
          have fx := h.fixed q (.inl (.inl ⟨.xor, .inl hq⟩))
          ⟨hhO q hq, notLiveF fx.1 fx.2.1 fx.2.2.1⟩
        live := fun b hb ↦ (hob b hb).1
        other := fun b hb ↦
          have o := src_other h (hob b hb).2
          ⟨o.1, fun t ht ↦ o.2 t fun e ↦ by subst e; exact absurd ht (by decide)⟩
        loose := fun _ b hb q hq ↦ src_loose ((hob b hb).2 q hq)
        lines := hln }⟩
  · -- The header: safe, fixed.
    have hfx := h.fixed q (.inl (.inl ⟨.mul, .inl hq⟩))
    have hnw := hA.wrApart .mul .xor q (by decide) (.inl hq)
    have xs : XSafe S C m q := ⟨hfx.1, hfx.2.1, hfx.2.2.2.1, fun h' ↦ hnw (.inl h'), fun h' ↦ hnw (.inr (.inl h')),
      fun c hc hin ↦ hnw (.inr (.inr ⟨c, hc, hin⟩)), (h.hdrApart .mul q hq).2.2.1⟩
    exact ⟨(hkeep q xs (.inl (.inl ⟨.mul, .inl hq⟩))).2.2, notLiveF hfx.1 hfx.2.1 hfx.2.2.1⟩
  · obtain ⟨-, xs⟩ := bufSafe hb hin
    have hr : InRegions (C.sfBlks ++ C.Bp) q :=
      ⟨b, List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)), hin⟩
    exact ⟨(hkeep q xs (.inr hr)).1, (hkeep q xs (.inr hr)).2.2⟩
  · have hpos := ((hA.thyp .mul).bKeep b ((hA.rtab .mul).bBuf b hb)).1
    obtain ⟨hbl, xs⟩ := bufSafe hb (self hpos)
    exact liveF hbl (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))) (self hpos) xs.mapped xs.notOwn
      xs.notBuf
  · have hpos := ((hA.thyp .mul).bKeep _ ((hA.rtab .mul).bChunks c hc)).1
    have hin : InRange (C.cp0 .mul c) Tbl.mul.cb (C.cp0 .mul c) := self hpos
    have hbs : (C.cp0 .mul c, Tbl.mul.cb) ∈ C.sfBlks ++ C.Bp := List.mem_append_left _ (CallG.mem_sfBlks
      (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))
    have hbl := h.blk_live hbs
    have lk := h.live_ok hbl hin
    have wr := hA.wrApart .mul .xor _ (by decide) (.inr (.inr ⟨c, hc, hin⟩))
    exact liveF hbl hbs hin lk.2.2 lk.2.1 fun h' ↦ wr (.inr (.inl h'))
  · -- An old chunk's bytes.
    have hbs : (C.cp0 .mul c, Tbl.mul.cb) ∈ C.sfBlks ++ C.Bp := List.mem_append_left _ (CallG.mem_sfBlks
      (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))
    have hbl := h.blk_live hbs
    have lk := h.live_ok hbl hin
    have wr := hA.wrApart .mul .xor q (by decide) (.inr (.inr ⟨c, hc, hin⟩))
    exact (hkeep q ⟨lk.2.2, lk.2.1, lk.1, fun h' ↦ wr (.inl h'), fun h' ↦ wr (.inr (.inl h')),
      fun c' hc' h' ↦ wr (.inr (.inr ⟨c', hc', h'⟩)),
      fun hit ↦ (h.fixed q (.inl (CallG.fixed_of (.inr (.inr (.inl hit)))))).2.2.1 ⟨_, hbl, hin⟩⟩ (.inr ⟨_, hbs, hin⟩)).1
  · -- The kept bytes: fixed, none of the `XOR` table's `RowSet` words, not `IN_TASK`.
    obtain ⟨⟨t, ht, hfx, hnh⟩, hit⟩ := hq
    have fx := h.fixed q (.inl hfx)
    have xs : XSafe S C m q := ⟨fx.1, fx.2.1, fx.2.2.2.1, hnh .xor (Nat.le_trans (by decide) ht),
      fun h' ↦ fx.2.2.1 (xbufL h'), fun c hc h' ↦ fx.2.2.1 (xchL c hc h'), hit⟩
    exact ⟨(hkeep q xs (.inl hfx)).1, fx.1, (hkeep q xs (.inl hfx)).2.2, notLiveF fx.1 fx.2.1 fx.2.2.1⟩
  · obtain ⟨⟨t, -, hfx, -⟩, -⟩ := hq
    exact (h.fixed q (.inl hfx)).2.2.2.1 (h.low_scr hlo)
  · obtain ⟨⟨t, ht, -, hnh⟩, -⟩ := hq
    exact hnh .mul ht (hdr32 hh)
  · -- The parts' blocks: live, their bytes as at the entry.
    have hpos := (h.live b (List.mem_append_right _ hb)).2
    obtain ⟨hbl, xs⟩ := partSafe hb (self hpos)
    exact ⟨liveF hbl (List.mem_append_right _ hb) (self hpos) xs.mapped xs.notOwn xs.notBuf,
      fun q hq ↦ (hkeep q (partSafe hb hq).2 (.inr ⟨b, List.mem_append_right _ hb, hq⟩)).1⟩
  · -- `IN_TASK`: fixed.
    have hii : InRange C.it 1 C.it := by
      show (C.it - C.it).toNat < 1
      rw [BitVec.sub_self]
      decide
    have fx := h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
    exact notLiveF fx.1 fx.2.1 fx.2.2.1
  · -- A later table's blocks: live at the entry, safe (none of the `XOR` table's places), live at `σF`, as at the entry.
    have hsf : b ∈ C.sfBlks := List.mem_flatMap.mpr ⟨t', by cases t' <;> simp [Tbl.all], hb⟩
    have hbl := h.blk_live (List.mem_append_left _ hsf)
    have hne : t' ≠ .xor := fun e ↦ by subst e; simp [Tbl.idx] at ht'
    have wrT : ∀ {q}, InRange b.1 b.2 q → TG.Wr t' C.sf ((C.ghost m.dmem).g t') q := fun {q} hin ↦ by
      rcases List.mem_append.mp hb with hb' | hb'
      · exact .inr (.inl ⟨b, hb', hin⟩)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb'
        exact .inr (.inr ⟨c, List.mem_range.mp hc, hin⟩)
    have bSafe : ∀ {q}, InRange b.1 b.2 q → XSafe S C m q := fun {q} hin ↦ by
      have lk := h.live_ok hbl hin
      have wr := hA.wrApart t' .xor q hne (wrT hin)
      exact ⟨lk.2.2, lk.2.1, lk.1, fun h' ↦ wr (.inl h'), fun h' ↦ wr (.inr (.inl h')),
        fun c hc h' ↦ wr (.inr (.inr ⟨c, hc, h'⟩)),
        fun hit ↦ (h.fixed q (.inl (CallG.fixed_of (.inr (.inr (.inl hit)))))).2.2.1 ⟨b, hbl, hin⟩⟩
    have hpos : 0 < b.2 := (hla0.2.2 _ hbl).2.2.2.2.1
    have xs := bSafe (self hpos)
    exact ⟨liveF hbl (List.mem_append_left _ hsf) (self hpos) xs.mapped xs.notOwn xs.notBuf,
      fun q hq ↦ (hkeep q (bSafe hq) (.inr ⟨b, List.mem_append_left _ hsf, hq⟩)).1⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `MUL` table's tasks' loop's start from `.LBB507_105`** (x86-64), for any way there: the runtime `σF` keeps what the
resize needs (`RsRt`, `MulGap`), not `IN_TASK`; the `MUL` table's parts' words, not the runtime's, and its `RowSet` words as at
the entry; with two threads or more `PoolWayNew` for the lines `l`, none of them a block of the `MUL` table or a later one; the
frame's words. The code resets the tasks' `Vec`, stores the `MUL` table's length as `end` and reaches part `0`'s head or the
tasks' end (`MulStartAt` at the machine `st.data`). No contract is called. -/
theorem mul_start_of (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {σF : RtState}
    {hb : BitVec 64} {l : Nat → BitVec 64 × Nat} (hrF : RsRt rt S m C.F (fun _ ↦ False) hb σF st.data.dmem)
    (hparts : ∀ q, PartsBytes Tbl.mul.H (C.Q .mul) q →
      st.data.dmem.get? q = m.dmem.get? q ∧ (st.data.dmem.get? q).isSome ∧ ¬ σF.own q)
    (hhdr : ∀ q, C.Hdr .mul q → st.data.dmem.get? q = m.dmem.get? q) (gap : MulGap S C m st.data σF (mulKr C m))
    (hitOwn : ¬ σF.own C.it) (hway : 2 ≤ C.T → PoolWayNew rt C m σF l st.data.dmem ∧ LinesOff C l .mul)
    (hwTls : WordAt st.data.dmem (slot C.F 8) 8 C.it.toNat) (hwSf : WordAt st.data.dmem (slot C.F 80) 8 C.sf.toNat)
    (hwPp : WordAt st.data.dmem (slot C.F 88) 8 (C.Q .mul).pp.toNat)
    (hwLast : WordAt st.data.dmem (slot C.F 128) 8 ((C.Q .mul).ent (C.Q .mul).P).toNat)
    (hwP : WordAt st.data.dmem (slot C.F 152) 8 (C.Q .mul).P) (hpc : st.pc = Host.addrOf (K0 + b129Offset))
    (hrsp : reg st.data .rsp = C.F) (hdf : st.data.df = false) (hrbx : reg st.data .rbx = C.sf)
    (hr14 : reg st.data .r14 = (C.Q .xor).pp) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σL, MulStartAt K0 rt S C m st.data σL l st' ∧ ¬ σL.own C.it) st := by
  have hP := h.toAppendCallPre
  have hA := append_call_pre hP
  have hF : FrameFit S C.F := hP.frameFit
  have hdr56 : ∀ i < 8, C.Hdr .mul (C.sf + BitVec.ofNat 64 56 + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold CallG.Hdr
    rw [show C.sf + BitVec.ofNat 64 56 + BitVec.ofNat 64 i = C.sf + BitVec.ofNat 64 Tbl.mul.H + BitVec.ofNat 64 (24 + i) by
      rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat, show Tbl.mul.H + (24 + i) = 56 + i by simp only [Tbl.H, Tbl.idx]; omega]]
    exact inRange_off0 (by omega) (by decide)
  have hlenF : WordAt st.data.dmem (C.sf + BitVec.ofNat 64 56) 8 (C.start .mul) :=
    (hP.len .mul).of_agree fun i hi ↦ hhdr _ (hdr56 i hi)
  -- `THyp` at `.LBB507_105`.
  have hyM := hA.thyp .mul
  have hy : THyp Tbl.mul.H S st.data C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) :=
    ⟨hF, GotApart.mono hP.got fun p hp ↦ inRange_le hp (by omega),
      hyM.parts.of_agree fun q hq ↦ (hparts q hq).1, hyM.fit, fun _ h ↦ h,
      fun q hq ↦ hyM.keepLow q (hyM.keepParts q hq), fun q hq ↦ (hparts q hq).2.1, fun _ h ↦ h.elim,
      fun _ h ↦ absurd h List.not_mem_nil⟩
  refine (tbl_entry (mulTSeg_placed hcode) mul_entCode hP hrF hy (fun q hq ↦ (hparts q hq).2.2) hlenF
    (fun i hi hl ↦ (hP.fixed _ (.inl (.inl ⟨.mul, .inl (hdr56 i hi)⟩))).2.2.2.1 (hP.low_scr hl)) hwTls hwSf hwPp hwLast
    hwP hpc hrsp hdf hrbx hr14 rfl).mono fun _ h' ↦ ⟨σF, ⟨hy, h', hhdr, hwTls, gap, hway⟩, hitOwn⟩

/-- **The `MUL` table's tasks' loop's start** (x86-64): from `.LBB507_105` after the `XOR` table's inline dispatch and frees
(`AtXDropped`), for a call with `AppendCallSite`, the pinned code, placed at `K0`, resets the tasks' `Vec`, stores the `MUL`
table's length as `end` and reaches part `0`'s head (`TOut .mul`) or, with no part, the tasks' end (`TEnd .mul`): `MulStartAt`
at the machine `st.data` there, and a runtime state `σL` that does not own `IN_TASK`. No contract is called. -/
theorem append_mulStart_at (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σL, MulStartAt K0 rt S C m st.data σL C.lines st' ∧ ¬ σL.own C.it) st := by
  have hP := h.toAppendCallPre
  have hA := append_call_pre hP
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, d95, stE, σ1, d1, σF, -, r, hk, hm, hx, hdst, htask, hpc, hrsp,
    hdf, hrbx, hr14, hrtF, htabX⟩ := hs
  have hx' := hx
  obtain ⟨⟨-, -, -, -, hk2, hs2, hitE, -⟩, -⟩ := hx
  have hF : FrameFit S C.F := hP.frameFit
  obtain ⟨hkE, hsE, hW⟩ := r.endW hP hk hm hk2 hs2
  set Cn := chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) with hCn
  -- What the runtime's state keeps at the dispatch's end and after each free.
  have hrE : RsRt rt S m C.F (fun _ ↦ False) (rszCtx C m σT dT).hb σ' stE.data.dmem :=
    ⟨RtAt.of_same r.rs.rt hkE hsE (fun q hq ↦ (hW q hq).2.1)
      (fun l hl i hi hq ↦ (hW _ hq).2.2.1 l hl i hi (by simp [InRange])),
      fun q hq ↦ ⟨hkE q (r.rs.lowOk q hq).1, (r.rs.lowOk q hq).2⟩, fun q hq ↦ ⟨hkE q (r.rs.hdrOk q hq).1, (r.rs.hdrOk q hq).2⟩,
      fun _ h ↦ h.elim⟩
  have hl1 : Cn ≠ 0 → (dp, 8 * Cn) ∈ σ'.live := fun h0 ↦ r.dst.live (Nat.pos_of_ne_zero h0)
  have hr1 : RsRt rt S m C.F (fun _ ↦ False) (rszCtx C m σT dT).hb σ1 d1 := by
    rcases hdst with ⟨-, rfl, rfl⟩ | ⟨h0, x⟩
    · exact hrE
    · exact x.rsRt hrE (hl1 h0)
  have hl2 : hv.cap.toNat ≠ 0 → (hv.ptr, 32 * hv.cap.toNat) ∈ σ1.live := fun h0 ↦ by
    obtain ⟨h1, -, h3⟩ := r.tasksIn hP h0
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact h1
    · rw [x.live]; exact (List.mem_erase_of_ne h3).mpr h1
  have hrF : RsRt rt S m C.F (fun _ ↦ False) (rszCtx C m σT dT).hb σF st.data.dmem := by
    rcases htask with ⟨-, rfl, hd⟩ | ⟨h0, x⟩
    · rw [hd]; exact hr1
    · exact x.rsRt hr1 (hl2 h0)
  -- The frame's words at `.LBB507_105`: as at the head's end.
  have fw : ∀ {o v : Nat}, o + 8 ≤ 32 ∨ 48 ≤ o → o + 8 ≤ 168 → WordAt m0.dmem (slot C.F o) 8 v →
      WordAt st.data.dmem (slot C.F o) 8 v := fun {o v} ho1 ho2 hw ↦ by
    have hwE : WordAt stE.data.dmem (slot C.F o) 8 v := hw.of_agree fun i hi ↦ hsE _ fun hq ↦ by
      have hlow : low C.F S (slot C.F o + BitVec.ofNat 64 i) :=
        slot_range_low hF (o := o) (n := 8) (by omega) (inRange_off0 hi (by decide))
      rcases (hW _ hq).2.2.2 with hs | hs
      · have e1 := hF.slot_toNat (o := 32) (by omega)
        have e2 := hF.slot_toNat (o := o) (by omega)
        have hh := hF.hi
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), e1, e2] at hs
        omega
      · exact hs hlow
    have hw1 : WordAt d1 (slot C.F o) 8 v := by
      rcases hdst with ⟨-, -, rfl⟩ | ⟨h0, x⟩
      · exact hwE
      · exact x.frameWord hF hrE (hl1 h0) ho2 hwE
    rcases htask with ⟨-, -, hd⟩ | ⟨h0, x⟩
    · rw [hd]; exact hw1
    · exact x.frameWord hF hr1 (hl2 h0) ho2 hw1
  have hwTls := fw (by omega) (by omega) r.frame.wtls
  have hwSf := fw (by omega) (by omega) r.frame.wsf
  have hwPp := fw (by omega) (by omega) (r.frame.wpp (by decide))
  have hwLast := fw (by omega) (by omega) r.frame.last
  have hwP := fw (by omega) (by omega) r.frame.wP
  -- The bytes the `XOR` table's dispatch and its frees keep.
  have keepO := fun {q} (hq : XOff S C m q) ↦ r.offKeep hP hk hm hk2 hs2 hdst htask hq
  have keepS := fun {q} (hq : XSafe S C m q) ↦ r.safeKeep hP hq (keepO (hq.off hP))
  -- `IN_TASK` is not the runtime's after the frees: it was not at the entry, and the frees give back only their blocks.
  have hitOwn : ¬ σF.own C.it := by
    have hE := ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
    have hii : InRange C.it 1 C.it := by
      show (C.it - C.it).toNat < 1
      rw [BitVec.sub_self]
      decide
    have hfx := hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
    have notFresh : ¬ (C.σ.own C.it ∨ (m.dmem.get? C.it).isNone ∨ InRegions ((C.hc0 .xor).block 24) C.it) :=
      fun h' ↦ h'.elim hfx.2.1 fun h' ↦ h'.elim (isSome_not_isNone hfx.1) fun ⟨b, hb, hin⟩ ↦
        hfx.2.2.1 ⟨b, hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
    have hown' : ¬ σ'.own C.it := fun ho ↦ notFresh (hE.own _ ho)
    have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) C.it := fun hs ↦
      hfx.2.2.2.1 (hP.low_scr (inRange_le hs (by omega)))
    have hmapE : (stE.data.dmem.get? C.it).isSome := by
      have := hitE.1 0 (by decide)
      rwa [add_ofNat_zero] at this
    obtain ⟨-, m1, o1⟩ : d1.get? C.it = stE.data.dmem.get? C.it ∧ (d1.get? C.it).isSome ∧ ¬ σ1.own C.it := by
      rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x⟩
      · exact ⟨rfl, hmapE, hown'⟩
      · exact x.keepAt hmapE hown' stk fun hin ↦ notFresh (r.loop.fresh_entry (r.dst.fresh _ hin))
    rcases htask with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact o1
    · refine (x.keepAt m1 o1 stk fun hin ↦ ?_).2.2
      have hcap : hv.cap ≠ 0 := fun e ↦ by rw [e] at hin; unfold InRange at hin; simp at hin
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]
      exact notFresh ((r.loop.freshT _ ⟨_, hmem, hin⟩).elim .inl fun h' ↦ .inr (.inl h'))
  -- The `PoolWayNew` at `.LBB507_105`.
  have hway : 2 ≤ C.T → PoolWayNew rt C m σF C.lines st.data.dmem := fun hT ↦ by
    have w0 : PoolWayNew rt C m σ' C.lines m0.dmem :=
      (((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt).way h hT
    have wE := PoolWayNew.of_write h hT w0 hkE hsE fun q hq ↦ ⟨(hW q hq).1, (hW q hq).2.1, (hW q hq).2.2.1⟩
    have w1 : PoolWayNew rt C m σ1 C.lines d1 := by
      rcases hdst with ⟨-, rfl, rfl⟩ | ⟨h0, x⟩
      · exact wE
      · exact PoolWayNew.of_free h hT wE x (hl1 h0) fun q hq ↦ r.loop.fresh_entry (r.dst.fresh q hq)
    rcases htask with ⟨-, rfl, hd⟩ | ⟨h0, x⟩
    · rw [hd]; exact w1
    · have hc0 : hv.cap ≠ 0 := fun e ↦ h0 (by rw [e]; rfl)
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      exact PoolWayNew.of_free h hT w1 x (hl2 h0) fun q hq ↦
        (r.loop.freshT q ⟨_, hmem, hq⟩).elim .inl fun h' ↦ .inr (.inl h')
  have hE := ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
  have gap : MulGap S C m st.data σF (mulKr C m) :=
    mulGap_of hP (fun b hb hb0 q hin ↦ (hE.grow b hb hb0 q hin).imp_right (Or.imp_right fun ⟨b', hb', hin'⟩ ↦
      ⟨b', hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb'))), hin'⟩))
      (fun b hb _ hx ↦ hE.live b hb hx) hE.threads hdst htask (fun q hq ↦ r.loop.fresh_entry (r.dst.fresh q hq)) r.loop.freshT
      (fun _ hq _ ↦ keepS hq) (r.saved.of_same fun _ hq ↦ (keepO (xoff_upper hP hq)).1) (fun _ hq ↦ (keepO (xoff_upper hP hq)).2)
      (fun q hq ↦ ⟨(keepS (hq.safe hP)).1, (keepS (hq.safe hP)).2.2⟩)
      (r.tabOut hP (fun _ _ ↦ rfl) (fun q hq ↦ hm q fun hs ↦
        (r.outOff hP hq).2.2.1 (slot_range_low hF (by omega) (xSpillM_scratch.mp hs))) hx' htabX)
      (fun q hq ↦
        have o := r.outOff hP (.inl hq)
        (frees_keep hdst htask (hkE q o.1) o.2.1 o.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2.1).2.2)
      (fun b hb ↦
        have o := r.outBlks hP hb
        ⟨frees_live hdst htask o.1 (r.rs.rt.2.1.2.2 _ o.1).2.2.2.2.1 fun q hq ↦ (o.2 q hq).2, fun q hq ↦ (o.2 q hq).1⟩)
      (fun hT l hl b hb i hi _ e ↦ by
        rw [lines_eq hl (hway hT).tls hi] at e
        have o := r.outBlks hP hb
        have hpos := (r.rs.rt.2.1.2.2 _ o.1).2.2.2.2.1
        have hq : InRange b.1 b.2 b.1 := by unfold InRange; simp; exact hpos
        exact src_line hP hT (o.2 _ hq).1 i hi (e ▸ hq))
      (fun b fb q hq _ ↦ (keepS (fb.safe hP hq)).1) fun hT l hl b fb i hi hp ↦ by
        rw [lines_eq hl (hway hT).tls hi] at hp ⊢
        exact fb.line hT i hi hp
  exact mul_start_of hcode h hrF (fun q hq ↦ keepS (xsafe_parts hP hq))
    (fun q hq ↦ (keepS (xsafe_hdr hP hq)).1) gap hitOwn (fun hT ↦ ⟨hway hT, linesOff_entry h hT⟩) hwTls hwSf hwPp hwLast hwP
    hpc hrsp hdf hrbx hr14

/-- **The `MUL` table's tasks' loop's start** (x86-64), `append_mulStart_at` without `m0` and `σL`. -/
theorem append_mulStart (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDropped K0 rt S C m st) : Eventually (step1 Host.exe) (MulStart K0 rt S C m) st :=
  (append_mulStart_at hcode h hs).mono fun _ ⟨σL, h', _⟩ ↦ ⟨_, σL, h'⟩

/-- **The `MUL` table's tasks' loop** (x86-64): from `MulStartAt` at `m0` and `σL`, under `grow_one`'s contract, `part_loop` with
`mul_loopCode` runs the loop to its end (`MulEndAt` at the same `m0` and `σL`, with `PoolWayNew` for two threads or more) or a stop
entry (`Stp`). -/
theorem append_mulTasks_at {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData} {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState}
    (hs : MulStartAt K0 rt S C m m0 σL l st) :
    Eventually (step1 Host.exe) (fun st' ↦ MulEndAt K0 rt S C m m0 σL l st' ∨ Stp st') st := by
  obtain ⟨hy, hcut, hhdr, -, g, hw⟩ := hs
  have fin : ∀ st', TEnd .mul (K0 + b129Offset) rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul)
      (C.start .mul) C.it C.sf st' → MulEndAt K0 rt S C m m0 σL l st' := fun st' ht ↦
    ⟨hy, ht, hhdr, g, fun hT ↦ by
      obtain ⟨-, σ, hv, hl, -⟩ := ht
      exact ⟨σ, PoolWayNew.of_loop h hT (hw hT).1 hl⟩⟩
  rcases hcut with hcut | hcut
  · exact (part_loop (Stp := Stp) mul_loopCode (mulTSeg_placed hcode) hy hgrow _ 0 rfl st hcut).mono fun st' h' ↦ h'.imp_left (fin st')
  · exact .done _ (.inl (fin st hcut))

/-- **The `MUL` table's tasks' loop** (x86-64): from `MulStart` to `MulEnd` or a stop entry (`append_mulTasks_at`). -/
theorem append_mulTasks {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} (hs : MulStart K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ MulEnd K0 rt S C m st' ∨ Stp st') st :=
  let ⟨m0, σL, hs'⟩ := hs
  (append_mulTasks_at (Stp := Stp) hcode hgrow h hs').mono fun _ h' ↦ h'.imp_left fun h1 ↦ ⟨m0, σL, h1⟩

end

end

#guard_axioms XHead.offKeep
#guard_axioms XHead.safeKeep
#guard_axioms mulGap_of
#guard_axioms linesOff_entry
#guard_axioms xsafe_parts
#guard_axioms xsafe_hdr
#guard_axioms mul_start_of
#guard_axioms PoolWayNew.of_loop
#guard_axioms append_mulStart_at
#guard_axioms append_mulStart
#guard_axioms append_mulTasks_at
#guard_axioms append_mulTasks

end ProverX64V3Clmul.Trace.Append.Body
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.outBlks
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.outOff
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.tabOut
