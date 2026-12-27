module

public import ProverX64V3Clmul.Trace.Append.Body.XDropEnd
public import ProverX64V3Clmul.Trace.Append.Body.MulLoop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.MulLoop

/-!
# The `MUL` table's tasks, after the `XOR` table's inline dispatch (x86-64)

At `.LBB507_105` (`mulTSeg` directive 0, `AtXDropped`), `RowSet::append` resets the tasks' `Vec` (`F + 56` to `F + 72`: `0`, `8`,
`0`), stores the `MUL` table's length (the `RowSet`'s word at `+ 56`) at `F + 16` as `end`, and tests the parts' count at `F + 152`:
with none, to the tasks' end (`TEnd .mul`, directive 56), else to part `0`'s head (`TOut .mul`, directive 17), R14 the parts'
array, RAX the tasks' pointer `8`, RBP `0` (`append_mulStart`, walk `wMul0`). From there `part_loop` with `mul_loopCode` runs the
`MUL` table's tasks' loop to its end or a stop (`append_mulTasks`).

`TOut` and `TEnd` are taken against the machine at `.LBB507_105` (`m0`, the runtime at `σL`): the loop's kept bytes are the `MUL`
table's parts' words (`PartsBytes`), none in no live block, no block kept live. `THyp` holds there: the parts' words are the
entry's (`XHead.safeKeep`: a byte that the entry mapped, not the runtime's, off the stack, none of the `XOR` table's `RowSet` words,
old buffer or old chunks, not `IN_TASK`, is as at the entry after the `XOR` table's dispatch and its frees).

`MulStart` also carries the `MUL` table's `RowSet` words (as at the entry), `MulGap` (what the table's resize needs at
`.LBB507_105`, `mulGap_of`: from the `XOR` table's head's `EntrySince`, the two frees, the freed blocks' freshness and
`XHead.safeKeep`) and, with two threads or more, `PoolWay` at `.LBB507_105`; `MulEnd` carries `MulGap` and `PoolWay` at the loop's
end (`PoolWay.of_loop`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- At `.LBB507_105`: region 0 the frame from the return slot, region 1 the `MUL` table's length in the `RowSet` (RBX the
`RowSet`), read-only. -/
def mul0S : SState := initRo [1] [176, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-56))] [] [] []

/-- **The bytes the `MUL` table's resize keeps**: its resize's (`Krd .mul`: the fixed bytes but the `RowSet` words of the `XOR`
and `MUL` tables) but `IN_TASK`, which the `XOR` table's publication writes. -/
def mulKr [Kraken.Labels] (C : CallG) (m : MachineData) (q : BitVec 64) : Prop :=
  (C.ghost m.dmem).Krd .mul q ∧ ¬ InRange C.it 1 q

/-- **What the `MUL` table's resize needs at `.LBB507_105`** (the machine `m0`, the runtime `σL`) and `MulStart` does not
carry, against the entry `m`, the bytes `K` that the resize keeps; and the parts' blocks, live at `σL`, their bytes as at the
entry (what the `MUL` table's job reads of the parts). -/
structure MulGap [Kraken.Labels] (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState) (K : BitVec 64 → Prop) :
    Prop where
  hdrOff : ∀ q, C.Hdr .mul q → ¬ σL.own q ∧ ¬ InLive σL q
  buf : ∀ q, InRegions ((C.hc0 .mul).block 24) q → m0.dmem.get? q = m.dmem.get? q ∧ ¬ σL.own q
  bufLive : ∀ b ∈ (C.hc0 .mul).block 24, b ∈ σL.live
  chunks : ∀ c < C.c0 .mul, (C.cp0 .mul c, Tbl.mul.cb) ∈ σL.live
  keep : ∀ q, K q → m0.dmem.get? q = m.dmem.get? q ∧ (m.dmem.get? q).isSome ∧ ¬ σL.own q ∧ ¬ InLive σL q
  keepLow : ∀ q, K q → ¬ low C.F S q
  keepHdr : ∀ q, K q → ¬ hdr (C.sf + BitVec.ofNat 64 Tbl.mul.H) q
  parts : ∀ b ∈ C.Bp, b ∈ σL.live ∧ ∀ q, InRange b.1 b.2 q → m0.dmem.get? q = m.dmem.get? q
  itOff : ¬ InLive σL C.it

section
variable [Host]

/-- The `MUL` table's loop's ghosts: its kept bytes, its parts' words. -/
abbrev mulK (C : CallG) : BitVec 64 → Prop := PartsBytes Tbl.mul.H (C.Q .mul)

/-- **The `MUL` table's tasks' loop's start**, at `TOut .mul` part `0` or `TEnd .mul` with no part, against the machine `m0` at
`.LBB507_105` and the runtime `σL` there: `THyp` at `m0`; the `MUL` table's `RowSet` words as at the entry `m`; the frame's word at
`F + 8`, `IN_TASK`'s address, at `m0`; what the table's resize needs at `m0` and `σL` (`MulGap`, its kept bytes `mulKr`); with two
threads or more, `PoolWay` at `m0`. `MulStartAt`: at the given `m0` and `σL`. -/
def MulStartAt (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState) (st : MachineState) :
    Prop :=
    THyp Tbl.mul.H S m0 C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) ∧
    (TOut .mul (K0 + b129Offset) rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) C.it C.sf 0 st ∨
      TEnd .mul (K0 + b129Offset) rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) C.it C.sf st) ∧
    (∀ q, C.Hdr .mul q → m0.dmem.get? q = m.dmem.get? q) ∧ WordAt m0.dmem (slot C.F 8) 8 C.it.toNat ∧
    MulGap S C m m0 σL (mulKr C m) ∧ (2 ≤ C.T → PoolWay rt C m σL C.lines m0.dmem)

@[inherit_doc MulStartAt]
def MulStart (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ (m0 : MachineData) (σL : RtState), MulStartAt K0 rt S C m m0 σL st

/-- **The `MUL` table's tasks' loop's end** (`TEnd .mul`), as `MulStart` says it from `m0`, `MulGap` at `m0` and `σL`; with two
threads or more, `PoolWay` at the machine's memory. `MulEndAt`: at the given `m0` and `σL`. -/
def MulEndAt (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState) (st : MachineState) :
    Prop :=
    THyp Tbl.mul.H S m0 C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) ∧
    TEnd .mul (K0 + b129Offset) rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) C.it C.sf st ∧
    (∀ q, C.Hdr .mul q → m0.dmem.get? q = m.dmem.get? q) ∧ MulGap S C m m0 σL (mulKr C m) ∧
    (2 ≤ C.T → ∃ σ, PoolWay rt C m σ C.lines st.data.dmem)

@[inherit_doc MulEndAt]
def MulEnd (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ (m0 : MachineData) (σL : RtState), MulEndAt K0 rt S C m m0 σL st

end

end

set_option Elab.async false

sym_walk wMul0 := run mulTSeg (jumpTable mulTSeg) Tbl.mul.cutsT 0 mul0S

public section

/-! ## Arithmetic -/

theorem add56_neg56 (x : BitVec 64) : x + BitVec.ofNat 64 56 + BitVec.ofInt 64 (-56) = x := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 56 + BitVec.ofInt 64 (-56) = 0#64 by decide, BitVec.add_zero]

theorem idx_zero (Q : Parts) : Q.idx 0 0 = 0 := by simp [Parts.idx, Parts.chunksBefore]

theorem rowsBefore_zero (Q : Parts) : Q.rowsBefore 0 0 = 0 := by simp [Parts.rowsBefore]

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

/-- **`PoolWay` survives a tasks' loop** (`LoopRt`) whose start is the machine `m0` with `PoolWay` at the runtime `σL`. -/
theorem PoolWay.of_loop (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σL σ : RtState} {m0 : MachineData}
    {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {hv : VecHdr} {d : DataMem}
    (w : PoolWay rt C m σL C.lines m0.dmem) (l : LoopRt rt S m0 σL m0.dmem C.F K Z B σ hv d) :
    PoolWay rt C m σ C.lines d := by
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
  have inPool : ∀ {o}, o + 8 ≤ poolBytes → ∀ i < 8, PoolMem C.p C.wp C.T m.dmem (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ ⟨hT, .inl (BarFix.sub (inRange_ofLt hi) ho (by decide))⟩
  have lineL : ∀ i < C.T, 0 < (C.lines i).2 → lineBlock (C.lines i) ∈ C.σ.live := fun i hi hp ↦
    ((h.scratch hT) i hi).2.1 hp
  exact
    { since := CallSince.trans since
        (CallSince.of_agree (fun q hn hm ↦ l.kept q (fun ho ↦ hn (.inl (.inl ho))) hm)
          (fun q hq ↦ (l.ownL q hq).elim (fun h1 ↦ .inl (.inl h1)) fun h1 ↦ .inl (.inr (.inl h1)))
          (fun w hw _ h' ↦ .inl (.inr (.inr ⟨w, hw, h'⟩))) l.threads (PoolAt.array (h.pool hT).pool).2
          fun q hq ↦ pool q ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide)
            (by decide))) fun hq ↦ .inr (.inl hq)⟩)
      live := fun b0 hb0 hnl hnr ↦ l.liveL b0 (w.live b0 hb0 hnl hnr)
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
        · have hp : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0] at hj
            simp at hj
          have hl := t2 hp
          have hin : InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2
              ((C.lines i).1 + BitVec.ofNat 64 j) := by
            rw [show (lineBlock (C.lines i)).1 = (C.lines i).1 from rfl]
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

/-- **A safe byte at the frees' end** (`AtXDropped`'s parts): as at the entry, mapped, not the runtime's. -/
theorem XHead.safeKeep (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0)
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
    {q : BitVec 64} (hq : XSafe S C m q) :
    dF.get? q = m.dmem.get? q ∧ (dF.get? q).isSome ∧ ¬ σF.own q := by
  have hE : EntrySince rt S C .xor m σ' m0.dmem :=
    ((EntrySince.of_resize h r.start r.loop r.rsz).tls h r.call r.rt2).head h r.kept r.same r.rs.rt
  have hla : LiveApart σ' m0.dmem := r.rs.rt.2.1
  have hlaE := h.la
  obtain ⟨hkE, hsE, -⟩ := r.endW h hk hm hk2 hs2
  -- A fresh byte (the runtime's at the entry, unmapped there or the old buffer's) is not `q`.
  have notFresh : ¬ (C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q) := fun h' ↦
    h'.elim hq.notOwn fun h' ↦ h'.elim (isSome_not_isNone hq.mapped) hq.notBuf
  have hm0 : m0.dmem.get? q = m.dmem.get? q :=
    hE.same q hq.mapped hq.notOwn hq.notScr hq.notHdr hq.notBuf hq.notIt
  have hmap0 : (m0.dmem.get? q).isSome := by rw [hm0]; exact hq.mapped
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
    · exact hq.notScr (h.low_scr (slot_range_low h.frameFit (by omega) hw))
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
      have h63 : 24 * hc.cap.toNat < 2 ^ 63 := (hla.2.2 _ hb).2.2.2.1
      refine notBufN ⟨_, hmem, ?_⟩
      obtain ⟨j, hj, rfl⟩ : ∃ j, j < 8 ∧ q = centry hc.ptr c + 16#64 + BitVec.ofNat 64 j :=
        ⟨_, hw, (addr_of_sub' _ q).symm⟩
      unfold centry
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
      exact inRange_off0 (by omega) (by omega)
  have hmapE : (dE.get? q).isSome := by rw [hE']; exact hmap0
  have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun hs ↦
    hq.notScr (h.low_scr (inRange_le hs (by omega)))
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
  exact ⟨e2.trans (e1.trans (hE'.trans hm0)), m2, o2⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`MulGap` at `.LBB507_105`** from the `XOR` table's head's `EntrySince`, the two frees (or their no-free cases), the freed
blocks' freshness and the safe bytes' keep. -/
theorem mulGap_of (h : AppendCallPre rt S Sw Sd C m) {σ' σ1 σF : RtState} {dX dE d1 : DataMem} {mF : MachineData}
    {n : Nat} {dp : BitVec 64} {hv : VecHdr}
    (hE : EntrySince rt S C .xor m σ' dX)
    (hdst : (n = 0 ∧ σ1 = σ' ∧ d1 = dE) ∨ (n ≠ 0 ∧ XFree rt S C.F σ' dE σ1 d1 (dp, 8 * n)))
    (htask : (hv.cap.toNat = 0 ∧ σF = σ1 ∧ mF.dmem = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF mF.dmem (hv.ptr, 32 * hv.cap.toNat)))
    (hdF : ∀ q, InRange dp (8 * n) q →
      C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q)
    (htF : ∀ q, InRegions (hv.block 32) q → C.σ.own q ∨ (m.dmem.get? q).isNone)
    (hkeep : ∀ q, XSafe S C m q → mF.dmem.get? q = m.dmem.get? q ∧ (mF.dmem.get? q).isSome ∧ ¬ σF.own q) :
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
      · rcases hE.grow b hb' hb0 q hin with h1 | h1 | h1
        · exact ho h1
        · exact isSome_not_isNone hm h1
        · exact hl (xbufL h1)
  -- A block live at the entry, not the `XOR` table's old buffer, with a byte mapped there, not the runtime's and not the old
  -- buffer's, is live at `σF`.
  have liveF : ∀ {b : BitVec 64 × Nat} {q}, b ∈ C.σ.live → InRange b.1 b.2 q → (m.dmem.get? q).isSome → ¬ C.σ.own q →
      ¬ InRegions ((C.hc0 .xor).block 24) q → b ∈ σF.live := fun {b q} hb hin hm ho hx ↦ by
    have h' : b ∈ σ'.live := hE.live b hb fun hbx ↦ hx ⟨b, hbx, hin⟩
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
  refine ⟨fun q hq ↦ ?_, fun q ⟨b, hb, hin⟩ ↦ ?_, fun b hb ↦ ?_, fun c hc ↦ ?_, fun q hq ↦ ?_, fun q hq hlo ↦ ?_,
    fun q hq hh ↦ ?_, fun b hb ↦ ?_, ?_⟩
  · -- The header: safe, fixed.
    have hfx := h.fixed q (.inl (.inl ⟨.mul, .inl hq⟩))
    have hnw := hA.wrApart .mul .xor q (by decide) (.inl hq)
    have xs : XSafe S C m q := ⟨hfx.1, hfx.2.1, hfx.2.2.2.1, fun h' ↦ hnw (.inl h'), fun h' ↦ hnw (.inr (.inl h')),
      fun c hc hin ↦ hnw (.inr (.inr ⟨c, hc, hin⟩)), (h.hdrApart .mul q hq).2.2.1⟩
    exact ⟨(hkeep q xs).2.2, notLiveF hfx.1 hfx.2.1 hfx.2.2.1⟩
  · obtain ⟨-, xs⟩ := bufSafe hb hin
    exact ⟨(hkeep q xs).1, (hkeep q xs).2.2⟩
  · have hpos := ((hA.thyp .mul).bKeep b ((hA.rtab .mul).bBuf b hb)).1
    obtain ⟨hbl, xs⟩ := bufSafe hb (self hpos)
    exact liveF hbl (self hpos) xs.mapped xs.notOwn xs.notBuf
  · have hpos := ((hA.thyp .mul).bKeep _ ((hA.rtab .mul).bChunks c hc)).1
    have hin : InRange (C.cp0 .mul c) Tbl.mul.cb (C.cp0 .mul c) := self hpos
    have hbl := h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (List.mem_append_right _
      (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))))
    have lk := h.live_ok hbl hin
    have wr := hA.wrApart .mul .xor _ (by decide) (.inr (.inr ⟨c, hc, hin⟩))
    exact liveF hbl hin lk.2.2 lk.2.1 fun h' ↦ wr (.inr (.inl h'))
  · -- The kept bytes: fixed, none of the `XOR` table's `RowSet` words, not `IN_TASK`.
    obtain ⟨⟨t, ht, hfx, hnh⟩, hit⟩ := hq
    have fx := h.fixed q (.inl hfx)
    have xs : XSafe S C m q := ⟨fx.1, fx.2.1, fx.2.2.2.1, hnh .xor (Nat.le_trans (by decide) ht),
      fun h' ↦ fx.2.2.1 (xbufL h'), fun c hc h' ↦ fx.2.2.1 (xchL c hc h'), hit⟩
    exact ⟨(hkeep q xs).1, fx.1, (hkeep q xs).2.2, notLiveF fx.1 fx.2.1 fx.2.2.1⟩
  · obtain ⟨⟨t, -, hfx, -⟩, -⟩ := hq
    exact (h.fixed q (.inl hfx)).2.2.2.1 (h.low_scr hlo)
  · obtain ⟨⟨t, ht, -, hnh⟩, -⟩ := hq
    exact hnh .mul ht (hdr32 hh)
  · -- The parts' blocks: live, their bytes as at the entry.
    have hpos := (h.live b (List.mem_append_right _ hb)).2
    obtain ⟨hbl, xs⟩ := partSafe hb (self hpos)
    exact ⟨liveF hbl (self hpos) xs.mapped xs.notOwn xs.notBuf, fun q hq ↦ (hkeep q (partSafe hb hq).2).1⟩
  · -- `IN_TASK`: fixed.
    have hii : InRange C.it 1 C.it := by
      show (C.it - C.it).toNat < 1
      rw [BitVec.sub_self]
      decide
    have fx := h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
    exact notLiveF fx.1 fx.2.1 fx.2.2.1

end

section
variable [Host] {F : BitVec 64}

/-- `wMul0`'s writes are the frame's words at `F + 16`, `F + 56`, `F + 64` and `F + 72`: no other byte of the frame. -/
theorem mul0_unw {S : Nat} (hF : FrameFit S F) {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d)
    (hwf : env.WFRo) (hb0 : env.regions[0]? = some (F - 8#64, 176))
    (hmem : S'.mem = [⟨0, 24, 8, .load 1 0 8⟩, ⟨0, 80, 8, .lit 0⟩, ⟨0, 72, 8, .lit 8⟩, ⟨0, 64, 8, .lit 0⟩])
    {o i : Nat} (ho : o + 8 ≤ 16 ∨ (24 ≤ o ∧ o + 8 ≤ 56) ∨ 80 ≤ o) (ho' : o + 8 ≤ 168) (hi : i < 8) :
    d.dmem.get? (slot F o + BitVec.ofNat 64 i) = env.mem0.get? (slot F o + BitVec.ofNat 64 i) := by
  have hfb := hF.fb
  have hlo := hF.lo
  have e := hF.slot_toNat (o := o) (by omega)
  have hh := hF.hi
  have ea : (slot F o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by rw [toNat_add_ofNat _ _ (by omega), e]
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
  rw [hmem] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> (rw [hb0] at hb; cases hb; dsimp only at h1 h2; rw [ea, hfb] at h1 h2; omega)

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `MUL` table's tasks' loop's start** (x86-64): from `.LBB507_105` after the `XOR` table's inline dispatch and frees
(`AtXDropped`), for a call with `AppendCallSite`, the pinned code, placed at `K0`, resets the tasks' `Vec`, stores the `MUL`
table's length as `end` and reaches part `0`'s head (`TOut .mul`) or, with no part, the tasks' end (`TEnd .mul`): `MulStartAt`
at the machine `st.data` there, and a runtime state `σL` that does not own `IN_TASK`. No contract is called. -/
theorem append_mulStart_at (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σL, MulStartAt K0 rt S C m st.data σL st' ∧ ¬ σL.own C.it) st := by
  have hP := h.toAppendCallPre
  have hA := append_call_pre hP
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, d95, stE, σ1, d1, σF, -, r, hk, hm, hx, hdst, htask, hpc, hrsp,
    hdf, hrbx, hr14, hrtF, -⟩ := hs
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
  have keepS := fun {q} (hq : XSafe S C m q) ↦ r.safeKeep hP hk hm hk2 hs2 hdst htask hq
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
  have gap : MulGap S C m st.data σF (mulKr C m) :=
    mulGap_of hP (((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt)
      hdst htask (fun q hq ↦ r.loop.fresh_entry (r.dst.fresh q hq)) r.loop.freshT fun _ hq ↦ keepS hq
  have partsSafe : ∀ q, PartsBytes Tbl.mul.H (C.Q .mul) q → XSafe S C m q := fun q hq ↦ by
    have hFP : C.FP .mul q := .inl hq
    have hKd : (C.ghost m.dmem).Kd .xor q := ⟨.mul, by decide, hA.fpK .mul q hFP⟩
    have hk' := hA.pro.keep q hKd
    have hnw := hA.fpWr .xor .mul q (by decide) hFP
    refine ⟨(hA.thyp .xor).keepMapped q hKd, hk'.2, fun hs ↦ ?_, fun h' ↦ hnw (.inl h'), fun h' ↦ hnw (.inr (.inl h')),
      fun c hc hin ↦ hnw (.inr (.inr ⟨c, hc, hin⟩)), hA.fpIt .mul q hFP⟩
    rcases AppendCallPre.scr_split hP hs with h' | h'
    · exact (hA.thyp .xor).keepLow q hKd h'
    · exact hk'.1 h'
  have hdrSafe : ∀ q, C.Hdr .mul q → XSafe S C m q := fun q hq ↦ by
    have hfx := hP.fixed q (.inl (.inl ⟨.mul, .inl hq⟩))
    have hnw := hA.wrApart .mul .xor q (by decide) (.inl hq)
    exact ⟨hfx.1, hfx.2.1, hfx.2.2.2.1, fun h' ↦ hnw (.inl h'), fun h' ↦ hnw (.inr (.inl h')),
      fun c hc hin ↦ hnw (.inr (.inr ⟨c, hc, hin⟩)), (hP.hdrApart .mul q hq).2.2.1⟩
  have hdr56 : ∀ i < 8, C.Hdr .mul (C.sf + BitVec.ofNat 64 56 + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold CallG.Hdr
    rw [show C.sf + BitVec.ofNat 64 56 + BitVec.ofNat 64 i = C.sf + BitVec.ofNat 64 Tbl.mul.H + BitVec.ofNat 64 (24 + i) by
      rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat, show Tbl.mul.H + (24 + i) = 56 + i by simp only [Tbl.H, Tbl.idx]; omega]]
    exact inRange_off0 (by omega) (by decide)
  have hlenF : WordAt st.data.dmem (C.sf + BitVec.ofNat 64 56) 8 (C.start .mul) :=
    (hP.len .mul).of_agree fun i hi ↦ (keepS (hdrSafe _ (hdr56 i hi))).1
  have hsfNw := hP.sfNw
  have hlenNw : NoWrap (C.sf + BitVec.ofNat 64 56) 8 := by
    unfold NoWrap at hsfNw ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hst := hP.rowsLt .mul
  have hP64 := hP.P64
  -- The walk.
  have hp := mulTSeg_placed hcode
  let env : Env := { Env.ofMachine st.data [(C.F - 8#64, 176), (C.sf + BitVec.ofNat 64 56, 8)] with roRegions := [1] }
  have hap : Apart (C.F - 8#64) 176 (C.sf + BitVec.ofNat 64 56) 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      (hP.fixed _ (.inl (.inl ⟨.mul, .inl (hdr56 i hi)⟩))).2.2.2.1 (hP.low_scr (low_of_frame hF hin))
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ (hrF.lowOk _ (frame_low hF hi)).1, hF.noWrap⟩,
      ⟨fun i hi ↦ (keepS (hdrSafe _ (hdr56 i hi))).2.1, hlenNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    cases h1
    obtain rfl : r' = 1 := by omega
    cases h2
    exact hap
  have hm0 : Match env mul0S st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show reg st.data .rbx = C.sf + BitVec.ofNat 64 56 + BitVec.ofInt 64 (-56)
      rw [hrbx, add56_neg56]
  have hlen : env.load 1 0 8 = BitVec.ofNat 64 (C.start .mul) := eval_load (by rw [add_ofNat_zero]; exact hlenF)
  have h152 : env.load 0 160 8 = BitVec.ofNat 64 C.P := frame_load (env := env) rfl rfl hwP
  have hcond : (SBool.cmp .eq .W64 (.load 0 160 8) (.lit 0)).eval env = decide (C.P = 0) := by
    show CmpOp.apply .eq .W64 (env.load 0 160 8) (BitVec.ofNat 64 0) = _
    rw [h152, eq_zero_apply]
    simp only [decide_eq_decide]
    exact ofNat_eq_zero_iff' hP64
  have hpc0 : st.pc = Host.addrOf (K0 + b129Offset + 0) := hpc
  -- The `PoolWay` at `.LBB507_105`.
  have hway : 2 ≤ C.T → PoolWay rt C m σF C.lines st.data.dmem := fun hT ↦ by
    have w0 : PoolWay rt C m σ' C.lines m0.dmem :=
      (((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt).way h hT
    have wE := PoolWay.of_write h hT w0 hkE hsE fun q hq ↦ ⟨(hW q hq).1, (hW q hq).2.1, (hW q hq).2.2.1⟩
    have w1 : PoolWay rt C m σ1 C.lines d1 := by
      rcases hdst with ⟨-, rfl, rfl⟩ | ⟨h0, x⟩
      · exact wE
      · exact PoolWay.of_free h hT wE x (hl1 h0) fun q hq ↦ r.loop.fresh_entry (r.dst.fresh q hq)
    rcases htask with ⟨-, rfl, hd⟩ | ⟨h0, x⟩
    · rw [hd]; exact w1
    · have hc0 : hv.cap ≠ 0 := fun e ↦ h0 (by rw [e]; rfl)
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      exact PoolWay.of_free h hT w1 x (hl2 h0) fun q hq ↦
        (r.loop.freshT q ⟨_, hmem, hq⟩).elim .inl fun h' ↦ .inr (.inl h')
  -- `THyp` at `.LBB507_105`.
  have hyM := hA.thyp .mul
  have hy : THyp Tbl.mul.H S st.data C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) :=
    ⟨hF, GotApart.mono hP.got fun p hp ↦ inRange_le hp (by omega),
      hyM.parts.of_agree fun q hq ↦ (keepS (partsSafe q hq)).1, hyM.fit, fun _ h ↦ h,
      fun q hq ↦ hyM.keepLow q (hyM.keepParts q hq), fun q hq ↦ (keepS (partsSafe q hq)).2.1, fun _ h ↦ h.elim,
      fun _ h ↦ absurd h List.not_mem_nil⟩
  have hhdr : ∀ q, C.Hdr .mul q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ (keepS (hdrSafe q hq)).1
  refine walk_then hp wMul0 hwf ⟨trivial, trivial, trivial⟩ hpc0 hm0 ⟨?_, ?_, trivial⟩
  all_goals
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcond] at hc1
    have hk' : Kept st.data.dmem d.dmem := hm'.kept_ro hwf
    have hsame : SameOutside st.data.dmem d.dmem (InRange (C.F - 8#64) 176) := fun q hq ↦
      get?_of_unwritten hm' hwf (rs := [0]) (by decide) fun r hr b sz hb hin ↦ by
        simp only [List.mem_singleton] at hr
        subst hr
        cases hb
        exact hq hin
    have unw : ∀ {o v : Nat}, o + 8 ≤ 16 ∨ (24 ≤ o ∧ o + 8 ≤ 56) ∨ 80 ≤ o → o + 8 ≤ 168 →
        WordAt st.data.dmem (slot C.F o) 8 v → WordAt d.dmem (slot C.F o) 8 v := fun {o v} ho ho' hw ↦
      hw.of_agree fun i hi ↦ mul0_unw hF hm' hwf rfl rfl ho ho' hi
    have w16 : WordAt d.dmem (slot C.F 16) 8 (C.start .mul) := by
      have := wordAt_of_bytesAt (hm'.bytesAt_write (r := 0) rfl (o := 24) (n := 8) (by omega)
        (wroteAt_get (v := .load 1 0 8) rfl))
      rw [(slot_eq C.F 16 : C.F - 8#64 + BitVec.ofNat 64 24 = slot C.F 16),
        show (Sym.load 1 0 8).eval env = BitVec.ofNat 64 (C.start .mul) from hlen, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have w56 : WordAt d.dmem (slot C.F 56) 8 0 := by
      have := wordAt_of_bytesAt (hm'.bytesAt_write (r := 0) rfl (o := 64) (n := 8) (by omega)
        (wroteAt_get (v := .lit 0) rfl))
      rw [(slot_eq C.F 56 : C.F - 8#64 + BitVec.ofNat 64 64 = slot C.F 56)] at this
      exact this
    have w64 : WordAt d.dmem (slot C.F 64) 8 8 := by
      have := wordAt_of_bytesAt (hm'.bytesAt_write (r := 0) rfl (o := 72) (n := 8) (by omega)
        (wroteAt_get (v := .lit 8) rfl))
      rw [(slot_eq C.F 64 : C.F - 8#64 + BitVec.ofNat 64 72 = slot C.F 64)] at this
      exact this
    have w72 : WordAt d.dmem (slot C.F 72) 8 0 := by
      have := wordAt_of_bytesAt (hm'.bytesAt_write (r := 0) rfl (o := 80) (n := 8) (by omega)
        (wroteAt_get (v := .lit 0) rfl))
      rw [(slot_eq C.F 72 : C.F - 8#64 + BitVec.ofNat 64 80 = slot C.F 72)] at this
      exact this
    have hl : LoopRt rt S st.data σF st.data.dmem C.F (mulK C) (fun _ ↦ False) [] σF ⟨0#64, 8#64⟩ d.dmem :=
      { rt := RtAt.of_same hrtF hk' hsame (fun q hq ↦ (hrF.lowOk q (low_of_frame hF hq)).2.1)
          fun l hl i hi hq ↦ hP.got l hl i hi (inRange_le (low_of_frame hF hq) (by omega))
        live := fun b hb ↦ by simp [VecHdr.block] at hb
        cap := by simp
        lowOk := fun q hq ↦ ⟨hk' q (hrF.lowOk q hq).1, (hrF.lowOk q hq).2.1, fun ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb⟩
        keep := fun q hq ↦ ⟨hsame q fun hin ↦ hyM.keepLow q (hyM.keepParts q hq) (low_of_frame hF hin),
          (keepS (partsSafe q hq)).2.2, fun ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb⟩
        kept := fun q _ hm ↦ hk' q hm
        lowLive := fun q hq ↦ (hrF.lowOk q hq).2.2
        zLive := fun _ h ↦ h.elim
        bLive := fun _ h ↦ absurd h List.not_mem_nil
        laL := hrtF.2.1
        liveL := fun _ h ↦ h
        ownL := fun _ h ↦ .inl h
        growL := fun b hb hn ↦ absurd hb hn
        freshT := fun q ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb
        threads := ⟨rfl, rfl⟩
        same := fun q hq ↦ hsame q fun hin ↦ hq (.inl (low_of_frame hF hin)) }
    have tf : TFrame .mul (C.Q .mul) C.F C.it C.sf ⟨0#64, 8#64⟩ ((C.Q .mul).idx 0 0)
        (C.start .mul + (C.Q .mul).rowsBefore 0 0) d :=
      { rsp := (hm'.regs .rsp _ rfl).trans (fb_add8 C.F)
        df := hm'.df.trans hdf
        cap := w56
        ptr := w64
        wn := by rw [idx_zero]; exact w72
        wend := by rw [rowsBefore_zero, Nat.add_zero]; exact w16
        last := unw (by omega) (by omega) hwLast
        wtls := unw (by omega) (by omega) hwTls
        wsf := unw (by omega) (by omega) hwSf
        le := Nat.le_refl _
        wpp := fun _ ↦ unw (by omega) (by omega) hwPp
        wP := unw (by omega) (by omega) hwP }
    first
    | -- No part: the tasks' end.
      have hP0 : (C.Q .mul).P = 0 := of_decide_eq_true hc1
      refine .done _ ⟨σF, ⟨hy, .inr ⟨hpc', σF, ⟨0#64, 8#64⟩, hl, ?_, ?_⟩, hhdr, hwTls, gap, hway⟩, hitOwn⟩
      · rw [hP0]; exact tf
      · rw [hP0]; exact DoneAt.zero
    | -- Part `0`'s head.
      have hP0 : ¬ (C.Q .mul).P = 0 := of_decide_eq_false hc1
      refine .done _ ⟨σF, ⟨hy, .inl ⟨hpc', Nat.pos_of_ne_zero hP0, σF, ⟨0#64, 8#64⟩, hl, tf,
        hm'.regs .rax _ rfl, (hm'.regs .rbp _ rfl).trans (by rw [idx_zero]; rfl),
        (hm'.regs .r14 _ rfl).trans (hr14.trans (by unfold Parts.ent; rw [Nat.mul_zero, add_ofNat_zero]; rfl)), DoneAt.zero⟩,
        hhdr, hwTls, gap, hway⟩, hitOwn⟩

/-- **The `MUL` table's tasks' loop's start** (x86-64), `append_mulStart_at` without `m0` and `σL`. -/
theorem append_mulStart (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDropped K0 rt S C m st) : Eventually (step1 Host.exe) (MulStart K0 rt S C m) st :=
  (append_mulStart_at hcode h hs).mono fun _ ⟨σL, h', _⟩ ↦ ⟨_, σL, h'⟩

/-- **The `MUL` table's tasks' loop** (x86-64): from `MulStartAt` at `m0` and `σL`, under `grow_one`'s contract, `part_loop` with
`mul_loopCode` runs the loop to its end (`MulEndAt` at the same `m0` and `σL`, with `PoolWay` for two threads or more) or a stop
entry (`AtStop`). -/
theorem append_mulTasks_at (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData} {σL : RtState} {st : MachineState}
    (hs : MulStartAt K0 rt S C m m0 σL st) :
    Eventually (step1 Host.exe) (fun st' ↦ MulEndAt K0 rt S C m m0 σL st' ∨ AtStop st') st := by
  obtain ⟨hy, hcut, hhdr, -, g, hw⟩ := hs
  have fin : ∀ st', TEnd .mul (K0 + b129Offset) rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul)
      (C.start .mul) C.it C.sf st' → MulEndAt K0 rt S C m m0 σL st' := fun st' ht ↦
    ⟨hy, ht, hhdr, g, fun hT ↦ by
      obtain ⟨-, σ, hv, hl, -⟩ := ht
      exact ⟨σ, PoolWay.of_loop h hT (hw hT) hl⟩⟩
  rcases hcut with hcut | hcut
  · exact (part_loop mul_loopCode (mulTSeg_placed hcode) hy hgrow _ 0 rfl st hcut).mono fun st' h' ↦ h'.imp_left (fin st')
  · exact .done _ (.inl (fin st hcut))

/-- **The `MUL` table's tasks' loop** (x86-64): from `MulStart` to `MulEnd` or a stop entry (`append_mulTasks_at`). -/
theorem append_mulTasks (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} (hs : MulStart K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ MulEnd K0 rt S C m st' ∨ AtStop st') st :=
  let ⟨m0, σL, hs'⟩ := hs
  (append_mulTasks_at hcode hgrow h hs').mono fun _ h' ↦ h'.imp_left fun h1 ↦ ⟨m0, σL, h1⟩

end

end

#guard_axioms XHead.safeKeep
#guard_axioms mulGap_of
#guard_axioms PoolWay.of_loop
#guard_axioms append_mulStart_at
#guard_axioms append_mulStart
#guard_axioms append_mulTasks_at
#guard_axioms append_mulTasks

end ProverX64V3Clmul.Trace.Append.Body
