module

public import ProverX64V3Clmul.Trace.Append.Body.MulRStart
public import ProverX64V3Clmul.Trace.Append.Body.XFix
public import ProverX64V3Clmul.Trace.Append.Body.XDrop
public import ProverX64V3Clmul.Trace.Append.Body.XDropWay
public import ProverX64V3Clmul.Trace.Append.Body.XWay

/-!
# The frees after a table's dispatch on its inline path (x86-64)

After the `MUL` and `SET` tables' dispatch on the inline path (`XJEndGC` at the test before `dst`'s `free`), `RowSet::append`
frees `dst` and the tasks' `Vec` with the `XOR` table's code (`XDropCode`, `xd_44G` and `xd_103G`). `tab_drop_at` is the one proof,
for a table `tb` but `KECCAK` (after which no table follows) whose resize keeps the bytes `K` (none of them `IN_TASK` or the table's `RowSet` words, `hK`) and whose job's
head writes in `sJobW`, from the tasks' loop's end (`TLoopEndAt`) and the job at the inline path (`TRaw`); `append_mdrop`
(`MulDrop.lean`) and `append_sdrop` (`SetDrop.lean`) are its instances.

What the frees need is carried from what the chain has. At the job's memory (`TRaw`, the resize's state `AState` at `dJ`):

- `TRaw.rtAt`: the runtime's state at the inline path (`RtAt`), from the resize's, the job's words and `IN_TASK` written since;
- `TRaw.way`: with two threads or more, `PoolWay` there for the lines `ln`, from the tasks' loop's start through the loop
  (`PoolWay.of_loop`), the resize (`PoolWay.of_resizeL`, no line the old buffer by `LinesOff`) and the writes
  (`PoolWay.of_writeL`);
- `TRaw.keepK`: the bytes the resize keeps as at the entry, not the runtime's, in no live block;
- `TRaw.keepNL`, `TRaw.keepBlk`: the bytes and the blocks that the table's job does not touch, from its loop's start;
- `TRaw.tabOut`, `TRaw.outAt`: what the table holds after its dispatch and frees, by either path, and `OutAt` there;
- `TRaw.later`: the parts' blocks and the later tables' blocks live, as at the entry, none of the table's bytes, `dst`'s or the
  tasks';
- `TRaw.loose`: with two threads or more, the bytes of the chunks, of the chunks' buffer, of `dst` and of the tasks' block are
  `Loose` at the entry: an old block of the `RowSet` or made of bytes that were the runtime's or unmapped.

Each free keeps `PoolWay` for the lines `ln` (`PoolWay.of_freeW`): the block is no block live at the entry that `PoolWay` keeps
live (`PoolWay.live`: none of the entry's lines or regions) and no line of `ln` (`TlsScratch`): `dst`'s bytes are `Fresh` at the
tasks' end, where those blocks are live and none is the old buffer (`LinesOff`); the tasks' bytes are the runtime's at `σL` or
unmapped at `m0`, where those blocks are live.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **What the end of a table's dispatch writes**, from `d0` to `dE`: memory kept; `IN_TASK` `0`; the table's length `E`; the length of
each chunk from `start / 2 ^ 14` on. Nothing else. -/
structure FixMem (hb ptr it : BitVec 64) (E start Cn : Nat) (d0 dE : DataMem) : Prop where
  kept : Kept d0 dE
  same : SameOutside d0 dE (fun q ↦ InRange it 1 q ∨ InRange (hb + BitVec.ofNat 64 24) 8 q ∨
    ∃ c, start / 16384 ≤ c ∧ c < Cn ∧ InRange (centry ptr c + 16#64) 8 q)
  it0 : WordAt dE it 1 0
  len : WordAt dE (hb + BitVec.ofNat 64 24) 8 E ∧
    ∀ c, start / 16384 ≤ c → c < Cn → WordAt dE (centry ptr c + 16#64) 8 (xLen E c)

/-- The frame's bytes that the `SET` table's job's head writes: the job's words (`jobW`) and the task count at `F + 24`; the
`MUL` table's job's head writes only `jobW`. -/
def sJobW (F q : BitVec 64) : Prop := jobW F q ∨ InRange (slot F 24) 8 q

/-- The frame's bytes that a table's job's head writes: `sJobW`; the `KECCAK` table's also the task count at `F + 128`. -/
def tJobW (tb : Tbl) (F q : BitVec 64) : Prop := sJobW F q ∨ (tb = .kec ∧ InRange (slot F 128) 8 q)

section
variable [Host]

/-- **A table's tasks' loop's end, for what follows the resize**: the loop (`LoopRt`, the parts' words `PartsBytes`) from `m0`
and `σL`, the tasks' `Vec` `hv` and its words and entries, `TabGap` for the bytes `K` the resize keeps, `IN_TASK` not the
runtime's at `σL` and mapped at `m0`, the frame's words that the table's end reads, the table's `RowSet` words at `m0` as at the
entry, with two threads or more `PoolWay` at `σL`, `m0` for the lines `l`, none of them a block of the table or a later one;
the parts' end and count. The parts' array's word at `F + 88` is there for a table but `KECCAK`, whose loop keeps the part's entry
there. `MLoopEndAt` and `SLoopEndAt` are its instances. -/
def TLoopEndAt (tb : Tbl) (K : BitVec 64 → Prop) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σT : RtState)
    (dT : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat) : Prop :=
  LoopRt rt S m0 σL m0.dmem C.F (PartsBytes tb.H (C.Q tb)) (fun _ ↦ False) [] σT hv dT ∧
    (C.Q tb).idx (C.Q tb).P 0 ≤ hv.cap.toNat ∧ WordAt dT (slot C.F 64) 8 hv.ptr.toNat ∧
    WordAt dT (slot C.F 72) 8 ((C.Q tb).idx (C.Q tb).P 0) ∧
    DoneAt dT hv.ptr (C.Q tb) (C.start tb) (C.Q tb).P 0 ∧
    TabGap tb S C m m0 σL K ∧ ¬ σL.own C.it ∧ (m0.dmem.get? C.it).isSome ∧
    WordAt dT (slot C.F 8) 8 C.it.toNat ∧ WordAt dT (slot C.F 80) 8 C.sf.toNat ∧
    WordAt dT (slot C.F 16) 8 (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) ∧
    (tb ≠ .kec → WordAt dT (slot C.F 88) 8 (C.Q tb).pp.toNat) ∧ (∀ q, C.Hdr tb q → m0.dmem.get? q = m.dmem.get? q) ∧
    WordAt dT (slot C.F 56) 8 hv.cap.toNat ∧ (2 ≤ C.T → PoolWay rt C m σL l m0.dmem ∧ LinesOff C l tb) ∧
    WordAt dT (slot C.F 128) 8 ((C.Q tb).ent (C.Q tb).P).toNat ∧ WordAt dT (slot C.F 152) 8 (C.Q tb).P

/-- **A table's job at its inline path's memory `md`**: the resize's and the copy's state at their memory `dJ` (`AState`, the
runtime `σ`, the chunks' `Vec` `hc`, the chunks `cp`; `dst` at `dp`, `DstOk`), for the context `tblCtx C tb` at the tasks' end;
from `dJ` memory kept and changed only in `tJobW tb`, the call's stack and `IN_TASK`; the job's words (`XWords`); `IN_TASK` `1`; the
job's facts (`JobSt`, for the tasks' `Vec` `hv`); a byte in no live block in no row; `IN_TASK` and the table's `RowSet` words in
no live block. `MRaw.toT` and `SRaw.toT` give it. -/
structure TRaw (tb : Tbl) (K : BitVec 64 → Prop) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σT : RtState)
    (dT : DataMem) (hv : VecHdr) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem)
    (md : MachineData) : Prop where
  a : AState rt S m K (tblCtx C tb σT dT) σ hc cp (chunksOf (tblCtx C tb σT dT).E) (chunksOf (tblCtx C tb σT dT).E) dJ
  dst : DstOk (tblCtx C tb σT dT) σ hc cp dp dJ
  kept : Kept dJ md.dmem
  same : SameOutside dJ md.dmem (fun q ↦ tJobW tb C.F q ∨ callSt C.F S q ∨ InRange C.it 1 q)
  words : XWords C.F (chunksOf (tblCtx C tb σT dT).E) dp md.dmem
  it1 : WordAt md.dmem C.it 1 1
  job : JobSt S C m tb hv dp cp σ md
  off : ∀ q, ¬ InLive σ q → OffRows tb.kind (tLayout tb C hv dp cp) q
  itNL : ¬ InLive σ C.it
  hdrNL : ∀ q, C.Hdr tb q → ¬ InLive σ q

end

section
variable [Kraken.Labels]

/-- **Table `tb`'s bytes**: `IN_TASK`, its `RowSet` words, its chunks' rows and its chunks' buffer. -/
def TTab (tb : Tbl) (C : CallG) (hc : VecHdr) (cp : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  InRange C.it 1 q ∨ C.Hdr tb q ∨
    (∃ c < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0), InRange (cp c) tb.cb q) ∨
    InRange hc.ptr (24 * hc.cap.toNat) q

end

section
variable [Host]

/-- **After a table's frees** (directive 13 of the frees' code, placed so that `kF` is its address, the next table's entry), for
the tasks' loop's start `m0`:
the dispatch's end at `stE` (`XJEndGC fc` at `kE`, the test before `dst`'s `free`); `dst` freed from the runtime at `σ` to `σ1`
and memory `d1`, or its capacity (the chunks' count) `0`; the tasks freed from there to `σF` and the machine's memory, or their
capacity `0`; RSP `F`, RBX the `RowSet`, R14 the parts' array; what the runtime's state keeps at `σF` (`RsRt`); the table's bytes
(`TTab`) as at the dispatch's end, not the runtime's; the bytes the resize keeps (`K`) as at the entry, not the runtime's, in no
live block; `IN_TASK` in no live block; the parts' blocks and the later tables' blocks live, their bytes as at the entry; the
frame's words the next table reads (`IN_TASK`'s address, the `RowSet`, the parts, their end and count); with two threads or
more, `PoolWay` at `σF` for the lines `ln`; the tables up to this one finished, the saved registers and the bytes that the call does
not touch as at the entry (`OutAt`). -/
def AtTDroppedAt (fc : FixCuts) (kE kF : Nat) (tb : Tbl) (K : BitVec 64 → Prop) (rt : Runtime) (S : Nat) (C : CallG)
    (m m0 : MachineData) (ln : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  ∃ (σT : RtState) (dT : DataMem) (σL : RtState) (hv : VecHdr) (σ : RtState) (hc : VecHdr)
    (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (md : MachineData) (d0 : DataMem) (stE : MachineState)
    (σ1 : RtState) (d1 : DataMem) (σF : RtState),
    TLoopEndAt tb K rt S C m σT dT m0 σL hv ln ∧ TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md ∧ Kept md.dmem d0 ∧
    MemAt (xSpillM C.F md) 16 (doneTo tb.kind (tLayout tb C hv dp cp) 0 (tLayout tb C hv dp cp).n 0 md.dmem) d0 ∧
    XJEndGC fc kE C.F C.sf (C.sf + BitVec.ofNat 64 tb.H) hc.ptr C.it
      (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) (C.start tb)
      (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) d0 (C.Q tb).pp stE ∧
    ((chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) = 0 ∧ σ1 = σ ∧ d1 = stE.data.dmem) ∨
      (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) ≠ 0 ∧
        XFree rt S C.F σ stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)))) ∧
    ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ st.data.dmem = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF st.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
    st.pc = Host.addrOf kF ∧ reg st.data .rsp = C.F ∧ st.data.df = false ∧ reg st.data .rbx = C.sf ∧
    reg st.data .r14 = (C.Q tb).pp ∧ RsRt rt S m C.F (fun _ ↦ False) (tblCtx C tb σT dT).hb σF st.data.dmem ∧
    (∀ q, TTab tb C hc cp q → st.data.dmem.get? q = stE.data.dmem.get? q ∧ ¬ σF.own q) ∧
    (∀ q, K q → st.data.dmem.get? q = m.dmem.get? q ∧ ¬ σF.own q ∧ ¬ InLive σF q) ∧ ¬ InLive σF C.it ∧
    (∀ b, (b ∈ C.Bp ∨ ∃ t, tb.idx < t.idx ∧ b ∈ C.sfBlk t) →
      b ∈ σF.live ∧ ∀ q, InRange b.1 b.2 q → st.data.dmem.get? q = m.dmem.get? q) ∧
    WordAt st.data.dmem (slot C.F 8) 8 C.it.toNat ∧ WordAt st.data.dmem (slot C.F 80) 8 C.sf.toNat ∧
    WordAt st.data.dmem (slot C.F 88) 8 (C.Q tb).pp.toNat ∧
    WordAt st.data.dmem (slot C.F 128) 8 ((C.Q tb).ent (C.Q tb).P).toNat ∧
    WordAt st.data.dmem (slot C.F 152) 8 (C.Q tb).P ∧
    (2 ≤ C.T → PoolWay rt C m σF ln st.data.dmem) ∧ OutAt (tb.idx + 1) S C m σF st.data.dmem

end

end

public section

/-! ## The fix-up's memory -/

theorem XJEndGC.mem [Host] {fc : FixCuts} {k : Nat} {F rs hb ptr it pp : BitVec 64} {E start Cn : Nat} {d0 : DataMem}
    {st : MachineState} (h : XJEndGC fc k F rs hb ptr it E start Cn d0 pp st) :
    FixMem hb ptr it E start Cn d0 st.data.dmem := ⟨h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2⟩

theorem XJEndR.mem [Host] {fc : FixCuts} {k : Nat} {F rs hb ptr it pp : BitVec 64} {E start Cn : Nat} {d0 : DataMem}
    {st : MachineState} (h : XJEndR fc k F rs hb ptr it E start Cn d0 pp st) :
    FixMem hb ptr it E start Cn d0 st.data.dmem := ⟨h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2⟩

/-! ## The frame's arithmetic -/

theorem sJobW_low {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : sJobW F q) : low F S q := by
  rcases h with h | h
  · exact jobW_low hF h
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  have e24 := hF.slot_toNat (o := 24) (by omega)
  unfold low
  rw [Sym.inRange_iff (by omega)]
  rw [Sym.inRange_iff (by omega)] at h
  omega

theorem tJobW_low {S : Nat} {tb : Tbl} {F q : BitVec 64} (hF : FrameFit S F) (h : tJobW tb F q) : low F S q :=
  h.elim (sJobW_low hF) fun h ↦ slot_range_low hF (by omega) h.2

/-- A frame byte below `F + 24`, from `F + 32` to `F + 96`, from `F + 128` to `F + 136` or from `F + 152` to `F + 168` is neither
the `SET` table's job's writes nor the call's stack. -/
theorem slot_off_sjob {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) {o n : Nat}
    (hon : o + n ≤ 24 ∨ (32 ≤ o ∧ o + n ≤ 96) ∨ (128 ≤ o ∧ o + n ≤ 136) ∨ (152 ≤ o ∧ o + n ≤ 168))
    (hq : InRange (slot F o) n q) : ¬ sJobW F q ∧ ¬ callSt F S q := by
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  have eo := hF.slot_toNat (o := o) (by omega)
  have e24 := hF.slot_toNat (o := 24) (by omega)
  have e96 := hF.slot_toNat (o := 96) (by omega)
  have e136 := hF.slot_toNat (o := 136) (by omega)
  rw [Sym.inRange_iff (by omega)] at hq
  unfold sJobW jobW callSt
  rw [Sym.inRange_iff (by omega), Sym.inRange_iff (by omega), Sym.inRange_iff (by omega), Sym.inRange_iff (by omega)]
  omega

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {tb : Tbl} {K : BitVec 64 → Prop}
  {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {σ : RtState} {hc : VecHdr}
  {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData} {ln : Nat → BitVec 64 × Nat}

/-- **Not `Fresh` at the table's resize's start**: a byte off `low`, not the runtime's at `σL`, mapped at `m0` and none of
the old buffer's. -/
theorem TLoopEndAt.notFresh (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln) {q : BitVec 64} (hlo : ¬ low C.F S q)
    (ho : ¬ σL.own q) (hm : (m0.dmem.get? q).isSome) (hb : ¬ InRegions ((C.hc0 tb).block 24) q) :
    ¬ (tblCtx C tb σT dT).Fresh q := by
  rintro (h1 | h1 | h1)
  · exact (hE.1.ownL q h1).elim ho (isSome_not_isNone hm)
  · change (dT.get? q).isNone = true at h1
    rw [hE.1.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim ho (isSome_not_isNone hm)] at h1
    exact isSome_not_isNone hm h1
  · exact hb h1

/-- **`IN_TASK` and the table's `RowSet` words at the job**: not the runtime's, in no live block, apart from the GOT
slots, off `low`. -/
theorem TRaw.fixedOff (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {q : BitVec 64} (hq : C.Hdr tb q ∨ InRange C.it 1 q) :
    ¬ σ.own q ∧ ¬ InLive σ q ∧ GotApart q 1 ∧ ¬ low C.F S q := by
  obtain ⟨-, -, -, -, -, g, hown, hit0, -, -, -, -, hhdrM, -, -⟩ := id hE
  have oldBlk : ∀ {b}, b ∈ (C.hc0 tb).block 24 → b ∈ C.σ.live := fun hb ↦
    h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
  rcases hq with hH | hit
  · have fx := h.fixed q (.inl (.inl ⟨tb, .inl hH⟩))
    have hlo : ¬ low C.F S q := fun hl ↦ fx.2.2.2.1 (h.low_scr hl)
    refine ⟨fun ho ↦ hE.notFresh hlo (g.hdrOff q hH).1 (by rw [hhdrM q hH]; exact fx.1)
      (fun ⟨b, hb, hin⟩ ↦ fx.2.2.1 ⟨b, oldBlk hb, hin⟩) (r.a.ownR q ho), r.hdrNL q hH, fx.2.2.2.2, hlo⟩
  · obtain rfl := eq_of_inRange_one hit
    have fx := h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hit)))))
    have hlo : ¬ low C.F S C.it := fun hl ↦ fx.2.2.2.1 (h.low_scr hl)
    exact ⟨fun ho ↦ hE.notFresh hlo hown hit0 (fun ⟨b, hb, hin⟩ ↦ fx.2.2.1 ⟨b, oldBlk hb, hin⟩) (r.a.ownR _ ho), r.itNL,
      fx.2.2.2.2, hlo⟩

/-- **The writes from the job's state to the inline path** (the job's words, the call's stack, `IN_TASK`): not the runtime's,
apart from the GOT slots, `low` or `IN_TASK`. -/
theorem TRaw.w1 (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {q : BitVec 64}
    (hq : tJobW tb C.F q ∨ callSt C.F S q ∨ InRange C.it 1 q) :
    ¬ σ.own q ∧ GotApart q 1 ∧ (low C.F S q ∨ InRange C.it 1 q) := by
  have hF : FrameFit S C.F := h.frameFit
  have lowW : ∀ {q}, low C.F S q → ¬ σ.own q ∧ GotApart q 1 ∧ (low C.F S q ∨ InRange C.it 1 q) := fun {q} hlow ↦
    ⟨(r.a.rs.lowOk q hlow).2.1, GotApart.mono h.got fun p hp ↦ by rw [eq_of_inRange_one hp]; exact inRange_le hlow (by omega),
      .inl hlow⟩
  rcases hq with hq | hq | hq
  · exact lowW (tJobW_low hF hq)
  · exact lowW (callSt_low hF hq)
  · have := r.fixedOff h hE (.inr hq)
    exact ⟨this.1, this.2.2.1, .inr hq⟩

/-- **The runtime's state at the table's inline path** (`RtAt`), from the resize's. -/
theorem TRaw.rtAt (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) : RtAt rt σ md.dmem :=
  RtAt.of_same r.a.rs.rt r.kept r.same (fun q hq ↦ (r.w1 h hE hq).1) fun l hl i hi hq ↦
    (r.w1 h hE hq).2.1 l hl i hi (by simp [InRange])

/-- **`PoolWay` at the table's inline path**, with two threads or more: from the tasks' loop's start (`TLoopEndAt`)
through the loop, the resize and the writes since. -/
theorem TRaw.way (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) : PoolWay rt C m σ ln md.dmem := by
  have hP := h.toAppendCallPre
  obtain ⟨hl, -, -, -, -, g, -, -, -, -, -, -, -, -, hw, -, -⟩ := id hE
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 tb.H) q → C.Hdr tb q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  have wJ : PoolWay rt C m σ ln dJ :=
    PoolWay.of_resizeL h hT (X := tblCtx C tb σT dT) (PoolWay.of_loop h hT (hw hT).1 hl)
      (fun _ hi hp _ hb ↦ (hw hT).2.buf (t' := tb) (Nat.le_refl _) hi hp hb) r.a rfl
      (fun b hb ↦ CallG.mem_sfBlks (CallG.buf_sfBlk hb)) (fun b hb ↦ hl.liveL b (g.bufLive b hb)) fun q hq ↦ ⟨tb, hdr32 hq⟩
  refine PoolWay.of_writeL h hT tb wJ r.kept r.same fun q hq ↦ ?_
  obtain ⟨h1, h2, h3⟩ := r.w1 hP hE hq
  exact ⟨h3.elim (fun hl' ↦ .inl (hP.low_scr hl')) fun hi ↦ .inr (.inr (.inl hi)), h1, h2⟩

/-- **The bytes the table's resize keeps** (`K`: the later tables' fixed bytes but `IN_TASK`, `hK`) at the inline path: as at
the entry, mapped there, not the runtime's, in no live block. -/
theorem TRaw.keepK (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (hK : ∀ q, K q → ¬ InRange C.it 1 q ∧ ¬ C.Hdr tb q) (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {q : BitVec 64}
    (hq : K q) :
    md.dmem.get? q = m.dmem.get? q ∧ (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q := by
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨e, hm, ho, hl⟩ := r.a.rs.keep q hq
  have hlo : ¬ low C.F S q := hE.2.2.2.2.2.1.keepLow q hq
  refine ⟨(r.same q fun h' ↦ ?_).trans e, hm, ho, hl⟩
  rcases h' with h' | h' | h'
  · exact hlo (tJobW_low hF h')
  · exact hlo (callSt_low hF h')
  · exact (hK q hq).1 h'

/-- **A byte that the loop, the resize, the copy and the job's head do not write**: in no live block at the loop's start, not the
runtime's there, off the frame's words, the table's `RowSet` words and `IN_TASK`. At the inline path as there, not the runtime's and
in no live block. -/
theorem TRaw.keepNL (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln) (hF : FrameFit S C.F)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {q : BitVec 64} (hlo : ¬ low C.F S q) (hH : ¬ C.Hdr tb q)
    (hit : ¬ InRange C.it 1 q) (hm : (m0.dmem.get? q).isSome) (ho : ¬ σL.own q) (hnl : ¬ InLive σL q) :
    md.dmem.get? q = m0.dmem.get? q ∧ ¬ σ.own q ∧ ¬ InLive σ q := by
  obtain ⟨hl, -, -, -, -, g, -⟩ := id hE
  have hnF := hE.notFresh hlo ho hm fun ⟨b, hb, hin⟩ ↦ hnl ⟨b, g.bufLive b hb, hin⟩
  have hdT : dT.get? q = m0.dmem.get? q := hl.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim ho (isSome_not_isNone hm)
  have hJ : dJ.get? q = dT.get? q := r.a.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim (fun hh ↦ hH (show InRange _ 32 q from
    inRange_le (show InRange _ 24 q from hh) (by omega))) hnF
  have hM : md.dmem.get? q = dJ.get? q := r.same q fun h' ↦
    h'.elim (fun h' ↦ hlo (tJobW_low hF h')) fun h' ↦ h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit
  refine ⟨hM.trans (hJ.trans hdT), fun ho' ↦ hnF (r.a.ownR q ho'), fun ⟨b, hb, hin⟩ ↦ ?_⟩
  by_cases hbT : b ∈ σT.live
  · by_cases hbL : b ∈ σL.live
    · exact hnl ⟨b, hbL, hin⟩
    · exact (hl.growL b hbT hbL q hin).elim ho (isSome_not_isNone hm)
  · exact hnF (r.a.growR b hb hbT q hin)

/-- **The table's blocks are loose at the entry**, with two threads or more: a `Fresh` byte of the resize; a chunk's (an
old chunk of the `RowSet`, the old buffer's, or a block made of `Fresh` bytes); the chunks' buffer's; `dst`'s (`Fresh`); the
tasks' (the runtime's at `σL` or unmapped at `m0`). -/
theorem TRaw.loose (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) :
    (∀ q, (tblCtx C tb σT dT).Fresh q → Loose C.σ C.T C.lines C.regs m.dmem q) ∧
    (∀ c < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0), ∀ q, InRange (cp c) tb.cb q →
      Loose C.σ C.T C.lines C.regs m.dmem q) ∧
    (∀ q, InRange hc.ptr (24 * hc.cap.toNat) q → Loose C.σ C.T C.lines C.regs m.dmem q) ∧
    (∀ q, InRange dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) q →
      Loose C.σ C.T C.lines C.regs m.dmem q) ∧
    (∀ q, InRange hv.ptr (32 * hv.cap.toNat) q → Loose C.σ C.T C.lines C.regs m.dmem q) := by
  obtain ⟨hl, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, -, -⟩ := id hE
  have wT := PoolWay.of_loop h hT (hw hT).1 hl
  have wL := (hw hT).1
  have regsOf : ∀ {b q}, b ∈ C.sfBlks → InRange b.1 b.2 q → Loose C.σ C.T C.lines C.regs m.dmem q := fun hb hin ↦
    .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb)), hin⟩
  have oldL : ∀ {q}, InRegions ((C.hc0 tb).block 24) q → Loose C.σ C.T C.lines C.regs m.dmem q := fun ⟨b, hb, hin⟩ ↦
    regsOf (CallG.mem_sfBlks (CallG.buf_sfBlk hb)) hin
  -- Unmapped at a memory that `PoolWay` relates to the entry.
  have unm : ∀ {σ' : RtState} {d' : DataMem} {q}, PoolWay rt C m σ' ln d' → (d'.get? q).isNone →
      Loose C.σ C.T C.lines C.regs m.dmem q := fun {σ' d' q} w hn ↦ by
    by_cases hm : (m.dmem.get? q).isSome
    · by_contra hL
      exact isSome_not_isNone (w.since.kept q hL hm) hn
    · exact .inl (.inr (.inl (by cases hx : m.dmem.get? q <;> simp_all)))
  have fr : ∀ q, (tblCtx C tb σT dT).Fresh q → Loose C.σ C.T C.lines C.regs m.dmem q := fun q hq ↦ by
    rcases hq with h1 | h1 | h1
    · exact wT.since.own q h1
    · exact unm wT h1
    · exact oldL h1
  have a := r.a
  refine ⟨fr, fun c hc q hin ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ fr q (r.dst.fresh q hq), fun q hq ↦ ?_⟩
  · by_cases hc0 : c < C.c0 tb
    · rw [a.old c hc0] at hin
      exact regsOf (CallG.mem_sfBlks (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc0, rfl⟩))) hin
    · by_cases hL : InLive σT q
      · exact oldL (a.new c (by show C.c0 tb ≤ c; omega) hc q hin hL)
      · exact fr q (a.growR _ (a.chunks c hc) (fun hb ↦ hL ⟨_, hb, hin⟩) q hin)
  · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
    have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    by_cases hbT : (hc.ptr, 24 * hc.cap.toNat) ∈ σT.live
    · by_cases hold : InRegions ((C.hc0 tb).block 24) q
      · exact oldL hold
      · exact absurd ⟨_, hmem, hq⟩ (a.fixed q ⟨_, hbT, hq⟩ hold).2.1
    · exact fr q (a.growR _ (a.live _ hmem).1 hbT q hq)
  · have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    rcases hl.freshT q ⟨_, hmem, hq⟩ with h1 | h1
    · exact wL.since.own q h1
    · exact unm wL h1

/-- **A frame word off the job's words at the tasks' loop's end** (below `F + 24`, from `F + 32` to `F + 96`, at `F + 152`; for a
table but `KECCAK`, at `F + 128`) is the inline path's: the resize keeps the frame, the job's words and the call's stack are apart from it,
`IN_TASK` is not in it. -/
theorem TRaw.frameW (h : AppendCallPre rt S Sw Sd C m) (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {o v : Nat}
    (hon : o + 8 ≤ 24 ∨ (32 ≤ o ∧ o + 8 ≤ 96) ∨ (152 ≤ o ∧ o + 8 ≤ 168) ∨ (tb ≠ .kec ∧ 128 ≤ o ∧ o + 8 ≤ 136))
    (hw : WordAt dT (slot C.F o) 8 v) :
    WordAt md.dmem (slot C.F o) 8 v := by
  have hF : FrameFit S C.F := h.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (h.low_scr hl')
  have ho : o + 8 ≤ 168 := by omega
  refine (r.a.word hF ho hw).of_agree fun i hi ↦ ?_
  have hq := inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)
  have hoff := slot_off_sjob hF (o := o) (n := 8) (by omega) hq
  refine r.same _ fun h' ↦ h'.elim (fun h' ↦ h'.elim hoff.1 fun ⟨hk, h'⟩ ↦ ?_) fun h' ↦ h'.elim hoff.2 fun hin ↦ ?_
  · rcases hon with h1 | h1 | h1 | h1
    pick_goal 4
    · exact h1.1 hk
    all_goals
      have hh := hF.hi
      have eo := hF.slot_toNat (o := o) (by omega)
      have e128 := hF.slot_toNat (o := 128) (by omega)
      change InRange (slot C.F 128) 8 (slot C.F o + BitVec.ofNat 64 i) at h'
      rw [Sym.inRange_iff (by omega)] at hq h'
      omega
  · have e : slot C.F o + BitVec.ofNat 64 i = C.it := eq_of_inRange_one hin
    exact itLow (e ▸ slot_range_low hF ho hq)

/-- **A byte in no live block at the job's runtime, not `IN_TASK` and none of the table's `RowSet` words**, is none of the table's
bytes (`TTab`), `dst`'s or the tasks'. -/
theorem TRaw.offTab (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {q : BitVec 64} (hnl : ¬ InLive σ q)
    (hit : ¬ InRange C.it 1 q) (hH : ¬ C.Hdr tb q) : ¬ TTab tb C hc cp q ∧
      ¬ InRange dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) q ∧
      ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
  refine ⟨?_, fun hd ↦ hnl ⟨_, r.dst.live (Nat.pos_of_ne_zero fun h0 ↦ ?_), hd⟩, fun ht ↦ ?_⟩
  · rintro (hq | hq | ⟨c, hcN, hq⟩ | hq)
    · exact hit hq
    · exact hH hq
    · exact hnl ⟨_, r.a.chunks c hcN, hq⟩
    · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
      exact hnl ⟨_, (r.a.live (hc.ptr, 24 * hc.cap.toNat)
        (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])).1, hq⟩
  · change chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) = 0 at h0
    rw [h0] at hd
    unfold InRange at hd
    omega
  · have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at ht; unfold InRange at ht; simp at ht
    exact hnl ⟨_, (r.job.tlive (hv.ptr, 32 * hv.cap.toNat)
      (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])).1, ht⟩

/-- **A block live at the loop's start that the `RowSet` did not have for the table**, at the table's inline path: live; its bytes
as at the loop's start, mapped there, none of the table's (`TTab`), `dst`'s or the tasks'. -/
theorem TRaw.keepBlk (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {b : BitVec 64 × Nat} (hbL : b ∈ σL.live) (hbn : b ∉ C.sfBlk tb) :
    b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q →
      md.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧ ¬ TTab tb C hc cp q ∧
      ¬ InRange dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) q ∧
      ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
  have hF : FrameFit S C.F := h.frameFit
  have a := r.a
  obtain ⟨hl, -, -, -, -, g, -⟩ := id hE
  have selfB : ∀ {b : BitVec 64 × Nat}, 0 < b.2 → InRange b.1 b.2 b.1 := fun {b} h0 ↦ by unfold InRange; simp; omega
  -- None of the table's old buffer and old chunks.
  have notW : ∀ q, InRange b.1 b.2 q → ¬ InRegions ((C.hc0 tb).block 24) q ∧
      ∀ c < C.c0 tb, ¬ InRange (C.cp0 tb c) tb.cb q := fun q hq ↦
    ⟨fun ⟨b', hb', hin⟩ ↦ inRange_live_apart hl.laL hbL (g.bufLive b' hb') (fun e ↦ hbn (e ▸ CallG.buf_sfBlk hb')) hq hin,
      fun c hc hin ↦ inRange_live_apart hl.laL hbL (g.chunks c hc) (fun e ↦ hbn (e ▸ List.mem_append_right _
        (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))) hq hin⟩
  have hpos : 0 < b.2 := (hl.laL.2.2 _ hbL).2.2.2.2.1
  have hbT := hl.liveL b hbL
  have hbJ : b ∈ σ.live := a.blk b hbT fun hbo ↦ (notW _ (selfB hpos)).1 ⟨b, hbo, selfB hpos⟩
  refine ⟨hbJ, fun q hq ↦ ?_⟩
  have hqL : InLive σL q := ⟨b, hbL, hq⟩
  have hm0 := InLive.mapped hl.laL hqL
  have hlo : ¬ low C.F S q := fun hlw ↦ hl.lowLive q hlw ⟨b, hbT, hq⟩
  have hit' : ¬ InRange C.it 1 q := fun hin ↦ by
    have e := eq_of_inRange_one hin
    subst e
    exact g.itOff hqL
  have hdT : dT.get? q = m0.dmem.get? q :=
    hl.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim (InLive.not_own hl.laL hqL) (isSome_not_isNone hm0)
  have hJ : dJ.get? q = dT.get? q := (a.fixed q ⟨b, hbT, hq⟩ (notW q hq).1).2.2
  have hmd : md.dmem.get? q = dJ.get? q :=
    r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (tJobW_low hF h')) fun h' ↦ h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit'
  refine ⟨hmd.trans (hJ.trans hdT), hm0, ?_,
    fun hd ↦ (r.dst.off q hd).2 ⟨⟨b, hbT, hq⟩, (notW q hq).1⟩, fun ht' ↦ ?_⟩
  · rintro (w | w | ⟨c, hcN, hin⟩ | w)
    · exact hit' w
    · exact (g.hdrOff q w).2 hqL
    · by_cases hc0 : c < C.c0 tb
      · rw [a.old c hc0] at hin
        exact (notW q hq).2 c hc0 hin
      · exact (notW q hq).1 (a.new c (by show C.c0 tb ≤ c; omega) hcN q hin ⟨b, hbT, hq⟩)
    · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at w; unfold InRange at w; simp at w
      exact (a.fixed q ⟨b, hbT, hq⟩ (notW q hq).1).2.1
        ⟨(hc.ptr, 24 * hc.cap.toNat), by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton], w⟩
  · have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at ht'; unfold InRange at ht'; simp at ht'
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    exact (hl.freshT q ⟨_, hmem, ht'⟩).elim (InLive.not_own hl.laL hqL) (isSome_not_isNone hm0)

/-- **A parts' block or a later table's block at the table's inline path**: live at the entry, at the loop's start and at the
job's runtime; its bytes as at the entry, mapped there, none of the table's (`TTab`), `dst`'s or the tasks'. -/
theorem TRaw.later (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {b : BitVec 64 × Nat}
    (hb : b ∈ C.Bp ∨ ∃ t, tb.idx < t.idx ∧ b ∈ C.sfBlk t) :
    b ∈ C.σ.live ∧ b ∈ σL.live ∧ b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q →
      md.dmem.get? q = m.dmem.get? q ∧ (m.dmem.get? q).isSome ∧ ¬ TTab tb C hc cp q ∧
      ¬ InRange dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) q ∧
      ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
  obtain ⟨-, -, -, -, -, g, -⟩ := id hE
  obtain ⟨hbL, hbm⟩ : b ∈ σL.live ∧ ∀ q, InRange b.1 b.2 q → m0.dmem.get? q = m.dmem.get? q := by
    rcases hb with hb | ⟨t', ht', hb⟩
    · exact g.parts b hb
    · exact g.later t' ht' b hb
  obtain ⟨hb0, hbn⟩ : b ∈ C.σ.live ∧ b ∉ C.sfBlk tb := by
    rcases hb with hb | ⟨t', ht', hb⟩
    · exact ⟨h.blk_live (List.mem_append_right _ hb), fun hb' ↦ h.bpOther b hb (CallG.mem_sfBlks hb')⟩
    · exact ⟨h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb)),
        h.sfApart t' tb (fun e ↦ by subst e; exact Nat.lt_irrefl _ ht') b hb⟩
  obtain ⟨hbJ, hbq⟩ := r.keepBlk h hE hbL hbn
  exact ⟨hb0, hbL, hbJ, fun q hq ↦ ⟨(hbq q hq).1.trans (hbm q hq), by rw [← hbm q hq]; exact (hbq q hq).2.1, (hbq q hq).2.2⟩⟩

/-! ## The table finished -/

/-- **The table's blocks at the job's runtime**: live, none of their bytes `dst`'s or the tasks'. -/
theorem TRaw.outBlks (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {b : BitVec 64 × Nat} (hb : b ∈ outBlk tb C hc cp) :
    b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q →
      ¬ InRange dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) q ∧
      ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
  obtain ⟨hl, -, -, -, -, g, -⟩ := id hE
  -- A byte of the tasks' block: live at the tasks' end, none of the old buffer's.
  have task : ∀ {q}, InRange hv.ptr (32 * hv.cap.toNat) q → InRegions (hv.block 32) q ∧ InLive σT q ∧
      ¬ InRegions ((C.hc0 tb).block 24) q := fun {q} hq ↦ by
    have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    refine ⟨⟨_, hmem, hq⟩, ⟨_, (hl.live _ hmem).1, hq⟩, fun ⟨b, hb, hin⟩ ↦ ?_⟩
    exact (hl.freshT q ⟨_, hmem, hq⟩).elim (g.buf q ⟨b, hb, hin⟩).2
      (isSome_not_isNone (InLive.mapped hl.laL ⟨b, g.bufLive b hb, hin⟩))
  rcases mem_outBlk.mp hb with hb | ⟨c, hcN, rfl⟩
  · exact ⟨(r.a.live b hb).1, fun q hq ↦ ⟨fun hd ↦ (r.dst.off q hd).1 ⟨b, hb, hq⟩, fun ht ↦
      (r.a.fixed q (task ht).2.1 (task ht).2.2).2.1 ⟨b, hb, hq⟩⟩⟩
  · exact ⟨r.a.chunks c hcN, fun q hq ↦ ⟨fun hd ↦ r.dst.noChunk q hd c hcN hq, fun ht ↦
      (r.job.rowOff c hcN q hq).1 (task ht).1⟩⟩

/-- **The table's bytes at the job's runtime**: mapped, not the runtime's, off the frame's words and `IN_TASK`, as at the
copy's end. -/
theorem TRaw.outOff (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {q : BitVec 64} (hq : OutB tb C hc cp q) :
    (md.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ low C.F S q ∧ ¬ InRange C.it 1 q ∧ md.dmem.get? q = dJ.get? q := by
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨hl, -, -, -, -, g, -, -, -, -, -, -, hhdrM, -⟩ := id hE
  have same : ¬ low C.F S q → ¬ InRange C.it 1 q → md.dmem.get? q = dJ.get? q := fun hlo hit ↦ r.same q fun h' ↦
    h'.elim (fun h' ↦ hlo (tJobW_low hF h')) fun h' ↦ h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit
  rcases hq.blk with hH | ⟨b, hb, hin⟩
  · obtain ⟨f1, f2, -, f4⟩ := r.fixedOff h hE (.inl hH)
    have hit := (h.hdrApart tb q hH).2.2.1
    have fx := h.fixed q (.inl (.inl ⟨tb, .inl hH⟩))
    have hm0 : (m0.dmem.get? q).isSome := by rw [hhdrM q hH]; exact fx.1
    have ho := (g.hdrOff q hH).1
    have hmT : (dT.get? q).isSome := hl.kept q ho hm0
    refine ⟨r.kept q (r.a.kept q (fun h' ↦ h'.elim (fun h' ↦ (hl.ownL q h').elim ho (isSome_not_isNone hm0))
      fun ⟨b, hb, hin⟩ ↦ (g.hdrOff q hH).2 ⟨b, g.bufLive b hb, hin⟩) hmT), f1, f4, hit, same f4 hit⟩
  · have hL : InLive σ q := ⟨b, (r.outBlks hE hb).1, hin⟩
    have hlo : ¬ low C.F S q := fun hl' ↦ (r.job.lowOk q hl').2 hL
    have hit : ¬ InRange C.it 1 q := fun hi ↦ by
      have e := eq_of_inRange_one hi
      subst e
      exact r.itNL hL
    exact ⟨hL.mapped r.job.la, hL.not_own r.job.la, hlo, hit, same hlo hit⟩

/-- **With two threads or more, the table's blocks are none of the workers' lines**: a line is live at the loop's start and is none of
the blocks that the `RowSet` had for the table (`LinesOff`). -/
theorem TRaw.outLine (h : AppendCallPre rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {b : BitVec 64 × Nat} (hb : b ∈ outBlk tb C hc cp) :
    ∀ i < C.T, 0 < (ln i).2 → lineBlock (ln i) ≠ b := fun i hi hp e ↦ by
  obtain ⟨hl, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, -⟩ := id hE
  have hbL := ((hw hT).1.tls i hi).2.1 hp
  have hpos := (hl.laL.2.2 _ hbL).2.2.2.2.1
  have self : InRange (lineBlock (ln i)).1 (lineBlock (ln i)).2 (lineBlock (ln i)).1 := by unfold InRange; simp; exact hpos
  exact ((r.keepBlk h hE hbL (((hw hT).2 i hi hp).1 tb (Nat.le_refl _))).2 _ self).2.2.1 (.inr (outB_of_blk hb (e ▸ self)))

/-- **With two threads or more, the table's bytes are loose and in no line.** -/
theorem TRaw.outPool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {q : BitVec 64} (hq : OutB tb C hc cp q) :
    Loose C.σ C.T C.lines C.regs m.dmem q ∧ ∀ i < C.T, ¬ InRange (lineBlock (ln i)).1 (lineBlock (ln i)).2 q := by
  have hP := h.toAppendCallPre
  have lv : ∀ {i}, i < C.T → InRange (lineBlock (ln i)).1 (lineBlock (ln i)).2 q →
      0 < (ln i).2 ∧ lineBlock (ln i) ∈ σ.live := fun {i} hi hin ↦ by
    have hp : 0 < (ln i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
      simp only [lineBlock, lineBytes, InRange, h0] at hin
      omega
    exact ⟨hp, ((r.way h hT hE).tls i hi).2.1 hp⟩
  rcases hq.blk with hH | ⟨b, hb, hin⟩
  · exact ⟨hdr_loose hP hH, fun i hi hin ↦ r.hdrNL q hH ⟨_, (lv hi hin).2, hin⟩⟩
  · obtain ⟨-, lch, lbf, -⟩ := r.loose h hT hE
    refine ⟨?_, fun i hi hin' ↦ inRange_live_apart r.job.la (lv hi hin').2 (r.outBlks hE hb).1
      (r.outLine hP hT hE hb i hi (lv hi hin').1) hin' hin⟩
    rcases outB_of_blk hb hin with hH | ⟨c, hc', hq⟩ | hq
    · exact hdr_loose hP hH
    · exact lch c hc' q hq
    · exact lbf q hq

/-- **What the table holds after its dispatch and frees** (`TabOut`), by either path: `dM` the memory before the rows, which has the
table's bytes as at the job; `d1` after them; `dE` after the lengths (`FixMem`); `d` with the table's bytes as `dE`. -/
theorem TRaw.tabOut (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {dM d1 d : DataMem}
    (hM : ∀ q, OutB tb C hc cp q → dM.get? q = md.dmem.get? q)
    (hD : ∀ q, OutB tb C hc cp q →
      d1.get? q = (doneTo tb.kind (tLayout tb C hv dp cp) 0 (tLayout tb C hv dp cp).n 0 dM).get? q)
    {dE : DataMem}
    (hx : FixMem (C.sf + BitVec.ofNat 64 tb.H) hc.ptr C.it (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)
      (C.start tb) (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) d1 dE)
    (hF : ∀ q, OutB tb C hc cp q → d.get? q = dE.get? q) : TabOut tb C m hc cp d := by
  obtain ⟨-, hs, -, hln, hls⟩ := hx
  obtain ⟨hl, -, -, -, -, g, -⟩ := id hE
  -- A block live at the loop's start: its bytes at the tasks' end.
  have keepT : ∀ {b : BitVec 64 × Nat} {q}, b ∈ σL.live → InRange b.1 b.2 q → dT.get? q = m0.dmem.get? q ∧ InLive σT q :=
    fun {b q} hb hq ↦ by
      have hLT : InLive σT q := ⟨b, hl.liveL b hb, hq⟩
      have hL : InLive σL q := ⟨b, hb, hq⟩
      exact ⟨hl.same q fun h' ↦ h'.elim (fun h' ↦ hl.lowLive q h' hLT) fun h' ↦
        h'.elim (hL.not_own hl.laL) (isSome_not_isNone (hL.mapped hl.laL)), hLT⟩
  refine tabOut_of (X := tblCtx C tb σT dT) (hv := hv) (dp := dp) (dM := dM) (d1 := d1) (dE := dE) h rfl rfl rfl rfl
    rfl rfl r.a (fun q hq ↦ ?_) (fun c hc' q hq ↦ ⟨(keepT (g.chunks c hc') hq).2, fun ⟨b, hb, hin⟩ ↦ ?_,
      (keepT (g.chunks c hc') hq).1.trans (g.chunksM c hc' q hq)⟩) r.hdrNL (fun q hq ↦ (r.outOff h hE hq).2.2.2.1)
    (fun q hq ↦ (hM q hq).trans (r.outOff h hE hq).2.2.2.2) hD hs hln hls hF
  · obtain ⟨b, hb, hin⟩ := id hq
    exact (keepT (g.bufLive b hb) hin).1.trans (g.buf q hq).1
  · refine inRange_live_apart hl.laL (g.chunks c hc') (g.bufLive b hb) (fun e ↦ h.chunkNe tb c hc' (e.trans ?_)) hq hin
    unfold VecHdr.block at hb
    split at hb
    · exact absurd hb List.not_mem_nil
    · exact List.mem_singleton.mp hb

/-- **The table passed** (`OutAt`), by either path, from its loop's start: given, from the job's runtime `σ` and memory `md` to the
frees' end `σF`, `dF`, that a byte off the pool, the frame's words, the lines `ln`, the table's bytes, `dst` and the tasks is kept
(`hkeep`), that a mapped byte in no live block stays so (`hnl`), that a block that is no line, `dst`'s or the tasks' stays live
(`hlv`) and is none of the new lines `lF` (`hln`); and what the table holds there. -/
theorem TRaw.outAt (h : AppendCallSite rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {σF : RtState} {dF : DataMem} {lF : Nat → BitVec 64 × Nat}
    (hthr : SameThreads σ σF)
    (hkeep : ∀ q, (2 ≤ C.T → (¬ PoolMem C.p C.wp C.T m.dmem q ∧ ¬ LateMem C.σ C.T C.tbs q) ∧
        ∀ i < C.T, ¬ InRange (lineBlock (ln i)).1 (lineBlock (ln i)).2 q) →
      ¬ low C.F S q → (md.dmem.get? q).isSome → ¬ σ.own q → ¬ TTab tb C hc cp q →
      ¬ InRange dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) q →
      ¬ InRange hv.ptr (32 * hv.cap.toNat) q → dF.get? q = md.dmem.get? q ∧ ¬ σF.own q)
    (hnl : ∀ q, (md.dmem.get? q).isSome → ¬ σ.own q → ¬ InLive σ q → ¬ InLive σF q)
    (hlv : ∀ b ∈ σ.live, (2 ≤ C.T → ∀ i < C.T, 0 < (ln i).2 → lineBlock (ln i) ≠ b) →
      (∀ q, InRange b.1 b.2 q → ¬ InRange dp (8 * chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) q ∧
        ¬ InRange hv.ptr (32 * hv.cap.toNat) q) → b ∈ σF.live)
    (hln : 2 ≤ C.T → ∀ b ∈ σ.live, (∀ i < C.T, 0 < (ln i).2 → lineBlock (ln i) ≠ b) →
      ∀ i < C.T, 0 < (lF i).2 → lineBlock (lF i) ≠ b)
    (htls : 2 ≤ C.T → TlsScratch σF C.T C.tbs C.off lF dF) (hout : TabOut tb C m hc cp dF)
    (hhdr : ∀ q, C.Hdr tb q → ¬ σF.own q) : OutAt (tb.idx + 1) S C m σF dF := by
  have hP := h.toAppendCallPre
  obtain ⟨hl, -, -, -, -, g, -, -, -, -, -, -, -, -, hw, -⟩ := id hE
  have self : ∀ {b : BitVec 64 × Nat}, 0 < b.2 → InRange b.1 b.2 b.1 := fun {b} h0 ↦ by unfold InRange; simp; exact h0
  -- A line with a byte `q`: a block live at the job's runtime.
  have lv : 2 ≤ C.T → ∀ {i q}, i < C.T → InRange (lineBlock (ln i)).1 (lineBlock (ln i)).2 q →
      0 < (ln i).2 ∧ lineBlock (ln i) ∈ σ.live := fun hT {i q} hi hin ↦ by
    have hp : 0 < (ln i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
      simp only [lineBlock, lineBytes, InRange, h0] at hin
      omega
    exact ⟨hp, ((r.way h hT hE).tls i hi).2.1 hp⟩
  -- A block live at the loop's start that the `RowSet` did not have for the table is none of the table's after it.
  have notOut : ∀ {b}, b ∈ σL.live → b ∉ C.sfBlk tb → b ∉ outBlk tb C hc cp := fun {b} hb hn hb' ↦
    have hs := self (hl.laL.2.2 _ hb).2.2.2.2.1
    ((r.keepBlk hP hE hb hn).2 _ hs).2.2.1 (.inr (outB_of_blk hb' hs))
  refine g.saved.next h ((hl.threads.trans r.a.threads).trans hthr) (hc := hc) (cp := cp) (fun q ⟨hlo, hH, hit, hp⟩ hm ho hn ↦ ?_) (fun b hb hbn hp ↦ ?_)
    { out := hout
      hdr := fun q hq ↦
        have o := r.outOff hP hE (.inl hq)
        ⟨hhdr q hq, hnl q o.1 o.2.1 (r.hdrNL q hq)⟩
      live := fun b hb ↦ hlv b (r.outBlks hE hb).1 (fun hT ↦ r.outLine hP hT hE hb) (r.outBlks hE hb).2
      other := fun b hb ↦ ⟨fun fb ↦ notOut (g.saved.foreign b fb).1 (fun hx ↦ fb.notSf (CallG.mem_sfBlks hx)) hb,
        fun t ht hb' ↦ notOut (g.later t ht b hb').1
          (h.sfApart t tb (fun e ↦ by subst e; exact Nat.not_succ_le_self _ ht) b hb') hb⟩
      loose := fun hT b hb q hq ↦ (r.outPool h hT hE (outB_of_blk hb hq)).1
      lines := fun hT l hl' b hb i hi hp ↦ by
        rw [lines_eq hl' (htls hT) hi] at hp ⊢
        exact hln hT b (r.outBlks hE hb).1 (r.outLine hP hT hE hb) i hi hp }
  · obtain ⟨e, ho', hn'⟩ := r.keepNL hE hP.frameFit hlo hH hit hm ho hn
    obtain ⟨nT, nd, nt⟩ := r.offTab hn' hit hH
    have hm' : (md.dmem.get? q).isSome := by rw [e]; exact hm
    have k := hkeep q (fun hT ↦ ⟨hp hT, fun i hi hin ↦ hn' ⟨_, (lv hT hi hin).2, hin⟩⟩) hlo hm' ho' nT nd nt
    exact ⟨k.1.trans e, k.2, hnl q hm' ho' hn'⟩
  · obtain ⟨hbJ, hbq⟩ := r.keepBlk hP hE hb hbn
    have lne : 2 ≤ C.T → ∀ i < C.T, 0 < (ln i).2 → lineBlock (ln i) ≠ b := fun hT ↦ (hp hT).2 ln (hw hT).1.tls
    refine ⟨hlv b hbJ lne fun q hq ↦ (hbq q hq).2.2.2, fun q hq ↦ ?_, notOut hb hbn, fun hT l hl' i hi hp' ↦ ?_⟩
    · obtain ⟨e, hm, nT, nd, nt⟩ := hbq q hq
      have hL : InLive σ q := ⟨b, hbJ, hq⟩
      exact (hkeep q (fun hT ↦ ⟨(hp hT).1 q hq, fun i hi hin ↦ inRange_live_apart r.job.la (lv hT hi hin).2 hbJ
        (lne hT i hi (lv hT hi hin).1) hin hq⟩) (fun hl' ↦ (r.job.lowOk q hl').2 hL) (by rw [e]; exact hm)
        (hL.not_own r.job.la) nT nd nt).1.trans e
    · rw [lines_eq hl' (htls hT) hi] at hp' ⊢
      exact hln hT b hbJ (lne hT) i hi hp'

/-- **A table's frees** (x86-64): from the end of its dispatch on the inline path (`XJEndGC fc` at `kE`, after `TLoopEndAt`
and `TRaw`), for a call with `AppendCallSite`, under `free`'s contract `FreeSpec` at the call's stack, the frees' code `seg`
(the `XOR` table's, `XDropCode`), placed at `kD` with its first test at `kE + fc.iEnd`, frees `dst` and the tasks (each unless its
capacity is `0`) and reaches directive 13 (`AtTDroppedAt`), with `PoolWay` kept for the lines `ln`. -/
theorem tab_drop_at (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S) {tb : Tbl} (hne : tb ≠ .kec) {K : BitVec 64 → Prop}
    {ln : Nat → BitVec 64 × Nat} (hpcO : tb.kind.pcOff + 4 ≤ tb.kind.size) (hbrO : tb.kind.brOff + 4 ≤ tb.kind.size)
    (hK : ∀ q, K q → ¬ InRange C.it 1 q ∧ ¬ C.Hdr tb q) {fc : FixCuts} {kE kD : Nat} {seg : List Directive}
    (hX : XDropCode seg) (hp : Placed seg kD) (hkD : kE + fc.iEnd = kD + 2) {σT : RtState} {dT : DataMem}
    {m0 : MachineData} {σL : RtState} {hv : VecHdr} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {dJ : DataMem} {md : MachineData} {d203 : DataMem} {st : MachineState}
    (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln) (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md)
    (hk : Kept md.dmem d203)
    (hm : MemAt (xSpillM C.F md) 16 (doneTo tb.kind (tLayout tb C hv dp cp) 0 (tLayout tb C hv dp cp).n 0 md.dmem) d203)
    (hx : XJEndGC fc kE C.F C.sf (C.sf + BitVec.ofNat 64 tb.H) hc.ptr C.it
      (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) (C.start tb)
      (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) d203 (C.Q tb).pp st) :
    Eventually (step1 Host.exe) (AtTDroppedAt fc kE (kD + 13) tb K rt S C m m0 ln) st := by
  have hx' := hx
  obtain ⟨⟨hpc, hrsp, hdf, hrbx, hk2, hs2, -⟩, hr14⟩ := hx'
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hla0 := hP.pre.2.2.1
  have J := r.job
  have offOf := r.off
  obtain ⟨hl, -, -, -, -, g, -, -, hwtlsT, hwsfT, -, hwppT, hhdrM, hcapT, hw, hlastT, hPT⟩ := id hE
  have hcon := (tabCtxK rfl hpcO hbrO hP J).hc
  have la : LiveApart σ md.dmem := J.la
  have rtM : RtAt rt σ md.dmem := r.rtAt hP hE
  have a := r.a
  set N := chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) with hN
  have hcap : N ≤ hc.cap.toNat := a.capC
  have oldBlk : ∀ {b}, b ∈ (C.hc0 tb).block 24 → b ∈ C.σ.live := fun hb ↦
    hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
  -- A byte of a live block at `σ`: not the runtime's, apart from the GOT slots, off `low`.
  have liveW : ∀ {b : BitVec 64 × Nat}, b ∈ σ.live → ∀ {q}, InRange b.1 b.2 q →
      ¬ σ.own q ∧ GotApart q 1 ∧ ¬ low C.F S q := fun {b} hb {q} hq ↦
    ⟨InLive.not_own la ⟨b, hb, hq⟩, GotApart.mono (rtM.2.2.2.1 _ hb) fun p hp ↦ by rw [eq_of_inRange_one hp]; exact hq,
      fun hlow ↦ (J.lowOk q hlow).2 ⟨b, hb, hq⟩⟩
  -- The table's `RowSet` words are mapped at the inline path: as at the tasks' end there, or the chunks' `Vec`'s, which the
  -- resize keeps mapped.
  have hdrMd : ∀ q, C.Hdr tb q → (md.dmem.get? q).isSome := fun q hH ↦ by
    have fx := hP.fixed q (.inl (.inl ⟨tb, .inl hH⟩))
    have hlo : ¬ low C.F S q := fun hl' ↦ fx.2.2.2.1 (hP.low_scr hl')
    have hm0 : (m0.dmem.get? q).isSome := by rw [hhdrM q hH]; exact fx.1
    by_cases hb : hdr (C.sf + BitVec.ofNat 64 tb.H) q
    · exact r.kept q (a.rs.hdrOk q hb).1
    · have hnF := hE.notFresh hlo (g.hdrOff q hH).1 hm0 (fun ⟨b, hb', hin⟩ ↦ fx.2.2.1 ⟨b, oldBlk hb', hin⟩)
      have hdT : dT.get? q = m0.dmem.get? q :=
        hl.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim (g.hdrOff q hH).1 (isSome_not_isNone hm0)
      have hJ : dJ.get? q = dT.get? q := a.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim hb hnF
      refine r.kept q ?_
      rw [hJ, hdT]
      exact hm0
  have hbufM : 0 < hc.cap.toNat → (hc.ptr, 24 * hc.cap.toNat) ∈ σ.live := fun h0 ↦ by
    have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at h0; simp at h0
    exact (a.live _ (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])).1
  -- The writes from the inline path to the dispatch's end.
  have hkE : Kept md.dmem st.data.dmem := fun q hq ↦ hk2 q (hk q hq)
  have hsE : SameOutside md.dmem st.data.dmem (fun q ↦ InRange (slot C.F 32) 16 q ∨
      ¬ OffRows tb.kind (tLayout tb C hv dp cp) q ∨ InRange C.it 1 q ∨
      InRange (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, C.start tb / 16384 ≤ c ∧ c < N ∧ InRange (centry hc.ptr c + 16#64) 8 q) := fun q hq ↦ by
    rw [hs2 q fun h' ↦ hq (.inr (.inr h')), hm q fun hsc ↦ hq (.inl (xSpillM_scratch.mp hsc))]
    exact doneTo_out hcon (Classical.not_not.mp fun h' ↦ hq (.inr (.inl h'))) 0 _ 0 md.dmem
  have wr2 : ∀ q, (InRange (slot C.F 32) 16 q ∨ ¬ OffRows tb.kind (tLayout tb C hv dp cp) q ∨ InRange C.it 1 q ∨
      InRange (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, C.start tb / 16384 ≤ c ∧ c < N ∧ InRange (centry hc.ptr c + 16#64) 8 q) →
      ¬ σ.own q ∧ GotApart q 1 ∧ (InRange (slot C.F 32) 16 q ∨ ¬ low C.F S q) ∧
      (low C.F S q ∨ (∃ c < N, InRange (cp c) tb.cb q) ∨ InRange C.it 1 q ∨ C.Hdr tb q ∨
        InRange hc.ptr (24 * hc.cap.toNat) q) := by
    intro q hq
    rcases hq with hq | hq | hq | hq | ⟨c, -, hcN, hq⟩
    · have hlow := slot_range_low hF (by omega) hq
      exact ⟨(a.rs.lowOk q hlow).2.1,
        GotApart.mono hP.got fun p hp ↦ by rw [eq_of_inRange_one hp]; exact inRange_le hlow (by omega), .inl hq, .inl hlow⟩
    · by_contra hP'
      refine hq fun i _ hi0 hr0 ↦ hP' ?_
      have hi : i < (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) := hi0
      have hr : rowReg tb.kind cp i q := hr0
      have hposn := (C.Q tb).tpos_idx0 (C.start tb) _ (Nat.le_refl _)
      have hcN : i / 16384 < N := by
        rw [hposn] at hi
        rw [hN]
        unfold chunksOf
        omega
      have ecb : tb.cb = tb.kind.size * 16384 := Nat.mul_comm _ _
      have hlv0 : (cp (i / 16384), tb.cb) ∈ σ.live := a.chunks _ hcN
      have hlv : (cp (i / 16384), tb.kind.size * 16384) ∈ σ.live := ecb ▸ hlv0
      have hin := inBlock_inRange (row_inBlock tb.kind cp i (la.2.2 _ hlv).2.1) (la.2.2 _ hlv).2.1 hr
      obtain ⟨w1, w2, w3⟩ := liveW hlv hin
      exact ⟨w1, w2, .inr w3, .inr (.inl ⟨_, hcN, ecb ▸ hin⟩)⟩
    · obtain ⟨f1, -, f3, f4⟩ := r.fixedOff hP hE (.inr hq)
      exact ⟨f1, f3, .inr f4, .inr (.inr (.inl hq))⟩
    · have hH : C.Hdr tb q := show InRange (C.sf + BitVec.ofNat 64 tb.H) 32 q from inRange_of_add hq (by omega) (by omega)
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
  have ht := (append_call_pre hP).rtab tb
  have hyy := (append_call_pre hP).thyp tb
  have hry : RHyp S C.F (fun _ ↦ False) (tblCtx C tb σT dT).hb :=
    ⟨hyy.frame, hyy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hyy.keepLow q (hyy.zKeep q (ht.zHdr q hq)),
      fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  have hrE : RsRt rt S m C.F (fun _ ↦ False) (tblCtx C tb σT dT).hb σ st.data.dmem :=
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
  have hEn : C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0 < 2 ^ 62 := hP.rowsLt tb
  have hc64 : N < 2 ^ 64 := by rw [hN]; unfold chunksOf; omega
  have hcw : WordAt st.data.dmem (slot C.F 104) 8 N := fw (by omega) (by omega) r.words.dcap
  have hpw : WordAt st.data.dmem (slot C.F 112) 8 dp.toNat := fw (by omega) (by omega) r.words.dptr
  have htc : WordAt st.data.dmem (slot C.F 56) 8 hv.cap.toNat := fw (by omega) (by omega) (r.frameW hP (by omega) hcapT)
  have htp : WordAt st.data.dmem (slot C.F 64) 8 hv.ptr.toNat := fw (by omega) (by omega) J.ptr
  have hl1 : N ≠ 0 → (dp, 8 * N) ∈ σ.live := fun h0 ↦ r.dst.live (Nat.pos_of_ne_zero h0)
  -- The tasks' block.
  have tasksB : ∀ {q}, InRange hv.ptr (32 * hv.cap.toNat) q → (hv.ptr, 32 * hv.cap.toNat) ∈ σ.live ∧ InLive σT q ∧
      ¬ InRegions ((C.hc0 tb).block 24) q := fun {q} hq ↦ by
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
  have tabOff : ∀ q, TTab tb C hc cp q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ low C.F S q ∧
      ¬ InRange dp (8 * N) q ∧ ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
    intro q hq
    rcases hq with hq | hq | ⟨c, hcN, hq⟩ | hq
    · obtain ⟨f1, f2, -, f4⟩ := r.fixedOff hP hE (.inr hq)
      obtain rfl := eq_of_inRange_one hq
      have hm1 := r.it1.1 0 (by decide)
      rw [add_ofNat_zero] at hm1
      exact ⟨hkE _ hm1, f1, f4, fun hd ↦ f2 (dstL hd), fun ht' ↦ f2 ⟨_, (tasksB ht').1, ht'⟩⟩
    · obtain ⟨f1, f2, -, f4⟩ := r.fixedOff hP hE (.inl hq)
      have hm1 := hdrMd q hq
      exact ⟨hkE _ hm1, f1, f4, fun hd ↦ f2 (dstL hd), fun ht' ↦ f2 ⟨_, (tasksB ht').1, ht'⟩⟩
    · have hlv : (cp c, tb.cb) ∈ σ.live := a.chunks c hcN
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
  have tabOf : ∀ {q}, ((∃ c < N, InRange (cp c) tb.cb q) ∨ InRange C.it 1 q ∨ C.Hdr tb q ∨
      InRange hc.ptr (24 * hc.cap.toNat) q) → TTab tb C hc cp q := fun {q} h' ↦ by
    rcases h' with h' | h' | h' | h'
    · exact .inr (.inr (.inl h'))
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inr h'))
  have keepE : ∀ q, K q → st.data.dmem.get? q = m.dmem.get? q ∧ (st.data.dmem.get? q).isSome ∧
      ¬ σ.own q ∧ ¬ low C.F S q ∧ ¬ InRange dp (8 * N) q ∧ ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
    intro q hq
    obtain ⟨e, hm0, ho, hnl⟩ := r.keepK hP hE hK hq
    have hlo : ¬ low C.F S q := g.keepLow q hq
    obtain ⟨nT, nd, nt⟩ := r.offTab hnl (hK q hq).1 (hK q hq).2
    have e2 : st.data.dmem.get? q = md.dmem.get? q := hsE q fun h' ↦ (wr2 q h').2.2.2.elim hlo fun h'' ↦ nT (tabOf h'')
    exact ⟨e2.trans e, hkE q (by rw [e]; exact hm0), ho, hlo, nd, nt⟩
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have selfB : ∀ {b : BitVec 64 × Nat}, 0 < b.2 → InRange b.1 b.2 b.1 := fun {b} h0 ↦ by unfold InRange; simp; omega
  have hpc' : st.pc = Host.addrOf (kD + 2) := by rw [hpc, hkD]
  have stkLow : ∀ {q}, ¬ low C.F S q → ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q :=
    fun hl' hs ↦ hl' (inRange_le hs (by omega))
  refine (xd_44G hX hp hfree hry hrE hpc' hrsp hdf hc64 hcw hpw hl1).bind fun st1 hst1 ↦ ?_
  obtain ⟨hpc1, hrsp1, hdf1, hrbx1, hr141, hcase1⟩ := hst1
  -- After `dst`'s free: the runtime at `σ1`.
  obtain ⟨σ1, hr1, hdst⟩ : ∃ σ1, RsRt rt S m C.F (fun _ ↦ False) (tblCtx C tb σT dT).hb σ1 st1.data.dmem ∧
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
  refine (xd_103G hX hp hfree hry hr1 hpc1 hrsp1 hdf1 (hv.cap.isLt) htc1 htp1 hl2).mono fun st2 hst2 ↦ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hrbx2, hr142, hcase2⟩ := hst2
  obtain ⟨σF, hrF, htask, keep2⟩ : ∃ σF, RsRt rt S m C.F (fun _ ↦ False) (tblCtx C tb σT dT).hb σF st2.data.dmem ∧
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
  have tabF : ∀ q, TTab tb C hc cp q → st2.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σF.own q := fun q hq ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := tabOff q hq
    obtain ⟨e1, e2, e3⟩ := keep1 q h1 h2 h3 h4
    exact ⟨(keep2 q e2 e3 h3 h5).1.trans e1, (keep2 q e2 e3 h3 h5).2⟩
  -- The pool's way: the writes since the inline path, then each free.
  have wayF : 2 ≤ C.T → PoolWay rt C m σF ln st2.data.dmem := fun hT ↦ by
    obtain ⟨-, lch, lbf, lds, ltk⟩ := r.loose h hT hE
    have wT := PoolWay.of_loop h hT (hw hT).1 hl
    have wL := (hw hT).1
    have wE : PoolWay rt C m σ ln st.data.dmem :=
      PoolWay.of_writeL h hT tb (r.way h hT hE) hkE hsE fun q hq ↦ by
        obtain ⟨w1, w2, -, w4⟩ := wr2 q hq
        refine ⟨?_, w1, w2⟩
        rcases w4 with w4 | ⟨c, hc', hin⟩ | w4 | w4 | w4
        · exact .inl (hP.low_scr w4)
        · exact .inr (.inl (lch c hc' q hin))
        · exact .inr (.inr (.inl w4))
        · exact .inr (.inr (.inr w4))
        · exact .inr (.inl (lbf q w4))
    have self : ∀ {b : BitVec 64 × Nat}, 0 < b.2 → InRange b.1 b.2 b.1 := fun {b} h0 ↦ by unfold InRange; simp; omega
    have regsSf : ∀ {b}, b ∈ C.sfBlks → b ∈ C.regs := fun hb ↦
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))
    have w1 : PoolWay rt C m σ1 ln st1.data.dmem := by
      rcases hdst with ⟨-, rfl, hd⟩ | ⟨h0, x⟩
      · rw [hd]; exact wE
      · -- `dst`'s block: made of bytes `Fresh` at the tasks' end, where a block live at the entry and none of its lines or
        -- regions is live (`PoolWay.live`), and so is each line of `ln` (`TlsScratch`), none of them the old buffer.
        have laT : LiveApart σT dT := hl.rt.2.1
        have dstNot : ∀ {b0 : BitVec 64 × Nat}, b0 ∈ σT.live → (∀ b' ∈ (C.hc0 tb).block 24, b0 ≠ b') →
            b0 ≠ (dp, 8 * N) := fun {b0} hb0 hnb e ↦ by
          have hq0 := self (laT.2.2 _ hb0).2.2.2.2.1
          rw [e] at hq0 hb0 hnb
          have hlT : InLive σT dp := ⟨_, hb0, hq0⟩
          rcases r.dst.fresh dp hq0 with h1 | h1 | ⟨b', hb', hin'⟩
          · exact InLive.not_own laT hlT h1
          · exact isSome_not_isNone (InLive.mapped laT hlT) h1
          · exact inRange_live_apart laT hb0 (hl.liveL b' (g.bufLive b' hb')) (hnb b' hb') hq0 hin'
        refine PoolWay.of_freeW h hT wE x (hl1 h0) lds (fun bk hbk hnl hnr ↦ dstNot (wT.live bk hbk hnl hnr)
          fun b' hb' e ↦ hnr (e ▸ regsSf (CallG.mem_sfBlks (CallG.buf_sfBlk hb')))) fun i hi hp ↦
          dstNot ((wT.tls i hi).2.1 hp) fun b' hb' ↦ (hw hT).2.buf (t' := tb) (Nat.le_refl _) hi hp hb'
    rcases htask with ⟨-, rfl, hd⟩ | ⟨h0, x⟩
    · rw [hd]; exact w1
    · -- The tasks' block: made of bytes the runtime's at `σL` or unmapped at `m0`, where a block live at the entry and none
      -- of its lines or regions is live, and so is each line of `ln`.
      have hc0 : hv.cap ≠ 0 := fun e' ↦ h0 (by rw [e']; rfl)
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      have tNot : ∀ {b0 : BitVec 64 × Nat}, b0 ∈ σL.live → b0 ≠ (hv.ptr, 32 * hv.cap.toNat) := fun {b0} hb0 e ↦ by
        have hq0 := self (hl.laL.2.2 _ hb0).2.2.2.2.1
        rw [e] at hq0 hb0
        rcases hl.freshT _ ⟨_, hmem, hq0⟩ with h1 | h1
        · exact InLive.not_own hl.laL ⟨_, hb0, hq0⟩ h1
        · exact isSome_not_isNone (InLive.mapped hl.laL ⟨_, hb0, hq0⟩) h1
      exact PoolWay.of_freeW h hT w1 x (hl2 h0) ltk (fun bk hbk hnl hnr ↦ tNot (wL.live bk hbk hnl hnr))
        fun i hi hp ↦ tNot ((wL.tls i hi).2.1 hp)
  refine ⟨σT, dT, σL, hv, σ, hc, cp, dp, dJ, md, d203, st, σ1, st1.data.dmem, σF, hE, r, hk, hm, hx, ?_, htask,
    hpc2, hrsp2, hdf2, hrbx2.trans (hrbx1.trans hrbx), hr142.trans (hr141.trans hr14), hrF,
    tabF, fun q hq ↦ ?_, notLiveF _ (r.fixedOff hP hE (.inr hii)).2.1, fun b hb ↦ ?_,
    fin (by omega) (by omega) (r.frameW hP (by omega) hwtlsT), fin (by omega) (by omega) (r.frameW hP (by omega) hwsfT),
    fin (by omega) (by omega) (r.frameW hP (by omega) (hwppT hne)), fin (by omega) (by omega) (r.frameW hP (.inr (.inr (.inr ⟨hne, by omega, by omega⟩))) hlastT),
    fin (by omega) (by omega) (r.frameW hP (by omega) hPT), wayF,
    r.outAt h hE (frees_threads hdst htask) (fun q _ hlo hmq ho nT nd nt ↦ ?_) (fun q _ _ hn ↦ notLiveF q hn)
      (fun b hb _ hk' ↦ frees_live hdst htask hb (la.2.2 _ hb).2.2.2.2.1 hk') (fun hT b _ hne ↦ hne) (fun hT ↦ (wayF hT).tls)
      (r.tabOut hP hE (fun _ _ ↦ rfl) (fun q hq ↦ hm q fun hs ↦
        (r.outOff hP hE hq).2.2.1 (slot_range_low hF (by omega) (xSpillM_scratch.mp hs))) hx.mem fun q hq ↦ (tabF q (.inr hq)).1)
      fun q hq ↦ (tabF q (.inr (.inl hq))).2⟩
  · rcases hdst with ⟨h0, e, hd⟩ | ⟨h0, x⟩
    · exact .inl ⟨h0, e, hd⟩
    · exact .inr ⟨h0, x⟩
  · obtain ⟨e0, h1, h2, h3, h4, h5⟩ := keepE q hq
    obtain ⟨e1, e2, e3⟩ := keep1 q h1 h2 h3 h4
    obtain ⟨e4, e5⟩ := keep2 q e2 e3 h3 h5
    exact ⟨e4.trans (e1.trans e0), e5, notLiveF q (r.keepK hP hE hK hq).2.2.2⟩
  · -- A later block: live at `σ`, neither `dst`'s nor the tasks' block; its bytes kept by the frees.
    obtain ⟨hb0, -, hbJ, hbq⟩ := r.later hP hE hb
    have offD : ∀ q, InRange b.1 b.2 q → ¬ InRange dp (8 * N) q := fun q hq ↦ (hbq q hq).2.2.2.1
    have offT : ∀ q, InRange b.1 b.2 q → ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun q hq ↦ (hbq q hq).2.2.2.2
    have hpos : 0 < b.2 := (hla0.2.2 _ hb0).2.2.2.2.1
    have kb : ∀ q, InRange b.1 b.2 q → st2.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
      have h2 : ¬ σ.own q := InLive.not_own la ⟨b, hbJ, hq⟩
      have h3 : ¬ low C.F S q := fun hlw ↦ (J.lowOk q hlw).2 ⟨b, hbJ, hq⟩
      have e0 : st.data.dmem.get? q = m.dmem.get? q :=
        (hsE q fun h' ↦ (wr2 q h').2.2.2.elim h3 fun h'' ↦ (hbq q hq).2.2.1 (tabOf h'')).trans (hbq q hq).1
      have h1 : (st.data.dmem.get? q).isSome := by rw [e0]; exact (hbq q hq).2.1
      obtain ⟨e1, e2, e3⟩ := keep1 q h1 h2 h3 (offD q hq)
      exact ((keep2 q e2 e3 h3 (offT q hq)).1.trans e1).trans e0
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
  · -- A byte that the dispatch and the frees do not write.
    have e0 : st.data.dmem.get? q = md.dmem.get? q := hsE q fun h' ↦ (wr2 q h').2.2.2.elim hlo fun h'' ↦ nT (tabOf h'')
    have k := frees_keep hdst htask (by rw [e0]; exact hmq) ho hlo nd nt
    exact ⟨k.1.trans e0, k.2.2⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tJobW_low
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.slot_off_sjob
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TLoopEndAt.notFresh
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.fixedOff
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.w1
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.rtAt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.way
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.keepK
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.tabOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.outAt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.loose
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.frameW
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.offTab
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.later
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_drop_at
