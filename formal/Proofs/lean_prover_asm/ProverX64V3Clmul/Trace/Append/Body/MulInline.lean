module

public import ProverX64V3Clmul.Trace.Append.Body.MulPub
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XLoop

/-!
# The `MUL` table's inline path (x86-64)

With fewer than two tasks or threads (`MInline`, `.LBB507_172`), `RowSet::append` runs the `MUL` dispatch's closure inline:
blocks 203 to 212 (`mulLoopSeg`). They are the `XOR` table's blocks 74 to 83 (`xLoopSeg`) instruction for instruction; only the
labels differ: the loop's own (inside the segment, through its jump table), the end `.LBB507_203` for `.LBB507_95` and the three
panics `.LBB507_652`, `_651`, `_650` for `_649`, `_648`, `_647` (`mulRelabel`). So `mulLoopCode : XLoopCode mulLoopSeg mulRelabel`
(`XLoop.lean`, where the `XOR` walks' states unfold: the `MUL` walks are the `XOR` walks with these labels), and the `XOR` table's
loop proof (`xl_loop_of`) is the `MUL` table's: there is no second copy of it.

- `mul_inline_entry` (blocks 203 and 204, `wMlIn`): the task count (R15) tested; with none, to `.LBB507_203` (`XDoneL`), else
  RAX the environment (`F + 136`, the word at `F + 96`), RDI `0`, to task `0`'s head (`XOuter`, `.LBB507_175`). No memory written.
- `mul_inline_loop`: then every task's rows written (`xl_loop_of`), to `.LBB507_203`, `MUL`'s `IN_TASK` clear (`movb $0, (%rax)`,
  the analogue of `.LBB507_95`), which is not here. `IN_TASK` is still `1` there: the loop writes rows and the spill slot only.

THE JOB'S INVARIANT. The loop takes the job's invariant (`XCtx`) at `MInline`'s memory for the `MUL` table's layout
(`tLayout .mul`). It is `tabCtx` (`XJob.lean`, the one proof for the `.drow` tables) on `MInline.jobSt`: the tasks' loop's end
(`MLoopEnd`, from `mul_xdropped_pub`) carried through the resize and the copy by what `AState` proves (`word`, `fixed`, `same`,
`blk`, `chunks`, `old`, `new`, `growR`), the job's words and `IN_TASK`'s set; the parts by `MulGap.parts`. No `LoopRt` is claimed
past the allocator: only `AState`'s facts are.

`mul_xdropped_inline`: from `AtXDropped`, all of it, to `.LBB507_203` with every `MUL` task's rows written and `IN_TASK` `1`, or
`POOL`'s test (`MPool`, an end cut), or a stop.

`MInline.jobSt` also gives what the table's end reads (`XClG`, by `mulClG`) and which bytes no row writes.

WHAT IS NOT HERE. `.LBB507_203` on: `IN_TASK`'s clear and the rows' fix-up (`MulFix.lean`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The entry of the `MUL` table's inline path, blocks 203 and 204: to the tasks' loop's head or its end. -/
def mulInSeg : List Directive := b203 ++ b204

theorem mulInSeg_in_code : mulInSeg.IsInfixAt code b203Offset :=
  isInfixAt_append_of' b203_in_code b203_next b204_in_code

theorem mulInSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mulInSeg (K + b203Offset) :=
  Placed.infix hp mulInSeg_in_code (append_ne_nil (ne_nil_of_length b203_length (by decide)))

end

set_option Elab.async false

sym_walk wMlIn := run mulInSeg (jumpTable mulInSeg) [] 0 xinS

public section

section
variable [Host]

/-- **The entry of the `MUL` table's inline path** (x86-64): from `MInline` (`.LBB507_172`), for a layout `L` whose environment is
`F + 136` and whose task count is R15's, the code tests the task count: with none, to `.LBB507_203` (`XDoneL`, no row written);
else to task `0`'s head (`XOuter`), from the memory there. No memory is written; no contract is called. -/
theorem mul_inline_entry {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {T : Nat} (hF : FrameFit S X.F) (hitLow : ¬ low X.F S X.tls) {L : AppendLayout}
    {st : MachineState} (hs : MInline K0 rt S m0 K X T st) (he : L.e = slot X.F 136)
    (hn : reg st.data .r15 = BitVec.ofNat 64 L.n) (hn64 : L.n < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun st' ↦ (0 < L.n ∧ XOuter (K0 + b203Offset) L X.F st.data 0 st') ∨
      (L.n = 0 ∧ XDoneL ".LRowSetAppend_203" L X.F st.data st')) st := by
  obtain ⟨hpc, -, s, hj, -, hrsp, hdf, -, -, -, hk, hsame, -⟩ := hs
  obtain ⟨-, σ, hc, cp, dp, dJ, hsA, -, hkJ, -, hw, -⟩ := hj
  have hp : Placed mulInSeg (K0 + b203Offset) := mulInSeg_placed hcode
  have hw96 : WordAt st.data.dmem (slot X.F 96) 8 (slot X.F 136).toNat := hw.data.of_agree fun i hi ↦
    hsame _ fun hin ↦ hitLow ((eq_of_inRange_one hin) ▸ slot_range_low hF (by omega) (inRange_off0 hi (by decide)))
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ hk _ (hkJ _ (hsA.rs.lowOk _ (frame_low hF hi)).1), hF.noWrap⟩,
      trivial⟩ ?_
    intro r' r'' b b' n n' hr _ h1 _
    have hr1 : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (List.mem_singleton.mpr (by omega)) hr
  have hm0 : Match env xinS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have c_n : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)).eval env = decide (L.n = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r15) (reg st.data .r15)) (BitVec.ofNat 64 0) = _
    rw [hn]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact eq_apply hn64 (by decide)
  have hpc0 : st.pc = Host.addrOf (K0 + b203Offset + 0) := hpc.trans (hp.label rfl)
  -- Memory as at the entry: the tasks before `0` written, none.
  have hmem : ∀ {d : MachineData}, d.dmem = st.data.dmem → ∀ t, t = 0 →
      Kept st.data.dmem d.dmem ∧ MemAt (xSpillM X.F st.data) 16 (doneTo .drow L 0 t 0 st.data.dmem) d.dmem := by
    intro d hdm t ht0
    subst ht0
    refine ⟨fun p hp ↦ by rw [hdm]; exact hp, fun q _ ↦ ?_⟩
    rw [hdm, show doneTo .drow L 0 0 0 st.data.dmem = st.data.dmem by simp [doneTo]]
  refine walk_then hp wMlIn hwf ⟨trivial, trivial, trivial⟩ hpc0 hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    have h0 : L.n = 0 := of_decide_eq_true hc1
    obtain ⟨g1, g2⟩ := hmem (hm'.dmem_eq_ro hwf rfl) L.n h0
    exact .done _ (.inr ⟨h0, hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf, g1, g2⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    have hrax : reg d .rax = L.e := by
      have hL : env.load 0 104 8 = slot X.F 136 := by
        rw [frame_load (env := env) rfl rfl hw96, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact ((hm'.regs .rax (.load 0 104 8) rfl).trans hL).trans he.symm
    obtain ⟨g1, g2⟩ := hmem (hm'.dmem_eq_ro hwf rfl) 0 rfl
    exact .done _ (.inl ⟨Nat.pos_of_ne_zero (of_decide_eq_false hc1),
      hpc'.trans ((mulLoopSeg_placed hcode).label rfl),
      ⟨(hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf, hrax, hm'.regs .rdi (.lit 0) rfl,
        (hm'.regs .r15 _ rfl).trans hn⟩, g1, g2⟩)

/-- **The `MUL` table's inline path** (x86-64): from `MInline` (`.LBB507_172`), for a layout `L` that meets the inline loop's
context at the memory there (`XCtx`), its environment `F + 136`, its task count R15's and `IN_TASK` off its rows, every task's
rows written, to `.LBB507_203` (`XDoneL`, before `MUL`'s `IN_TASK` clear), `IN_TASK` still `1`. No contract is called. -/
theorem mul_inline_loop {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {T : Nat} (hF : FrameFit S X.F) (hitLow : ¬ low X.F S X.tls) {L : AppendLayout}
    {st : MachineState} (hs : MInline K0 rt S m0 K X T st) (hctx : XCtx L X.F st.data) (he : L.e = slot X.F 136)
    (hn : reg st.data .r15 = BitVec.ofNat 64 L.n) (hn64 : L.n < 2 ^ 64) (hoff : OffRows .drow L X.tls) :
    Eventually (step1 Host.exe) (fun st' ↦ XDoneL ".LRowSetAppend_203" L X.F st.data st' ∧
      WordAt st'.data.dmem X.tls 1 1) st := by
  have hit1 : WordAt st.data.dmem X.tls 1 1 := by
    obtain ⟨-, -, _, -, -, -, -, -, -, -, -, -, h1⟩ := hs
    exact h1
  -- `IN_TASK` off the spill slot and the rows: as at `MInline`.
  have keep : ∀ {d : DataMem} {t : Nat}, MemAt (xSpillM X.F st.data) 16 (doneTo .drow L 0 t 0 st.data.dmem) d →
      WordAt d X.tls 1 1 := fun hm ↦ hit1.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero, hm X.tls fun hsc ↦ hitLow (slot_range_low (o := 32) (n := 24) hF (by omega)
      (inRange_le (N := 24) (xSpillM_scratch.mp hsc) (by omega)))]
    exact doneTo_out hctx.hc hoff 0 _ 0 st.data.dmem
  refine (mul_inline_entry hcode hF hitLow hs he hn hn64).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hpos, h1⟩ | ⟨-, h1⟩
  · refine (xl_loop_of (mulLoopSeg_placed hcode) mulLoopCode hctx hn64 hpos h1).mono fun st' h' ↦ ?_
    rw [mulRelabel_end] at h'
    exact ⟨h', keep h'.2.2.2.2⟩
  · exact .done _ ⟨h1, keep h1.2.2.2.2⟩

end


/-- A frame byte below `F + 96`, from `F + 128` to `F + 136` or from `F + 152` to `F + 168` is neither the job's words nor the
call's stack. -/
theorem slot_off_job {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) {o n : Nat}
    (hon : o + n ≤ 96 ∨ (128 ≤ o ∧ o + n ≤ 136) ∨ (152 ≤ o ∧ o + n ≤ 168))
    (hq : InRange (slot F o) n q) : ¬ jobW F q ∧ ¬ callSt F S q := by
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  have eo := hF.slot_toNat (o := o) (by omega)
  have e96 := hF.slot_toNat (o := 96) (by omega)
  have e136 := hF.slot_toNat (o := 136) (by omega)
  rw [Sym.inRange_iff (by omega)] at hq
  unfold jobW callSt
  rw [Sym.inRange_iff (by omega), Sym.inRange_iff (by omega), Sym.inRange_iff (by omega)]
  omega

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `MUL` table's job at its inline path's memory `md`**: the resize's and the copy's state at their memory `dJ`
(`AState`, the runtime `σ`, the chunks' `Vec` `hc`, the chunks `cp`; `dst` at `dp`, `DstOk`), for the context `mulCtx` at the
tasks' end; from `dJ` memory kept and changed only in the job's words, the call's stack and `IN_TASK`; the job's words (`XWords`);
`IN_TASK` `1`; R15 the task count. -/
structure MRaw (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σT : RtState) (dT : DataMem) (σ : RtState)
    (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (md : MachineData) : Prop where
  a : AState rt S m (mulKr C m) (mulCtx C σT dT) σ hc cp (chunksOf (mulCtx C σT dT).E) (chunksOf (mulCtx C σT dT).E) dJ
  dst : DstOk (mulCtx C σT dT) σ hc cp dp dJ
  kept : Kept dJ md.dmem
  same : SameOutside dJ md.dmem (fun q ↦ jobW C.F q ∨ callSt C.F S q ∨ InRange C.it 1 q)
  words : XWords C.F (chunksOf (mulCtx C σT dT).E) dp md.dmem
  it1 : WordAt md.dmem C.it 1 1
  r15 : reg md .r15 = BitVec.ofNat 64 ((C.Q .mul).idx (C.Q .mul).P 0)

/-- **The job at `MInline`** (`MRaw`), from the tasks' loop's end (`MLoopEndAt`, its tasks' count at `F + 72`). -/
theorem MInline.raw (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} {ln : Nat → BitVec 64 × Nat} (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln) {T : Nat}
    {st : MachineState} (hs : MInline K0 rt S m (mulKr C m) (mulCtx C σT dT) T st) :
    ∃ σ hc cp dp dJ, MRaw rt S C m σT dT σ hc cp dp dJ st.data := by
  have hF : FrameFit S C.F := h.frameFit
  have hwn := hE.2.2.2.1
  obtain ⟨-, -, s, hj, -, -, -, -, -, hr15, hks, hss, hit1⟩ := hs
  obtain ⟨-, σ, hc, cp, dp, dJ, a, hd, hkJ, hsJ, hw, -, -, -, -, hr15J⟩ := hj
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (h.low_scr hl')
  have ws : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt s.data.dmem (slot C.F o) 8 v → WordAt st.data.dmem (slot C.F o) 8 v :=
    fun {o _} ho hw' ↦ hw'.of_agree fun i hi ↦ hss _ fun hin ↦ by
      have e : slot C.F o + BitVec.ofNat 64 i = C.it := eq_of_inRange_one hin
      exact itLow (e ▸ slot_range_low hF ho (inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)))
  refine ⟨σ, hc, cp, dp, dJ, a, hd, fun p hp ↦ hks p (hkJ p hp), fun q hq ↦ ?_,
    ⟨ws (by omega) hw.data, ws (by omega) hw.dcap, ws (by omega) hw.dptr, ws (by omega) hw.dlen, ws (by omega) hw.tasks,
      ws (by omega) hw.dst⟩, hit1, hr15.trans (hr15J _ (a.word hF (by omega) hwn))⟩
  exact (hss q fun hin ↦ hq (.inr (.inr hin))).trans (hsJ q fun h' ↦ hq (h'.elim .inl fun h' ↦ .inr (.inl h')))

/-- **What the `MUL` table's end reads** (`XClG`, its header `32` above the `RowSet`), in memory `d` after the job's state
`dJ` (`AState`, the chunks' `Vec` `hc`): the frame's words given; the chunks' `Vec` the resize's, kept since (a byte off `low` and
`IN_TASK` is `dJ`'s); the table's length the entry's, kept by the tasks' loop (`LoopRt.same`, the header not `σL`'s and mapped),
the resize (not its header's 24 bytes, not `Fresh`) and since; the entries in the buffer, a live block that neither `IN_TASK` nor
the header is in. -/
theorem mulClG (h : AppendCallPre rt S Sw Sd C m) {m0 : MachineData} {σL σT σ : RtState} {hv hc : VecHdr}
    {cp : Nat → BitVec 64} {dT dJ d : DataMem}
    (a : AState rt S m (mulKr C m) (mulCtx C σT dT) σ hc cp (chunksOf (mulCtx C σT dT).E) (chunksOf (mulCtx C σT dT).E) dJ)
    (hl : LoopRt rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] σT hv dT) (g : MulGap S C m m0 σL (mulKr C m))
    (hhdrM : ∀ q, C.Hdr .mul q → m0.dmem.get? q = m.dmem.get? q) (hkst : Kept dJ d)
    (eqst : ∀ q, ¬ low C.F S q → ¬ InRange C.it 1 q → d.get? q = dJ.get? q) (hit1 : WordAt d C.it 1 1)
    (la : LiveApart σ d) (itNL : ¬ InLive σ C.it) (hdrNL : ∀ q, C.Hdr .mul q → ¬ InLive σ q)
    (fIt : WordAt d (slot C.F 8) 8 C.it.toNat) (fSf : WordAt d (slot C.F 80) 8 C.sf.toNat)
    (fE : WordAt d (slot C.F 16) 8 (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) :
    XClG C.F C.sf (C.sf + BitVec.ofNat 64 32) hc.ptr C.it 32 (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)
      (C.start .mul) (chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) d := by
  have hF : FrameFit S C.F := h.frameFit
  have hnw : NoWrap C.sf 192 := h.sfNw
  have ehb : (C.sf + BitVec.ofNat 64 32).toNat = C.sf.toNat + 32 := by
    unfold NoWrap at hnw
    rw [toNat_add_ofNat _ _ (by omega)]
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have oldBlk : ∀ {b}, b ∈ (C.hc0 .mul).block 24 → b ∈ C.σ.live := fun hb ↦
    h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
  -- The header's bytes.
  have hdrOf : ∀ {o i : Nat}, o + i < 32 →
      C.Hdr .mul (C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o i} hoi ↦ by
    show InRange (C.sf + BitVec.ofNat 64 32) 32 _
    rw [add_ofNat_add_ofNat]
    exact inRange_off0 hoi (by decide)
  have lowH : ∀ {q}, C.Hdr .mul q → ¬ low C.F S q := fun {q} hH hl' ↦
    (h.fixed q (.inl (.inl ⟨.mul, .inl hH⟩))).2.2.2.1 (h.low_scr hl')
  have itH : ∀ {q}, C.Hdr .mul q → ¬ InRange C.it 1 q := fun {q} hH ↦ (h.hdrApart .mul q hH).2.2.1
  have hdrW : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt dJ (C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 o) 8 v →
      WordAt d (C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 o) 8 v :=
    fun {o _} ho hw ↦ hw.of_agree fun i hi ↦ eqst _ (lowH (hdrOf (by omega))) (itH (hdrOf (by omega)))
  have hPtr : WordAt d (C.sf + BitVec.ofNat 64 32 + 8#64) 8 hc.ptr.toNat := hdrW (o := 8) (by omega) a.vec.2
  have hCn : WordAt d (C.sf + BitVec.ofNat 64 32 + 16#64) 8 (chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) :=
    hdrW (o := 16) (by omega) a.len
  -- The table's length: the entry's.
  have hLen : WordAt d (C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 24) 8 (C.start .mul) := by
    have hlen : WordAt m.dmem (C.sf + BitVec.ofNat 64 (Tbl.mul.H + 24)) 8 (C.start .mul) := h.len .mul
    rw [show C.sf + BitVec.ofNat 64 (Tbl.mul.H + 24) = C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 24 by
      rw [add_ofNat_add_ofNat]; rfl] at hlen
    refine hlen.of_agree fun i hi ↦ ?_
    have hH := hdrOf (o := 24) (i := i) (by omega)
    have fx := h.fixed _ (.inl (.inl ⟨.mul, .inl hH⟩))
    have hm0 : (m0.dmem.get? (C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 24 + BitVec.ofNat 64 i)).isSome := by
      rw [hhdrM _ hH]; exact fx.1
    have hdT := hl.same _ fun h' ↦ h'.elim (lowH hH) fun h' ↦ h'.elim (g.hdrOff _ hH).1 (isSome_not_isNone hm0)
    refine (eqst _ (lowH hH) (itH hH)).trans ((a.same _ fun h' ↦ ?_).trans (hdT.trans (hhdrM _ hH)))
    rcases h' with h' | h' | h' | h' | ⟨b, hb, hin⟩
    · exact lowH hH h'
    · have hw : InRange (C.sf + BitVec.ofNat 64 32) 24 (C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 24 + BitVec.ofNat 64 i) :=
        h'
      rw [add_ofNat_add_ofNat] at hw
      unfold NoWrap at hnw
      rw [Sym.inRange_iff (by omega), toNat_add_ofNat (C.sf + BitVec.ofNat 64 32) _ (by omega)] at hw
      omega
    · exact (hl.ownL _ h').elim (g.hdrOff _ hH).1 (isSome_not_isNone hm0)
    · change (dT.get? _).isNone = true at h'
      rw [hdT] at h'
      exact isSome_not_isNone hm0 h'
    · exact fx.2.2.1 ⟨b, oldBlk hb, hin⟩
  -- The entries: in the buffer, a live block.
  have hcap : chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) ≤ hc.cap.toNat := a.capC
  have hbuf : 0 < chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) →
      (hc.ptr, 24 * hc.cap.toNat) ∈ σ.live := fun h0 ↦ by
    have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hcap; simp at hcap; omega
    exact (a.live _ (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])).1
  have hent : ∀ c < chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0), ∀ i < 8,
      InLive σ (centry hc.ptr c + 16#64 + BitVec.ofNat 64 i) ∧
        (d.get? (centry hc.ptr c + 16#64 + BitVec.ofNat 64 i)).isSome := fun c hc' i hi ↦ by
    have hb := hbuf (by omega)
    have hlm : Mapped d hc.ptr (24 * hc.cap.toNat) ∧ NoWrap hc.ptr (24 * hc.cap.toNat) ∧ hc.ptr ≠ 0 ∧
        24 * hc.cap.toNat < 2 ^ 63 ∧ 0 < 24 * hc.cap.toNat ∧ hc.ptr.toNat + 24 * hc.cap.toNat < 2 ^ 64 := la.2.2 _ hb
    have e : centry hc.ptr c + 16#64 + BitVec.ofNat 64 i = hc.ptr + BitVec.ofNat 64 (24 * c + 16 + i) := by
      unfold centry
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
        Nat.add_assoc]
    rw [e]
    have hlt : 24 * c + 16 + i < 24 * hc.cap.toNat := by omega
    exact ⟨⟨_, hb, inRange_off0 hlt (by have := hlm.2.2.2.1; omega)⟩, hlm.1 _ hlt⟩
  have hentNw : hc.ptr.toNat + 24 * chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) < 2 ^ 64 := by
    by_cases h0 : chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) = 0
    · rw [h0]; have := hc.ptr.isLt; omega
    · have : hc.ptr.toNat + 24 * hc.cap.toNat < 2 ^ 64 := (la.2.2 _ (hbuf (by omega))).2.2.2.2.2
      omega
  refine
    { fIt := fIt
      fSf := fSf
      fE := fE
      hPtr := hPtr
      hCn := hCn
      hLen := hLen
      frameM := fun i hi ↦ hkst _ (a.rs.lowOk _ (frame_low hF hi)).1
      frameNw := hF.noWrap
      hdrM := fun i hi ↦ ?_
      hdrNw := by unfold NoWrap at hnw ⊢; omega
      itM := hit1.1
      itNw := by unfold NoWrap; have := C.it.isLt; omega
      itFrame := apart_symm (apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ ?_)
      itHdr := apart_symm (apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ ?_)
      entM := fun c hc' i hi ↦ (hent c hc' i hi).2
      entNw := hentNw
      itEnt := fun c hc' ↦ apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        itNL (eq_of_inRange_one hin ▸ (hent c hc' i hi).1)
      lenEnt := fun c hc' ↦ apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        hdrNL _ (show InRange (C.sf + BitVec.ofNat 64 32) 32 _ from inRange_of_add hin (by omega) (by omega))
          (hent c hc' i hi).1
      cn := rfl
      eLt := h.rowsLt .mul
      start := Nat.le_add_right _ _
      hbE := rfl }
  · by_cases h24 : i < 24
    · exact hkst _ (a.rs.hdrOk (C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) (inRange_off0 h24 (by decide))).1
    · have := hLen.1 (i - 24) (by omega)
      rwa [add_ofNat_add_ofNat, show 24 + (i - 24) = i by omega] at this
  · obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero] at hin
    exact hfx.2.2.2.1 (h.frame_scr (inRange_le hin (by decide)))
  · obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero] at hin
    exact (h.hdrApart .mul C.it hin).2.2.1 hii

/-- **The `MUL` table's job's facts at its inline path** (`JobSt .mul`, at `MInline`'s memory), from the tasks' loop's end
(`MLoopEnd`: `LoopRt`, the tasks' words and entries, `MulGap`) carried through the resize and the copy (`AState`, `DstOk`), the
job's words (`MJobW`) and `IN_TASK`'s set (`MPubAt`): the frame's words by `AState.word`, the tasks' entries by `AState.fixed`
(their block was live at the loop's end, none of it the old buffer's), the parts by `AState.same` and `AState.blk`; a chunk is an
old one (a block of the entry, live at `σL`) or a new one (in the old buffer if it was live before). Also R15 the task count;
a byte in no live block (the frame's, the table's `RowSet` words', `IN_TASK`) in no row; and what the table's end reads
(`XClG`, its header `32` above the `RowSet`, the chunks' `Vec` `hc` the resize's) and the parts' word at `F + 88`. -/
theorem MRaw.jobSt (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} {ln : Nat → BitVec 64 × Nat} (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln) {σ : RtState} {hc : VecHdr}
    {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData} (r : MRaw rt S C m σT dT σ hc cp dp dJ md) :
    JobSt S C m .mul hv dp cp σ md ∧
      (∀ q, ¬ InLive σ q → OffRows .drow (tLayout .mul C hv dp cp) q) ∧ ¬ InLive σ C.it ∧
      (∀ q, C.Hdr .mul q → ¬ InLive σ q) ∧
      XClG C.F C.sf (C.sf + BitVec.ofNat 64 32) hc.ptr C.it 32
        (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) (C.start .mul)
        (chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) md.dmem ∧
      WordAt md.dmem (slot C.F 88) 8 (C.Q .mul).pp.toNat := by
  obtain ⟨hl, hle, hptr, hwn, hdone, g, hown, hit0, hwtls, hwsf, hwend, hwpp, hhdrM, -, -⟩ := hE
  have a := r.a
  have hd := r.dst
  have hit1 := r.it1
  have hF : FrameFit S C.F := h.frameFit
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have itLow : ¬ low C.F S C.it := fun hl' ↦ hfx.2.2.2.1 (h.low_scr hl')
  have notIt : ∀ {q}, InRange C.it 1 q → ¬ low C.F S q := fun hq hl' ↦ itLow (eq_of_inRange_one hq ▸ hl')
  have oldBlk : ∀ {b}, b ∈ (C.hc0 .mul).block 24 → b ∈ C.σ.live := fun hb ↦
    h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
  set N := chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) with hN
  have hNE : chunksOf (mulCtx C σT dT).E = N := rfl
  -- Memory at `MInline` from the copy's end `dJ`: changed only in the job's words, the call's stack (`low`) and `IN_TASK`.
  have hkst : Kept dJ md.dmem := r.kept
  have eqst : ∀ q, ¬ low C.F S q → ¬ InRange C.it 1 q → md.dmem.get? q = dJ.get? q := fun q hlo hit ↦
    r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (jobW_low hF h')) fun h' ↦ h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit
  have wF : ∀ {o v : Nat}, o + 8 ≤ 96 → WordAt dT (slot C.F o) 8 v → WordAt md.dmem (slot C.F o) 8 v :=
    fun {o _} hon hw' ↦ (a.word hF (by omega) hw').of_agree fun i hi ↦ by
      have hq := inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)
      exact r.same _ fun h' ↦ h'.elim (slot_off_job hF (.inl hon) hq).1 fun h' ↦ h'.elim (slot_off_job hF (.inl hon) hq).2
        fun hin ↦ notIt hin (slot_range_low hF (by omega) hq)
  -- The old buffer: mapped at `m0`, not the runtime's at `σL`.
  have oldMapped : ∀ q, InRegions ((C.hc0 .mul).block 24) q → (m0.dmem.get? q).isSome ∧ ¬ σL.own q := fun q hq ↦ by
    obtain ⟨b, hb, hin⟩ := hq
    have hk := h.live_ok (oldBlk hb) hin
    obtain ⟨e, ho⟩ := g.buf q ⟨b, hb, hin⟩
    exact ⟨by rw [e]; exact hk.2.2, ho⟩
  have notOldT : ∀ q, InRegions (hv.block 32) q → ¬ InRegions ((C.hc0 .mul).block 24) q := fun q hq ho ↦
    (hl.freshT q hq).elim (oldMapped q ho).2 (isSome_not_isNone (oldMapped q ho).1)
  -- `IN_TASK`: not fresh at the resize's start.
  have hitT : dT.get? C.it = m0.dmem.get? C.it :=
    hl.same _ fun h' ↦ h'.elim itLow fun h' ↦ h'.elim hown (isSome_not_isNone hit0)
  have notFreshIt : ¬ (mulCtx C σT dT).Fresh C.it := by
    rintro (ho | hn | ⟨b, hb, hin⟩)
    · exact (hl.ownL _ ho).elim hown (isSome_not_isNone hit0)
    · change (dT.get? C.it).isNone = true at hn
      rw [hitT] at hn
      exact isSome_not_isNone hit0 hn
    · exact hfx.2.2.1 ⟨b, oldBlk hb, hin⟩
  have itTask : ¬ InRegions (hv.block 32) C.it := fun hq ↦
    (hl.freshT _ hq).elim hown (isSome_not_isNone hit0)
  -- The live blocks.
  have laJ : LiveApart σ dJ := a.rs.rt.2.1
  have la : LiveApart σ md.dmem :=
    ⟨laJ.1, laJ.2.1, fun b hb ↦ ⟨fun i hi ↦ hkst _ ((laJ.2.2 b hb).1 i hi), (laJ.2.2 b hb).2⟩⟩
  -- The tasks.
  have taskEq : ∀ q, InRegions (hv.block 32) q → md.dmem.get? q = dT.get? q := fun q hq ↦ by
    have hlo : ¬ low C.F S q := fun hlo ↦ (hl.lowOk q hlo).2.2 hq
    rw [eqst q hlo fun hin ↦ itTask (eq_of_inRange_one hin ▸ hq)]
    exact (a.fixed q (inLive_of_block hl.live hq) (notOldT q hq)).2.2
  have tasks : DoneAt md.dmem hv.ptr (C.Q .mul) (C.start .mul) (C.Q .mul).P 0 :=
    hdone.of_agree fun p' c' hc' hb j hj ↦
      taskEq _ (entry_inBlock (Nat.lt_of_lt_of_le ((C.Q .mul).idx_lt_of_before hc' hb) hle) hj hl.cap)
  have tlive : BlocksLive σ md.dmem (hv.block 32) := fun b hb ↦ by
    obtain ⟨rfl, h0⟩ := mem_block hb
    have hbl : (hv.ptr, 32 * hv.cap.toNat) ∈ σ.live := a.blk _ (hl.live _ hb).1 fun hb' ↦ by
      have hin : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by
        have := cap_pos h0
        simp only [InRange, BitVec.sub_self, BitVec.toNat_ofNat]
        omega
      exact notOldT hv.ptr ⟨_, hb, hin⟩ ⟨_, hb', hin⟩
    exact ⟨hbl, (la.2.2 _ hbl).1, (hl.live _ hb).2.2⟩
  -- The parts.
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 Tbl.mul.H) q → C.Hdr .mul q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  have parts : ∀ b ∈ C.Bp, ∀ q, InRange b.1 b.2 q → md.dmem.get? q = m.dmem.get? q ∧ InLive σ q := by
    intro b hb q hq
    obtain ⟨bL, hbm⟩ := g.parts b hb
    have hb0 : b ∈ C.σ.live := h.blk_live (List.mem_append_right _ hb)
    have hq0 : InLive C.σ q := ⟨b, hb0, hq⟩
    have notOldB : b ∉ (C.hc0 .mul).block 24 := fun h' ↦ h.bpOther b hb (CallG.mem_sfBlks (CallG.buf_sfBlk h'))
    have hlo : ¬ low C.F S q := fun hlo ↦ h.stackLive q (h.low_scr hlo) hq0
    have hnit : ¬ InRange C.it 1 q := fun hin ↦ hfx.2.2.1 (eq_of_inRange_one hin ▸ hq0)
    have hm0 : m0.dmem.get? q = m.dmem.get? q := hbm q hq
    have hmap0 : (m0.dmem.get? q).isSome := by rw [hm0]; exact hq0.mapped hla0
    have hσL : ¬ σL.own q := InLive.not_own hl.laL ⟨b, bL, hq⟩
    have hdT : dT.get? q = m0.dmem.get? q :=
      hl.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim hσL (isSome_not_isNone hmap0)
    refine ⟨(eqst q hlo hnit).trans ((a.same q fun h' ↦ ?_).trans (hdT.trans hm0)),
      b, a.blk b (hl.liveL b bL) notOldB, hq⟩
    rcases h' with h' | h' | h' | h' | ⟨b', hb', hq'⟩
    · exact hlo h'
    · exact (h.fixed q (.inl (.inl ⟨.mul, .inl (hdr32 h')⟩))).2.2.1 hq0
    · exact (hl.ownL q h').elim hσL (isSome_not_isNone hmap0)
    · change (dT.get? q).isNone = true at h'
      rw [hdT] at h'
      exact isSome_not_isNone hmap0 h'
    · exact inRange_live_apart hla0 hb0 (oldBlk hb') (fun e ↦ notOldB (e ▸ hb')) hq hq'
  -- The chunks: an old one is a block of the entry, live at `σL`; a new one, if live before, in the old buffer.
  have chM : ∀ c < C.c0 .mul, (C.cp0 .mul c, Tbl.mul.cb) ∈ C.sfBlks := fun c hc ↦
    CallG.mem_sfBlks (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))
  have rowOff : ∀ c < N, ∀ q, InRange (cp c) Tbl.mul.cb q →
      ¬ InRegions (hv.block 32) q ∧ ∀ b ∈ C.Bp, ¬ InRange b.1 b.2 q := by
    intro c hc q hin
    by_cases hc0 : c < C.c0 .mul
    · have e : cp c = C.cp0 .mul c := a.old c hc0
      rw [e] at hin
      refine ⟨fun h1 ↦ ?_, fun b hb h1 ↦ ?_⟩
      · have hq : InLive σL q := ⟨_, g.chunks c hc0, hin⟩
        exact (hl.freshT q h1).elim (hq.not_own hl.laL) (isSome_not_isNone (hq.mapped hl.laL))
      · exact inRange_live_apart hla0 (h.blk_live (List.mem_append_right _ hb))
          (h.blk_live (List.mem_append_left _ (chM c hc0))) (fun e ↦ h.bpOther b hb (e ▸ chM c hc0)) h1 hin
    · have hc0' : (mulCtx C σT dT).c0 ≤ c := by show C.c0 .mul ≤ c; omega
      refine ⟨fun h1 ↦ ?_, fun b hb h1 ↦ ?_⟩
      · have ho := a.new c hc0' hc q hin (inLive_of_block hl.live h1)
        exact (hl.freshT q h1).elim (oldMapped q ho).2 (isSome_not_isNone (oldMapped q ho).1)
      · obtain ⟨b', hb', hq'⟩ := a.new c hc0' hc q hin ⟨b, hl.liveL b (g.parts b hb).1, h1⟩
        exact inRange_live_apart hla0 (h.blk_live (List.mem_append_right _ hb)) (oldBlk hb')
          (fun e ↦ h.bpOther b hb (e ▸ CallG.mem_sfBlks (CallG.buf_sfBlk hb'))) h1 hq'
  -- A byte in no live block at `σ`: in no row (each row is in its chunk, a live block).
  have offOf : ∀ q, ¬ InLive σ q → OffRows .drow (tLayout .mul C hv dp cp) q := by
    intro q hq i _ hi hr
    have hposn := (C.Q .mul).tpos_idx0 (C.start .mul) _ (Nat.le_refl _)
    have hc : i / 16384 < N := by
      have hi' : i < (C.Q .mul).tpos (C.start .mul) ((C.Q .mul).idx (C.Q .mul).P 0) := hi
      rw [hposn] at hi'
      rw [hN]
      unfold chunksOf
      omega
    have hcl : (cp (i / 16384), RowKind.drow.size * 16384) ∈ σ.live := a.chunks _ hc
    have hw := (la.2.2 _ hcl).2.1
    exact hq ⟨_, hcl, inBlock_inRange (row_inBlock .drow cp i hw) hw hr⟩
  -- A byte off `low`, neither the runtime's nor in a live block at `σL`, mapped at `m0` and not the old buffer's: in no live
  -- block at `σ` (a block live since `σT` is made of `Fresh` bytes; one live at `σT` but not at `σL`, of `σL`'s or unmapped
  -- bytes).
  have notLive : ∀ q, ¬ low C.F S q → ¬ σL.own q → ¬ InLive σL q → (m0.dmem.get? q).isSome →
      ¬ InRegions ((C.hc0 .mul).block 24) q → ¬ InLive σ q := by
    rintro q hlo ho hnl hm hob ⟨b, hb, hin⟩
    by_cases hbT : b ∈ σT.live
    · by_cases hbL : b ∈ σL.live
      · exact hnl ⟨b, hbL, hin⟩
      · exact (hl.growL b hbT hbL q hin).elim ho (isSome_not_isNone hm)
    · rcases a.growR b hb hbT q hin with h' | h' | h'
      · exact (hl.ownL q h').elim ho (isSome_not_isNone hm)
      · change (dT.get? q).isNone = true at h'
        rw [hl.same q fun h'' ↦ h''.elim hlo fun h'' ↦ h''.elim ho (isSome_not_isNone hm)] at h'
        exact isSome_not_isNone hm h'
      · exact hob h'
  have itNL : ¬ InLive σ C.it :=
    notLive C.it itLow hown g.itOff hit0 fun ⟨b, hb, hin⟩ ↦ hfx.2.2.1 ⟨b, oldBlk hb, hin⟩
  have hoff : OffRows .drow (tLayout .mul C hv dp cp) C.it := offOf _ itNL
  -- The table's `RowSet` words: fixed at the entry, as at the entry at `m0`.
  have hdrNL : ∀ q, C.Hdr .mul q → ¬ InLive σ q := fun q hH ↦ by
    have fx := h.fixed q (.inl (.inl ⟨.mul, .inl hH⟩))
    exact notLive q (fun hl' ↦ fx.2.2.2.1 (h.low_scr hl')) (g.hdrOff q hH).1 (g.hdrOff q hH).2
      (by rw [hhdrM _ hH]; exact fx.1) fun ⟨b, hb, hin⟩ ↦ fx.2.2.1 ⟨b, oldBlk hb, hin⟩
  -- The job's words and `dst`'s pointers.
  refine ⟨⟨la, fun q hq ↦ ⟨hkst _ (a.rs.lowOk q hq).1, (a.rs.lowOk q hq).2.2⟩, parts, hle, hl.cap,
    wF (by omega) hptr, wF (by omega) hwn, tasks, tlive, a.chunks, r.words, hd.live, hd.noChunk, fun c hc ↦ ?_, rowOff⟩,
    offOf, itNL, hdrNL, ?_, wF (by omega) hwpp⟩
  swap
  · exact mulClG h a hl g hhdrM hkst eqst hit1 la itNL hdrNL (wF (by omega) hwtls) (wF (by omega) hwsf)
      (wF (by omega) hwend)
  refine (hd.copied c hc).of_agree fun i hi ↦ ?_
  have hdl := hd.live (by omega)
  have hsz := (laJ.2.2 _ hdl).2.2.2.1
  have hq : InRange dp (8 * N) (dp + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 i) :=
    inRange_of_add (inRange_off0 hi (by decide)) (by omega) (by omega)
  exact eqst _ (fun hlo ↦ (a.rs.lowOk _ hlo).2.2 ⟨_, hdl, hq⟩)
    (fun hin ↦ notFreshIt (eq_of_inRange_one hin ▸ hd.fresh _ hq))

/-- **The `MUL` table's job's facts at its inline path** (`MRaw.jobSt` on `MInline.raw`), with R15 the task count, for the
loop's lines `ln`. -/
theorem MInline.jobSt (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} {ln : Nat → BitVec 64 × Nat} (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln) {T : Nat} {st : MachineState}
    (hs : MInline K0 rt S m (mulKr C m) (mulCtx C σT dT) T st) :
    ∃ dp cp σ, JobSt S C m .mul hv dp cp σ st.data ∧
      reg st.data .r15 = BitVec.ofNat 64 ((C.Q .mul).idx (C.Q .mul).P 0) ∧
      (∀ q, ¬ InLive σ q → OffRows .drow (tLayout .mul C hv dp cp) q) ∧ ¬ InLive σ C.it ∧
      (∀ q, C.Hdr .mul q → ¬ InLive σ q) ∧
      (∃ hc : VecHdr, XClG C.F C.sf (C.sf + BitVec.ofNat 64 32) hc.ptr C.it 32
        (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) (C.start .mul)
        (chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) st.data.dmem) ∧
      WordAt st.data.dmem (slot C.F 88) 8 (C.Q .mul).pp.toNat := by
  obtain ⟨σ, hc, cp, dp, dJ, r⟩ := MInline.raw h hE hs
  obtain ⟨J, offOf, itNL, hdrNL, cl, hpp⟩ := r.jobSt h hE
  exact ⟨dp, cp, σ, J, r.r15, offOf, itNL, hdrNL, ⟨hc, cl⟩, hpp⟩

/-- **From the `XOR` table's inline path through the `MUL` table's inline path** (x86-64): from `.LBB507_105` after the `XOR`
table's inline dispatch and frees (`AtXDropped`), for a call with `AppendCallSite`, the pinned code, placed at `K0`, under
`grow_one`'s, `malloc`'s and `do_reserve_and_handle`'s contracts: the `MUL` table's tasks' loop, resize, copy, job's words and
`IN_TASK`'s test, then with fewer than two tasks or threads every task's rows written, to `.LBB507_203` (`XDoneL` for
`tLayout .mul`), `IN_TASK` still `1`; or `POOL`'s test (`MPool`, the pooled path's opening, an end cut); or a stop. -/
theorem mul_xdropped_inline (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m)
    {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ hv dp cp md, XDoneL ".LRowSetAppend_203" (tLayout .mul C hv dp cp) C.F md st' ∧
      WordAt st'.data.dmem C.it 1 1) ∨ (∃ σT d0, MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st') ∨
      AtStop st') st := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (hP.low_scr hl')
  refine (mul_xdropped_pub hcode hgrow hmal hres h hs).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨σT, d0, ⟨m0, σL, hv, hE⟩, h1 | h1⟩ | h1
  · obtain ⟨dp, cp, σ, J, hn, offOf, itNL, -⟩ := MInline.jobSt hP hE h1
    exact (mul_inline_loop (X := mulCtx C σT d0) (L := tLayout .mul C hv dp cp) hcode hF itLow h1 (tabCtx rfl hP J) rfl
      hn (lt_of_wordAt J.wn) (offOf _ itNL)).mono fun _ h' ↦
      .inl ⟨hv, dp, cp, st1.data, h'⟩
  · exact .done _ (.inr (.inl ⟨σT, d0, h1⟩))
  · exact .done _ (.inr (.inr h1))

/-- **The `MUL` job at `POOL`'s test** (`MRaw`), from `MPubAt`'s own job witnesses (`hA` to `hSs`); R15 through the job's state
of `MPubAt`'s `MJobW`. -/
theorem MPool.raw {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr}
    {l : Nat → BitVec 64 × Nat} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}
    (h : AppendCallPre rt S Sw Sd C m) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l) {st s : MachineState}
    (hs : MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st)
    (hA : AState rt S m (mulKr C m) (mulCtx C σT d0) σ hc cp (chunksOf (mulCtx C σT d0).E) (chunksOf (mulCtx C σT d0).E) dJ)
    (hD : DstOk (mulCtx C σT d0) σ hc cp dp dJ)
    (hKJ : Kept dJ s.data.dmem) (hSJ : SameOutside dJ s.data.dmem (fun q ↦ jobW C.F q ∨ callSt C.F S q))
    (hXW : XWords C.F (chunksOf (mulCtx C σT d0).E) dp s.data.dmem)
    (hKs : Kept s.data.dmem st.data.dmem) (hSs : SameOutside s.data.dmem st.data.dmem (InRange C.it 1)) :
    MRaw rt S C m σT d0 σ hc cp dp dJ st.data := by
  have hF : FrameFit S C.F := h.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (h.low_scr hl')
  obtain ⟨-, -, -, s', hj', -, -, -, -, -, hr15, -, -, hit1⟩ := hs
  obtain ⟨-, σ', hc', cp', dp', dJ', a', -, -, -, -, -, -, -, -, hr15J⟩ := hj'
  have hwn := hE.2.2.2.1
  have ws : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt s.data.dmem (slot C.F o) 8 v → WordAt st.data.dmem (slot C.F o) 8 v :=
    fun {o _} ho hw' ↦ hw'.of_agree fun i hi ↦ hSs _ fun hin ↦ by
      have e : slot C.F o + BitVec.ofNat 64 i = C.it := eq_of_inRange_one hin
      exact itLow (e ▸ slot_range_low hF ho (inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)))
  exact
    { a := hA
      dst := hD
      kept := fun p hp ↦ hKs p (hKJ p hp)
      same := fun q hq ↦ (hSs q fun hin ↦ hq (.inr (.inr hin))).trans
        (hSJ q fun h' ↦ hq (h'.elim .inl fun h' ↦ .inr (.inl h')))
      words := ⟨ws (by omega) hXW.data, ws (by omega) hXW.dcap, ws (by omega) hXW.dptr, ws (by omega) hXW.dlen,
        ws (by omega) hXW.tasks, ws (by omega) hXW.dst⟩
      it1 := hit1
      r15 := hr15.trans (hr15J _ (a'.word hF (by omega) hwn)) }

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_inline_entry
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_inline_loop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.slot_off_job
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mulClG
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MInline.raw
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MRaw.jobSt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MInline.jobSt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MPool.raw
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_xdropped_inline
