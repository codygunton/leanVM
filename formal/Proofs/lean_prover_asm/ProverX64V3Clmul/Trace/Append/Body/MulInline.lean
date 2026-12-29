module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.TabRaw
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

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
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

/-- **The entry of a table's inline path** (x86-64): from `TabInline`, for a layout `L` whose environment is `F + 136` and whose
task count is R15's, the code tests the task count: with none, to the loop's end (`XDoneL`, no row written); else to task `0`'s
head (`XOuter`), from the memory there. The code at `kI` is `segI`, whose walk is the `MUL` table's with its labels out moved by
`f` (`hW`), and the loop's `segL`, with the head's label at directive 11. No memory is written; no contract is called. -/
theorem tab_inline_entry {segI segL : List Directive} {f : Label → Label}
    (hW : run segI (jumpTable segI) [] 0 xinS = (run mulInSeg (jumpTable mulInSeg) [] 0 xinS).map (List.map (Leaf.relabel f)))
    {lI : Label} {kI kR : Nat} (hp : Placed segI kI) (hlI : segI[0]? = some (.label lI)) (hpL : Placed segL kI)
    (hlH : segL[11]? = some (.label (f ".LRowSetAppend_175"))) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {T : Nat} (hF : FrameFit S X.F) (hitLow : ¬ low X.F S X.tls) {L : AppendLayout}
    {st : MachineState} (hs : TabInline lI kR rt S m0 K X T st) (he : L.e = slot X.F 136)
    (hn : reg st.data .r15 = BitVec.ofNat 64 L.n) (hn64 : L.n < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun st' ↦ (0 < L.n ∧ XOuter kI L X.F st.data 0 st') ∨
      (L.n = 0 ∧ XDoneL (f ".LRowSetAppend_203") L X.F st.data st')) st := by
  obtain ⟨hpc, -, s, hj, -, hrsp, hdf, -, -, -, hk, hsame, -⟩ := hs
  obtain ⟨-, σ, hc, cp, dp, dJ, hsA, -, hkJ, -, hw, -⟩ := hj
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
  have hpc0 : st.pc = Host.addrOf (kI + 0) := hpc.trans (hp.label hlI)
  -- Memory as at the entry: the tasks before `0` written, none.
  have hmem : ∀ {d : MachineData}, d.dmem = st.data.dmem → ∀ t, t = 0 →
      Kept st.data.dmem d.dmem ∧ MemAt (xSpillM X.F st.data) 16 (doneTo .drow L 0 t 0 st.data.dmem) d.dmem := by
    intro d hdm t ht0
    subst ht0
    refine ⟨fun p hp ↦ by rw [hdm]; exact hp, fun q _ ↦ ?_⟩
    rw [hdm, show doneTo .drow L 0 0 0 st.data.dmem = st.data.dmem by simp [doneTo]]
  refine walk_then hp (walk_relabel hW wMlIn) hwf ⟨trivial, trivial, trivial⟩ hpc0 hm0 ⟨?_, ?_, trivial⟩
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
      hpc'.trans (hpL.label hlH),
      ⟨(hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf, hrax, hm'.regs .rdi (.lit 0) rfl,
        (hm'.regs .r15 _ rfl).trans hn⟩, g1, g2⟩)

/-- **A table's inline path** (x86-64): from `TabInline`, for a layout `L` that meets the inline loop's
context at the memory there (`XCtx`), its environment `F + 136`, its task count R15's and `IN_TASK` off its rows, every task's
rows written, to the loop's end (`XDoneL` at `lE`, before the table's `IN_TASK` clear), `IN_TASK` still `1`. No contract is called. -/
theorem tab_inline_loop {segI segL : List Directive} {f fL : Label → Label}
    (hW : run segI (jumpTable segI) [] 0 xinS = (run mulInSeg (jumpTable mulInSeg) [] 0 xinS).map (List.map (Leaf.relabel f)))
    (hX : XLoopCode segL fL) {lI lE : Label} (hf : f ".LRowSetAppend_203" = lE) (hfL : fL ".LRowSetAppend_95" = lE)
    {kI kR : Nat} (hp : Placed segI kI) (hlI : segI[0]? = some (.label lI)) (hpL : Placed segL kI)
    (hlH : segL[11]? = some (.label (f ".LRowSetAppend_175"))) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {T : Nat} (hF : FrameFit S X.F) (hitLow : ¬ low X.F S X.tls) {L : AppendLayout}
    {st : MachineState} (hs : TabInline lI kR rt S m0 K X T st) (hctx : XCtx L X.F st.data) (he : L.e = slot X.F 136)
    (hn : reg st.data .r15 = BitVec.ofNat 64 L.n) (hn64 : L.n < 2 ^ 64) (hoff : OffRows .drow L X.tls) :
    Eventually (step1 Host.exe) (fun st' ↦ XDoneL lE L X.F st.data st' ∧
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
  refine (tab_inline_entry hW hp hlI hpL hlH hF hitLow hs he hn hn64).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hpos, h1⟩ | ⟨-, h1⟩
  · refine (xl_loop_of hpL hX hctx hn64 hpos h1).mono fun st' h' ↦ ?_
    rw [hfL] at h'
    exact ⟨h', keep h'.2.2.2.2⟩
  · rw [hf] at h1
    exact .done _ ⟨h1, keep h1.2.2.2.2⟩


omit [Host] in
/-- The `MUL` table's walk of its inline path's entry is its own, no label moved. -/
theorem mulIn_walk : run mulInSeg (jumpTable mulInSeg) [] 0 xinS =
    (run mulInSeg (jumpTable mulInSeg) [] 0 xinS).map (List.map (Leaf.relabel id)) := by
  rw [wMlIn]
  rfl

/-- **The `MUL` table's inline path** (`tab_inline_loop` at the `MUL` table's code), from `MInline` to `.LBB507_203`. -/
theorem mul_inline_loop {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {T : Nat} (hF : FrameFit S X.F) (hitLow : ¬ low X.F S X.tls) {L : AppendLayout}
    {st : MachineState} (hs : MInline K0 rt S m0 K X T st) (hctx : XCtx L X.F st.data) (he : L.e = slot X.F 136)
    (hn : reg st.data .r15 = BitVec.ofNat 64 L.n) (hn64 : L.n < 2 ^ 64) (hoff : OffRows .drow L X.tls) :
    Eventually (step1 Host.exe) (fun st' ↦ XDoneL ".LRowSetAppend_203" L X.F st.data st' ∧
      WordAt st'.data.dmem X.tls 1 1) st :=
  tab_inline_loop mulIn_walk mulLoopCode rfl mulRelabel_end (mulInSeg_placed hcode) rfl (mulLoopSeg_placed hcode) rfl hF hitLow hs
    hctx he hn hn64 hoff

end


section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `MUL` table's job at its inline path's memory `md`** (`JRaw` for the `MUL` table, whose resize keeps `mulKr`). -/
abbrev MRaw (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σT : RtState) (dT : DataMem) (σ : RtState)
    (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (md : MachineData) : Prop :=
  JRaw .mul (mulKr C m) rt S C m σT dT σ hc cp dp dJ md

/-- **The job at `MInline`** (`MRaw`), from the tasks' loop's end (`MLoopEndAt`, its tasks' count at `F + 72`). -/
theorem MInline.raw (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} {ln : Nat → BitVec 64 × Nat} (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln) {T : Nat}
    {st : MachineState} (hs : MInline K0 rt S m (mulKr C m) (mulCtx C σT dT) T st) :
    ∃ σ hc cp dp dJ, MRaw rt S C m σT dT σ hc cp dp dJ st.data :=
  JRaw.of_pub h (tb := .mul) hE hs.2.2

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
      WordAt md.dmem (slot C.F 88) 8 (C.Q .mul).pp.toNat :=
  JRaw.jobSt (tb := .mul) rfl h hE r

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
theorem mul_xdropped_inline {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (h : AppendCallSite rt S Sw Sd C m)
    {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ hv dp cp md, XDoneL ".LRowSetAppend_203" (tLayout .mul C hv dp cp) C.F md st' ∧
      WordAt st'.data.dmem C.it 1 1) ∨ (∃ σT d0, MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st') ∨
      Stp st') st := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (hP.low_scr hl')
  refine (mul_xdropped_pub (Stp := Stp) hcode hgrow hmal hres h hs).bind fun st1 h1 ↦ ?_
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
    MRaw rt S C m σT d0 σ hc cp dp dJ st.data :=
  JRaw.of_job (tb := .mul) h hE hs.2.2.2 hA hD hKJ hSJ hXW hKs hSs

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_inline_entry
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_inline_loop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_inline_loop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MInline.raw
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MRaw.jobSt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MInline.jobSt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MPool.raw
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_xdropped_inline
