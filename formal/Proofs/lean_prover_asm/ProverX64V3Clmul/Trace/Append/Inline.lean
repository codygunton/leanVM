module

public import ProverX64V3Clmul.Trace.Append.Join
public import ProverX64V3Clmul.Trace.Srow
public meta import ProverX64V3Clmul.Trace.Append.Join
public meta import ProverX64V3Clmul.Trace.Srow

/-!
# The `SET` dispatch's inline path, in `RowSet::append` (x86-64)

With fewer than two tasks or threads (`PInline`), `for_each` runs the closure in the dispatcher, and
`RowSet::append` inlines `Rows<Srow>::append`'s trampoline as a loop (the segment `inlineSeg`,
`b333` on, `.LBB507_280`): the task count at `F + 24`, the environment's word at `F + 96` in RAX,
task `t` in RDI. The blocks are the trampoline's (`Trace/Srow.lean`) with other registers and no
stack: a task's head (`.LBB507_283`, directive 12, `in_head`), a row (`.LBB507_286`, 33, `in_row`)
and the tasks' loop's end (`.LBB507_282`, 8, `in_next`); `in_pro` (directive 0) skips the loop with
no task. The loop invariant is the trampoline's (`doneTo`, `MemAt` with no scratch stack), so the
rows' and the reads' lemmas of `Trace/Common.lean` apply.

**`set_inline`**: from `PInline` with the job's invariant (`AppendInv`), the machine reaches
`.LBB507_311`, where `set_after_drain` ends the other path, with the table's rows written and every
other byte as before (`AppendBytes`, outside no byte; `AppendBytes.mono` weakens it to `drain`'s
frame), data memory kept and the pool between two dispatches (`PoolAt.of_agree`).

The other tables' inline loops differ in more than registers: `XOR`, `MUL`, `DEREF` and `JUMP` copy
24-byte rows through a stack slot (`vmovups` to `F + 32`) with the task count in R15, `KECCAK`
copies 176-byte rows, so their loops need their own walks; the four 24-byte loops are one shape.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The inline path: `.LBB507_280` to `.LBB507_286`'s loop's end. -/
def inlineSeg : List Directive :=
  b333 ++ (b334 ++ (b335 ++ (b336 ++ (b337 ++ (b338 ++ (b339 ++ (b340 ++ (b341 ++ (b342 ++ b343)))))))))

theorem inlineSeg_in_code : inlineSeg.IsInfixAt code b333Offset := by
  have h342 := isInfixAt_append_of' b342_in_code b342_next b343_in_code
  have h341 := isInfixAt_append_of' b341_in_code b341_next h342
  have h340 := isInfixAt_append_of' b340_in_code b340_next h341
  have h339 := isInfixAt_append_of' b339_in_code b339_next h340
  have h338 := isInfixAt_append_of' b338_in_code b338_next h339
  have h337 := isInfixAt_append_of' b337_in_code b337_next h338
  have h336 := isInfixAt_append_of' b336_in_code b336_next h337
  have h335 := isInfixAt_append_of' b335_in_code b335_next h336
  have h334 := isInfixAt_append_of' b334_in_code b334_next h335
  exact isInfixAt_append_of' b333_in_code b333_next h334

theorem inlineSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed inlineSeg (K + b333Offset) :=
  Placed.infix hp inlineSeg_in_code fun h ↦ by
    have := congrArg List.length h
    rw [inlineSeg, List.length_append, b333_length] at this
    unfold b333Length at this
    rw [List.length_nil] at this
    omega

/-- The cuts: the tasks' loop's end (`.LBB507_282`), a task's head (`.LBB507_283`), a row
(`.LBB507_286`). -/
def cutsI : List Nat := [8, 12, 33]

/-- At `.LBB507_280` and at the tasks' loop's end: region 0 the frame from the return slot. -/
def frameI : SState := initRo [0] [176] [(.rsp, .ptr 0 8)]

/-- Task `t`'s entry (`t` in RDI), from the tasks' buffer. -/
def teI : Sym := .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.reg .rdi) (.lit 5))

/-- At a task's head: as the trampoline's (`Srow.headS`), the environment's words at RAX. -/
def headI : SState := initRo [0, 1, 2, 3] [16, 16, 32, 16] [(.rax, .ptr 0 0)] [] []
  [(.load 0 0 8, 1, -8), (teI, 2, 0), (.load 2 0 8, 3, -8)]

/-- The offset at the row's pc, the offsets in R11. -/
def offI : Sym := .bin .add .W64 (.reg .r11) (.bin .mul .W64 (.load 0 0 4) (.lit 4))

/-- At a row: as the trampoline's (`Srow.rowS`), the source row at RBX, the chunk addresses' `Vec`
at R10. -/
def rowI : SState := initRo [0, 1, 2, 3] [16, 16, 4, 8, 16] [(.rbx, .ptr 0 0), (.r10, .ptr 1 (-8))]
  [] [] [(offI, 2, 0), (Srow.dpA, 3, 0), (Srow.rowA, 4, 0)]

set_option Elab.async false

sym_walk wInPro := run inlineSeg (jumpTable inlineSeg) cutsI 0 frameI
sym_walk wInHead := run inlineSeg (jumpTable inlineSeg) cutsI 12 headI
sym_walk wInRow := run inlineSeg (jumpTable inlineSeg) cutsI 33 rowI
sym_walk wInNext := run inlineSeg (jumpTable inlineSeg) cutsI 8 frameI

end

/-! ## The loop's states -/

section
variable [Kraken.Labels]

/-- What the inline path takes, at `.LBB507_280` with memory `m0`'s: the job's layout `L` and its
invariant (`AppendInv`, its environment at `F + 96`), the tasks' ranges consecutive, the frame
data memory, and the task count at `F + 24` in no row. -/
structure InCtx (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) : Prop where
  hc : Consecutive L.pos L.len
  inv : AppendInv .srow L m0.dmem
  data : L.data = slot F 96
  frameMapped : Mapped m0.dmem (F - 8#64) 176
  frameNw : NoWrap (F - 8#64) 176
  n : WordAt m0.dmem (slot F 24) 8 L.n
  nOff : ∀ i < 8, OffRows .srow L (slot F 24 + BitVec.ofNat 64 i)

/-- What the loops keep at task `t`: RSP the frame, the direction flag clear, RAX the environment's
word, RDI `t`. -/
structure IRegs (L : AppendLayout) (F : BitVec 64) (t : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = F
  df : m.df = false
  rax : reg m .rax = L.e
  rdi : reg m .rdi = BitVec.ofNat 64 t

end

section
variable [Host]

/-- Task `t`'s head (`.LBB507_283`), memory `m0`'s with the tasks before it. -/
def IOuter (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 12) ∧ IRegs L F t st.data ∧
    MemAt m0 0 (doneTo .srow L 0 t 0 m0.dmem) st.data.dmem

/-- Row `j` of task `t` (`.LBB507_286`): the chunk addresses' `Vec` in R10, the part's offsets in
R11, their count in RSI, the source row in RBX, the source chunk's end in R9, the row's index in
R15. -/
def IInner (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t j : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 33) ∧ IRegs L F t st.data ∧ reg st.data .r10 = L.dv ∧
    reg st.data .r11 = L.offs t ∧ reg st.data .rsi = BitVec.ofNat 64 (L.m t) ∧
    reg st.data .rbx = L.srcRow .srow t j ∧
    reg st.data .r9 = L.src t + BitVec.ofNat 64 (16 * L.len t) ∧
    reg st.data .r15 = BitVec.ofNat 64 (L.pos t + j) ∧
    MemAt m0 0 (doneTo .srow L 0 t j m0.dmem) st.data.dmem

/-- Task `t`'s end (`.LBB507_282`). -/
def INext (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 8) ∧ IRegs L F t st.data ∧
    MemAt m0 0 (doneTo .srow L 0 (t + 1) 0 m0.dmem) st.data.dmem

end

section
variable [Kraken.Labels]

/-- At `.LBB507_311`, the tasks done: RSP the frame, the direction flag clear, memory `m0`'s with
all the tasks' rows. -/
def IDone (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.label! ".LRowSetAppend_311" ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    MemAt m0 0 (doneTo .srow L 0 L.n 0 m0.dmem) st.data.dmem

end

/-! ## The loop's memory -/

/-- The inline path has no scratch stack. -/
theorem not_scratch_zero (m : MachineData) (q : BitVec 64) : ¬ scratch m 0 q :=
  fun h ↦ absurd h (Nat.not_lt_zero _)

section
variable {L : AppendLayout} {F : BitVec 64} {m0 : MachineData} {t j : Nat}
  {d : DataMem}

/-- What the loop reads is as at `.LBB507_280`: the environment holds. -/
theorem InCtx.envAt (h : InCtx L F m0) (hm : MemAt m0 0 (doneTo .srow L 0 t j m0.dmem) d) :
    AppendEnvAt .srow L d :=
  h.inv.env.of_agree h.inv.srcFit h.inv.offsFit fun p hp ↦ by
    rw [hm p (not_scratch_zero _ _)]
    exact doneTo_out h.hc (h.inv.apart p hp) 0 t j _

theorem InCtx.rowsMapped (h : InCtx L F m0) (hm : MemAt m0 0 (doneTo .srow L 0 t j m0.dmem) d)
    {i : Nat} (h0 : L.pos 0 ≤ i) (hi : i < L.pos L.n) :
    Mapped d (rowAddr .srow L.chunkPtr i) RowKind.srow.size := fun b hb ↦ by
  rw [hm _ (not_scratch_zero _ _)]
  exact doneTo_kept 0 t j _ _ (h.inv.mapped i h0 hi b hb)

theorem InCtx.srcMapped (h : InCtx L F m0) (hm : MemAt m0 0 (doneTo .srow L 0 t j m0.dmem) d)
    {t' : Nat} (ht : t' < L.n) : Mapped d (L.src t') (RowKind.srow.size * L.len t') := fun b hb ↦ by
  rw [hm _ (not_scratch_zero _ _), doneTo_out h.hc (h.inv.apart _ (.inr ⟨t', ht, .inl (by
    simp only [InRange]
    rw [toNat_add_ofNat_sub _ (by have := h.inv.srcFit t' ht; omega)]
    exact hb)⟩))]
  exact h.inv.srcMapped t' ht b hb

/-- The frame is data memory in the loop's memory. -/
theorem InCtx.frameMapped' (h : InCtx L F m0) (hm : MemAt m0 0 (doneTo .srow L 0 t j m0.dmem) d) :
    Mapped d (F - 8#64) 176 := fun i hi ↦ by
  rw [hm _ (not_scratch_zero _ _)]
  exact doneTo_kept 0 t j _ _ (h.frameMapped i hi)

/-- The task count at `F + 24`, in no row, in the loop's memory. -/
theorem InCtx.n' (h : InCtx L F m0) (hm : MemAt m0 0 (doneTo .srow L 0 t j m0.dmem) d) :
    WordAt d (slot F 24) 8 L.n :=
  h.n.of_agree fun i hi ↦ by
    rw [hm _ (not_scratch_zero _ _)]
    exact doneTo_out h.hc (h.nOff i hi) 0 t j _

/-- **A row step's regions are mapped and do not wrap**, as `rowRegs_ok`, for the loop's memory
with no scratch stack. -/
theorem InCtx.rowRegsOk (h : InCtx L F m0) (hm : MemAt m0 0 (doneTo .srow L 0 t j m0.dmem) d)
    (ht : t < L.n) (hj : j < L.len t) {pc off : Nat}
    (hoffw : WordAt d (L.offs t + BitVec.ofNat 64 (4 * pc)) 4 off) (hlt : pc < L.m t)
    (he0 : L.pos 0 ≤ L.pos t + j) (he : L.pos t + j < L.pos L.n)
    (hcf : (L.pos t + j) / 16384 < L.chunks) :
    ∀ y ∈ rowRegs .srow L t j pc, Mapped d y.1 y.2 ∧ NoWrap y.1 y.2 := by
  have hd := h.envAt hm
  have hf := h.inv.fits
  have hsj : RowKind.srow.size * j + RowKind.srow.size ≤ RowKind.srow.size * L.len t := by
    have := Nat.mul_le_mul_left RowKind.srow.size (show j + 1 ≤ L.len t by omega)
    rwa [Nat.mul_succ] at this
  have hsrc := hf.src t ht
  have hk := RowKind.srow.size_pos
  unfold NoWrap at hsrc
  have hoffNW := hf.offs t ht
  unfold NoWrap at hoffNW
  intro y hy
  simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · refine ⟨mapped_sub' (h.srcMapped hm ht) hsj, ?_⟩
    unfold NoWrap AppendLayout.srcRow
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · exact ⟨mapped16 hd.dstBuf.1 (by rw [BitVec.add_assoc]; exact hd.dstLen.1), hf.dv⟩
  · refine ⟨hoffw.1, ?_⟩
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · exact ⟨(hd.chunk _ hcf).1, hf.dp _ hcf⟩
  · exact ⟨h.rowsMapped hm he0 he, hf.rows _ he0 he⟩

end

/-! ## The blocks -/

section
variable [Kraken.Labels]

/-- The frame's environment, at `.LBB507_280` and at the tasks' loop's end. -/
def frameEnvI (F : BitVec 64) (m : MachineData) : Env :=
  { Env.ofMachine m [(F - 8#64, 176)] with roRegions := [0] }

omit [Kraken.Labels] in
theorem frameEnvI_wf {F : BitVec 64} {m : MachineData} (hm : Mapped m.dmem (F - 8#64) 176)
    (hnw : NoWrap (F - 8#64) 176) : (frameEnvI F m).WFRo :=
  Env.wf_of_ro ⟨⟨hm, hnw⟩, trivial⟩ fun r r' b b' n n' hr _ h1 _ ↦ by
    have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (by simp only [frameEnvI, List.mem_cons, List.not_mem_nil]; omega) hr

theorem frameEnvI_match {F : BitVec 64} {m : MachineData} (hrsp : reg m .rsp = F) :
    Match (frameEnvI F m) frameI m :=
  match_ofMachine_ro ⟨rfl, trivial⟩ ⟨by
    show reg m .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8], trivial⟩ trivial trivial trivial

end

section
variable [Host] {k : Nat} {L : AppendLayout} {F : BitVec 64} {m0 : MachineData}

/-- **`.LBB507_280`**: no task to the end, else to task `0`'s head. -/
theorem in_pro (hp : Placed inlineSeg k) (h : InCtx L F m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false)
    (hd : st.data.dmem = m0.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ if L.n = 0 then IDone L F m0 st' else IOuter k L F m0 0 st')
      st := by
  have hwf := frameEnvI_wf (m := st.data) (by rw [hd]; exact h.frameMapped) h.frameNw
  have hmem : (frameEnvI F st.data).mem0 = m0.dmem := hd
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt h.n
  have hL24 : (frameEnvI F st.data).load 0 32 8 = BitVec.ofNat 64 L.n :=
    frame_load rfl rfl (by rw [hmem]; exact h.n)
  have hL96 : (frameEnvI F st.data).load 0 104 8 = L.e := by
    rw [frame_load rfl rfl (by rw [hmem, ← h.data]; exact h.inv.env.data), ofNat_toNat']
  have hm0 : MemAt m0 0 (doneTo .srow L 0 0 0 m0.dmem) st.data.dmem := fun q _ ↦ by
    rw [hd, show doneTo .srow L 0 0 0 m0.dmem = m0.dmem by simp [doneTo]]
  have hc0 : CmpOp.eq.apply Width.W64 (BitVec.ofNat 64 L.n) 0#64 = decide (L.n = 0) :=
    eq_apply (b := 0) hn64 (by decide)
  refine walk_then hp wInPro hwf ⟨trivial, trivial, trivial⟩ hpc (frameEnvI_match hrsp) ⟨?_, ?_, trivial⟩
  · -- No task.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hL24, hc0, and_true, decide_eq_true_eq] at hcs
    have hdm : d.dmem = m0.dmem := (hm'.dmem_eq_ro hwf rfl).trans hmem
    refine .done _ ?_
    simp only [hcs, ↓reduceIte]
    refine ⟨hpc', (hm'.regs .rsp (.ptr 0 8) rfl).trans (fb_add8 F), hm'.df.trans hdf, fun q _ ↦ ?_⟩
    show d.dmem.get? q = _
    rw [hdm, hcs, show doneTo .srow L 0 0 0 m0.dmem = m0.dmem by simp [doneTo]]
  · -- Task `0`'s head.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hL24, hc0, and_true, decide_eq_false_iff_not]
      at hcs
    have hdm : d.dmem = m0.dmem := (hm'.dmem_eq_ro hwf rfl).trans hmem
    refine .done _ ?_
    simp only [hcs, ↓reduceIte]
    refine ⟨hpc', ⟨(hm'.regs .rsp (.ptr 0 8) rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .rax (.load 0 104 8) rfl).trans hL96, hm'.regs .rdi (.lit 0) rfl⟩, fun q _ ↦ ?_⟩
    show d.dmem.get? q = _
    rw [hdm, show doneTo .srow L 0 0 0 m0.dmem = m0.dmem by simp [doneTo]]

/-- **A task's head** (`.LBB507_283`), as the trampoline's (`Srow.head_spec`): to the task's end for an
empty task, else to its first row; `t` below the task count, the bounds check passes. -/
theorem in_head (hp : Placed inlineSeg k) (h : InCtx L F m0) {t : Nat} (ht : t < L.n)
    {st : MachineState} (hs : IOuter k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if L.len t = 0 then INext k L F m0 t st'
      else IInner k L F m0 t 0 st') st := by
  obtain ⟨hpc, hx, hm⟩ := hs
  have hd := h.envAt hm
  have hf := h.inv.fits
  let env : Env := { Env.ofMachine st.data [(L.e, 16), (L.tv + 8#64, 16), (L.te t, 32),
    (L.cv t + 8#64, 16)] with roRegions := [0, 1, 2, 3] }
  have e8 : ∀ a : BitVec 64, a + 8#64 + 8#64 = a + 16#64 := fun a ↦ by
    rw [BitVec.add_assoc]; rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨mapped16 hd.tasks.1 hd.dst.1, hf.e⟩,
      ⟨mapped16 hd.tasksBuf.1 (by rw [e8]; exact hd.tasksLen.1), hf.tv⟩,
      ⟨mapped32 (hd.taskChunk t ht).1 (hd.taskOffs t ht).1 (hd.taskM t ht).1
        (hd.taskPos t ht).1, hf.te t ht⟩,
      ⟨mapped16 (hd.srcBuf t ht).1 (by rw [e8]; exact (hd.srcLen t ht).1), hf.cv t ht⟩,
      trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (by simp only [env, List.mem_cons, List.not_mem_nil]; omega) hr
  have hb0 : env.base 0 = L.e := rfl
  have hb1 : env.base 1 = L.tv + 8#64 := rfl
  have hb2 : env.base 2 = L.te t := rfl
  have hb3 : env.base 3 = L.cv t + 8#64 := rfl
  have htv : env.load 0 0 8 = L.tv := by
    rw [eval_load (v := L.tv.toNat) (by rw [hb0, add_ofNat_zero]; exact hd.tasks), ofNat_toNat']
  have hdv : env.load 0 8 8 = L.dv := by
    rw [eval_load (v := L.dv.toNat) (by rw [hb0]; exact hd.dst), ofNat_toNat']
  have htp : env.load 1 0 8 = L.tp := by
    rw [eval_load (v := L.tp.toNat) (by rw [hb1, add_ofNat_zero]; exact hd.tasksBuf),
      ofNat_toNat']
  have hn : env.load 1 8 8 = BitVec.ofNat 64 L.n :=
    eval_load (by rw [hb1, show BitVec.ofNat 64 8 = 8#64 from rfl, e8]; exact hd.tasksLen)
  have hcv : env.load 2 0 8 = L.cv t := by
    rw [eval_load (v := (L.cv t).toNat) (by rw [hb2, add_ofNat_zero]; exact hd.taskChunk t ht),
      ofNat_toNat']
  have hoffs : env.load 2 8 8 = L.offs t := by
    rw [eval_load (v := (L.offs t).toNat) (by rw [hb2]; exact hd.taskOffs t ht), ofNat_toNat']
  have hmm : env.load 2 16 8 = BitVec.ofNat 64 (L.m t) :=
    eval_load (by rw [hb2]; exact hd.taskM t ht)
  have hpos : env.load 2 24 8 = BitVec.ofNat 64 (L.pos t) :=
    eval_load (by rw [hb2]; exact hd.taskPos t ht)
  have hsrc : env.load 3 0 8 = L.src t := by
    rw [eval_load (v := (L.src t).toNat) (by rw [hb3, add_ofNat_zero]; exact hd.srcBuf t ht),
      ofNat_toNat']
  have hlen : env.load 3 8 8 = BitVec.ofNat 64 (L.len t) :=
    eval_load (by rw [hb3, show BitVec.ofNat 64 8 = 8#64 from rfl, e8]; exact hd.srcLen t ht)
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt hd.tasksLen
  have hlen64 : L.len t < 2 ^ 64 := lt_of_wordAt (hd.srcLen t ht)
  have hrdi : env.regs .rdi = BitVec.ofNat 64 t := hx.rdi
  have ht64 : t < 2 ^ 64 := by omega
  have hm0 : Match env headI st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .rax = L.e + BitVec.ofInt 64 0
      rw [hx.rax, add_ofInt_zero]
    · show env.load 0 0 8 = L.tv + 8#64 + BitVec.ofInt 64 (-8)
      rw [htv, add_ofInt_neg8]
    · show teI.eval env = L.te t + BitVec.ofInt 64 0
      simp only [teI, Sym.eval]
      rw [htp, hrdi, shl_apply _ _ (by decide), add_apply, add_ofInt_zero]
      rfl
    · show env.load 2 0 8 = L.cv t + 8#64 + BitVec.ofInt 64 (-8)
      rw [hcv, add_ofInt_neg8]
  -- The registers the head keeps.
  have keep : ∀ {d : MachineData} {S' : SState}, Match env S' d → S'.reg .rsp = some (.reg .rsp) →
      S'.reg .rdi = some (.reg .rdi) → S'.reg .rax = some (.ptr 0 0) → IRegs L F t d :=
    fun hm' h1 h2 h3 ↦ ⟨(hm'.regs .rsp _ h1).trans hx.rsp, hm'.df.trans hx.df,
      (hm'.regs .rax _ h3).trans (add_ofInt_zero _), (hm'.regs .rdi _ h2).trans hx.rdi⟩
  refine walk_then hp wInHead hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, trivial⟩
  · -- `t` past the task count: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hrdi, hn, ult_apply ht64 hn64, decide_eq_true ht] at hc1
    cases hc1
  · -- An empty task.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have h0 : L.len t = 0 := by
      simp only [SBool.eval, Sym.eval] at hc1
      rw [hlen] at hc1
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, CmpOp.apply, beq_iff_eq] at hc1
      have := congrArg BitVec.toNat hc1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at this
      exact this
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [h0, ↓reduceIte]
    refine ⟨rfl, keep hm' rfl rfl rfl, ?_⟩
    rw [hdm, ← doneTo_next (Nat.zero_le t) ht, h0]
    exact hm
  · -- A task with rows.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have h0 : L.len t ≠ 0 := by
      intro h0
      simp only [SBool.eval, Sym.eval] at hc1
      rw [hlen, h0] at hc1
      exact absurd hc1 (by decide)
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [h0, ↓reduceIte]
    refine ⟨rfl, keep hm' rfl rfl rfl, (hm'.regs .r10 (.load 0 8 8) rfl).trans hdv,
      (hm'.regs .r11 (.load 2 8 8) rfl).trans hoffs, (hm'.regs .rsi (.load 2 16 8) rfl).trans hmm,
      ?_, ?_, ?_, by rw [hdm]; exact hm⟩
    · rw [show reg d .rbx = _ from hm'.regs .rbx (.load 3 0 8) rfl]
      show env.load 3 0 8 = _
      rw [hsrc]
      simp [AppendLayout.srcRow]
    · rw [show reg d .r9 = _ from hm'.regs .r9
        (.bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.load 3 8 8) (.lit 4))) rfl]
      simp only [Sym.eval]
      rw [hsrc, hlen, shl_apply _ _ (by decide), add_apply]
      rfl
    · rw [show reg d .r15 = _ from hm'.regs .r15 (.load 2 24 8) rfl]
      show env.load 2 24 8 = _
      rw [hpos, Nat.add_zero]


/-- **A row** (`.LBB507_286`), as the trampoline's (`Srow.row_spec`): source row `j` copied to the
table's row `pos t + j`, both bounds checks passing; to the next row, or to the task's end after its
last. -/
theorem in_row (hp : Placed inlineSeg k) (h : InCtx L F m0) {t j : Nat} (ht : t < L.n)
    (hj : j < L.len t) {st : MachineState} (hs : IInner k L F m0 t j st) :
    Eventually (step1 Host.exe) (fun st' ↦ if j + 1 = L.len t then INext k L F m0 t st'
      else IInner k L F m0 t (j + 1) st') st := by
  obtain ⟨hpc, hx, hr10, hr11, hrsi, hrbx, hr9, hr15, hm⟩ := hs
  have hc := h.hc
  have hd := h.envAt hm
  have hf := h.inv.fits
  obtain ⟨pc, br, off, hpcw, hbrw, hlt, hoffw, hbytes⟩ := hd.rows t ht j hj
  have hle : L.pos t + L.len t ≤ L.pos L.n := hc.le ht
  have he : L.pos t + j < L.pos L.n := by omega
  have he0 : L.pos 0 ≤ L.pos t + j := Nat.le_trans (hc.pos_zero_le t) (Nat.le_add_right _ _)
  have he64 : L.pos t + j < 2 ^ 64 := Nat.lt_trans he hf.pos
  have hcf := hf.chunk _ he0 he
  have hm64 : L.m t < 2 ^ 64 := lt_of_wordAt (hd.taskM t ht)
  have hch64 : L.chunks < 2 ^ 64 := lt_of_wordAt hd.dstLen
  have hpc32 : pc < 2 ^ 32 := by rw [← hpcw.2]; exact wordOf_lt' _ _ 4
  have hsrcNW : (L.src t).toNat + 16 * L.len t ≤ 2 ^ 64 := hf.src t ht
  let e := L.pos t + j
  let c := e / 16384
  let env : Env := rowEnv .srow L st.data t j pc []
  have hwf : env.WFRo := rowEnv_wf (h.rowRegsOk hm ht hj hoffw hlt he0 he hcf)
    (row_aparts h.inv ht hj hlt he0 he hcf) (.inl rfl)
  obtain ⟨hdp, hchunks, hcp⟩ := rowEnv_loads (L := L) (pc := pc) (extra := []) hd hcf
  have hl0 : env.load 0 0 4 = BitVec.ofNat 64 pc := eval_load hpcw
  have hr11' : env.regs .r11 = L.offs t := hr11
  have hrsi' : env.regs .rsi = BitVec.ofNat 64 (L.m t) := hrsi
  have hr15' : env.regs .r15 = BitVec.ofNat 64 e := hr15
  have hr9' : env.regs .r9 = L.src t + BitVec.ofNat 64 (16 * L.len t) := hr9
  have hshr : BinOp.apply .shr .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 14) = BitVec.ofNat 64 c :=
    shr_apply he64 14 (by decide)
  have hidx : (Srow.idxS.eval env) = BitVec.ofNat 64 (e % 16384) := by
    simp only [Srow.idxS, Sym.eval]
    rw [hr15']
    exact and32_eval he64
  have hm0 : Match env rowI st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .rbx = L.srcRow .srow t j + BitVec.ofInt 64 0
      rw [hrbx, add_ofInt_zero]
    · show reg st.data .r10 = L.dv + 8#64 + BitVec.ofInt 64 (-8)
      rw [hr10, add_ofInt_neg8]
    · show offI.eval env = L.offs t + BitVec.ofNat 64 (4 * pc) + BitVec.ofInt 64 0
      simp only [offI, Sym.eval]
      rw [hr11', hl0, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show Srow.dpA.eval env = L.dp + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 0
      simp only [Srow.dpA, Sym.eval]
      rw [hdp, hr15', hshr, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show Srow.rowA.eval env = rowAddr .srow L.chunkPtr e + BitVec.ofInt 64 0
      simp only [Srow.rowA, Sym.eval]
      rw [hcp, hidx, shl32_4_apply (by omega), add_apply, add_ofInt_zero]
      rfl
  -- The step's writes: the row's bytes, nothing else.
  have post : ∀ (S' : SState) (st' : MachineState), Match env S' st'.data →
      rowOk .srow S'.mem = true → writesIn [4] S' = true →
      (∀ r ∈ [Reg64.rax, .rdi, .rsp], S'.reg r = some (.reg r)) →
      IRegs L F t st'.data ∧ MemAt m0 0 (doneTo .srow L 0 t (j + 1) m0.dmem) st'.data.dmem := by
    intro S' st' hm' hok hwi hkeep
    have hk : ∀ r ∈ [Reg64.rax, .rdi, .rsp], reg st'.data r = reg st.data r :=
      fun r hr ↦ hm'.regs r (.reg r) (hkeep r hr)
    exact ⟨⟨(hk .rsp (by simp)).trans hx.rsp, hm'.df.trans hx.df, (hk .rax (by simp)).trans hx.rax,
      (hk .rdi (by simp)).trans hx.rdi⟩,
      row_post hm' hwf he hm hok hwi (fun r hr h4 ↦ absurd (List.mem_singleton.mp hr) h4) hbrw
        hoffw hbytes⟩
  have hsrc1 : L.srcRow .srow t j + BitVec.ofInt 64 16 = L.src t + BitVec.ofNat 64 (16 * (j + 1)) := by
    show L.src t + BitVec.ofNat 64 (16 * j) + BitVec.ofInt 64 16 = _
    rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 by decide, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.mul_succ]
  have hend : (SBool.cmp .eq .W64 (.ptr 0 16) (.reg .r9)).eval env = decide (j + 1 = L.len t) := by
    simp only [SBool.eval, Sym.eval]
    rw [show env.base 0 = L.srcRow .srow t j from rfl, hsrc1, hr9']
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      have := (L.src t).isLt
      omega
    · intro h
      rw [h]
  refine walk_then hp wInRow hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- The pc past the part's offsets: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hrsi', hl0, ult_apply hm64 (by omega), eq_apply hm64 (by omega)] at hc1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1
    omega
  · -- The row's chunk past the table's chunks: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hr15', hshr, hchunks, ult_apply (by omega) hch64, decide_eq_true hcf] at hc1
    cases hc1
  · -- The next row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 16) (.reg .r9))).eval env =
      !decide (j + 1 = L.len t) by rw [SBool.eval, hend]] at hc1
    have hne : ¬ j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [hne, ↓reduceIte]
    refine ⟨rfl, hx', (hm'.regs .r10 (.ptr 1 (-8)) rfl).trans (add_ofInt_neg8 _),
      (hm'.regs .r11 (.reg .r11) rfl).trans hr11, (hm'.regs .rsi (.reg .rsi) rfl).trans hrsi, ?_,
      (hm'.regs .r9 (.reg .r9) rfl).trans hr9, ?_, hm''⟩
    · rw [show reg d .rbx = _ from hm'.regs .rbx (.ptr 0 16) rfl]
      exact hsrc1
    · rw [show reg d .r15 = _ from hm'.regs .r15 (.bin .add .W64 (.reg .r15) (.lit 1)) rfl]
      simp only [Sym.eval]
      rw [hr15', add_apply, ← BitVec.ofNat_add]
      rfl
  · -- The task's last row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 16) (.reg .r9))).eval env =
      !decide (j + 1 = L.len t) by rw [SBool.eval, hend]] at hc1
    have he1 : j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [he1, ↓reduceIte]
    refine ⟨rfl, hx', ?_⟩
    rw [← doneTo_next (Nat.zero_le t) ht, ← he1]
    exact hm''

/-- **The tasks' loop's end** (`.LBB507_282`): `t + 1` against the task count at `F + 24`; to the
end past the last task, else to the next task's head. -/
theorem in_next (hp : Placed inlineSeg k) (h : InCtx L F m0) {t : Nat} (ht : t < L.n)
    {st : MachineState} (hs : INext k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if t + 1 = L.n then IDone L F m0 st'
      else IOuter k L F m0 (t + 1) st') st := by
  obtain ⟨hpc, hx, hm⟩ := hs
  have hwf := frameEnvI_wf (h.frameMapped' hm) h.frameNw
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt h.n
  have hL24 : (frameEnvI F st.data).load 0 32 8 = BitVec.ofNat 64 L.n :=
    frame_load rfl rfl (h.n' hm)
  have hrdi1 : (Sym.bin .add .W64 (.reg .rdi) (.lit 1)).eval (frameEnvI F st.data) =
      BitVec.ofNat 64 (t + 1) := by
    simp only [Sym.eval]
    rw [show (frameEnvI F st.data).regs .rdi = _ from hx.rdi, add_apply, BitVec.ofNat_add]
  have hc : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (t + 1)) (BitVec.ofNat 64 L.n) = decide (t + 1 = L.n) :=
    eq_apply (by omega) hn64
  have hcond : ∀ b : Bool, CondsOk (frameEnvI F st.data)
      [(SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.load 0 32 8), b)] →
      decide (t + 1 = L.n) = b := fun b hcs ↦ by
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hcs
    rw [hrdi1, show (Sym.load 0 32 8).eval (frameEnvI F st.data) = (frameEnvI F st.data).load 0 32 8
      from rfl, hL24, hc] at hcs
    exact hcs
  have hdm : ∀ {d : MachineData}, Match (frameEnvI F st.data) wInNext.S0 d → d.dmem = st.data.dmem :=
    fun hm' ↦ hm'.dmem_eq_ro hwf rfl
  refine walk_then hp wInNext hwf ⟨trivial, trivial, trivial⟩ hpc (frameEnvI_match hx.rsp)
    ⟨?_, ?_, trivial⟩
  · -- Past the last task.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have he : t + 1 = L.n := of_decide_eq_true (hcond true hcs)
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨hpc', (hm'.regs .rsp (.ptr 0 8) rfl).trans (fb_add8 F), hm'.df.trans hx.df, ?_⟩
    show MemAt m0 0 _ d.dmem
    rw [hdm hm', ← he]
    exact hm
  · -- The next task's head.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have he : ¬ t + 1 = L.n := of_decide_eq_false (hcond false hcs)
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨hpc', ⟨(hm'.regs .rsp (.ptr 0 8) rfl).trans (fb_add8 F), hm'.df.trans hx.df,
      (hm'.regs .rax (.reg .rax) rfl).trans hx.rax, (hm'.regs .rdi _ rfl).trans hrdi1⟩, ?_⟩
    show MemAt m0 0 _ d.dmem
    rw [hdm hm']
    exact hm
end

/-! ## The loop -/

section
variable [Host] {k : Nat} {L : AppendLayout} {F : BitVec 64} {m0 : MachineData}

/-- **The inline path's loops**: from `.LBB507_280`, every task's rows copied, to `.LBB507_311`. -/
theorem in_loop (hp : Placed inlineSeg k) (h : InCtx L F m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false)
    (hd : st.data.dmem = m0.dmem) : Eventually (step1 Host.exe) (IDone L F m0) st := by
  refine Eventually.bind (in_pro hp h hpc hrsp hdf hd) fun st1 h1 ↦ ?_
  by_cases h0 : L.n = 0
  · rw [ite_eq_left h0] at h1
    exact .done _ h1
  rw [ite_eq_right h0] at h1
  exact claim_loop (len := L.len) (Outer := IOuter k L F m0) (Inner := IInner k L F m0)
    (Next := INext k L F m0) (fun t _ ht st hs ↦ in_head hp h ht hs)
    (fun t j _ ht hj st hs ↦ in_row hp h ht hj hs) (fun t _ ht st hs ↦ in_next hp h ht hs)
    0 (Nat.le_refl _) (by omega) st1 h1

end

/-! ## The rows and the pool after the inline path -/

/-- `AppendBytes` outside a frame holds outside a larger one. -/
theorem AppendBytes.mono {k : RowKind} {cp : Nat → BitVec 64} {bytes : Nat → Nat → UInt8}
    {pos : Nat → Nat} {n : Nat} {Fr Fr' : BitVec 64 → Prop} {d d' : DataMem}
    (h : AppendBytes k cp bytes pos n Fr d d') (hF : ∀ q, Fr q → Fr' q) :
    AppendBytes k cp bytes pos n Fr' d d' := fun q hq ↦ h q fun h' ↦ hq (hF q h')

section
variable [Kraken.Labels]

/-- **The pool survives the rows**: memory that agrees with `d` on the `Pool`, the workers' array and
the statics, and keeps data memory mapped, still holds the pool between two dispatches. -/
theorem PoolAt.of_agree {p wp : BitVec 64} {T : Nat} {d d' : DataMem} (hp : PoolAt p wp T d)
    (hk : Kept d d') (hP : ∀ q, InRange p poolBytes q → d'.get? q = d.get? q)
    (harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q)
    (hst : ∀ q, Statics q → d'.get? q = d.get? q) : PoolAt p wp T d' := by
  have hnw := (PoolAt.bytes hp).2
  have hPi : ∀ i < poolBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ hP _ (inRange_off0 hi (by decide))
  have hw : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d (p + BitVec.ofNat 64 o) n v →
      WordAt d' (p + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_off]; exact hPi _ (by omega)
  have hpl := WordAt.zero_sub (show WordAt d _ 5 0 from hp.2.2.2.2.2.1) (o := 0) (m := 4) (by decide)
  rw [BitVec.add_zero] at hpl
  exact PoolAt.of_join hp hk (fun i hi _ _ ↦ hPi i hi) harr hst
    (hw (by unfold poolDispatchLock poolBytes; omega) (PoolAt.lock hp))
    (hw (by unfold poolPanicLock poolBytes; omega) hpl)
    (hw (by unfold poolPanicPayload poolBytes; omega) hp.2.2.2.2.2.2.1)

end

section
variable [Host]

/-- **The `SET` dispatch's inline path** (fewer than two tasks or threads, `PInline`, memory `d0`):
with the job's layout `L` (its environment at `F + 96`, its `n` tasks) and its invariant in memory,
the tasks' ranges consecutive and the rows apart, the frame data memory and in no row, and the pool
`PoolAt` with its bytes, the workers' array and the statics in no row, the row-copy loops
(`.LBB507_283`, `.LBB507_286`) reach `.LBB507_311`, where `set_after_drain` ends the other path:
RSP `F`, the direction flag clear, the table's rows `pos 0` to `pos n` their bytes and every other
byte as before (`AppendBytes` outside no byte, so outside `drain`'s frame too, `AppendBytes.mono`),
and the pool between two dispatches. -/
theorem set_inline {K0 : Nat} (hcode : Placed code K0) {F it : BitVec 64} {n C : Nat} {dp : BitVec 64}
    {T : Nat} {d0 : DataMem} {L : AppendLayout} {S : Nat} {p wp : BitVec 64} {cell : BitVec 64}
    (hc : Consecutive L.pos L.len) (hr : RowsApart .srow L.chunkPtr (L.pos L.n) cell)
    (hL : L.data = slot F 96) (hLn : L.n = n) (hF : FrameFit S F) {st : MachineState}
    (h : PInline F it n C dp T d0 st) (hinv : AppendInv .srow L st.data.dmem)
    (hfm : Mapped st.data.dmem (F - 8#64) 176)
    (hfr : ∀ q, InRange (F - 8#64) 176 q → OffRows .srow L q)
    (hpool : PoolAt p wp T st.data.dmem)
    (hpr : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q) →
      OffRows .srow L q) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! ".LRowSetAppend_311" ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧
      AppendBytes .srow L.chunkPtr L.bytes L.pos L.n (fun _ ↦ False) st.data.dmem st'.data.dmem ∧
      Kept st.data.dmem st'.data.dmem ∧ PoolAt p wp T st'.data.dmem) st := by
  obtain ⟨hpc, -, hrsp, hdf, hpf, -⟩ := h
  have hp := inlineSeg_placed hcode
  have hfr24 : ∀ i < 8, OffRows .srow L (slot F 24 + BitVec.ofNat 64 i) := fun i hi ↦
    hfr _ (frame_of_inRange hF (slot_inRange (by omega) hF.hi))
  have hx : InCtx L F st.data := ⟨hc, hinv, hL, hfm, hF.noWrap, hLn ▸ hpf.n, hfr24⟩
  refine Eventually.mono (in_loop hp hx (hpc.trans (hp.label (j := 0) rfl)) hrsp hdf rfl)
    fun st' ⟨hpc', hrsp', hdf', hm⟩ ↦ ?_
  -- Memory is the tasks in order: no scratch stack.
  have hrun : ∀ q, ¬ False → st'.data.dmem.get? q =
      (tasksRun (appendTask .srow L.chunkPtr L.bytes L.pos L.len L.n) L.n st.data.dmem).get? q :=
    fun q _ ↦ by
      rw [hm q (not_scratch_zero _ _), doneTo_eff 0 L.n 0, appendEff, regionsEff_whole]
  have hab := appendBytes_of_tasksRun hc hr hrun
  have hk : Kept st.data.dmem st'.data.dmem := fun q hq ↦ by
    rw [hm q (not_scratch_zero _ _)]
    exact doneTo_kept 0 L.n 0 _ q hq
  have hag : ∀ q, OffRows .srow L q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq ↦ (hab q id).2 hq
  exact ⟨hpc', hrsp', hdf', hab, hk, PoolAt.of_agree hpool hk (fun q hq ↦ hag q (hpr q (.inl hq)))
    (fun q hq ↦ hag q (hpr q (.inr (.inl hq)))) (fun q hq ↦ hag q (hpr q (.inr (.inr hq))))⟩

end

end ProverX64V3Clmul.Trace.Append
