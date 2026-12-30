module

public import ProverX64V3Clmul.Trace.Append.Body.SetPub
public import ProverX64V3Clmul.Trace.Append.Body.XLoop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XLoop

/-!
# The `SET` table's inline tasks' loop (x86-64)

With fewer than two tasks or threads (`SInline`, `.LRowSetAppend_280`), `RowSet::append` runs the `SET` dispatch's closure
inline: blocks 333 to 343 (`setInSeg`). It is NOT the `XOR` and `MUL` tables' loop (`xLoopSeg`, `XLoopCode`): the task count is
the frame's word at `F + 24` (`cmpq $0, 24(%rsp)` at the entry, `cmpq 24(%rsp), %rdi` at a task's end), not R15; a row is a
`SET` row (`Srow`, 16 bytes), written straight into the table's chunk (no spill slot), with other registers. The blocks are those
of `Rows<Srow>::append`'s trampoline (`Trace/Srow.lean`) with other registers, so its loop invariant is the trampoline's.

- the entry (directive 0, `sl_entry`): with no task, out to `.LRowSetAppend_311` (`SDoneL`); else RAX the environment (the word at
  `F + 96`), RDI `0`, to task `0`'s head;
- a task's head (`.LRowSetAppend_283`, 12, `sl_head`): its entry and its source chunk, `t` below the tasks' length; the task's
  end if it has no row, else its first row; the walk's state is the `XOR` table's (`xHeadS`);
- a row (`.LRowSetAppend_286`, 33, `sl_row`): source row `j` copied to the table's row `pos t + j` (its `bytecode_read` at 12
  advanced by its pc's offset), both bounds checks passing;
- a task's end (`.LRowSetAppend_282`, 8, `sl_next`): `t + 1` against the word at `F + 24`, to `.LRowSetAppend_311` past the last.

The loop takes the job's invariant for the `SET` table's rows (`SCtx`: `AppendInv .srow`, the count at `F + 24` off the rows).
Memory is `m0`'s with the tasks so far written (`doneTo .srow`), outside the `XOR` table's spill slot (`xSpillM`), which no `SET`
row is in and which the loop does not write.

`set_inline_loop`: from `SInline`, every task's rows written, to `.LRowSetAppend_311` (`SDoneL`), `IN_TASK` still `1`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `SET` table's inline path, blocks 333 (`.LRowSetAppend_280`) to 343. -/
def setInSeg : List Directive :=
  b333 ++ (b334 ++ (b335 ++ (b336 ++ (b337 ++ (b338 ++ (b339 ++ (b340 ++ (b341 ++ (b342 ++ b343)))))))))

theorem setInSeg_in_code : setInSeg.IsInfixAt code b333Offset := by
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

theorem setInSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed setInSeg (K + b333Offset) :=
  Placed.infix hp setInSeg_in_code (append_ne_nil (ne_nil_of_length b333_length (by decide)))

/-- The cuts: a task's end (`.LRowSetAppend_282`), a task's head (`.LRowSetAppend_283`), a row (`.LRowSetAppend_286`). -/
def sCuts : List Nat := [8, 12, 33]

/-- The offset at the row's pc, the offsets in R11. -/
def sOffA : Sym := .bin .add .W64 (.reg .r11) (.bin .mul .W64 (.load 0 0 4) (.lit 4))
/-- The row's chunk's word in the chunk addresses, the row's index in R15. -/
def sDpA : Sym :=
  .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.bin .shr .W64 (.reg .r15) (.lit 14)) (.lit 8))
/-- The row's index in its chunk. -/
def sIdxA : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16383)
/-- The row: `16 · idx` bytes into its chunk. -/
def sRowA : Sym := .bin .add .W64 (.load 3 0 8) (.bin .shl .W32 sIdxA (.lit 4))

/-- At a row: the source row at RBX (region 0), the chunk addresses' `Vec` at R10 (region 1), the offset at the row's pc
(region 2), the row's chunk's address (region 3), all read-only, and the row (region 4). -/
def sRowS : SState := initRo [0, 1, 2, 3] [16, 16, 4, 8, 16] [(.rbx, .ptr 0 0), (.r10, .ptr 1 (-8))]
  [] [] [(sOffA, 2, 0), (sDpA, 3, 0), (sRowA, 4, 0)]

end

set_option Elab.async false

sym_walk wSlIn := run setInSeg (jumpTable setInSeg) sCuts 0 xinS
sym_walk wSlHead := run setInSeg (jumpTable setInSeg) sCuts 12 xHeadS
sym_walk wSlRow := run setInSeg (jumpTable setInSeg) sCuts 33 sRowS
sym_walk wSlNext := run setInSeg (jumpTable setInSeg) sCuts 8 xinS

@[expose] public section

section
variable [Kraken.Labels]

/-- **What the `SET` table's inline loop takes**, memory `m0`'s: the job's layout `L` and its invariant for `SET` rows
(`AppendInv .srow`, its environment's address at `F + 96`), the tasks' ranges consecutive, the frame data memory, not wrapping
around; its spill bytes (`F + 32` to `F + 56`) none of the job's bytes; the task count at `F + 24`, off the rows. -/
structure SCtx (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) : Prop where
  hc : Consecutive L.pos L.len
  inv : AppendInv .srow L m0.dmem
  data : L.data = slot F 96
  frameMapped : Mapped m0.dmem (F - 8#64) 176
  frameNw : NoWrap (F - 8#64) 176
  hi : F.toNat + 176 ≤ 2 ^ 64
  spillJ : ∀ q, InRange (slot F 32) 24 q → ¬ L.J .srow q
  n24 : WordAt m0.dmem (slot F 24) 8 L.n
  n24off : ∀ i < 8, OffRows .srow L (slot F 24 + BitVec.ofNat 64 i)

/-- What the loop keeps at task `t`: RSP the frame, the direction flag clear, RAX the environment's address, RDI `t`. -/
structure SRegs (L : AppendLayout) (F : BitVec 64) (t : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = F
  df : m.df = false
  rax : reg m .rax = L.e
  rdi : reg m .rdi = BitVec.ofNat 64 t

omit [Kraken.Labels] in
/-- The spill slot holds none of the job's bytes. -/
theorem SCtx.hJ {L : AppendLayout} {F : BitVec 64} {m0 : MachineData} (h : SCtx L F m0) :
    ∀ p, scratchRet (xSpillM F m0) 16 p → ¬ L.J .srow p := fun p hp ↦
  h.spillJ p (xSpillM_scratchRet.mp hp)

end

section
variable [Host]

/-- **Task `t`'s head** (`.LRowSetAppend_283`), the segment at `k`: memory `m0`'s with the tasks before `t` written, outside the
spill slot, and kept. -/
def SOuter (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 12) ∧ SRegs L F t st.data ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (xSpillM F m0) 16 (doneTo .srow L 0 t 0 m0.dmem) st.data.dmem

/-- **Row `j` of task `t`** (`.LRowSetAppend_286`): the chunk addresses' `Vec` in R10, the part's offsets in R11, their count in
RSI, the source row in RBX, the source chunk's end in R9, the row's index in R15. -/
def SInner (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 33) ∧ SRegs L F t st.data ∧ reg st.data .r10 = L.dv ∧
    reg st.data .r11 = L.offs t ∧ reg st.data .rsi = BitVec.ofNat 64 (L.m t) ∧
    reg st.data .rbx = L.srcRow .srow t j ∧ reg st.data .r9 = L.src t + BitVec.ofNat 64 (16 * L.len t) ∧
    reg st.data .r15 = BitVec.ofNat 64 (L.pos t + j) ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (xSpillM F m0) 16 (doneTo .srow L 0 t j m0.dmem) st.data.dmem

/-- **Task `t`'s end** (`.LRowSetAppend_282`): its rows written. -/
def SNext (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 8) ∧ SRegs L F t st.data ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (xSpillM F m0) 16 (doneTo .srow L 0 (t + 1) 0 m0.dmem) st.data.dmem

end

section
variable [Kraken.Labels]

/-- **The `SET` table's tasks done** (`.LRowSetAppend_311`): RSP the frame, the direction flag clear, memory `m0`'s kept, with
all the tasks' rows written outside the spill slot. -/
def SDone (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.label! ".LRowSetAppend_311" ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    Kept m0.dmem st.data.dmem ∧ MemAt (xSpillM F m0) 16 (doneTo .srow L 0 L.n 0 m0.dmem) st.data.dmem

end

end

public section

/-! ## The blocks -/

section
variable [Host] {k : Nat} {L : AppendLayout} {F : BitVec 64} {m0 : MachineData}

omit [Host] in
/-- In a memory `d` that is `m0`'s with tasks written outside the spill slot, the task count at `F + 24` is `m0`'s. -/
theorem SCtx.n24At (h : SCtx L F m0) {t j : Nat} {d : DataMem}
    (hm : MemAt (xSpillM F m0) 16 (doneTo .srow L 0 t j m0.dmem) d) : WordAt d (slot F 24) 8 L.n :=
  h.n24.of_agree fun i hi ↦ by
    have hhi := h.hi
    rw [hm _ fun hsc ↦ ?_]
    · exact doneTo_out h.hc (h.n24off i hi) 0 t j m0.dmem
    · have h2 := xSpillM_scratch.mp hsc
      have e24 : (slot F 24).toNat = F.toNat + 24 := by
        unfold slot; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e32 : (slot F 32).toNat = F.toNat + 32 := by
        unfold slot; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h1 : InRange (slot F 24) 8 (slot F 24 + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
      rw [Sym.inRange_iff (by omega)] at h1 h2
      omega

/-- **The entry**: the task count at `F + 24` tested; with none, to `.LRowSetAppend_311`; else to task `0`'s head, RAX the
environment (the word at `F + 96`), RDI `0`. No memory is written. -/
theorem sl_entry (hp : Placed setInSeg k) (h : SCtx L F m0) {st : MachineState} (hst : st.data = m0)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ (0 < L.n ∧ SOuter k L F m0 0 st') ∨ (L.n = 0 ∧ SDone L F m0 st')) st := by
  subst hst
  have hd := h.inv.env
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨h.frameMapped, h.frameNw⟩, trivial⟩ ?_
    intro r' r'' b b' n n' hr _ h1 _
    have hr1 : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (List.mem_singleton.mpr (by omega)) hr
  have hm0 : Match env xinS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt h.n24
  have hL24 : env.load 0 32 8 = BitVec.ofNat 64 L.n := frame_load (env := env) rfl rfl h.n24
  have c_n : (SBool.cmp .eq .W64 (.load 0 32 8) (.lit 0)).eval env = decide (L.n = 0) := by
    show CmpOp.apply .eq .W64 (env.load 0 32 8) (BitVec.ofNat 64 0) = _
    rw [hL24]
    exact eq_apply hn64 (by decide)
  have hmem : ∀ {d : MachineData}, d.dmem = st.data.dmem → ∀ t, t = 0 →
      Kept st.data.dmem d.dmem ∧ MemAt (xSpillM F st.data) 16 (doneTo .srow L 0 t 0 st.data.dmem) d.dmem := by
    intro d hdm t ht0
    subst ht0
    refine ⟨fun p hp ↦ by rw [hdm]; exact hp, fun q _ ↦ ?_⟩
    rw [hdm, show doneTo .srow L 0 0 0 st.data.dmem = st.data.dmem by simp [doneTo]]
  refine walk_then hp wSlIn hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    have h0 : L.n = 0 := of_decide_eq_true hc1
    obtain ⟨g1, g2⟩ := hmem (hm'.dmem_eq_ro hwf rfl) L.n h0
    exact .done _ (.inr ⟨h0, hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf, g1, g2⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have hrax : reg d .rax = L.e := by
      have hL : env.load 0 104 8 = L.e := by
        rw [frame_load (env := env) (o := 96) rfl rfl (h.data ▸ hd.data), ofNat_toNat']
      exact (hm'.regs .rax (.load 0 104 8) rfl).trans hL
    obtain ⟨g1, g2⟩ := hmem (hm'.dmem_eq_ro hwf rfl) 0 rfl
    exact .done _ (.inl ⟨Nat.pos_of_ne_zero (of_decide_eq_false hc1), rfl,
      ⟨(hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf, hrax, hm'.regs .rdi (.lit 0) rfl⟩, g1, g2⟩)

/-- **A task's head**: to the task's end for an empty task, else to its first row. `t` below the tasks' length: the bounds
check's panic is not reached. -/
theorem sl_head (hp : Placed setInSeg k) (h : SCtx L F m0) {t : Nat} (ht : t < L.n) {st : MachineState}
    (hs : SOuter k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if L.len t = 0 then SNext k L F m0 t st' else SInner k L F m0 t 0 st') st := by
  obtain ⟨hpc, hx, hk, hm⟩ := hs
  have hd := envAt_of_memAt h.hc h.inv h.hJ hm
  have hf := h.inv.fits
  let env : Env := { Env.ofMachine st.data [(L.e, 16), (L.tv + 8#64, 16), (L.te t, 32), (L.cv t + 8#64, 16)] with
    roRegions := [0, 1, 2, 3] }
  have e8 : ∀ a : BitVec 64, a + 8#64 + 8#64 = a + 16#64 := fun a ↦ by
    rw [BitVec.add_assoc]; rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨mapped16 hd.tasks.1 hd.dst.1, hf.e⟩,
      ⟨mapped16 hd.tasksBuf.1 (by rw [e8]; exact hd.tasksLen.1), hf.tv⟩,
      ⟨mapped32 (hd.taskChunk t ht).1 (hd.taskOffs t ht).1 (hd.taskM t ht).1 (hd.taskPos t ht).1, hf.te t ht⟩,
      ⟨mapped16 (hd.srcBuf t ht).1 (by rw [e8]; exact (hd.srcLen t ht).1), hf.cv t ht⟩, trivial⟩ ?_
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
    rw [eval_load (v := L.tp.toNat) (by rw [hb1, add_ofNat_zero]; exact hd.tasksBuf), ofNat_toNat']
  have hn : env.load 1 8 8 = BitVec.ofNat 64 L.n :=
    eval_load (by rw [hb1, show BitVec.ofNat 64 8 = 8#64 from rfl, e8]; exact hd.tasksLen)
  have hcv : env.load 2 0 8 = L.cv t := by
    rw [eval_load (v := (L.cv t).toNat) (by rw [hb2, add_ofNat_zero]; exact hd.taskChunk t ht), ofNat_toNat']
  have hoffs : env.load 2 8 8 = L.offs t := by
    rw [eval_load (v := (L.offs t).toNat) (by rw [hb2]; exact hd.taskOffs t ht), ofNat_toNat']
  have hmm : env.load 2 16 8 = BitVec.ofNat 64 (L.m t) := eval_load (by rw [hb2]; exact hd.taskM t ht)
  have hpos : env.load 2 24 8 = BitVec.ofNat 64 (L.pos t) := eval_load (by rw [hb2]; exact hd.taskPos t ht)
  have hsrc : env.load 3 0 8 = L.src t := by
    rw [eval_load (v := (L.src t).toNat) (by rw [hb3, add_ofNat_zero]; exact hd.srcBuf t ht), ofNat_toNat']
  have hlen : env.load 3 8 8 = BitVec.ofNat 64 (L.len t) :=
    eval_load (by rw [hb3, show BitVec.ofNat 64 8 = 8#64 from rfl, e8]; exact hd.srcLen t ht)
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt hd.tasksLen
  have hlen64 : L.len t < 2 ^ 64 := lt_of_wordAt (hd.srcLen t ht)
  have hrdi : env.regs .rdi = BitVec.ofNat 64 t := hx.rdi
  have ht64 : t < 2 ^ 64 := by omega
  have hm0 : Match env xHeadS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .rax = L.e + BitVec.ofInt 64 0
      rw [hx.rax, add_ofInt_zero]
    · show env.load 0 0 8 = L.tv + 8#64 + BitVec.ofInt 64 (-8)
      rw [htv, add_ofInt_neg8]
    · show xTeA.eval env = L.te t + BitVec.ofInt 64 0
      simp only [xTeA, Sym.eval]
      rw [htp, hrdi, shl_apply _ _ (by decide), add_apply, add_ofInt_zero]
      rfl
    · show env.load 2 0 8 = L.cv t + 8#64 + BitVec.ofInt 64 (-8)
      rw [hcv, add_ofInt_neg8]
  have keep : ∀ {d : MachineData} {S' : SState}, Match env S' d → S'.reg .rsp = some (.reg .rsp) →
      S'.reg .rdi = some (.reg .rdi) → S'.reg .rax = some (.ptr 0 0) → SRegs L F t d :=
    fun hm' h1 h2 h3 ↦ ⟨(hm'.regs .rsp _ h1).trans hx.rsp, hm'.df.trans hx.df,
      (hm'.regs .rax _ h3).trans (add_ofInt_zero _), (hm'.regs .rdi _ h2).trans hx.rdi⟩
  refine walk_then hp wSlHead hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- `t` past the tasks' length: the bounds check's panic, not reached.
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
    refine ⟨rfl, keep hm' rfl rfl rfl, by rw [hdm]; exact hk, ?_⟩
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
      ?_, ?_, ?_, by rw [hdm]; exact hk, by rw [hdm]; exact hm⟩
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

/-- **A task's end**: `t + 1` against the task count at `F + 24`; to `.LRowSetAppend_311` past the last task, else to the next
task's head. -/
theorem sl_next (hp : Placed setInSeg k) (h : SCtx L F m0) {t : Nat} (ht : t < L.n) {st : MachineState}
    (hs : SNext k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if t + 1 = L.n then SDone L F m0 st' else SOuter k L F m0 (t + 1) st') st := by
  obtain ⟨hpc, hx, hk, hm⟩ := hs
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt h.n24
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ hk _ (h.frameMapped i hi), h.frameNw⟩, trivial⟩ ?_
    intro r' r'' b b' n n' hr _ h1 _
    have hr1 : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (List.mem_singleton.mpr (by omega)) hr
  have hm0 : Match env xinS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hx.rsp, fb_add8]
  have hL24 : env.load 0 32 8 = BitVec.ofNat 64 L.n := frame_load (env := env) rfl rfl (h.n24At hm)
  have hrdi1 : (Sym.bin .add .W64 (.reg .rdi) (.lit 1)).eval env = BitVec.ofNat 64 (t + 1) := by
    show BinOp.apply .add .W64 (reg st.data .rdi) (BitVec.ofNat 64 1) = _
    rw [hx.rdi, add_apply, BitVec.ofNat_add]
  have hcond : ∀ b : Bool, CondsOk env [(SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.load 0 32 8), b)] →
      decide (t + 1 = L.n) = b := fun b hcs ↦ by
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hcs
    rw [hrdi1] at hcs
    simp only [Sym.eval] at hcs
    rw [hL24, eq_apply (by omega) hn64] at hcs
    exact hcs
  have hdm : ∀ {d : MachineData}, Match env wSlNext.S0 d → d.dmem = st.data.dmem := fun hm' ↦ hm'.dmem_eq_ro hwf rfl
  refine walk_then hp wSlNext hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- Past the last task.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have he : t + 1 = L.n := of_decide_eq_true (hcond true hcs)
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hx.df,
      by rw [show d.dmem = _ from hdm hm']; exact hk, ?_⟩
    show MemAt _ 16 _ d.dmem
    rw [hdm hm', ← he]
    exact hm
  · -- The next task's head.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have he : ¬ t + 1 = L.n := of_decide_eq_false (hcond false hcs)
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨rfl, ⟨(hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hx.df,
      (hm'.regs .rax (.reg .rax) rfl).trans hx.rax, (hm'.regs .rdi _ rfl).trans hrdi1⟩,
      by rw [show d.dmem = _ from hdm hm']; exact hk, ?_⟩
    show MemAt _ 16 _ d.dmem
    rw [hdm hm']
    exact hm

/-- **A row**: source row `j` copied to the table's row `pos t + j`, its `bytecode_read` advanced by its pc's offset; to the next
row, or to the task's end after its last. The row's pc below its part's offsets' count (`AppendEnvAt.rows`) and the row's chunk
below the table's chunks (`AppendFits.chunk`): neither bounds check's panic is reached. -/
theorem sl_row (hp : Placed setInSeg k) (h : SCtx L F m0) {t j : Nat} (ht : t < L.n) (hj : j < L.len t)
    {st : MachineState} (hs : SInner k L F m0 t j st) :
    Eventually (step1 Host.exe) (fun st' ↦ if j + 1 = L.len t then SNext k L F m0 t st'
      else SInner k L F m0 t (j + 1) st') st := by
  obtain ⟨hpc, hx, hr10, hr11, hrsi, hrbx, hr9, hr15, hk, hm⟩ := hs
  have hc := h.hc
  have hJ := h.hJ
  have hd := envAt_of_memAt hc h.inv hJ hm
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
  have hwf : env.WFRo := rowEnv_wf (rowRegs_ok hc h.inv hJ hm ht hj hoffw hlt he0 he hcf)
    (row_aparts h.inv ht hj hlt he0 he hcf) (.inl rfl)
  obtain ⟨hdp, hchunks, hcp⟩ := rowEnv_loads (L := L) (pc := pc) (extra := []) hd hcf
  have hl0 : env.load 0 0 4 = BitVec.ofNat 64 pc := eval_load hpcw
  have hr11' : env.regs .r11 = L.offs t := hr11
  have hrsi' : env.regs .rsi = BitVec.ofNat 64 (L.m t) := hrsi
  have hr15' : env.regs .r15 = BitVec.ofNat 64 e := hr15
  have hr9' : env.regs .r9 = L.src t + BitVec.ofNat 64 (16 * L.len t) := hr9
  have hshr : BinOp.apply .shr .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 14) = BitVec.ofNat 64 c :=
    shr_apply he64 14 (by decide)
  have hidx : (sIdxA.eval env) = BitVec.ofNat 64 (e % 16384) := by
    simp only [sIdxA, Sym.eval]
    rw [hr15']
    exact and32_eval he64
  have hm0 : Match env sRowS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .rbx = L.srcRow .srow t j + BitVec.ofInt 64 0
      rw [hrbx, add_ofInt_zero]
    · show reg st.data .r10 = L.dv + 8#64 + BitVec.ofInt 64 (-8)
      rw [hr10, add_ofInt_neg8]
    · show sOffA.eval env = L.offs t + BitVec.ofNat 64 (4 * pc) + BitVec.ofInt 64 0
      simp only [sOffA, Sym.eval]
      rw [hr11', hl0, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show sDpA.eval env = L.dp + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 0
      simp only [sDpA, Sym.eval]
      rw [hdp, hr15', hshr, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show sRowA.eval env = rowAddr .srow L.chunkPtr e + BitVec.ofInt 64 0
      simp only [sRowA, Sym.eval]
      rw [hcp, hidx, shl32_4_apply (by omega), add_apply, add_ofInt_zero]
      rfl
  -- The step's writes: the row's bytes only.
  have post : ∀ (S' : SState) (st' : MachineState), Match env S' st'.data → rowOk .srow S'.mem = true →
      writesIn [4] S' = true → (∀ r ∈ [Reg64.rax, .rdi, .rsp], S'.reg r = some (.reg r)) →
      SRegs L F t st'.data ∧ Kept m0.dmem st'.data.dmem ∧
        MemAt (xSpillM F m0) 16 (doneTo .srow L 0 t (j + 1) m0.dmem) st'.data.dmem := by
    intro S' st' hm' hok hwi hkeep
    have hk' : ∀ r ∈ [Reg64.rax, .rdi, .rsp], reg st'.data r = reg st.data r :=
      fun r hr ↦ hm'.regs r (.reg r) (hkeep r hr)
    exact ⟨⟨(hk' .rsp (by simp)).trans hx.rsp, hm'.df.trans hx.df, (hk' .rax (by simp)).trans hx.rax,
      (hk' .rdi (by simp)).trans hx.rdi⟩, fun p hp ↦ hm'.kept_ro hwf p (hk p hp),
      row_post hm' hwf he hm hok hwi (fun r hr h4 ↦ absurd (List.mem_singleton.mp hr) h4) hbrw hoffw hbytes⟩
  have hsrc1 : L.srcRow .srow t j + BitVec.ofInt 64 16 = L.src t + BitVec.ofNat 64 (16 * (j + 1)) := by
    show L.src t + BitVec.ofNat 64 (16 * j) + BitVec.ofInt 64 16 = _
    rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 by decide, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  have hend : (SBool.cmp .eq .W64 (.ptr 0 16) (.reg .r9)).eval env = decide (j + 1 = L.len t) := by
    simp only [SBool.eval, Sym.eval]
    rw [show env.base 0 = L.srcRow .srow t j from rfl, hsrc1, hr9']
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h'
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      have := (L.src t).isLt
      omega
    · intro h'
      rw [h']
  refine walk_then hp wSlRow hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- The pc past the part's offsets: the bounds check's panic, not reached.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hrsi', hl0, ult_apply hm64 (by omega), eq_apply hm64 (by omega)] at hc1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1
    omega
  · -- The row's chunk past the table's chunks: the bounds check's panic, not reached.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hr15', hshr, hchunks, ult_apply (by omega) hch64, decide_eq_true hcf] at hc1
    cases hc1
  · -- The next row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 16) (.reg .r9))).eval env = !decide (j + 1 = L.len t) by
      rw [SBool.eval, hend]] at hc1
    have hne : ¬ j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hk', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [hne, ↓reduceIte]
    refine ⟨rfl, hx', (hm'.regs .r10 (.ptr 1 (-8)) rfl).trans (add_ofInt_neg8 _),
      (hm'.regs .r11 (.reg .r11) rfl).trans hr11, (hm'.regs .rsi (.reg .rsi) rfl).trans hrsi, ?_,
      (hm'.regs .r9 (.reg .r9) rfl).trans hr9, ?_, hk', hm''⟩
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
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 16) (.reg .r9))).eval env = !decide (j + 1 = L.len t) by
      rw [SBool.eval, hend]] at hc1
    have he1 : j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hk', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [he1, ↓reduceIte]
    refine ⟨rfl, hx', hk', ?_⟩
    rw [← doneTo_next (Nat.zero_le t) ht, ← he1]
    exact hm''

/-- **The `SET` table's inline loop**: from task `t`'s head, every task's rows written, to `.LRowSetAppend_311`. -/
theorem sl_loop (hp : Placed setInSeg k) (h : SCtx L F m0) {t : Nat} (ht : t < L.n) {st : MachineState}
    (hs : SOuter k L F m0 t st) : Eventually (step1 Host.exe) (SDone L F m0) st :=
  claim_loop (len := L.len) (Outer := SOuter k L F m0) (Inner := SInner k L F m0) (Next := SNext k L F m0)
    (fun _ _ ht _ hs ↦ sl_head hp h ht hs) (fun _ _ _ ht hj _ hs ↦ sl_row hp h ht hj hs)
    (fun _ _ ht _ hs ↦ sl_next hp h ht hs) t (Nat.zero_le t) ht st hs

end

section
variable [Host]

/-- **The `SET` table's inline path** (x86-64): from `SInline` (`.LRowSetAppend_280`), for a layout `L` that meets the `SET`
inline loop's context at the memory there (`SCtx`) and `IN_TASK` off its rows, every task's rows written, to `.LRowSetAppend_311`
(`SDone`, before the `SET` table's `IN_TASK` clear), `IN_TASK` still `1`. No contract is called. -/
theorem set_inline_loop {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {T : Nat} {σ : RtState} (hF : FrameFit S X.F) (hitLow : ¬ low X.F S X.tls)
    {L : AppendLayout} {st : MachineState} (hs : SInline K0 rt S m0 K X T σ st) (hctx : SCtx L X.F st.data)
    (hoff : OffRows .srow L X.tls) :
    Eventually (step1 Host.exe) (fun st' ↦ SDone L X.F st.data st' ∧ WordAt st'.data.dmem X.tls 1 1) st := by
  obtain ⟨hpc, -, s, r15, -, -, hrsp, hdf, -, -, -, -, -, hit1⟩ := hs
  have hp := setInSeg_placed hcode
  -- `IN_TASK` off the spill slot and the rows: as at `SInline`.
  have keep : ∀ {d : DataMem} {t : Nat}, MemAt (xSpillM X.F st.data) 16 (doneTo .srow L 0 t 0 st.data.dmem) d →
      WordAt d X.tls 1 1 := fun hm ↦ hit1.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero, hm X.tls fun hsc ↦ hitLow (slot_range_low (o := 32) (n := 24) hF (by omega)
      (inRange_le (N := 24) (xSpillM_scratch.mp hsc) (by omega)))]
    exact doneTo_out hctx.hc hoff 0 _ 0 st.data.dmem
  refine (sl_entry hp hctx rfl (hpc.trans (hp.label rfl)) hrsp hdf).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hpos, h1⟩ | ⟨-, h1⟩
  · exact (sl_loop hp hctx hpos h1).mono fun st' h' ↦ ⟨h', keep h'.2.2.2.2⟩
  · exact .done _ ⟨h1, keep h1.2.2.2.2⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.setInSeg_placed
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sl_entry
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sl_head
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sl_next
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sl_row
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sl_loop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_inline_loop
