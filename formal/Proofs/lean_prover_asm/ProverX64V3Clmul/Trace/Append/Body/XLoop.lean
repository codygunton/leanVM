module

public import ProverX64V3Clmul.Trace.Append.Body.XInline
public import ProverX64V3Clmul.Trace.Common
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XInline

/-!
# The `XOR` table's inline tasks' loop (x86-64)

With fewer than two tasks or threads, `RowSet::append` runs the `XOR` dispatch's closure inline: blocks 74 to 83 (`xLoopSeg`,
from `.LBB507_66`). The task count is in R15, the environment's address (`F + 136`) in RAX, task `t` in RDI. A task's head
(`.LBB507_69`, directive 11, `xl_head`) reads its entry and its source chunk, checking `t` against the tasks' length; a row
(`.LBB507_72`, directive 32, `xl_row`) copies source row `j` to the table's row `pos t + j`, its 24 bytes through a 16-byte spill
slot at `F + 32` (`vmovups`/`vmovaps`, 16-aligned as `F` is), checking the row's pc against its part's offsets' count and the
row's chunk against the table's chunks; the tasks' loop's end (`.LBB507_68`, directive 7, `xl_next`) goes to the next task or
to `.LBB507_95`.

These are the blocks of `Rows<Drow>::append`'s trampoline (`Trace/Drow.lean`) with other registers, so the trampoline's loop
invariant applies: memory `m0`'s with the tasks so far written (`doneTo`), outside the spill slot (`MemAt` with the scratch stack
of `xSpillM`, RSP `F + 48`). The blocks take the job's invariant (`XCtx`: `AppendInv` for a layout `L` whose environment is at
`F + 96`); every bounds check's panic is then unreachable: `t < n` is the loop's, the pc's bound is `AppendEnvAt.rows`', the
chunk's `AppendFits.chunk`.

`xl_loop`: from task `t`'s head, every task's rows written, to `.LBB507_95` (`XDone`).

THE SAME CODE ELSEWHERE. The `MUL` table's inline path (`MulInline.lean`) is these blocks at other places, with other labels: its
jumps out (`.LBB507_95` and the three panics) go to other labels. So the proofs are taken for any segment `seg` whose walks are
these with their labels moved by a map `f` (`XLoopCode seg f`): `xl_head_of`, `xl_row_of`, `xl_next_of`, `xl_task_of`,
`xl_loop_of`, the end at `f ".LRowSetAppend_95"` (`XDoneL`). `xl_head` … `xl_loop` are their instances at `xLoopSeg`, `f = id`
(`xLoopCode`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `XOR` table's inline path, blocks 74 (`.LBB507_66`) to 83. -/
def xLoopSeg : List Directive :=
  b74 ++ (b75 ++ (b76 ++ (b77 ++ (b78 ++ (b79 ++ (b80 ++ (b81 ++ (b82 ++ b83))))))))

theorem xLoopSeg_in_code : xLoopSeg.IsInfixAt code b74Offset := by
  have h82 := isInfixAt_append_of' b82_in_code b82_next b83_in_code
  have h81 := isInfixAt_append_of' b81_in_code b81_next h82
  have h80 := isInfixAt_append_of' b80_in_code b80_next h81
  have h79 := isInfixAt_append_of' b79_in_code b79_next h80
  have h78 := isInfixAt_append_of' b78_in_code b78_next h79
  have h77 := isInfixAt_append_of' b77_in_code b77_next h78
  have h76 := isInfixAt_append_of' b76_in_code b76_next h77
  have h75 := isInfixAt_append_of' b75_in_code b75_next h76
  exact isInfixAt_append_of' b74_in_code b74_next h75

theorem xLoopSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xLoopSeg (K + b74Offset) :=
  Placed.infix hp xLoopSeg_in_code (append_ne_nil (ne_nil_of_length b74_length (by decide)))

/-- The cuts: the tasks' loop's end (`.LBB507_68`), a task's head (`.LBB507_69`), a row (`.LBB507_72`). -/
def xCuts : List Nat := [7, 11, 32]

/-- Task `t`'s entry (`t` in RDI), from the tasks' buffer. -/
def xTeA : Sym := .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.reg .rdi) (.lit 5))

/-- At a task's head: region 0 the environment's words at RAX, region 1 the tasks' `Vec`'s buffer and length, region 2 task
`t`'s entry, region 3 its source chunk's buffer and length; all read-only. -/
def xHeadS : SState := initRo [0, 1, 2, 3] [16, 16, 32, 16] [(.rax, .ptr 0 0)] [] []
  [(.load 0 0 8, 1, -8), (xTeA, 2, 0), (.load 2 0 8, 3, -8)]

/-- The offset at the row's pc, the offsets in R10. -/
def xOffA : Sym := .bin .add .W64 (.reg .r10) (.bin .mul .W64 (.load 0 0 4) (.lit 4))
/-- The row's chunk's word in the chunk addresses, the row's index in R8. -/
def xDpA : Sym :=
  .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.bin .shr .W64 (.reg .r8) (.lit 14)) (.lit 8))
/-- The row's index in its chunk. -/
def xIdxA : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .r8)) (.lit 16383)
/-- The row: `3 · idx` 8-byte words into its chunk. -/
def xRowA : Sym :=
  .bin .add .W64 (.load 3 0 8) (.bin .mul .W64 (.bin .add .W64 xIdxA (.bin .mul .W64 xIdxA (.lit 2))) (.lit 8))

/-- At a row: the source row at R11 (region 0), the chunk addresses' `Vec` at R9 (region 1), the offset at the row's pc
(region 2), the row's chunk's address (region 3), the row (region 4), the spill slot at `F + 32` (region 5, RSP `F`),
16-aligned. -/
def xRowS : SState := initRo [0, 1, 2, 3] [24, 16, 4, 8, 24, 16]
  [(.r11, .ptr 0 0), (.r9, .ptr 1 (-8)), (.rsp, .ptr 5 (-32))] [] [alignFact 5 16]
  [(xOffA, 2, 0), (xDpA, 3, 0), (xRowA, 4, 0)]

/-- The tasks' loop's end: no region. -/
def xNextS : SState := init []

end

set_option Elab.async false

sym_walk wXlHead := run xLoopSeg (jumpTable xLoopSeg) xCuts 11 xHeadS
sym_walk wXlRow := run xLoopSeg (jumpTable xLoopSeg) xCuts 32 xRowS
sym_walk wXlNext := run xLoopSeg (jumpTable xLoopSeg) xCuts 7 xNextS

@[expose] public section

/-! ## The same code at other labels -/

/-- A stop with its label moved by `f`, if it jumps out. -/
def stopRelabel (f : Label → Label) : Stop → Stop
  | .out l => .out (f l)
  | s => s

/-- A leaf with its stop's label moved by `f`. -/
def Leaf.relabel (f : Label → Label) (lf : Leaf) : Leaf := { lf with stop := stopRelabel f lf.stop }

/-- **The inline loop's code at `seg`**: its walks are `xLoopSeg`'s, their labels out moved by `f`. -/
structure XLoopCode (seg : List Directive) (f : Label → Label) : Prop where
  head : run seg (jumpTable seg) xCuts 11 xHeadS =
    (run xLoopSeg (jumpTable xLoopSeg) xCuts 11 xHeadS).map (List.map (Leaf.relabel f))
  row : run seg (jumpTable seg) xCuts 32 xRowS =
    (run xLoopSeg (jumpTable xLoopSeg) xCuts 32 xRowS).map (List.map (Leaf.relabel f))
  next : run seg (jumpTable seg) xCuts 7 xNextS =
    (run xLoopSeg (jumpTable xLoopSeg) xCuts 7 xNextS).map (List.map (Leaf.relabel f))

/-- `xLoopSeg` is its own code, no label moved. -/
theorem xLoopCode : XLoopCode xLoopSeg id :=
  ⟨by rw [wXlHead]; rfl, by rw [wXlRow]; rfl, by rw [wXlNext]; rfl⟩

end

/-! ## The `MUL` table's copy of the loop

The `MUL` table's inline path, blocks 203 to 212 (`.LBB507_172`), is `xLoopSeg` instruction for instruction, at other labels.
Its walks are here, where the `XOR` walks' states unfold. -/

@[expose] public section

/-- The `MUL` table's inline path, blocks 203 (`.LBB507_172`) to 212. -/
def mulLoopSeg : List Directive :=
  b203 ++ (b204 ++ (b205 ++ (b206 ++ (b207 ++ (b208 ++ (b209 ++ (b210 ++ (b211 ++ b212))))))))

theorem mulLoopSeg_in_code : mulLoopSeg.IsInfixAt code b203Offset := by
  have h211 := isInfixAt_append_of' b211_in_code b211_next b212_in_code
  have h210 := isInfixAt_append_of' b210_in_code b210_next h211
  have h209 := isInfixAt_append_of' b209_in_code b209_next h210
  have h208 := isInfixAt_append_of' b208_in_code b208_next h209
  have h207 := isInfixAt_append_of' b207_in_code b207_next h208
  have h206 := isInfixAt_append_of' b206_in_code b206_next h207
  have h205 := isInfixAt_append_of' b205_in_code b205_next h206
  have h204 := isInfixAt_append_of' b204_in_code b204_next h205
  exact isInfixAt_append_of' b203_in_code b203_next h204

theorem mulLoopSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mulLoopSeg (K + b203Offset) :=
  Placed.infix hp mulLoopSeg_in_code (append_ne_nil (ne_nil_of_length b203_length (by decide)))

/-- The `MUL` table's labels for the `XOR` table's: the loop's end and the three panics. -/
def mulRelabel (l : Label) : Label :=
  if l = ".LRowSetAppend_95" then ".LRowSetAppend_203"
  else if l = ".LRowSetAppend_649" then ".LRowSetAppend_652"
  else if l = ".LRowSetAppend_648" then ".LRowSetAppend_651"
  else if l = ".LRowSetAppend_647" then ".LRowSetAppend_650"
  else l

theorem mulRelabel_end : mulRelabel ".LRowSetAppend_95" = ".LRowSetAppend_203" := by
  simp [mulRelabel]

end

sym_walk wMlHead := run mulLoopSeg (jumpTable mulLoopSeg) xCuts 11 xHeadS
sym_walk wMlRow := run mulLoopSeg (jumpTable mulLoopSeg) xCuts 32 xRowS
sym_walk wMlNext := run mulLoopSeg (jumpTable mulLoopSeg) xCuts 7 xNextS

public section

/-- **The `MUL` table's inline loop is the `XOR` table's**, its labels moved by `mulRelabel`. -/
theorem mulLoopCode : XLoopCode mulLoopSeg mulRelabel :=
  ⟨wMlHead.trans (by rw [wXlHead]; simp [Leaf.relabel, stopRelabel, mulRelabel]; exact ⟨rfl, rfl, rfl⟩),
    wMlRow.trans (by rw [wXlRow]; simp [Leaf.relabel, stopRelabel, mulRelabel]; exact ⟨rfl, rfl, rfl⟩),
    wMlNext.trans (by rw [wXlNext]; simp [Leaf.relabel, stopRelabel, mulRelabel]; rfl)⟩

end

@[expose] public section

/-! ## The loop's states -/

/-- The machine `m` with RSP `F + 48`: its scratch stack of 16 bytes is the spill slot at `F + 32`, so the trampolines' loop
invariant (`MemAt`) holds memory outside the slot. -/
def xSpillM (F : BitVec 64) (m : MachineData) : MachineData :=
  { m with regs := m.regs.set64 .rsp (F + 48#64) }

theorem xSpillM_scratch {F : BitVec 64} {m : MachineData} {q : BitVec 64} :
    scratch (xSpillM F m) 16 q ↔ InRange (slot F 32) 16 q := by
  unfold scratch rspOf xSpillM slot
  rw [get64_set64_self, show F + 48#64 - BitVec.ofNat 64 16 = F + BitVec.ofNat 64 32 by bv_omega]

theorem xSpillM_scratchRet {F : BitVec 64} {m : MachineData} {q : BitVec 64} :
    scratchRet (xSpillM F m) 16 q ↔ InRange (slot F 32) 24 q := by
  unfold scratchRet rspOf xSpillM slot
  rw [get64_set64_self, show F + 48#64 - BitVec.ofNat 64 16 = F + BitVec.ofNat 64 32 by bv_omega]

section
variable [Kraken.Labels]

/-- **What the inline loop takes**, memory `m0`'s: the job's layout `L` and its invariant (`AppendInv`, its environment at
`F + 96`), the tasks' ranges consecutive, the frame data memory, not wrapping around, 16-aligned, its spill bytes (`F + 32` to
`F + 56`) none of the job's bytes. -/
structure XCtx (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) : Prop where
  hc : Consecutive L.pos L.len
  inv : AppendInv .drow L m0.dmem
  data : L.data = slot F 96
  frameMapped : Mapped m0.dmem (F - 8#64) 176
  frameNw : NoWrap (F - 8#64) 176
  align : F.toNat % 16 = 0
  spillJ : ∀ q, InRange (slot F 32) 24 q → ¬ L.J .drow q

/-- What the loops keep at task `t`: RSP the frame, the direction flag clear, RAX the environment's address, RDI `t`, R15 the
task count. -/
structure XRegs (L : AppendLayout) (F : BitVec 64) (t : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = F
  df : m.df = false
  rax : reg m .rax = L.e
  rdi : reg m .rdi = BitVec.ofNat 64 t
  r15 : reg m .r15 = BitVec.ofNat 64 L.n

omit [Kraken.Labels] in
/-- The spill slot holds none of the job's bytes. -/
theorem XCtx.hJ {L : AppendLayout} {F : BitVec 64} {m0 : MachineData} (h : XCtx L F m0) :
    ∀ p, scratchRet (xSpillM F m0) 16 p → ¬ L.J .drow p := fun p hp ↦
  h.spillJ p (xSpillM_scratchRet.mp hp)

end

section
variable [Host]

/-- **Task `t`'s head** (`.LBB507_69`), the segment at `k`: memory `m0`'s with the tasks before `t` written, outside the spill
slot, and kept. -/
def XOuter (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 11) ∧ XRegs L F t st.data ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (xSpillM F m0) 16 (doneTo .drow L 0 t 0 m0.dmem) st.data.dmem

/-- **Row `j` of task `t`** (`.LBB507_72`): the chunk addresses' `Vec` in R9, the part's offsets in R10, their count in RSI,
the source row in R11, the source chunk's end in RBX, the row's index in R8. -/
def XInner (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 32) ∧ XRegs L F t st.data ∧ reg st.data .r9 = L.dv ∧
    reg st.data .r10 = L.offs t ∧ reg st.data .rsi = BitVec.ofNat 64 (L.m t) ∧
    reg st.data .r11 = L.srcRow .drow t j ∧ reg st.data .rbx = L.src t + BitVec.ofNat 64 (24 * L.len t) ∧
    reg st.data .r8 = BitVec.ofNat 64 (L.pos t + j) ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (xSpillM F m0) 16 (doneTo .drow L 0 t j m0.dmem) st.data.dmem

/-- **Task `t`'s end** (`.LBB507_68`): its rows written. -/
def XNext (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 7) ∧ XRegs L F t st.data ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (xSpillM F m0) 16 (doneTo .drow L 0 (t + 1) 0 m0.dmem) st.data.dmem

end

section
variable [Kraken.Labels]

/-- **The tasks done**, at the label `l`: RSP the frame, the direction flag clear, memory `m0`'s kept, with all the tasks' rows
written outside the spill slot. -/
def XDoneL (l : Label) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.label! l ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    Kept m0.dmem st.data.dmem ∧ MemAt (xSpillM F m0) 16 (doneTo .drow L 0 L.n 0 m0.dmem) st.data.dmem

/-- **The `XOR` table's tasks done** (`.LBB507_95`). -/
def XDone (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  XDoneL ".LRowSetAppend_95" L F m0 st

end

end

public section

/-! ## The blocks -/

section
variable [Host] {k : Nat} {L : AppendLayout} {F : BitVec 64} {m0 : MachineData} {seg : List Directive}
  {f : Label → Label}

/-- **A task's head**: to the task's end for an empty task, else to its first row. `t` below the tasks' length: the bounds
check's panic is not reached. -/
theorem xl_head_of (hp : Placed seg k) (hL : XLoopCode seg f) (h : XCtx L F m0) {t : Nat} (ht : t < L.n) {st : MachineState}
    (hs : XOuter k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if L.len t = 0 then XNext k L F m0 t st' else XInner k L F m0 t 0 st') st := by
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
      S'.reg .rdi = some (.reg .rdi) → S'.reg .rax = some (.ptr 0 0) → S'.reg .r15 = some (.reg .r15) →
      XRegs L F t d :=
    fun hm' h1 h2 h3 h4 ↦ ⟨(hm'.regs .rsp _ h1).trans hx.rsp, hm'.df.trans hx.df,
      (hm'.regs .rax _ h3).trans (add_ofInt_zero _), (hm'.regs .rdi _ h2).trans hx.rdi, (hm'.regs .r15 _ h4).trans hx.r15⟩
  have hW := hL.head
  rw [wXlHead] at hW
  dsimp only [Option.map, List.map, Leaf.relabel, stopRelabel] at hW
  refine walk_then hp hW hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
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
    refine ⟨rfl, keep hm' rfl rfl rfl rfl, by rw [hdm]; exact hk, ?_⟩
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
    refine ⟨rfl, keep hm' rfl rfl rfl rfl, (hm'.regs .r9 (.load 0 8 8) rfl).trans hdv,
      (hm'.regs .r10 (.load 2 8 8) rfl).trans hoffs, (hm'.regs .rsi (.load 2 16 8) rfl).trans hmm,
      ?_, ?_, ?_, by rw [hdm]; exact hk, by rw [hdm]; exact hm⟩
    · rw [show reg d .r11 = _ from hm'.regs .r11 (.load 3 0 8) rfl]
      show env.load 3 0 8 = _
      rw [hsrc]
      simp [AppendLayout.srcRow]
    · rw [show reg d .rbx = _ from hm'.regs .rbx (.bin .add .W64 (.load 3 0 8)
        (.bin .mul .W64 (.bin .add .W64 (.load 3 8 8) (.bin .mul .W64 (.load 3 8 8) (.lit 2))) (.lit 8))) rfl]
      simp only [Sym.eval]
      rw [hsrc, hlen, mul_apply, add_ofNat_apply, mul_apply, add_apply]
      congr 2
      omega
    · rw [show reg d .r8 = _ from hm'.regs .r8 (.load 2 24 8) rfl]
      show env.load 2 24 8 = _
      rw [hpos, Nat.add_zero]

/-- **The tasks' loop's end**: `t + 1` against the task count in R15; to `.LBB507_95` past the last task, else to the next
task's head. -/
theorem xl_next_of (hp : Placed seg k) (hL : XLoopCode seg f) (hn64 : L.n < 2 ^ 64) {t : Nat} (ht : t < L.n)
    {st : MachineState} (hs : XNext k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if t + 1 = L.n then XDoneL (f ".LRowSetAppend_95") L F m0 st'
      else XOuter k L F m0 (t + 1) st') st := by
  obtain ⟨hpc, hx, hk, hm⟩ := hs
  have hwf := (Env.wf_nil st.data).toWFRo
  have hrdi1 : (Sym.bin .add .W64 (.reg .rdi) (.lit 1)).eval (Env.ofMachine st.data []) = BitVec.ofNat 64 (t + 1) := by
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rdi = _ from hx.rdi, add_apply, BitVec.ofNat_add]
  have hcond : ∀ b : Bool, CondsOk (Env.ofMachine st.data [])
      [(SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.reg .r15), b)] → decide (t + 1 = L.n) = b :=
    fun b hcs ↦ by
      simp only [CondsOk, AllOf, SBool.eval, and_true] at hcs
      rw [hrdi1] at hcs
      simp only [Sym.eval, Env.ofMachine_regs] at hcs
      rw [show st.data.regs.get64 .r15 = _ from hx.r15, eq_apply (by omega) hn64] at hcs
      exact hcs
  have hdm : ∀ {d : MachineData}, Match (Env.ofMachine st.data []) wXlNext.S0 d → d.dmem = st.data.dmem :=
    fun hm' ↦ hm'.dmem_eq_ro hwf rfl
  have hW := hL.next
  rw [wXlNext] at hW
  dsimp only [Option.map, List.map, Leaf.relabel, stopRelabel] at hW
  refine walk_then hp hW hwf ⟨trivial, trivial, trivial⟩ hpc (match_nil st.data) ⟨?_, ?_, trivial⟩
  · -- Past the last task.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have he : t + 1 = L.n := of_decide_eq_true (hcond true hcs)
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨hpc', (hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp, hm'.df.trans hx.df,
      by rw [show d.dmem = _ from hdm hm']; exact hk, ?_⟩
    show MemAt _ 16 _ d.dmem
    rw [hdm hm', ← he]
    exact hm
  · -- The next task's head.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have he : ¬ t + 1 = L.n := of_decide_eq_false (hcond false hcs)
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨hpc', ⟨(hm'.regs .rsp (.reg .rsp) rfl).trans hx.rsp, hm'.df.trans hx.df,
      (hm'.regs .rax (.reg .rax) rfl).trans hx.rax, (hm'.regs .rdi _ rfl).trans hrdi1,
      (hm'.regs .r15 (.reg .r15) rfl).trans hx.r15⟩, by rw [show d.dmem = _ from hdm hm']; exact hk, ?_⟩
    show MemAt _ 16 _ d.dmem
    rw [hdm hm']
    exact hm

/-- **A row**: source row `j` copied to the table's row `pos t + j` through the spill slot at `F + 32`; to the next row, or to
the task's end after its last. The row's pc below its part's offsets' count (`AppendEnvAt.rows`) and the row's chunk below the
table's chunks (`AppendFits.chunk`): neither bounds check's panic is reached. -/
theorem xl_row_of (hp : Placed seg k) (hL : XLoopCode seg f) (h : XCtx L F m0) {t j : Nat} (ht : t < L.n)
    (hj : j < L.len t) {st : MachineState} (hs : XInner k L F m0 t j st) :
    Eventually (step1 Host.exe) (fun st' ↦ if j + 1 = L.len t then XNext k L F m0 t st'
      else XInner k L F m0 t (j + 1) st') st := by
  obtain ⟨hpc, hx, hr9, hr10, hrsi, hr11, hrbx, hr8, hk, hm⟩ := hs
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
  let e := L.pos t + j
  let c := e / 16384
  -- The spill slot, the scratch stack of `xSpillM`.
  have hslot : ∀ q, InRange (slot F 32) 16 q → scratch (xSpillM F m0) 16 q := fun q hq ↦ xSpillM_scratch.mpr hq
  have hfnw := h.frameNw
  unfold NoWrap at hfnw
  have hs32 : slot F 32 = F - 8#64 + BitVec.ofNat 64 40 := by unfold slot; bv_omega
  have hslotNw : NoWrap (slot F 32) 16 := by
    unfold NoWrap
    rw [hs32, toNat_add_ofNat _ _ (by omega)]
    omega
  have hslotM : Mapped st.data.dmem (slot F 32) 16 := fun i hi ↦ by
    have := h.frameMapped (40 + i) (by omega)
    rw [hs32, add_ofNat_add_ofNat]
    exact hk _ this
  let env : Env := rowEnv .drow L st.data t j pc [(slot F 32, 16)]
  have hwf : env.WFRo := rowEnv_wf (rowRegs_ok hc h.inv hJ hm ht hj hoffw hlt he0 he hcf)
    (row_aparts h.inv ht hj hlt he0 he hcf) (.inr ⟨(slot F 32, 16), rfl, hslotM, hslotNw,
      fun y hy ↦ apart_of_not_inRange (Nat.succ_pos _) (rowRegs_pos y hy) fun i hi hin ↦
        hJ _ (scratchRet_of_scratch (hslot _ hin)) (rowRegs_J h.inv ht hj hlt he0 he hcf y hy i hi)⟩)
  obtain ⟨hdp, hchunks, hcp⟩ := rowEnv_loads (L := L) (pc := pc) (extra := [(slot F 32, 16)]) hd hcf
  have hb5 : env.base 5 = slot F 32 := rfl
  have hl0 : env.load 0 0 4 = BitVec.ofNat 64 pc := eval_load hpcw
  have hr10' : env.regs .r10 = L.offs t := hr10
  have hrsi' : env.regs .rsi = BitVec.ofNat 64 (L.m t) := hrsi
  have hr8' : env.regs .r8 = BitVec.ofNat 64 e := hr8
  have hrbx' : env.regs .rbx = L.src t + BitVec.ofNat 64 (24 * L.len t) := hrbx
  have hshr : BinOp.apply .shr .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 14) = BitVec.ofNat 64 c :=
    shr_apply he64 14 (by decide)
  have hidx : (xIdxA.eval env) = BitVec.ofNat 64 (e % 16384) := by
    simp only [xIdxA, Sym.eval]
    rw [hr8']
    exact and32_eval he64
  have hm0 : Match env xRowS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial
      ⟨?_, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .r11 = L.srcRow .drow t j + BitVec.ofInt 64 0
      rw [hr11, add_ofInt_zero]
    · show reg st.data .r9 = L.dv + 8#64 + BitVec.ofInt 64 (-8)
      rw [hr9, add_ofInt_neg8]
    · show reg st.data .rsp = slot F 32 + BitVec.ofInt 64 (-32)
      rw [hx.rsp]
      unfold slot
      bv_omega
    · show (BinOp.apply .and .W64 (env.base 5 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
      rw [hb5, add_ofInt_zero]
      have hal := h.align
      have h32 : (slot F 32).toNat = F.toNat + 32 := by
        unfold slot
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hfnw
        omega
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
      rw [show 15 % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h32]
      omega
    · show xOffA.eval env = L.offs t + BitVec.ofNat 64 (4 * pc) + BitVec.ofInt 64 0
      simp only [xOffA, Sym.eval]
      rw [hr10', hl0, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show xDpA.eval env = L.dp + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 0
      simp only [xDpA, Sym.eval]
      rw [hdp, hr8', hshr, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show xRowA.eval env = rowAddr .drow L.chunkPtr e + BitVec.ofInt 64 0
      simp only [xRowA, Sym.eval]
      rw [hcp, hidx, mul_apply, add_ofNat_apply, mul_apply, add_apply, add_ofInt_zero]
      show _ = L.chunkPtr c + BitVec.ofNat 64 (24 * (e % 16384))
      congr 2
      omega
  -- The step's writes: the row's bytes and the slot's.
  have post : ∀ (S' : SState) (st' : MachineState), Match env S' st'.data → rowOk .drow S'.mem = true →
      writesIn [4, 5] S' = true → (∀ r ∈ [Reg64.rax, .rdi, .r15], S'.reg r = some (.reg r)) →
      S'.reg .rsp = some (.ptr 5 (-32)) →
      XRegs L F t st'.data ∧ Kept m0.dmem st'.data.dmem ∧
        MemAt (xSpillM F m0) 16 (doneTo .drow L 0 t (j + 1) m0.dmem) st'.data.dmem := by
    intro S' st' hm' hok hwi hkeep hrsp
    have hk' : ∀ r ∈ [Reg64.rax, .rdi, .r15], reg st'.data r = reg st.data r :=
      fun r hr ↦ hm'.regs r (.reg r) (hkeep r hr)
    refine ⟨⟨(hm'.regs .rsp _ hrsp).trans ?_, hm'.df.trans hx.df, (hk' .rax (by simp)).trans hx.rax,
      (hk' .rdi (by simp)).trans hx.rdi, (hk' .r15 (by simp)).trans hx.r15⟩,
      fun p hp ↦ hm'.kept_ro hwf p (hk p hp),
      row_post hm' hwf he hm hok hwi (fun r hr h4 b sz hb ↦ ?_) hbrw hoffw hbytes⟩
    · show slot F 32 + BitVec.ofInt 64 (-32) = F
      unfold slot
      bv_omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact absurd rfl h4
      · change (rowRegs .drow L t j pc ++ [(slot F 32, 16)])[5]? = some (b, sz) at hb
        simp only [rowRegs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hslot
  have hsrc1 : L.srcRow .drow t j + BitVec.ofInt 64 24 = L.src t + BitVec.ofNat 64 (24 * (j + 1)) := by
    show L.src t + BitVec.ofNat 64 (24 * j) + BitVec.ofInt 64 24 = _
    rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 by decide, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  have hend : (SBool.cmp .eq .W64 (.ptr 0 24) (.reg .rbx)).eval env = decide (j + 1 = L.len t) := by
    have hlhs : (Sym.ptr 0 24).eval env = BitVec.ofNat 64 ((L.src t).toNat + 24 * (j + 1)) := by
      show env.base 0 + BitVec.ofInt 64 24 = _
      rw [show env.base 0 = L.srcRow .drow t j from rfl, hsrc1, ← ofNat_toNat' (L.src t), ← BitVec.ofNat_add,
        ofNat_toNat']
    have hrhs : (Sym.reg .rbx).eval env = BitVec.ofNat 64 ((L.src t).toNat + 24 * L.len t) := by
      show env.regs .rbx = _
      rw [hrbx', ← ofNat_toNat' (L.src t), ← BitVec.ofNat_add, ofNat_toNat']
    show CmpOp.apply .eq .W64 ((Sym.ptr 0 24).eval env) ((Sym.reg .rbx).eval env) = _
    have hsrcNW : (L.src t).toNat + 24 * L.len t ≤ 2 ^ 64 := hf.src t ht
    have hlt1 : 24 * (j + 1) ≤ 24 * L.len t := Nat.mul_le_mul_left 24 (by omega)
    rw [hlhs, hrhs, eq_apply_le (by omega) (by omega) (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega
  have hW := hL.row
  rw [wXlRow] at hW
  dsimp only [Option.map, List.map, Leaf.relabel, stopRelabel] at hW
  refine walk_then hp hW hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, ?_, trivial⟩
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
    rw [hr8', hshr, hchunks, ult_apply (by omega) hch64, decide_eq_true hcf] at hc1
    cases hc1
  · -- The next row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 24) (.reg .rbx))).eval env = !decide (j + 1 = L.len t) by
      rw [SBool.eval, hend]] at hc1
    have hne : ¬ j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hk', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide) rfl
    refine .done _ ?_
    simp only [hne, ↓reduceIte]
    refine ⟨rfl, hx', (hm'.regs .r9 (.ptr 1 (-8)) rfl).trans (add_ofInt_neg8 _),
      (hm'.regs .r10 (.reg .r10) rfl).trans hr10, (hm'.regs .rsi (.reg .rsi) rfl).trans hrsi, ?_,
      (hm'.regs .rbx (.reg .rbx) rfl).trans hrbx, ?_, hk', hm''⟩
    · rw [show reg d .r11 = _ from hm'.regs .r11 (.ptr 0 24) rfl]
      exact hsrc1
    · rw [show reg d .r8 = _ from hm'.regs .r8 (.bin .add .W64 (.reg .r8) (.lit 1)) rfl]
      simp only [Sym.eval]
      rw [hr8', add_apply, ← BitVec.ofNat_add]
      rfl
  · -- The task's last row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.ptr 0 24) (.reg .rbx))).eval env = !decide (j + 1 = L.len t) by
      rw [SBool.eval, hend]] at hc1
    have he1 : j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hk', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide) rfl
    refine .done _ ?_
    simp only [he1, ↓reduceIte]
    refine ⟨rfl, hx', hk', ?_⟩
    rw [← doneTo_next (Nat.zero_le t) ht, ← he1]
    exact hm''

/-- **One task**: from task `t`'s head, its rows written, to the next task's head, or to `.LBB507_95` after the last task. -/
theorem xl_task_of (hp : Placed seg k) (hL : XLoopCode seg f) (h : XCtx L F m0) (hn64 : L.n < 2 ^ 64) {t : Nat}
    (ht : t < L.n) {st : MachineState} (hs : XOuter k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if t + 1 = L.n then XDoneL (f ".LRowSetAppend_95") L F m0 st'
      else XOuter k L F m0 (t + 1) st') st := by
  have rows : ∀ r j, j + r = L.len t → 0 < r → ∀ st, XInner k L F m0 t j st →
      Eventually (step1 Host.exe) (XNext k L F m0 t) st := by
    intro r
    induction r with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro j hj _ st h'
      refine Eventually.bind (xl_row_of hp hL h ht (by omega) h') fun st' h'' ↦ ?_
      by_cases e : j + 1 = L.len t
      · rw [ite_eq_left e] at h''
        exact .done _ h''
      · rw [ite_eq_right e] at h''
        exact ih (j + 1) (by omega) (by omega) st' h''
  refine Eventually.bind (Eventually.bind (xl_head_of hp hL h ht hs) fun st1 h1 ↦ ?_) fun st2 h2 ↦
    xl_next_of hp hL hn64 ht h2
  by_cases e : L.len t = 0
  · rw [ite_eq_left e] at h1
    exact .done _ h1
  · rw [ite_eq_right e] at h1
    exact rows (L.len t) 0 (by omega) (by omega) st1 h1

/-- **The inline loop**: from task `t`'s head, every task's rows written, to the end at `f ".LRowSetAppend_95"`. -/
theorem xl_loop_of (hp : Placed seg k) (hL : XLoopCode seg f) (h : XCtx L F m0) (hn64 : L.n < 2 ^ 64) {t : Nat}
    (ht : t < L.n) {st : MachineState} (hs : XOuter k L F m0 t st) :
    Eventually (step1 Host.exe) (XDoneL (f ".LRowSetAppend_95") L F m0) st :=
  claim_loop (len := L.len) (Outer := XOuter k L F m0) (Inner := XInner k L F m0) (Next := XNext k L F m0)
    (fun _ _ ht _ hs ↦ xl_head_of hp hL h ht hs) (fun _ _ _ ht hj _ hs ↦ xl_row_of hp hL h ht hj hs)
    (fun _ _ ht _ hs ↦ xl_next_of hp hL hn64 ht hs) t (Nat.zero_le t) ht st hs

/-! ## The `XOR` table's instances -/

/-- **A task's head** (`xl_head_of` at `xLoopSeg`). -/
theorem xl_head (hp : Placed xLoopSeg k) (h : XCtx L F m0) {t : Nat} (ht : t < L.n) {st : MachineState}
    (hs : XOuter k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if L.len t = 0 then XNext k L F m0 t st' else XInner k L F m0 t 0 st') st :=
  xl_head_of hp xLoopCode h ht hs

/-- **The tasks' loop's end** (`xl_next_of` at `xLoopSeg`). -/
theorem xl_next (hp : Placed xLoopSeg k) (hn64 : L.n < 2 ^ 64) {t : Nat} (ht : t < L.n) {st : MachineState}
    (hs : XNext k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if t + 1 = L.n then XDone L F m0 st' else XOuter k L F m0 (t + 1) st') st :=
  xl_next_of hp xLoopCode hn64 ht hs

/-- **A row** (`xl_row_of` at `xLoopSeg`). -/
theorem xl_row (hp : Placed xLoopSeg k) (h : XCtx L F m0) {t j : Nat} (ht : t < L.n) (hj : j < L.len t)
    {st : MachineState} (hs : XInner k L F m0 t j st) :
    Eventually (step1 Host.exe) (fun st' ↦ if j + 1 = L.len t then XNext k L F m0 t st'
      else XInner k L F m0 t (j + 1) st') st :=
  xl_row_of hp xLoopCode h ht hj hs

/-- **One task** (`xl_task_of` at `xLoopSeg`). -/
theorem xl_task (hp : Placed xLoopSeg k) (h : XCtx L F m0) (hn64 : L.n < 2 ^ 64) {t : Nat} (ht : t < L.n)
    {st : MachineState} (hs : XOuter k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if t + 1 = L.n then XDone L F m0 st' else XOuter k L F m0 (t + 1) st') st :=
  xl_task_of hp xLoopCode h hn64 ht hs

/-- **The inline loop**: from task `t`'s head, every task's rows written, to `.LBB507_95` (`xl_loop_of` at `xLoopSeg`). -/
theorem xl_loop (hp : Placed xLoopSeg k) (h : XCtx L F m0) (hn64 : L.n < 2 ^ 64) {t : Nat} (ht : t < L.n)
    {st : MachineState} (hs : XOuter k L F m0 t st) : Eventually (step1 Host.exe) (XDone L F m0) st :=
  xl_loop_of hp xLoopCode h hn64 ht hs

end

end

#guard_axioms xLoopCode
#guard_axioms mulLoopCode
#guard_axioms xl_head_of
#guard_axioms xl_row_of
#guard_axioms xl_next_of
#guard_axioms xl_task_of
#guard_axioms xl_loop_of
#guard_axioms xl_head
#guard_axioms xl_row
#guard_axioms xl_next
#guard_axioms xl_task
#guard_axioms xl_loop

end ProverX64V3Clmul.Trace.Append.Body
