module

public import ProverX64V3Clmul.Trace.Append.Body.XJob
public import ProverX64V3Clmul.Trace.Append.Body.XInline
public import ProverX64V3Clmul.Trace.Append.Body.XLoop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XLoop
public meta import ProverX64V3Clmul.Trace.Append.Body.XInline

/-!
# The `KECCAK` table's inline tasks' loop (x86-64)

With fewer than two tasks or threads, `RowSet::append` runs the `KECCAK` dispatch's closure inline: blocks 725 to 735 (`kecInSeg`,
`.LRowSetAppend_603`), after which no other table's loop has this code: the task count is the frame's word at `F + 128`, the
environment's address is in RDX, a row is 176 bytes, written by five 32-byte moves, a `vmovlps` and two `u32`s. The blocks are those
of `Rows<Krow>::append`'s trampoline (`Trace/Krow.lean`) with other registers, so its loop invariant is the trampoline's.

- the entry (directive 0, `kl_entry`): with no task, out to `.LRowSetAppend_634` (`KDoneL`); else to task `0`'s head;
- a task's head (`.LRowSetAppend_606`, 11, `kl_head`); a row (`.LRowSetAppend_609`, 33, `kl_row`): source row `j` copied to the
  table's row `pos t + j`, its `bytecode_read` advanced by its pc's offset, both bounds checks passing; a task's end
  (`.LRowSetAppend_605`, 7, `kl_next`).

The loop takes the job's invariant for the `KECCAK` table's rows (`KecCtx`). Memory is `m0`'s with the tasks so far written
(`doneTo .krow`), stated outside the `XOR` table's spill slot (`xSpillM`) as the other tables' loops are; this loop has no spill slot.
`kec_loop`: from the entry, every task's rows written, to `.LRowSetAppend_634`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `KECCAK` table's inline path, blocks 725 to 735: `.LRowSetAppend_603` to `.LRowSetAppend_609`'s loop's end. -/
def kecInSeg : List Directive :=
  b725 ++ (b726 ++ (b727 ++ (b728 ++ (b729 ++ (b730 ++ (b731 ++ (b732 ++ (b733 ++ (b734 ++ b735)))))))))

theorem kecInSeg_in_code : kecInSeg.IsInfixAt code b725Offset := by
  have h734 := isInfixAt_append_of' b734_in_code b734_next b735_in_code
  have h733 := isInfixAt_append_of' b733_in_code b733_next h734
  have h732 := isInfixAt_append_of' b732_in_code b732_next h733
  have h731 := isInfixAt_append_of' b731_in_code b731_next h732
  have h730 := isInfixAt_append_of' b730_in_code b730_next h731
  have h729 := isInfixAt_append_of' b729_in_code b729_next h730
  have h728 := isInfixAt_append_of' b728_in_code b728_next h729
  have h727 := isInfixAt_append_of' b727_in_code b727_next h728
  have h726 := isInfixAt_append_of' b726_in_code b726_next h727
  exact isInfixAt_append_of' b725_in_code b725_next h726

theorem kecInSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed kecInSeg (K + b725Offset) :=
  Placed.infix hp kecInSeg_in_code (append_ne_nil (ne_nil_of_length b725_length (by decide)))

/-- The cuts: the tasks' loop's end (`.LRowSetAppend_605`), a task's head (`.LRowSetAppend_606`), a row
(`.LRowSetAppend_609`). -/
def kCuts : List Nat := [7, 11, 33]

/-- At a task's head: as the `XOR` table's (`xHeadS`), the environment's words at RDX. -/
def kHeadS : SState := initRo [0, 1, 2, 3] [16, 16, 32, 16] [(.rdx, .ptr 0 0)] [] []
  [(.load 0 0 8, 1, -8), (xTeA, 2, 0), (.load 2 0 8, 3, -8)]

/-- The source row's `bytecode_read`'s end, from the source chunk past its first row's (R11) and the
row's offset (R12). -/
def srcK : Sym := .bin .add .W64 (.reg .r11) (.reg .r12)
/-- The source row, as the vector moves address it. -/
def rsiK : Sym := .bin .add .W64 (.lit 18446744073709551444) srcK
/-- The offset at the row's pc, the offsets in R10. -/
def offK : Sym := .bin .add .W64 (.reg .r10) (.bin .mul .W64 (.load 0 160 4) (.lit 4))
/-- The row's chunk's word in the chunk addresses, the row's index in RAX. -/
def dpK : Sym :=
  .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 14)) (.lit 8))
/-- The row's index in its chunk. -/
def idxK : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .rax)) (.lit 16383)
/-- The row. -/
def rowK : Sym := .bin .add .W64 (.load 3 0 8) (.bin .mul .W64 idxK (.lit 176))

/-- At a row: as the trampoline's (`Krow.rowS`), the chunk addresses' `Vec` at R9. -/
def kRowS : SState := initRo [0, 1, 2, 3] [176, 16, 4, 8, 176] [(.r9, .ptr 1 (-8))] [] []
  [(srcK, 0, 172), (rsiK, 0, 0), (offK, 2, 0), (dpK, 3, 0), (rowK, 4, 0)]

end

set_option Elab.async false

sym_walk wKlIn := run kecInSeg (jumpTable kecInSeg) kCuts 0 xinS
sym_walk wKlHead := run kecInSeg (jumpTable kecInSeg) kCuts 11 kHeadS
sym_walk wKlRow := run kecInSeg (jumpTable kecInSeg) kCuts 33 kRowS
sym_walk wKlNext := run kecInSeg (jumpTable kecInSeg) kCuts 7 xinS

@[expose] public section

section
variable [Kraken.Labels]

/-- **What the `KECCAK` table's inline loop takes**, memory `m0`'s: the job's layout `L` meets an inline loop's context (`KCtx .krow`);
the frame does not reach the address space's end; the task count at `F + 128`, off the rows. -/
structure KecCtx (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) : Prop extends KCtx .krow L F m0 where
  hi : F.toNat + 176 ≤ 2 ^ 64
  n : WordAt m0.dmem (slot F 128) 8 L.n
  noff : ∀ i < 8, OffRows .krow L (slot F 128 + BitVec.ofNat 64 i)

/-- What the loop keeps at task `t`: RSP the frame, the direction flag clear, RDX the environment's address, RDI `t`. -/
structure KRegs (L : AppendLayout) (F : BitVec 64) (t : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = F
  df : m.df = false
  rdx : reg m .rdx = L.e
  rdi : reg m .rdi = BitVec.ofNat 64 t

omit [Kraken.Labels] in
/-- The spill slot holds none of the job's bytes. -/
theorem KecCtx.hJ {L : AppendLayout} {F : BitVec 64} {m0 : MachineData} (h : KecCtx L F m0) :
    ∀ p, scratchRet (xSpillM F m0) 16 p → ¬ L.J .krow p := fun p hp ↦
  h.spillJ p (xSpillM_scratchRet.mp hp)

end

section
variable [Host]

/-- Task `t`'s head (`.LRowSetAppend_606`), memory `m0`'s with the tasks before it. -/
def KOuter (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 11) ∧ KRegs L F t st.data ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (xSpillM F m0) 16 (doneTo .krow L 0 t 0 m0.dmem) st.data.dmem

/-- Row `j` of task `t` (`.LRowSetAppend_609`): the chunk addresses' `Vec` in R9, the part's offsets in
R10, their count in RCX, the source chunk past its first row's `bytecode_read` in R11, the row's
offset in R12, the task's rows' bytes in RBX, the row's index in RAX. -/
def KInner (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t j : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 33) ∧ KRegs L F t st.data ∧ reg st.data .r9 = L.dv ∧
    reg st.data .r10 = L.offs t ∧ reg st.data .rcx = BitVec.ofNat 64 (L.m t) ∧
    reg st.data .r11 = L.src t + 172#64 ∧ reg st.data .r12 = BitVec.ofNat 64 (176 * j) ∧
    reg st.data .rbx = BitVec.ofNat 64 (176 * L.len t) ∧
    reg st.data .rax = BitVec.ofNat 64 (L.pos t + j) ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (xSpillM F m0) 16 (doneTo .krow L 0 t j m0.dmem) st.data.dmem

/-- Task `t`'s end (`.LRowSetAppend_605`). -/
def KNext (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 7) ∧ KRegs L F t st.data ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (xSpillM F m0) 16 (doneTo .krow L 0 (t + 1) 0 m0.dmem) st.data.dmem

end

section
variable [Kraken.Labels]

/-- **The `KECCAK` table's tasks done** (`.LRowSetAppend_634`): RSP the frame, the direction flag clear, memory `m0`'s kept, with
all the tasks' rows written outside the spill slot. -/
def KDoneL (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.label! ".LRowSetAppend_634" ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    Kept m0.dmem st.data.dmem ∧ MemAt (xSpillM F m0) 16 (doneTo .krow L 0 L.n 0 m0.dmem) st.data.dmem

end

end

public section

section
variable [Host] {k : Nat} {L : AppendLayout} {F : BitVec 64} {m0 : MachineData}

omit [Host] in
/-- In a memory `d` that is `m0`'s with tasks written outside the spill slot, the task count at `F + 128` is `m0`'s. -/
theorem KecCtx.nAt (h : KecCtx L F m0) {t j : Nat} {d : DataMem}
    (hm : MemAt (xSpillM F m0) 16 (doneTo .krow L 0 t j m0.dmem) d) : WordAt d (slot F 128) 8 L.n :=
  h.n.of_agree fun i hi ↦ by
    have hhi := h.hi
    rw [hm _ fun hsc ↦ ?_]
    · exact doneTo_out h.hc (h.noff i hi) 0 t j m0.dmem
    · have h2 := xSpillM_scratch.mp hsc
      have e128 : (slot F 128).toNat = F.toNat + 128 := by
        unfold slot; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e32 : (slot F 32).toNat = F.toNat + 32 := by
        unfold slot; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h1 : InRange (slot F 128) 8 (slot F 128 + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
      rw [Sym.inRange_iff (by omega)] at h1 h2
      omega

/-- **The entry**: the task count at `F + 128` tested; with none, to `.LRowSetAppend_634`; else to task `0`'s head, RDX the
environment (the word at `F + 96`), RDI `0`. No memory is written. -/
theorem kl_entry (hp : Placed kecInSeg k) (h : KecCtx L F m0) {st : MachineState} (hst : st.data = m0)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ (0 < L.n ∧ KOuter k L F m0 0 st') ∨ (L.n = 0 ∧ KDoneL L F m0 st')) st := by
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
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt h.n
  have hL128 : env.load 0 136 8 = BitVec.ofNat 64 L.n := frame_load (env := env) rfl rfl h.n
  have c_n : (SBool.cmp .eq .W64 (.load 0 136 8) (.lit 0)).eval env = decide (L.n = 0) := by
    show CmpOp.apply .eq .W64 (env.load 0 136 8) (BitVec.ofNat 64 0) = _
    rw [hL128]
    exact eq_apply hn64 (by decide)
  have hmem : ∀ {d : MachineData}, d.dmem = st.data.dmem → ∀ t, t = 0 →
      Kept st.data.dmem d.dmem ∧ MemAt (xSpillM F st.data) 16 (doneTo .krow L 0 t 0 st.data.dmem) d.dmem := by
    intro d hdm t ht0
    subst ht0
    refine ⟨fun p hp ↦ by rw [hdm]; exact hp, fun q _ ↦ ?_⟩
    rw [hdm, show doneTo .krow L 0 0 0 st.data.dmem = st.data.dmem by simp [doneTo]]
  refine walk_then hp wKlIn hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    have h0 : L.n = 0 := of_decide_eq_true hc1
    obtain ⟨g1, g2⟩ := hmem (hm'.dmem_eq_ro hwf rfl) L.n h0
    exact .done _ (.inr ⟨h0, hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf, g1, g2⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have hrdx : reg d .rdx = L.e := by
      have hL : env.load 0 104 8 = L.e := by
        rw [frame_load (env := env) (o := 96) rfl rfl (h.data ▸ hd.data), ofNat_toNat']
      exact (hm'.regs .rdx (.load 0 104 8) rfl).trans hL
    obtain ⟨g1, g2⟩ := hmem (hm'.dmem_eq_ro hwf rfl) 0 rfl
    exact .done _ (.inl ⟨Nat.pos_of_ne_zero (of_decide_eq_false hc1), rfl,
      ⟨(hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf, hrdx, hm'.regs .rdi (.lit 0) rfl⟩, g1, g2⟩)

/-- **A task's head** (`.LRowSetAppend_606`), as the trampoline's (`Krow.head_spec`). -/
theorem kl_head (hp : Placed kecInSeg k) (h : KecCtx L F m0) {t : Nat} (ht : t < L.n)
    {st : MachineState} (hs : KOuter k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if L.len t = 0 then KNext k L F m0 t st'
      else KInner k L F m0 t 0 st') st := by
  obtain ⟨hpc, hx, hk, hm⟩ := hs
  have hd := envAt_of_memAt h.hc h.inv h.hJ hm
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
  have hm0 : Match env kHeadS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .rdx = L.e + BitVec.ofInt 64 0
      rw [hx.rdx, add_ofInt_zero]
    · show env.load 0 0 8 = L.tv + 8#64 + BitVec.ofInt 64 (-8)
      rw [htv, add_ofInt_neg8]
    · show xTeA.eval env = L.te t + BitVec.ofInt 64 0
      simp only [xTeA, Sym.eval]
      rw [htp, hrdi, shl_apply _ _ (by decide), add_apply, add_ofInt_zero]
      rfl
    · show env.load 2 0 8 = L.cv t + 8#64 + BitVec.ofInt 64 (-8)
      rw [hcv, add_ofInt_neg8]
  have keep : ∀ {d : MachineData} {S' : SState}, Match env S' d → S'.reg .rsp = some (.reg .rsp) →
      S'.reg .rdi = some (.reg .rdi) → S'.reg .rdx = some (.ptr 0 0) → KRegs L F t d :=
    fun hm' h1 h2 h3 ↦ ⟨(hm'.regs .rsp _ h1).trans hx.rsp, hm'.df.trans hx.df,
      (hm'.regs .rdx _ h3).trans (add_ofInt_zero _), (hm'.regs .rdi _ h2).trans hx.rdi⟩
  refine walk_then hp wKlHead hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0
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
    refine ⟨rfl, keep hm' rfl rfl rfl, (hm'.regs .r9 (.load 0 8 8) rfl).trans hdv,
      (hm'.regs .r10 (.load 2 8 8) rfl).trans hoffs, (hm'.regs .rcx (.load 2 16 8) rfl).trans hmm,
      ?_, hm'.regs .r12 (.lit 0) rfl, ?_, ?_, by rw [hdm]; exact hk, by rw [hdm]; exact hm⟩
    · rw [show reg d .r11 = _ from hm'.regs .r11 (.bin .add .W64 (.lit 172) (.load 3 0 8)) rfl]
      simp only [Sym.eval]
      rw [hsrc, add_apply, BitVec.add_comm]
    · rw [show reg d .rbx = _ from hm'.regs .rbx (.bin .mul .W64 (.load 3 8 8) (.lit 176)) rfl]
      simp only [Sym.eval]
      rw [hlen, mul_apply, Nat.mul_comm]
    · rw [show reg d .rax = _ from hm'.regs .rax (.load 2 24 8) rfl]
      show env.load 2 24 8 = _
      rw [hpos, Nat.add_zero]

/-- **A task's end**: `t + 1` against the task count at `F + 128`; to `.LRowSetAppend_634` past the last task, else to the next
task's head. -/
theorem kl_next (hp : Placed kecInSeg k) (h : KecCtx L F m0) {t : Nat} (ht : t < L.n) {st : MachineState}
    (hs : KNext k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if t + 1 = L.n then KDoneL L F m0 st' else KOuter k L F m0 (t + 1) st') st := by
  obtain ⟨hpc, hx, hk, hm⟩ := hs
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt h.n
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
  have hL128 : env.load 0 136 8 = BitVec.ofNat 64 L.n := frame_load (env := env) rfl rfl (h.nAt hm)
  have hrdi1 : (Sym.bin .add .W64 (.reg .rdi) (.lit 1)).eval env = BitVec.ofNat 64 (t + 1) := by
    show BinOp.apply .add .W64 (reg st.data .rdi) (BitVec.ofNat 64 1) = _
    rw [hx.rdi, add_apply, BitVec.ofNat_add]
  have hcond : ∀ b : Bool, CondsOk env [(SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.load 0 136 8), b)] →
      decide (t + 1 = L.n) = b := fun b hcs ↦ by
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hcs
    rw [hrdi1] at hcs
    simp only [Sym.eval] at hcs
    rw [hL128, eq_apply (by omega) hn64] at hcs
    exact hcs
  have hdm : ∀ {d : MachineData}, Match env wKlNext.S0 d → d.dmem = st.data.dmem := fun hm' ↦ hm'.dmem_eq_ro hwf rfl
  refine walk_then hp wKlNext hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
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
      (hm'.regs .rdx (.reg .rdx) rfl).trans hx.rdx, (hm'.regs .rdi _ rfl).trans hrdi1⟩,
      by rw [show d.dmem = _ from hdm hm']; exact hk, ?_⟩
    show MemAt _ 16 _ d.dmem
    rw [hdm hm']
    exact hm

/-- **A row** (`.LRowSetAppend_609`), as the trampoline's (`Krow.row_spec`): source row `j` copied to the
table's row `pos t + j`, 176 bytes, both bounds checks passing. -/
theorem kl_row (hp : Placed kecInSeg k) (h : KecCtx L F m0) {t j : Nat} (ht : t < L.n)
    (hj : j < L.len t) {st : MachineState} (hs : KInner k L F m0 t j st) :
    Eventually (step1 Host.exe) (fun st' ↦ if j + 1 = L.len t then KNext k L F m0 t st'
      else KInner k L F m0 t (j + 1) st') st := by
  obtain ⟨hpc, hx, hr9, hr10, hrcx, hr11, hr12, hrbx, hrax, hk, hm⟩ := hs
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
  have hsrcNW : (L.src t).toNat + 176 * L.len t ≤ 2 ^ 64 := hf.src t ht
  let e := L.pos t + j
  let c := e / 16384
  let env : Env := rowEnv .krow L st.data t j pc []
  have hwf : env.WFRo := rowEnv_wf (rowRegs_ok hc h.inv hJ hm ht hj hoffw hlt he0 he hcf)
    (row_aparts h.inv ht hj hlt he0 he hcf) (.inl rfl)
  obtain ⟨hdp, hchunks, hcp⟩ := rowEnv_loads (L := L) (pc := pc) (extra := []) hd hcf
  have hl0 : env.load 0 160 4 = BitVec.ofNat 64 pc := eval_load hpcw
  have hr10' : env.regs .r10 = L.offs t := hr10
  have hrcx' : env.regs .rcx = BitVec.ofNat 64 (L.m t) := hrcx
  have hrax' : env.regs .rax = BitVec.ofNat 64 e := hrax
  have hr11' : env.regs .r11 = L.src t + 172#64 := hr11
  have hr12' : env.regs .r12 = BitVec.ofNat 64 (176 * j) := hr12
  have hrbx' : env.regs .rbx = BitVec.ofNat 64 (176 * L.len t) := hrbx
  have hshr : BinOp.apply .shr .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 14) = BitVec.ofNat 64 c :=
    shr_apply he64 14 (by decide)
  have hidx : (idxK.eval env) = BitVec.ofNat 64 (e % 16384) := by
    simp only [idxK, Sym.eval]
    rw [hrax']
    exact and32_eval he64
  have hsrcA : srcK.eval env = L.srcRow .krow t j + 172#64 := by
    simp only [srcK, Sym.eval]
    rw [hr11', hr12', add_apply]
    show L.src t + 172#64 + BitVec.ofNat 64 (176 * j) = L.src t + BitVec.ofNat 64 (176 * j) + 172#64
    ac_rfl
  have hm0 : Match env kRowS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · show reg st.data .r9 = L.dv + 8#64 + BitVec.ofInt 64 (-8)
      rw [hr9, add_ofInt_neg8]
    · show srcK.eval env = L.srcRow .krow t j + BitVec.ofInt 64 172
      rw [hsrcA, show BitVec.ofInt 64 172 = 172#64 by decide]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551444) (srcK.eval env) =
        L.srcRow .krow t j + BitVec.ofInt 64 0
      rw [hsrcA, add_apply, add_ofInt_zero, BitVec.add_comm, BitVec.add_assoc,
        show 172#64 + BitVec.ofNat 64 18446744073709551444 = 0#64 by decide, BitVec.add_zero]
    · show offK.eval env = L.offs t + BitVec.ofNat 64 (4 * pc) + BitVec.ofInt 64 0
      simp only [offK, Sym.eval]
      rw [hr10', hl0, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show dpK.eval env = L.dp + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 0
      simp only [dpK, Sym.eval]
      rw [hdp, hrax', hshr, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
    · show rowK.eval env = rowAddr .krow L.chunkPtr e + BitVec.ofInt 64 0
      simp only [rowK, Sym.eval]
      rw [hcp, hidx, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]
      rfl
  -- The step's writes: the row's bytes only.
  have post : ∀ (S' : SState) (st' : MachineState), Match env S' st'.data →
      rowOk .krow S'.mem = true → writesIn [4] S' = true →
      (∀ r ∈ [Reg64.rsp, .rdx, .rdi], S'.reg r = some (.reg r)) →
      KRegs L F t st'.data ∧ Kept m0.dmem st'.data.dmem ∧
        MemAt (xSpillM F m0) 16 (doneTo .krow L 0 t (j + 1) m0.dmem) st'.data.dmem := by
    intro S' st' hm' hok hwi hkeep
    have hk' : ∀ r ∈ [Reg64.rsp, .rdx, .rdi], reg st'.data r = reg st.data r :=
      fun r hr ↦ hm'.regs r (.reg r) (hkeep r hr)
    exact ⟨⟨(hk' .rsp (by simp)).trans hx.rsp, hm'.df.trans hx.df, (hk' .rdx (by simp)).trans hx.rdx,
      (hk' .rdi (by simp)).trans hx.rdi⟩, fun p hp ↦ hm'.kept_ro hwf p (hk p hp),
      row_post hm' hwf he hm hok hwi (fun r hr h4 ↦ absurd (List.mem_singleton.mp hr) h4) hbrw
        hoffw hbytes⟩
  have hend : (SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 176) (.reg .r12))).eval env =
      decide (j + 1 = L.len t) := by
    simp only [SBool.eval, Sym.eval]
    rw [hrbx', hr12', add_apply, ← BitVec.ofNat_add, eq_apply (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega
  refine walk_then hp wKlRow hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- The pc past the part's offsets: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hrcx', hl0, ult_apply hm64 (by omega), eq_apply hm64 (by omega)] at hc1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1
    omega
  · -- The row's chunk past the table's chunks: the bounds check's panic, unreachable.
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [hrax', hshr, hchunks, ult_apply (by omega) hch64, decide_eq_true hcf] at hc1
    cases hc1
  · -- The next row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 176) (.reg .r12)))).eval
      env = !decide (j + 1 = L.len t) by rw [SBool.eval, hend]] at hc1
    have hne : ¬ j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hk', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [hne, ↓reduceIte]
    refine ⟨rfl, hx', (hm'.regs .r9 (.ptr 1 (-8)) rfl).trans (add_ofInt_neg8 _),
      (hm'.regs .r10 (.reg .r10) rfl).trans hr10, (hm'.regs .rcx (.reg .rcx) rfl).trans hrcx,
      (hm'.regs .r11 (.reg .r11) rfl).trans hr11, ?_, (hm'.regs .rbx (.reg .rbx) rfl).trans hrbx,
      ?_, hk', hm''⟩
    · rw [show reg d .r12 = _ from hm'.regs .r12 (.bin .add .W64 (.lit 176) (.reg .r12)) rfl]
      simp only [Sym.eval]
      rw [hr12', add_apply, ← BitVec.ofNat_add]
      congr 1
      omega
    · rw [show reg d .rax = _ from hm'.regs .rax (.bin .add .W64 (.reg .rax) (.lit 1)) rfl]
      simp only [Sym.eval]
      rw [hrax', add_apply, ← BitVec.ofNat_add]
      rfl
  · -- The task's last row.
    rintro ⟨d, pc'⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 176) (.reg .r12)))).eval
      env = !decide (j + 1 = L.len t) by rw [SBool.eval, hend]] at hc1
    have he1 : j + 1 = L.len t := by simpa using hc1
    obtain ⟨hx', hk', hm''⟩ := post _ ⟨d, _⟩ hm' (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [he1, ↓reduceIte]
    refine ⟨rfl, hx', hk', ?_⟩
    rw [← doneTo_next (Nat.zero_le t) ht, ← he1]
    exact hm''

/-- **The `KECCAK` table's inline loop**: from `.LRowSetAppend_603`, every task's rows written, to `.LRowSetAppend_634`. -/
theorem kec_loop (hp : Placed kecInSeg k) (h : KecCtx L F m0) {st : MachineState} (hst : st.data = m0)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (KDoneL L F m0) st :=
  (kl_entry hp h hst hpc hrsp hdf).bind fun st1 h1 ↦ h1.elim
    (fun ⟨h0, h1⟩ ↦ claim_loop (len := L.len) (Outer := KOuter k L F m0) (Inner := KInner k L F m0) (Next := KNext k L F m0)
      (fun _ _ ht _ hs ↦ kl_head hp h ht hs) (fun _ _ _ ht hj _ hs ↦ kl_row hp h ht hj hs)
      (fun _ _ ht _ hs ↦ kl_next hp h ht hs) 0 (Nat.le_refl _) h0 st1 h1)
    fun h1 ↦ .done _ h1.2

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kecInSeg_placed
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_loop
