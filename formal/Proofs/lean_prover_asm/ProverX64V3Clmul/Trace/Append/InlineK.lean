module

public import ProverX64V3Clmul.Trace.Append.InlineD
public import ProverX64V3Clmul.Trace.Krow
public meta import ProverX64V3Clmul.Trace.Append.InlineD
public meta import ProverX64V3Clmul.Trace.Krow

/-!
# The `KECCAK` dispatch's inline path, in `RowSet::append` (x86-64)

With fewer than two tasks or threads (`PInline`), `RowSet::append` runs `Rows<Krow>::append`'s
closure inline (`kecISeg`, `.LBB507_603`): the task count at `F + 128`, the environment's word at `F
+ 96` in RDX, task `t` in RDI, a row's 176 bytes by five 32-byte vector moves, a `vmovlps` and two
`u32`s, no stack. The blocks are the trampoline's (`Trace/Krow.lean`) with other registers: the
entry (`kin_pro`), a task's head (directive 11, `kin_head`), a row (33, `kin_row`) and the tasks'
loop's end (7, `kin_next`). The loop invariant is `MemAt` with no scratch stack (`spillM F m0` with
`0` bytes).

**`kec_inline`**: from `PInline` with the job's invariant, the machine reaches `.LBB507_634`, the
label the `drain` path's join also ends at, with the table's rows written and every other byte as
before (`AppendBytes` outside no byte), data memory kept and the pool between two dispatches.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `KECCAK` table's inline path, blocks 725 to 735: `.LBB507_603` to `.LBB507_609`'s loop's end. -/
def kecISeg : List Directive :=
  b725 ++ (b726 ++ (b727 ++ (b728 ++ (b729 ++ (b730 ++ (b731 ++ (b732 ++ (b733 ++ (b734 ++ b735)))))))))

theorem kecISeg_in_code : kecISeg.IsInfixAt code b725Offset := by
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

theorem kecISeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed kecISeg (K + b725Offset) :=
  Placed.infix hp kecISeg_in_code (append_ne_nil (ne_nil_of_length b725_length (by decide)))

/-- The cuts: the tasks' loop's end (`.LBB507_605`), a task's head (`.LBB507_606`), a row
(`.LBB507_609`). -/
def cutsKI : List Nat := [7, 11, 33]

/-- At a task's head: as the trampoline's (`Krow.headS`), the environment's words at RDX, the task
`t` in RDI. -/
def headK : SState := initRo [0, 1, 2, 3] [16, 16, 32, 16] [(.rdx, .ptr 0 0)] [] []
  [(.load 0 0 8, 1, -8), (teI, 2, 0), (.load 2 0 8, 3, -8)]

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
def rowSK : SState := initRo [0, 1, 2, 3] [176, 16, 4, 8, 176] [(.r9, .ptr 1 (-8))] [] []
  [(srcK, 0, 172), (rsiK, 0, 0), (offK, 2, 0), (dpK, 3, 0), (rowK, 4, 0)]

set_option Elab.async false

sym_walk kecIProW := run kecISeg (jumpTable kecISeg) cutsKI 0 frameI
sym_walk kecIHeadW := run kecISeg (jumpTable kecISeg) cutsKI 11 headK
sym_walk kecIRowW := run kecISeg (jumpTable kecISeg) cutsKI 33 rowSK
sym_walk kecINextW := run kecISeg (jumpTable kecISeg) cutsKI 7 frameI


end

@[expose] public section

/-! ## The loop's states -/

theorem spillM_scratchRet0 {F : BitVec 64} {m : MachineData} {q : BitVec 64} :
    scratchRet (spillM F m) 0 q ↔ InRange (F + 48#64) 8 q := by
  unfold scratchRet rspOf spillM
  rw [get64_set64_self, show F + 48#64 - BitVec.ofNat 64 0 = F + 48#64 by bv_omega]

theorem spillM_scratch0 {F : BitVec 64} {m : MachineData} {q : BitVec 64} : ¬ scratch (spillM F m) 0 q :=
  fun h ↦ absurd h (Nat.not_lt_zero _)

section
variable [Kraken.Labels]

/-- What the `KECCAK` table's inline path takes, at `.LBB507_603` with memory `m0`'s: the job's
layout `L` and its invariant (`AppendInv`, its environment at `F + 96`), the tasks' ranges
consecutive, the frame data memory and in no row, its spill bytes (`F + 32` to `F + 56`) none of the
job's bytes, the task count at `F + 128`. -/
structure InCtxK (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) : Prop where
  hc : Consecutive L.pos L.len
  inv : AppendInv .krow L m0.dmem
  data : L.data = slot F 96
  frameMapped : Mapped m0.dmem (F - 8#64) 176
  frameNw : NoWrap (F - 8#64) 176
  frRows : ∀ q, InRange (F - 8#64) 176 q → OffRows .krow L q
  spillJ : ∀ q, InRange (slot F 32) 24 q → ¬ L.J .krow q
  n : WordAt m0.dmem (slot F 128) 8 L.n

/-- What the loops keep at task `t`: RSP the frame, the direction flag clear, RDX the environment's
word, RDI `t`. -/
structure IRegsK (L : AppendLayout) (F : BitVec 64) (t : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = F
  df : m.df = false
  rdx : reg m .rdx = L.e
  rdi : reg m .rdi = BitVec.ofNat 64 t

end

section
variable [Host]

/-- Task `t`'s head (`.LBB507_606`), memory `m0`'s with the tasks before it. -/
def IOuterK (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 11) ∧ IRegsK L F t st.data ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (spillM F m0) 0 (doneTo .krow L 0 t 0 m0.dmem) st.data.dmem

/-- Row `j` of task `t` (`.LBB507_609`): the chunk addresses' `Vec` in R9, the part's offsets in
R10, their count in RCX, the source chunk past its first row's `bytecode_read` in R11, the row's
offset in R12, the task's rows' bytes in RBX, the row's index in RAX. -/
def IInnerK (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t j : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 33) ∧ IRegsK L F t st.data ∧ reg st.data .r9 = L.dv ∧
    reg st.data .r10 = L.offs t ∧ reg st.data .rcx = BitVec.ofNat 64 (L.m t) ∧
    reg st.data .r11 = L.src t + 172#64 ∧ reg st.data .r12 = BitVec.ofNat 64 (176 * j) ∧
    reg st.data .rbx = BitVec.ofNat 64 (176 * L.len t) ∧
    reg st.data .rax = BitVec.ofNat 64 (L.pos t + j) ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (spillM F m0) 0 (doneTo .krow L 0 t j m0.dmem) st.data.dmem

/-- Task `t`'s end (`.LBB507_605`). -/
def INextK (k : Nat) (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (t : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 7) ∧ IRegsK L F t st.data ∧ Kept m0.dmem st.data.dmem ∧
    MemAt (spillM F m0) 0 (doneTo .krow L 0 (t + 1) 0 m0.dmem) st.data.dmem

end

section
variable [Kraken.Labels]

/-- At `.LBB507_634`, the tasks done: RSP the frame, the direction flag clear, memory `m0`'s kept
mapped, with all the tasks' rows. -/
def IDoneK (L : AppendLayout) (F : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.label! ".LRowSetAppend_634" ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    Kept m0.dmem st.data.dmem ∧ MemAt (spillM F m0) 0 (doneTo .krow L 0 L.n 0 m0.dmem) st.data.dmem

omit [Kraken.Labels] in
/-- The frame's word at `F + 48`, `spillM`'s return slot, holds none of the job's bytes. -/
theorem InCtxK.hJ {L : AppendLayout} {F : BitVec 64} {m0 : MachineData} (h : InCtxK L F m0) :
    ∀ p, scratchRet (spillM F m0) 0 p → ¬ L.J .krow p := fun p hp ↦ by
  rw [spillM_scratchRet0] at hp
  refine h.spillJ p ?_
  rw [show F + 48#64 = slot F 32 + BitVec.ofNat 64 16 by unfold slot; bv_omega] at hp
  exact inRange_shift hp (by decide) (by decide)

omit [Kraken.Labels] in
/-- A frame byte is in the loop's memory as at the entry. -/
theorem InCtxK.frame_eq {L : AppendLayout} {F : BitVec 64} {m0 : MachineData} (h : InCtxK L F m0)
    {t j : Nat} {d : DataMem} (hm : MemAt (spillM F m0) 0 (doneTo .krow L 0 t j m0.dmem) d) {q : BitVec 64}
    (hq : InRange (F - 8#64) 176 q) : d.get? q = m0.dmem.get? q := by
  rw [hm q spillM_scratch0]
  exact doneTo_out h.hc (fun i h0 hi hr ↦ h.frRows q hq i h0 hi hr) 0 t j _

end

/-! ## The blocks -/

section
variable [Host] {k : Nat} {L : AppendLayout} {F : BitVec 64} {m0 : MachineData}

theorem kin_frame (h : InCtxK L F m0) {t j : Nat} {st : MachineState}
    (hm : MemAt (spillM F m0) 0 (doneTo .krow L 0 t j m0.dmem) st.data.dmem) :
    (frameEnvI F st.data).WFRo ∧ (frameEnvI F st.data).load 0 136 8 = BitVec.ofNat 64 L.n := by
  have hfm : Mapped st.data.dmem (F - 8#64) 176 := fun i hi ↦ by
    rw [h.frame_eq hm (inRange_off0 hi (by decide))]
    exact h.frameMapped i hi
  refine ⟨frameEnvI_wf hfm h.frameNw, frame_load rfl rfl (h.n.of_agree fun i hi ↦ ?_)⟩
  have hnw := h.frameNw
  unfold NoWrap at hnw
  refine h.frame_eq hm ?_
  rw [show slot F 128 + BitVec.ofNat 64 i = F - 8#64 + BitVec.ofNat 64 (136 + i) by unfold slot; bv_omega]
  exact inRange_off0 (by omega) (by decide)

/-- **`.LBB507_603`**: no task to the end, else to task `0`'s head. -/
theorem kin_pro (hp : Placed kecISeg k) (h : InCtxK L F m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false)
    (hd : st.data.dmem = m0.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ if L.n = 0 then IDoneK L F m0 st' else IOuterK k L F m0 0 st')
      st := by
  have hm0 : MemAt (spillM F m0) 0 (doneTo .krow L 0 0 0 m0.dmem) st.data.dmem := fun q _ ↦ by
    rw [hd, show doneTo .krow L 0 0 0 m0.dmem = m0.dmem by simp [doneTo]]
  obtain ⟨hwf, hL⟩ := kin_frame h hm0
  have hmem : (frameEnvI F st.data).mem0 = m0.dmem := hd
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt h.n
  have hL96 : (frameEnvI F st.data).load 0 104 8 = L.e := by
    rw [frame_load rfl rfl (by rw [hmem, ← h.data]; exact h.inv.env.data), ofNat_toNat']
  have hc0 : CmpOp.eq.apply Width.W64 (BitVec.ofNat 64 L.n) 0#64 = decide (L.n = 0) :=
    eq_apply (b := 0) hn64 (by decide)
  refine walk_then hp kecIProW hwf ⟨trivial, trivial, trivial⟩ hpc (frameEnvI_match hrsp) ⟨?_, ?_, trivial⟩
  · -- No task.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hL, hc0, and_true, decide_eq_true_eq] at hcs
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [hcs, ↓reduceIte]
    refine ⟨hpc', (hm'.regs .rsp (.ptr 0 8) rfl).trans (fb_add8 F), hm'.df.trans hdf,
      fun q hq ↦ by rw [hdm, hd]; exact hq, ?_⟩
    rw [hcs]
    show MemAt _ 0 _ d.dmem
    rw [hdm]
    exact hm0
  · -- Task `0`'s head.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hL, hc0, and_true] at hcs
    have hcs' : ¬ L.n = 0 := of_decide_eq_false hcs
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ ?_
    simp only [hcs', ↓reduceIte]
    exact ⟨hpc', ⟨(hm'.regs .rsp (.ptr 0 8) rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .rdx (.load 0 104 8) rfl).trans hL96, hm'.regs .rdi (.lit 0) rfl⟩,
      fun q hq ↦ by rw [hdm, hd]; exact hq, by rw [show d.dmem = _ from hdm]; exact hm0⟩

/-- **A task's head** (`.LBB507_606`), as the trampoline's (`Krow.head_spec`). -/
theorem kin_head (hp : Placed kecISeg k) (h : InCtxK L F m0) {t : Nat} (ht : t < L.n)
    {st : MachineState} (hs : IOuterK k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if L.len t = 0 then INextK k L F m0 t st'
      else IInnerK k L F m0 t 0 st') st := by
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
  have hm0 : Match env headK st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .rdx = L.e + BitVec.ofInt 64 0
      rw [hx.rdx, add_ofInt_zero]
    · show env.load 0 0 8 = L.tv + 8#64 + BitVec.ofInt 64 (-8)
      rw [htv, add_ofInt_neg8]
    · show teI.eval env = L.te t + BitVec.ofInt 64 0
      simp only [teI, Sym.eval]
      rw [htp, hrdi, shl_apply _ _ (by decide), add_apply, add_ofInt_zero]
      rfl
    · show env.load 2 0 8 = L.cv t + 8#64 + BitVec.ofInt 64 (-8)
      rw [hcv, add_ofInt_neg8]
  have keep : ∀ {d : MachineData} {S' : SState}, Match env S' d → S'.reg .rsp = some (.reg .rsp) →
      S'.reg .rdi = some (.reg .rdi) → S'.reg .rdx = some (.ptr 0 0) → IRegsK L F t d :=
    fun hm' h1 h2 h3 ↦ ⟨(hm'.regs .rsp _ h1).trans hx.rsp, hm'.df.trans hx.df,
      (hm'.regs .rdx _ h3).trans (add_ofInt_zero _), (hm'.regs .rdi _ h2).trans hx.rdi⟩
  refine walk_then hp kecIHeadW hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0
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

/-- **The tasks' loop's end** (`.LBB507_605`): `t + 1` against the task count at `F + 128`. -/
theorem kin_next (hp : Placed kecISeg k) (h : InCtxK L F m0) {t : Nat} (ht : t < L.n)
    {st : MachineState} (hs : INextK k L F m0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ if t + 1 = L.n then IDoneK L F m0 st'
      else IOuterK k L F m0 (t + 1) st') st := by
  obtain ⟨hpc, hx, hk, hm⟩ := hs
  obtain ⟨hwf, hL⟩ := kin_frame h hm
  have hn64 : L.n < 2 ^ 64 := lt_of_wordAt h.n
  have hrdi1 : (Sym.bin .add .W64 (.reg .rdi) (.lit 1)).eval (frameEnvI F st.data) =
      BitVec.ofNat 64 (t + 1) := by
    simp only [Sym.eval]
    rw [show (frameEnvI F st.data).regs .rdi = _ from hx.rdi, add_apply, BitVec.ofNat_add]
  have hcond : ∀ b : Bool, CondsOk (frameEnvI F st.data)
      [(SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.load 0 136 8), b)] →
      decide (t + 1 = L.n) = b := fun b hcs ↦ by
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hcs
    rw [hrdi1, show (Sym.load 0 136 8).eval (frameEnvI F st.data) = (frameEnvI F st.data).load 0 136 8
      from rfl, hL, eq_apply (by omega) hn64] at hcs
    exact hcs
  have hdm : ∀ {d : MachineData}, Match (frameEnvI F st.data) kecINextW.S0 d → d.dmem = st.data.dmem :=
    fun hm' ↦ hm'.dmem_eq_ro hwf rfl
  refine walk_then hp kecINextW hwf ⟨trivial, trivial, trivial⟩ hpc (frameEnvI_match hx.rsp)
    ⟨?_, ?_, trivial⟩
  · -- Past the last task.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have he : t + 1 = L.n := of_decide_eq_true (hcond true hcs)
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨hpc', (hm'.regs .rsp (.ptr 0 8) rfl).trans (fb_add8 F), hm'.df.trans hx.df,
      by rw [show d.dmem = _ from hdm hm']; exact hk, ?_⟩
    show MemAt _ 0 _ d.dmem
    rw [hdm hm', ← he]
    exact hm
  · -- The next task's head.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have he : ¬ t + 1 = L.n := of_decide_eq_false (hcond false hcs)
    refine .done _ ?_
    simp only [he, ↓reduceIte]
    refine ⟨hpc', ⟨(hm'.regs .rsp (.ptr 0 8) rfl).trans (fb_add8 F), hm'.df.trans hx.df,
      (hm'.regs .rdx (.reg .rdx) rfl).trans hx.rdx, (hm'.regs .rdi _ rfl).trans hrdi1⟩,
      by rw [show d.dmem = _ from hdm hm']; exact hk, ?_⟩
    show MemAt _ 0 _ d.dmem
    rw [hdm hm']
    exact hm


/-- **A row** (`.LBB507_609`), as the trampoline's (`Krow.row_spec`): source row `j` copied to the
table's row `pos t + j`, 176 bytes, both bounds checks passing. -/
theorem kin_row (hp : Placed kecISeg k) (h : InCtxK L F m0) {t j : Nat} (ht : t < L.n)
    (hj : j < L.len t) {st : MachineState} (hs : IInnerK k L F m0 t j st) :
    Eventually (step1 Host.exe) (fun st' ↦ if j + 1 = L.len t then INextK k L F m0 t st'
      else IInnerK k L F m0 t (j + 1) st') st := by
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
  have hm0 : Match env rowSK st.data := by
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
      IRegsK L F t st'.data ∧ Kept m0.dmem st'.data.dmem ∧
        MemAt (spillM F m0) 0 (doneTo .krow L 0 t (j + 1) m0.dmem) st'.data.dmem := by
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
  refine walk_then hp kecIRowW hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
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

/-- **The `KECCAK` inline loops**: from `.LBB507_603`, every task's rows copied, to `.LBB507_634`. -/
theorem kin_loop (hp : Placed kecISeg k) (h : InCtxK L F m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false)
    (hd : st.data.dmem = m0.dmem) : Eventually (step1 Host.exe) (IDoneK L F m0) st := by
  refine Eventually.bind (kin_pro hp h hpc hrsp hdf hd) fun st1 h1 ↦ ?_
  by_cases h0 : L.n = 0
  · rw [ite_eq_left h0] at h1
    exact .done _ h1
  rw [ite_eq_right h0] at h1
  exact claim_loop (len := L.len) (Outer := IOuterK k L F m0) (Inner := IInnerK k L F m0)
    (Next := INextK k L F m0) (fun t _ ht st hs ↦ kin_head hp h ht hs)
    (fun t j _ ht hj st hs ↦ kin_row hp h ht hj hs) (fun t _ ht st hs ↦ kin_next hp h ht hs)
    0 (Nat.le_refl _) (by omega) st1 h1

end

section
variable [Host]

/-- **The `KECCAK` dispatch's inline path** (`PInline`, memory `d0`): with the job's layout `L` (its
environment at `F + 96`, its `n` tasks) and its invariant in memory, the tasks' ranges consecutive
and the rows apart, the frame data memory and in no row, its spill bytes none of the job's bytes, and the pool `PoolAt` with
its bytes, the workers' array and the statics in no row, the row-copy loops reach `.LBB507_634`,
where the `drain` path's join ends too: RSP `F`, the direction flag clear, the table's rows `pos 0`
to `pos n` their bytes and every other byte as before (`AppendBytes` outside no byte), data memory
kept, and the pool between two dispatches. -/
theorem kec_inline {K0 : Nat} (hcode : Placed code K0) {F it : BitVec 64} {n C : Nat} {dp : BitVec 64}
    {T : Nat} {d0 : DataMem} {L : AppendLayout} {p wp : BitVec 64} {cell : BitVec 64}
    (hc : Consecutive L.pos L.len) (hr : RowsApart .krow L.chunkPtr (L.pos L.n) cell)
    (hL : L.data = slot F 96) (hLn : L.n = n) {st : MachineState}
    (h : PInline .kec F it n C dp T d0 st) (hinv : AppendInv .krow L st.data.dmem)
    (hfm : Mapped st.data.dmem (F - 8#64) 176) (hfnw : NoWrap (F - 8#64) 176)
    (hfr : ∀ q, InRange (F - 8#64) 176 q → OffRows .krow L q)
    (hsp : ∀ q, InRange (slot F 32) 24 q → ¬ L.J .krow q)
    (hpool : PoolAt p wp T st.data.dmem)
    (hpr : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q) →
      OffRows .krow L q) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! ".LRowSetAppend_634" ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧
      AppendBytes .krow L.chunkPtr L.bytes L.pos L.n (fun _ ↦ False) st.data.dmem st'.data.dmem ∧
      Kept st.data.dmem st'.data.dmem ∧ PoolAt p wp T st'.data.dmem) st := by
  obtain ⟨hpc, -, ⟨hrsp, hdf, -⟩, hpn⟩ := h
  have hp := kecISeg_placed hcode
  have hx : InCtxK L F st.data := ⟨hc, hinv, hL, hfm, hfnw, hfr, hsp, hLn ▸ hpn⟩
  refine Eventually.mono (kin_loop hp hx (hpc.trans (hp.label (j := 0) rfl)) hrsp hdf rfl)
    fun st' ⟨hpc', hrsp', hdf', hk, hm⟩ ↦ ?_
  have hrun : ∀ q, ¬ False → st'.data.dmem.get? q =
      (tasksRun (appendTask .krow L.chunkPtr L.bytes L.pos L.len L.n) L.n st.data.dmem).get? q :=
    fun q _ ↦ by rw [hm q spillM_scratch0, doneTo_eff 0 L.n 0, appendEff, regionsEff_whole]
  have hab := appendBytes_of_tasksRun hc hr hrun
  have hag : ∀ q, OffRows .krow L q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq ↦ (hab q id).2 hq
  exact ⟨hpc', hrsp', hdf', hab, hk, PoolAt.of_agree hpool hk (fun q hq ↦ hag q (hpr q (.inl hq)))
    (fun q hq ↦ hag q (hpr q (.inr (.inl hq)))) (fun q hq ↦ hag q (hpr q (.inr (.inr hq))))⟩

end

end

end ProverX64V3Clmul.Trace.Append
