module

public import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public import ProverX64V3Clmul.Ntt.GatheredRun.Claims
public import ProverX64V3Clmul.Runtime.SegQuiet
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job: its claims' first boundaries

A claim's run is cut at its calls into the runtime (`LocalJob`). `Bd` states the boundaries `0`, `1` and `2`: the entry,
the return of `__tls_get_addr` (directive 20), and the return of `register` (1593) or, for a worker that has its
destructor registered, the borrow of `SCRATCH` (27). `Rest` is the caller's: the later boundaries. At all three the
window's rows and the shared bytes are as at the dispatch, and the worker's scratch is at rest.

`Site` is what the job needs of the dispatch. Its fields `tls`, `dtp` and `cxa` are for the closure's first call:
without the `tls_index` in memory that call has no precondition. `room` is the stack: 568 bytes of frames above the
runtime's budget.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- The address at offset `o` of the closure's frame, whose return address is at offset 512. -/
def fr (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 512 + BitVec.ofNat 64 o

/-- **What the job `y` needs of its dispatch `D`.** -/
structure Site [Kraken.Labels] (D : Disp) {κ : SrcKind} (y : GJob κ) : Prop where
  ok : LocalJob.EntryOk D
  entry : D.job.entry = Kraken.label! ProverX64V3Clmul.Ntt.RunClosure0.entryLabel
  data : D.job.data = y.env
  inv : y.Inv D.mem
  envNw : NoWrap y.env 32
  passNw : NoWrap y.pass 193
  bytes : ∀ q, y.R q ∨ InRange y.w y.winLen q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  tls : TlsIndexAt D.mem (addrOf scratchTlsIndexLabel)
  dtp : ScratchDtpoff D.off
  gpOk : y.gp.Ok
  winNw : y.winLen ≤ 2 ^ 64
  winOff : ∀ q, InRange y.w y.winLen q → ¬ y.R q ∧ ¬ D.Fixed q
  cxa : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0
  room : D.rt.budget + 568 ≤ D.S

/-- **The words that the prologue leaves in the frame**, by offset. -/
def proWords {κ : SrcKind} (y : GJob κ) (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m0 .rsi), (200, y.basep), (216, reg m0 .rdx), (224, y.win), (464, reg m0 .rbx), (472, reg m0 .r12),
    (480, reg m0 .r13), (488, reg m0 .r14), (496, reg m0 .r15), (504, reg m0 .rbp)]

/-- **The claim's registers and frame after the prologue**: the pass in R15, the table in R12, the words that the
claim's stage and scratch need in R13, and the frame's words. `D` gives the pass's words. -/
structure Body (D : Disp) {κ : SrcKind} (y : GJob κ) (m0 d : MachineData) : Prop where
  r15 : reg d .r15 = y.pass
  r12 : reg d .r12 = y.ntt
  r13 : reg d .r13 =
    BitVec.ofNat 64 (wordOf D.mem (off y.pass 160) 8) + BitVec.ofNat 64 (wordOf D.mem (off y.pass 168) 8)
  words : ∀ w ∈ proWords y m0, WordAt d.dmem (fr m0 w.1) 8 w.2.toNat
  ret : ∀ j < 8, d.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

/-- **What holds at each of the first boundaries** of claim `c`, entered at `m0`. -/
structure Rests [Kraken.Labels] (D : Disp) {κ : SrcKind} (y : GJob κ) (c : Claim) (m0 : MachineData)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  line : ∃ line, ScratchAt st.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line
  pre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0
  stk : rspOf m0 = D.stk c.worker
  mem : ∀ q, y.R q ∨ y.W c q → st.data.dmem.get? q = D.mem.get? q

/-- The state at boundary `1`, the return of `__tls_get_addr`. -/
structure AtTls [Host] (k : Nat) (D : Disp) {κ : SrcKind} (y : GJob κ) (c : Claim) (m0 : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 20)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  rax : reg st.data .rax = D.tbs c.worker
  body : Body D y m0 st.data

/-- The state at boundary `2`: after `register`, or at the borrow. -/
structure AtAlive [Host] (k : Nat) (D : Disp) {κ : SrcKind} (y : GJob κ) (c : Claim) (m0 : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1593) ∨ st.pc = Host.addrOf (k + 27)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  rbx : reg st.data .rbx = scratchCell (D.tbs c.worker) D.off
  cell : WordAt st.data.dmem (fr m0 152) 8 (scratchCell (D.tbs c.worker) D.off).toNat
  body : Body D y m0 st.data

/-- The state at boundary `0`, the closure's entry. -/
structure AtEntry (D : Disp) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = D.job.entry
  data : ∃ d, st.data = { m0 with dmem := d }
  same : ∀ q, scratchRet m0 D.S q → st.data.dmem.get? q = m0.dmem.get? q

/-- **The boundaries**: the first three, then the caller's `Rest`. -/
def Bd [Host] (k : Nat) (D : Disp) {κ : SrcKind} (y : GJob κ)
    (Rest : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) (c : Claim) (m0 : MachineData)
    (i : Nat) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  match i with
  | 0 => Rests D y c m0 tk st ∧ AtEntry D m0 st
  | 1 => Rests D y c m0 tk st ∧ AtTls k D y c m0 st
  | 2 => Rests D y c m0 tk st ∧ AtAlive k D y c m0 st
  | i + 3 => Rest c m0 i tk st

end

public section

/-! ## The frame's bytes -/

section
variable {m0 : MachineData}

/-- The offsets of the frame, as numbers. -/
theorem fr_toNat {N : Nat} (h0 : StackOk m0 N) (hN : 512 ≤ N) {o : Nat} (ho : o < 520) :
    (fr m0 o).toNat = (rspOf m0).toNat - 512 + o := by
  obtain ⟨h1, h2, -⟩ := h0
  have e := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 512) (by omega)
  unfold fr
  rw [BitVec.toNat_add, e, BitVec.toNat_ofNat]
  omega

theorem fr_add (m0 : MachineData) (o i : Nat) : fr m0 o + BitVec.ofNat 64 i = fr m0 (o + i) := by
  unfold fr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The return address is at offset 512. -/
theorem fr_top (m0 : MachineData) : fr m0 512 = rspOf m0 := by
  unfold fr
  exact BitVec.sub_add_cancel _ _

theorem fr_zero (m0 : MachineData) : fr m0 0 = rspOf m0 - BitVec.ofNat 64 512 := BitVec.add_zero _

/-- The frame's base is aligned as the entry's RSP. -/
theorem fr_al {m0 : MachineData} (h : (rspOf m0).toNat % 16 = 8) : (fr m0 0).toNat % 16 = 8 := by
  have := (rspOf m0).isLt
  rw [fr_zero, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The frame is on the claim's stack. -/
theorem fr_stk {N : Nat} (h0 : StackOk m0 N) (hN : 512 ≤ N) {o : Nat} (ho : o < 520) : scratchRet m0 N (fr m0 o) := by
  have e := fr_toNat h0 hN ho
  obtain ⟨h1, h2, -⟩ := h0
  have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0, e]
  omega

/-- The frame from offset 8 on is above the stack of a callee entered at offset 0. -/
theorem fr_above {N S : Nat} (h0 : StackOk m0 N) (hN : 512 ≤ N) (hS : S + 512 ≤ N) {m : MachineData}
    (hr : rspOf m = fr m0 0) {o : Nat} (ho : o < 520) : ¬ scratch m S (fr m0 o) := by
  have e := fr_toNat h0 hN ho
  have ez := fr_toNat h0 hN (o := 0) (by decide)
  obtain ⟨h1, h2, -⟩ := h0
  have e0 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 512 - S := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [hr, ez]; omega), hr, ez]
    omega
  unfold scratch
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0, e]
  omega

end

section
variable {D : Disp} {κ : SrcKind} {y : GJob κ} {m0 : MachineData}

/-- **The body's facts survive** a change that keeps its three registers and the frame from offset 8 on. -/
theorem Body.move {d d' : MachineData} (h : Body D y m0 d) (h15 : reg d' .r15 = reg d .r15)
    (h12 : reg d' .r12 = reg d .r12) (h13 : reg d' .r13 = reg d .r13)
    (hs : ∀ o, 8 ≤ o → o < 520 → ¬ (152 ≤ o ∧ o < 160) → d'.dmem.get? (fr m0 o) = d.dmem.get? (fr m0 o)) :
    Body D y m0 d' := by
  refine ⟨h15.trans h.r15, h12.trans h.r12, h13.trans h.r13, fun w hw => (h.words w hw).of_agree fun i hi => ?_,
    fun j hj => ?_⟩
  · rw [fr_add]
    simp only [proWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hs _ (by simp only; omega) (by simp only; omega) (by simp only; omega)
  · have e := hs (512 + j) (by omega) (by omega) (by omega)
    rw [← fr_add, fr_top] at e
    exact e.trans (h.ret j hj)

end

section
variable [Kraken.Labels] {D : Disp} {κ : SrcKind} {y : GJob κ} {c : Claim} {m0 : MachineData}

/-- A claim's bytes are bytes of the site. -/
theorem Site.use (h : Site D y) {q : BitVec 64} (hq : y.R q ∨ y.W c q) : ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q :=
  h.bytes q (hq.imp_right GJob.W.win)

/-- **What rests, rests** where memory keeps the scratch and the claim's bytes. -/
theorem Rests.move {tk tk' : List (BitVec 64 × Nat)} {st st' : MachineState} (h : Rests D y c m0 tk st)
    (hl : ∃ line, ScratchAt st'.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk' = lineTok line)
    (hs : ∀ q, y.R q ∨ y.W c q → st'.data.dmem.get? q = st.data.dmem.get? q) : Rests D y c m0 tk' st' :=
  ⟨hl, h.pre, h.stk, fun q hq => (hs q hq).trans (h.mem q hq)⟩

/-- `Rests` where the claim's stack, its bytes and its scratch agree. -/
theorem Rests.stable {tk : List (BitVec 64 × Nat)} {st : MachineState} {M : DataMem} (h : Rests D y c m0 tk st)
    (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hag : ∀ q, D.Local q ∨ y.R q ∨ y.W c q ∨ Scr D.tbs D.off c.worker tk q → M.get? q = st.data.dmem.get? q) :
    Rests D y c m0 tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  obtain ⟨line, hl, ht⟩ := h.line
  refine h.move ⟨line, LocalJob.scratchAt_congr hl (fun q hq => hag q (.inr (.inr (.inr (.inl hq))))) ?_, ht⟩
    fun q hq => hag q (.inr (hq.imp_right .inl))
  exact LocalJob.mapped_line (γ := ⟨D.σ, fun _ => tk, fun _ => False⟩) (w := 0) ht hm

end

section
variable [Host] {k : Nat} {D : Disp} {κ : SrcKind} {y : GJob κ}
  {Rest : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}

/-- **`LocalJob.start`**: the entry is boundary `0`. -/
theorem Bd.start {c : Claim} {m0 : MachineData} {tk : List (BitVec 64 × Nat)}
    (hp : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hstk : rspOf m0 = D.stk c.worker) (hm : ∀ q, y.R q ∨ y.W c q → m0.dmem.get? q = D.mem.get? q)
    (hl : ∃ line, ScratchAt m0.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line) :
    Bd k D y Rest c m0 0 tk ⟨m0, D.job.entry⟩ :=
  ⟨⟨hl, hp, hstk, hm⟩, rfl, ⟨_, rfl⟩, fun _ _ => rfl⟩

/-- **`LocalJob.stable`**: a boundary holds wherever its claim's own bytes, its stack and its scratch agree, if the
later ones do. -/
theorem Bd.stable (h : Site D y) (hR : ∀ c m0 i tk st M, ClaimOf D.T D.job.tasks c → Rest c m0 i tk st →
      (∀ b ∈ tk, Mapped M b.1 b.2) → KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem M →
      (∀ q, D.Local q ∨ y.R q ∨ y.W c q ∨ Scr D.tbs D.off c.worker tk q → M.get? q = st.data.dmem.get? q) →
      Rest c m0 i tk ⟨{ st.data with dmem := M }, st.pc⟩)
    {c : Claim} {m0 : MachineData} {i : Nat} {tk : List (BitVec 64 × Nat)} {st : MachineState} {M : DataMem}
    (hco : ClaimOf D.T D.job.tasks c) (hb : Bd k D y Rest c m0 i tk st) (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hk : KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem M)
    (hag : ∀ q, D.Local q ∨ y.R q ∨ y.W c q ∨ Scr D.tbs D.off c.worker tk q → M.get? q = st.data.dmem.get? q) :
    Bd k D y Rest c m0 i tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  have hN : 512 ≤ D.S := by have := h.room; omega
  -- the claim's stack is among the bytes that agree
  have hst : rspOf m0 = D.stk c.worker → ∀ q, scratchRet m0 D.S q → M.get? q = st.data.dmem.get? q := fun hs q hq =>
    hag q (.inl (LocalJob.scratch_local hs hco hq))
  match i, hb with
  | 0, ⟨r, a⟩ =>
    obtain ⟨d, hd⟩ := a.data
    refine ⟨r.stable hm hag, a.pc, ⟨M, ?_⟩, fun q hq => (hst r.stk q hq).trans (a.same q hq)⟩
    show { st.data with dmem := M } = _
    rw [hd]
  | 1, ⟨r, a⟩ =>
    exact ⟨r.stable hm hag, a.pc, a.rsp, a.df, a.rax, a.body.move rfl rfl rfl fun o _ ho _ =>
      hst r.stk _ (fr_stk r.pre.2.2.2.1 hN ho)⟩
  | 2, ⟨r, a⟩ =>
    refine ⟨r.stable hm hag, a.pc, a.rsp, a.df, a.rbx, a.cell.of_agree fun i hi => ?_, a.body.move rfl rfl rfl
      fun o _ ho _ => hst r.stk _ (fr_stk r.pre.2.2.2.1 hN ho)⟩
    rw [fr_add]
    exact hst r.stk _ (fr_stk r.pre.2.2.2.1 hN (by omega))
  | i + 3, hb => exact hR c m0 i tk st M hco hb hm hk hag

end

end

#guard_axioms Bd.stable

end ProverX64V3Clmul.Ntt.GatheredRun
