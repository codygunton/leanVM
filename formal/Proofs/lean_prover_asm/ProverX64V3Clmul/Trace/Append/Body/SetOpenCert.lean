module

public import ProverX64V3Clmul.Trace.Append.Body.XOpenCert
public import ProverX64V3Clmul.Trace.Append.Body.XWait

/-!
# The `SET` table's window and wait: their certificates and checks (x86-64)

The `SET` window has the `XOR` one's structure (`XOpenCert`), on `SET`'s own blocks and labels: from the opening store
`movq $0, 256(%r13)` (block 313 directive 9: one directive later than the `XOR` and `MUL` windows, as `SET`'s window loads the task
count from the frame's `F + 24` before) through the generation, `T`'s tests (`.LBB507_305`, block 368, the empty pool), the wake
loop (`.LBB507_289`, block 344; `.LBB507_290`, block 346; `.LBB507_291`, block 347) to `drain`'s call (`.LBB507_264`, block 315
directive 4). Before the call the code loads the frame's word at `F + 8` (`IN_TASK`'s address) into R12 (`movq 8(%rsp), %r12`).
The block numbers are the code's labels (`scert_labels`, `decide +kernel`).

`scert`: the certificate (own slot `F + 8` read, none written, R12 up by 24 each round); `scert_check`: `Open.check` accepts it;
`scert_fin`: at `drain`'s call R13 the pool (`var 1`), R12 the frame's word at `F + 8` (`var 108`).

The wait after `drain` (block 316, 20 directives: `.LBB507_266` at 3, `.LBB507_268` at 14, `.LBB507_269` at 19) is the `XOR`
one's (`XWait`) but for its slots: `F + 8` and the `SET` guard's word at `F + 160` (`[8, 160]`). `swait_check`: `QuietKit`'s check
accepts it; `set_quiet`: `QuietWait`; `set_wait_out`: at `out` RSP, R13, RBP as at the call, the guard's word kept.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The `SET` window's certificate**: `drain`'s call (block 315 directive 4), the read of a worker's flag (block 347 directive
1), R12 up by 24 each round, the frame's word at `F + 8` read, none written, the labels. -/
def scert : Open.Cert := ⟨b315Offset + 4, b347Offset + 1, [.r12], [8], [], [(".LRowSetAppend_305", b368Offset),
  (".LRowSetAppend_289", b344Offset), (".LRowSetAppend_290", b346Offset), (".LRowSetAppend_291", b347Offset),
  (".LRowSetAppend_264", b315Offset)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def shead : Open.St := Open.cutOf scert code 60 (b313Offset + 9) (Open.openSt .r13 [] scert)

/-- The callee-saved registers at `drain`'s call. -/
def sfin : Open.Vals := Open.finalsOf scert code 60 [] shead

/-- The wait's directives, from `drain`'s return (block 316). -/
def swaitCode : List Directive := (code.drop b316Offset).take 20

/-- The checker's states of the wait. -/
def swaitTable : List (Nat × Quiet.AS) := Quiet.table .r13 [8, 160] swaitCode 19 (Quiet.start [])

/-- What the code after the wait uses, as at the call: RSP, the pool in R13, RBP (the guard's flag). -/
def swaitRegs : List (Reg64 × Quiet.AV) := [(.rsp, .ini .rsp 0), (.r13, .ini .r13 0), (.rbp, .ini .rbp 0)]

/-- The site: its call entered at `m`, for the pool at `p`; its slots `F + 8` and the guard's word at `F + 160`. -/
abbrev swaitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .r13, [8, 160]⟩

end

public section

/-- The certificate's labels are the code's. -/
theorem scert_labels :
    Execute.RowSetAppend.code[b344Offset]? = some (.label ".LRowSetAppend_289") ∧
    Execute.RowSetAppend.code[b346Offset]? = some (.label ".LRowSetAppend_290") ∧
    Execute.RowSetAppend.code[b347Offset]? = some (.label ".LRowSetAppend_291") ∧
    Execute.RowSetAppend.code[b368Offset]? = some (.label ".LRowSetAppend_305") ∧
    Execute.RowSetAppend.code[b315Offset]? = some (.label ".LRowSetAppend_264") := by
  decide +kernel

/-- **The check accepts the `SET` window.** -/
theorem scert_check : Open.check scert sfin code shead 60 (b313Offset + 9) (Open.openSt .r13 [] scert) = true := by
  decide +kernel

theorem scert_fixed : sfin.fixed scert = true := by decide +kernel

/-- At `drain`'s call: R13 the pool, R12 the frame's word at `F + 8`. -/
theorem scert_fin : sfin.regs.lookup .r13 = some (.var 1) ∧ sfin.regs.lookup .r12 = some (.var 108) := by decide +kernel

/-- Its slots are in the frame. -/
theorem scert_bound : ∀ off ∈ scert.rd ++ scert.wr, off + 8 ≤ 168 := by decide

/-- `drain`'s return is block 316's first directive. -/
theorem swait_ret : b315Offset + 5 = b316Offset := rfl

/-- **The wait's loops are the labels of the pinned assembly.** -/
theorem swait_labels :
    swaitCode[3]? = some (.label ".LRowSetAppend_266") ∧ swaitCode[14]? = some (.label ".LRowSetAppend_268") ∧
    swaitCode[19]? = some (.label ".LRowSetAppend_269") := by
  decide +kernel

theorem swait_check : Quiet.check .r13 [8, 160] swaitCode 19 (Quiet.start []) = true := by decide +kernel

/-- At `out` the wait is over, and RSP and R13 are as at the call. -/
theorem swait_regs : swaitTable.all (fun x ↦ decide (x.1 ≤ 19) && (decide (x.1 ≠ 19) || (decide (x.2.ph = .waited) &&
    swaitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem swait_last : Quiet.isInstr swaitCode[19 - 1]? = true := by decide +kernel

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

omit [Host] in
/-- **What the wait's site must know** (`Ctx.Ok`): R13 the pool at the call, the `Pool`'s 640 bytes not wrapping around, the
slots at `F + 8` and `F + 160` at the call mapped, not wrapping around, apart from `Pool::entry`. -/
theorem swaitCtx_ok (h13 : m.regs.get64 .r13 = p) (hnw : NoWrap p 640)
    (hmap : ∀ o ∈ [8, 160], Mapped m.dmem (rspOf m + 8#64 + BitVec.ofNat 64 o) 8)
    (hsnw : ∀ o ∈ [8, 160], (rspOf m + 8#64 + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64)
    (hap : ∀ o ∈ [8, 160], Apart (p + BitVec.ofNat 64 poolEntry) 8 (rspOf m + 8#64 + BitVec.ofNat 64 o) 8) :
    (swaitCtx p m).Ok := by
  refine ⟨h13, nofun, ?_, hsnw, hmap, hap⟩
  unfold NoWrap at hnw
  show p.toNat + (poolExited + 8) ≤ 2 ^ 64
  simp only [poolExited]
  omega

/-- **The `SET` table's site meets `QuietWait`**: its call entered at `m` with the pool in R13; `J` its states before the call. -/
theorem set_quiet (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (swaitCtx p m).Ok)
    (hret : retOf m = Host.addrOf (k + b316Offset)) :
    QuietWait Host.exe p (swaitCtx p m).Slot m J (Host.addrOf (k + b316Offset + 19))
      (Quiet.Inv (swaitCtx p m) (k + b316Offset) swaitTable) :=
  Quiet.quietWait_of (K := swaitCtx p m) (o := 19) (kn := []) (Quiet.Frag.of_placed hp b316Offset 20) hK hJ
    (fun _ _ h ↦ by cases h) hret swait_check

/-- **At `out`** the wait is over; RSP, R13 and RBP are as the call left them, and the guard's word at `F + 160` as at the call. -/
theorem set_wait_out (hp : Placed code k) {st : MachineState}
    (h : Quiet.Inv (swaitCtx p m) (k + b316Offset) swaitTable st) (hpc : st.pc = Host.addrOf (k + b316Offset + 19)) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .r13 = m.regs.get64 .r13 ∧
      st.data.regs.get64 .rbp = m.regs.get64 .rbp ∧ st.data.df = false ∧
      ∀ q, InRange (rspOf m + 8#64 + BitVec.ofNat 64 160) 8 q → st.data.dmem.get? q = m.dmem.get? q := by
  have hall := List.all_eq_true.mp swait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 19) (Quiet.Frag.of_placed hp b316Offset 20) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) swait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hr : ∀ y ∈ swaitRegs, y ∈ x.2.regs := fun y hy ↦
    Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy))
  have hreg := fun y hy ↦ hs.regs y (hr y hy)
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (Quiet.AV.ini r 0).Ok (swaitCtx p m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (swaitCtx p m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right hne]
  refine ⟨?_, hini nofun (hreg (.r13, .ini .r13 0) (by simp [swaitRegs])),
    hini nofun (hreg (.rbp, .ini .rbp 0) (by simp [swaitRegs])), hs.df, fun q hq ↦ hs.slots q ⟨160, by simp, hq⟩⟩
  · have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (swaitCtx p m) .rsp + BitVec.ofNat 64 0 :=
      hreg (.rsp, .ini .rsp 0) (by simp [swaitRegs])
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
    exact h

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.scert_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.scert_check
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.scert_fixed
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.scert_fin
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.swait_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.swait_check
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.swaitCtx_ok
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_quiet
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_wait_out
