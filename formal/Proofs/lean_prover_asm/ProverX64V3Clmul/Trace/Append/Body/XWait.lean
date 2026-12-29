module

public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend

/-!
# The `XOR` table's wait after `drain` leaves the workers' memory alone (`QuietWait`, x86-64)

The wait is 20 directives from `drain`'s return (block 57, after `.LBB507_50`'s `callq`, block 56):

- 0, 1: RAX `Pool::entry` (`256(%r13)`), RDX the closing bit `2^63`;
- 3 to 7, `.LBB507_52`: `RCX = RAX | RDX`, `lock cmpxchgq %rcx, 256(%r13)`, `jne .LBB507_52` (on failure RAX is the word read);
- 8 to 12: RAX the ticket (`bzhi` at bit 63), RCX `Pool::exited` (`384(%r13)`), `je .LBB507_55`;
- 14 to 18, `.LBB507_54`: `pause`, RCX `Pool::exited`, `jne .LBB507_54`;
- 19, `.LBB507_55`: `out`.

It holds the pool in R13 and reads no slot of its frame; its slots, kept (`Sat.slots`), are `F + 8` (`IN_TASK`'s address, read before by the window) and the
guard's word at `F + 24` (read after by the release): one `slot` for `QuietOpen` and `QuietWait`.
`QuietKit`'s check (`check .r13 [8, 24] xwaitCode 19 (start [])`) accepts it,
so `quietWait_of` gives `QuietWait`, as for `fill_eq_table`'s site (`Mle/FillTab/Quiet.lean`). Nothing here says that the wait
ends: `QuietWait.ends` is the site alone, all workers gone (`AllLeft`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Quiet
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- `drain`'s return is block 57's first directive, after block 56's five (`.LBB507_50`, two moves, `vzeroupper`, the call). -/
theorem xwait_ret : b56Offset + 5 = b57Offset := rfl

/-- The wait's directives. -/
def xwaitCode : List Directive := (code.drop b57Offset).take 20

/-- The checker's states of the wait. -/
def xwaitTable : List (Nat × AS) := table .r13 [8, 24] xwaitCode 19 (start [])

/-- What the code after the wait uses, as at the call: RSP, the pool in R13, RBP (the guard's flag). -/
def xwaitRegs : List (Reg64 × AV) := [(.rsp, .ini .rsp 0), (.r13, .ini .r13 0), (.rbp, .ini .rbp 0)]

/-- The site: its call entered at `m`, for the pool at `p`; its slot the guard's word at `F + 24` (RSP `F` after the return). -/
abbrev xwaitCtx (p : BitVec 64) (m : MachineData) : Ctx := ⟨p, m, .r13, [8, 24]⟩

end

public section

/-- **The loops are the labels of the pinned assembly.** -/
theorem xwait_labels :
    xwaitCode[3]? = some (.label ".LRowSetAppend_52") ∧ xwaitCode[14]? = some (.label ".LRowSetAppend_54") ∧
    xwaitCode[19]? = some (.label ".LRowSetAppend_55") := by
  decide +kernel

theorem xwait_check : check .r13 [8, 24] xwaitCode 19 (start []) = true := by decide +kernel

/-- At `out` the wait is over, and RSP and R13 are as at the call. -/
theorem xwait_regs : xwaitTable.all (fun x ↦ decide (x.1 ≤ 19) && (decide (x.1 ≠ 19) || (decide (x.2.ph = .waited) &&
    xwaitRegs.all fun y ↦ decide (getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem xwait_last : isInstr xwaitCode[19 - 1]? = true := by decide +kernel

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

omit [Host] in
/-- **What the site must know** (`Ctx.Ok`), from R13 the pool at the call, the `Pool`'s 640 bytes not wrapping around (`PoolAt`),
and the slots at `F + 8` (`IN_TASK`'s address) and `F + 24` (the guard) at the call: mapped, not wrapping around, apart from
`Pool::entry`. -/
theorem xwaitCtx_ok (h13 : m.regs.get64 .r13 = p) (hnw : NoWrap p 640)
    (hmap : ∀ o ∈ [8, 24], Mapped m.dmem (rspOf m + 8#64 + BitVec.ofNat 64 o) 8)
    (hsnw : ∀ o ∈ [8, 24], (rspOf m + 8#64 + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64)
    (hap : ∀ o ∈ [8, 24], Apart (p + BitVec.ofNat 64 poolEntry) 8 (rspOf m + 8#64 + BitVec.ofNat 64 o) 8) :
    (xwaitCtx p m).Ok := by
  refine ⟨h13, nofun, ?_, hsnw, hmap, hap⟩
  unfold NoWrap at hnw
  show p.toNat + (poolExited + 8) ≤ 2 ^ 64
  simp only [poolExited]
  omega

/-- **The `XOR` table's site meets `QuietWait`**: its call entered at `m` with the pool in R13; `J` its states before the call. -/
theorem xor_quiet (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (xwaitCtx p m).Ok)
    (hret : retOf m = Host.addrOf (k + b57Offset)) :
    QuietWait Host.exe p (xwaitCtx p m).Slot m J (Host.addrOf (k + b57Offset + 19))
      (Quiet.Inv (xwaitCtx p m) (k + b57Offset) xwaitTable) :=
  quietWait_of (K := xwaitCtx p m) (o := 19) (kn := []) (Frag.of_placed hp b57Offset 20) hK hJ (fun _ _ h ↦ by cases h)
    hret xwait_check

/-- **At `out`** the wait is over; RSP, R13 and RBP are as the call left them, and the guard's word as at the call. -/
theorem xor_wait_out (hp : Placed code k) {st : MachineState} (h : Quiet.Inv (xwaitCtx p m) (k + b57Offset) xwaitTable st)
    (hpc : st.pc = Host.addrOf (k + b57Offset + 19)) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .r13 = m.regs.get64 .r13 ∧
      st.data.regs.get64 .rbp = m.regs.get64 .rbp ∧ st.data.df = false ∧
      ∀ q, InRange (rspOf m + 8#64 + BitVec.ofNat 64 24) 8 q → st.data.dmem.get? q = m.dmem.get? q := by
  have hall := List.all_eq_true.mp xwait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 19) (Frag.of_placed hp b57Offset 20) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) xwait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hr : ∀ y ∈ xwaitRegs, y ∈ x.2.regs := fun y hy ↦
    getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy))
  have hreg := fun y hy ↦ hs.regs y (hr y hy)
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (AV.ini r 0).Ok (xwaitCtx p m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Ctx.ini (xwaitCtx p m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Ctx.ini, ite_eq_right hne]
  refine ⟨?_, hini nofun (hreg (.r13, .ini .r13 0) (by simp [xwaitRegs])),
    hini nofun (hreg (.rbp, .ini .rbp 0) (by simp [xwaitRegs])), hs.df, fun q hq ↦ hs.slots q ⟨24, by simp, hq⟩⟩
  · have h : st.data.regs.get64 .rsp = Ctx.ini (xwaitCtx p m) .rsp + BitVec.ofNat 64 0 :=
      hreg (.rsp, .ini .rsp 0) (by simp [xwaitRegs])
    rw [BitVec.add_zero, Ctx.ini, ite_eq_left rfl] at h
    exact h

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xwait_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xwaitCtx_ok
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xor_quiet
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xor_wait_out
