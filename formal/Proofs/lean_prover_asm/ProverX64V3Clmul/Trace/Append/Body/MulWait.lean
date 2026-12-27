module

public import ProverX64V3Clmul.Trace.Append.Body.XWait

/-!
# The `MUL` table's wait after `drain` leaves the workers' memory alone (`QuietWait`, x86-64)

The `XOR` table's wait (`XWait`) instruction for instruction, but one label fewer: 19 directives from `drain`'s return
(`mwaitOffset`, after block 185's call), its loops at `.LBB507_158` and `.LBB507_160`, `out` at `.LBB507_161`. It holds the pool
in R13 and reads no slot of its frame; its slots are `F + 8` and `F + 24` (`xwaitCtx`). `QuietKit`'s check accepts it, so
`quietWait_of` gives `QuietWait`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Quiet
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- `drain`'s return: the directive after the call (`mcert.call + 1`). -/
abbrev mwaitOffset : Nat := b185Offset + 5

/-- The `MUL` wait's directives. -/
def mwaitCode : List Directive := (code.drop mwaitOffset).take 19

/-- The checker's states of the `MUL` wait. -/
def mwaitTable : List (Nat × AS) := table .r13 [8, 24] mwaitCode 18 (start [])

end

public section

/-- **The loops are the labels of the pinned assembly.** -/
theorem mwait_labels :
    mwaitCode[2]? = some (.label ".LRowSetAppend_158") ∧ mwaitCode[13]? = some (.label ".LRowSetAppend_160") ∧
    mwaitCode[18]? = some (.label ".LRowSetAppend_161") := by
  decide +kernel

theorem mwait_check : check .r13 [8, 24] mwaitCode 18 (start []) = true := by decide +kernel

/-- At `out` the wait is over, and RSP and R13 are as at the call. -/
theorem mwait_regs : mwaitTable.all (fun x ↦ decide (x.1 ≤ 18) && (decide (x.1 ≠ 18) || (decide (x.2.ph = .waited) &&
    xwaitRegs.all fun y ↦ decide (getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem mwait_last : isInstr mwaitCode[18 - 1]? = true := by decide +kernel

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **`QuietWait` for the `MUL` wait**, as `xor_quiet`. -/
theorem mul_quiet (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (xwaitCtx p m).Ok)
    (hret : retOf m = Host.addrOf (k + mwaitOffset)) :
    QuietWait Host.exe p (xwaitCtx p m).Slot m J (Host.addrOf (k + mwaitOffset + 18))
      (Quiet.Inv (xwaitCtx p m) (k + mwaitOffset) mwaitTable) :=
  quietWait_of (K := xwaitCtx p m) (o := 18) (kn := []) (Frag.of_placed hp mwaitOffset 19) hK hJ (fun _ _ h ↦ by cases h)
    hret mwait_check

/-- **At `out`** the wait is over; RSP, R13 and RBP are as the call left them, and the guard's word as at the call. -/
theorem mul_wait_out (hp : Placed code k) {st : MachineState} (h : Quiet.Inv (xwaitCtx p m) (k + mwaitOffset) mwaitTable st)
    (hpc : st.pc = Host.addrOf (k + mwaitOffset + 18)) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .r13 = m.regs.get64 .r13 ∧
      st.data.regs.get64 .rbp = m.regs.get64 .rbp ∧ st.data.df = false ∧
      ∀ q, InRange (rspOf m + 8#64 + BitVec.ofNat 64 24) 8 q → st.data.dmem.get? q = m.dmem.get? q := by
  have hall := List.all_eq_true.mp mwait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 18) (Frag.of_placed hp mwaitOffset 19) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) mwait_last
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

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mwait_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mwait_check
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_quiet
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_wait_out
