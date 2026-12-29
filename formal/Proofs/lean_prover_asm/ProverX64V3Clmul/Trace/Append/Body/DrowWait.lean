module

public import ProverX64V3Clmul.Trace.Append.Body.DrowPool
public import ProverX64V3Clmul.Trace.Append.Body.XWait

/-!
# A `.drow` table's wait after `drain` leaves the workers' memory alone (`QuietWait`, x86-64)

The wait's 19 directives from `drain`'s return (`DrowPool.waitCode`) hold the pool in R13 and read no slot of the frame; its slots
are `F + 8` and `F + 24` (`xwaitCtx`). `QuietKit`'s check accepts them (`DrowPool.Ok.waitCheck`), so `quietWait_of` gives
`QuietWait` (`drow_quiet`); `drow_wait_out`: the registers and the guard's word at the wait's end.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Quiet
open ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **`QuietWait` for the wait**, as `xor_quiet`. -/
theorem drow_quiet (hX : P.Ok) (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (xwaitCtx p m).Ok)
    (hret : retOf m = Host.addrOf (k + P.oWait)) :
    QuietWait Host.exe p (xwaitCtx p m).Slot m J (Host.addrOf (k + P.oWait + 18))
      (Quiet.Inv (xwaitCtx p m) (k + P.oWait) P.waitTable) :=
  quietWait_of (K := xwaitCtx p m) (o := 18) (kn := []) (Frag.of_placed hp P.oWait 19) hK hJ (fun _ _ h ↦ by cases h)
    hret hX.waitCheck

/-- **At `out`** the wait is over; RSP, R13 and RBP are as the call left them, and the guard's word as at the call. -/
theorem drow_wait_out (hX : P.Ok) (hp : Placed code k) {st : MachineState}
    (h : Quiet.Inv (xwaitCtx p m) (k + P.oWait) P.waitTable st)
    (hpc : st.pc = Host.addrOf (k + P.oWait + 18)) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .r13 = m.regs.get64 .r13 ∧
      st.data.regs.get64 .rbp = m.regs.get64 .rbp ∧ st.data.df = false ∧
      ∀ q, InRange (rspOf m + 8#64 + BitVec.ofNat 64 24) 8 q → st.data.dmem.get? q = m.dmem.get? q := by
  have hall := List.all_eq_true.mp hX.waitRegs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 18) (Frag.of_placed hp P.oWait 19) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) hX.waitLast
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

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_quiet
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_wait_out
