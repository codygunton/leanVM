module

public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun

/-!
# `finish`'s two dispatches leave the workers' memory alone while they wait (`QuietWait`, x86-64)

Each wait of `segments::run` is 18 directives from `drain`'s return: the loop that closes `Pool::entry`, the spin on
`Pool::exited`, and `out`, 17 directives after the return (`3776` to `3793` for the fixups, `4007` to `4024` for the
count pass). It holds the pool in RBP and reads no slot of its frame. `WaitCode` is what the shared checker says of one
wait; `fixWait` and `cntWait` are the two.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Quiet
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-- The wait after the return `ret`. -/
def waitCode (ret : Nat) : List Directive := (code.drop ret).take 18

/-- The checker's states of the wait after `ret`. -/
def waitTable (ret : Nat) : List (Nat × AS) := table .rbp [] (waitCode ret) 17 (start [])

/-- What the code after the wait uses, as at the call: RSP, the pool and the lock's flag. -/
def waitRegs : List (Reg64 × AV) := [(.rsp, .ini .rsp 0), (.rbp, .ini .rbp 0), (.r13, .ini .r13 0)]

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (p : BitVec 64) (m : MachineData) : Ctx := ⟨p, m, .rbp, []⟩

/-- **A wait that the checker accepts**, after the return `ret`, and what holds of the registers at its end. -/
structure WaitCode where
  ret : Nat
  chk : check .rbp [] (waitCode ret) 17 (start []) = true
  /-- At `out` the wait is over, and `waitRegs` are as at the call. -/
  regs : (waitTable ret).all (fun x ↦ decide (x.1 ≤ 17) && (decide (x.1 ≠ 17) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (getR x.2.regs y.1 = some y.2)))) = true
  last : isInstr (waitCode ret)[17 - 1]? = true

/-- The fixups' wait. -/
def fixWait : WaitCode where
  ret := 3776
  chk := by decide +kernel
  regs := by decide +kernel
  last := by decide +kernel

/-- The count pass's wait. -/
def cntWait : WaitCode where
  ret := 4007
  chk := by decide +kernel
  regs := by decide +kernel
  last := by decide +kernel

end

public section

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **A dispatch of `finish` meets `QuietWait`**: its call entered at `m` with the pool in RBP; `J` its states before
the call, which keep the callee-saved registers. -/
theorem WaitCode.quiet (W : WaitCode) (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (waitCtx p m).Ok)
    (hret : retOf m = Host.addrOf (k + W.ret)) :
    QuietWait Host.exe p (waitCtx p m).Slot m J (Host.addrOf (k + (W.ret + 17)))
      (Quiet.Inv (waitCtx p m) (k + W.ret) (waitTable W.ret)) := by
  have h := quietWait_of (K := waitCtx p m) (o := 17) (kn := []) (Frag.of_placed hp W.ret 18) hK hJ
    (fun _ _ h ↦ by cases h) hret W.chk
  rwa [Nat.add_assoc] at h

/-- **At `out`** the wait is over, and RSP, RBP and R13 are as the call left them. -/
theorem WaitCode.at_out (W : WaitCode) (hp : Placed code k) {st : MachineState}
    (h : Quiet.Inv (waitCtx p m) (k + W.ret) (waitTable W.ret) st) (hpc : st.pc = Host.addrOf (k + (W.ret + 17))) :
    rspOf st.data = rspOf m + 8#64 ∧ reg st.data .rbp = reg m .rbp ∧ reg st.data .r13 = reg m .r13 ∧
      st.data.df = false := by
  have hall := List.all_eq_true.mp W.regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 17) (Frag.of_placed hp W.ret 18) h
    (by rw [hpc, Nat.add_assoc])
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) W.last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hr : ∀ y ∈ waitRegs, y ∈ x.2.regs := fun y hy ↦
    getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy))
  have hreg := fun y hy ↦ hs.regs y (hr y hy)
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (AV.ini r 0).Ok (waitCtx p m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Ctx.ini (waitCtx p m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Ctx.ini, ite_eq_right hne]
  refine ⟨?_, hini nofun (hreg (.rbp, .ini .rbp 0) (by simp [waitRegs])),
    hini nofun (hreg (.r13, .ini .r13 0) (by simp [waitRegs])), hs.df⟩
  have h : st.data.regs.get64 .rsp = Ctx.ini (waitCtx p m) .rsp + BitVec.ofNat 64 0 :=
    hreg (.rsp, .ini .rsp 0) (by simp [waitRegs])
  rw [BitVec.add_zero, Ctx.ini, ite_eq_left rfl] at h
  exact h

#guard_axioms WaitCode.quiet
#guard_axioms WaitCode.at_out

end

end

end ProverX64V3Clmul.Pool.FinishCall
