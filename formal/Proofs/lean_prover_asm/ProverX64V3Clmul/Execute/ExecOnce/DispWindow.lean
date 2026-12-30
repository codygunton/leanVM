module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce

/-!
# `Plan::new`'s dispatch: the window and the wait, checked (x86-64)

The pool's contract covers a dispatch from the store that opens `Pool::entry` (288) to the end of the site's wait (320). The
site holds the pool in R15 and has no slot of its own.

- The window, 288 to `drain`'s call (299) with the wake loop (418 to 447): the certificate `openCert` and its check.
- The wait, from `drain`'s return (300): the loop that closes `Pool::entry`, the spin on `Pool::exited`, and `out`, the
  release of the locks (320). `eo_quiet` is the contract's `QuietWait`; `eo_out` gives the registers at `out`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.Window

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- The window: `drain`'s call, the read of a worker's flag, the loop's register, the labels. -/
def openCert : Open.Cert := ⟨299, 430, [.rbp], [], [], [(".LExecuteExecuteOnce_45", 297), (".LExecuteExecuteOnce_69", 418),
  (".LExecuteExecuteOnce_70", 425), (".LExecuteExecuteOnce_71", 429), (".LExecuteExecuteOnce_560", 3157)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def openHead : Open.St := Open.cutOf openCert code 60 288 (Open.openSt .r15 [] openCert)

/-- The callee-saved registers at `drain`'s call. -/
def openFin : Open.Vals := Open.finalsOf openCert code 60 [] openHead

/-- The wait's directives. -/
def waitCode : List Directive := (code.drop 300).take 21

/-- The checker's states of the wait. -/
def waitTable : List (Nat × Quiet.AS) := Quiet.table .r15 [] waitCode 20 (Quiet.start [])

/-- What the code after the wait uses, as at the call. -/
def waitRegs : List (Reg64 × Quiet.AV) := [(.rsp, .ini .rsp 0), (.r15, .ini .r15 0), (.rbx, .ini .rbx 0)]

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .r15, []⟩

end

public section

theorem open_check : Open.check openCert openFin code openHead 60 288 (Open.openSt .r15 [] openCert) = true := by
  decide +kernel

theorem open_fixed : openFin.fixed openCert = true := by decide +kernel

/-- At the call R15 holds the pool. -/
theorem open_pool : openFin.regs.lookup .r15 = some (.var 1) := by decide +kernel

theorem wait_check : Quiet.check .r15 [] waitCode 20 (Quiet.start []) = true := by decide +kernel

/-- At `out` the wait is over, and `waitRegs` are as at the call. -/
theorem wait_regs : waitTable.all (fun x ↦ decide (x.1 ≤ 20) && (decide (x.1 ≠ 20) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem wait_last : Quiet.isInstr waitCode[20 - 1]? = true := by decide +kernel

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in R15; `J` its states before the call. -/
theorem eo_quiet (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (waitCtx p m).Ok)
    (hret : retOf m = Host.addrOf (k + 300)) :
    QuietWait Host.exe p (waitCtx p m).Slot m J (Host.addrOf (k + 320))
      (Quiet.Inv (waitCtx p m) (k + 300) waitTable) :=
  Quiet.quietWait_of (K := waitCtx p m) (o := 20) (kn := []) (Quiet.Frag.of_placed hp 300 21) hK hJ
    (fun _ _ h ↦ by cases h) hret wait_check

/-- **At `out`** the wait is over, and RSP, R15 and RBX are as the call left them. -/
theorem eo_out (hp : Placed code k) {st : MachineState} (h : Quiet.Inv (waitCtx p m) (k + 300) waitTable st)
    (hpc : st.pc = Host.addrOf (k + 320)) :
    rspOf st.data = rspOf m + 8#64 ∧ reg st.data .r15 = reg m .r15 ∧ reg st.data .rbx = reg m .rbx ∧
      st.data.df = false := by
  have hall := List.all_eq_true.mp wait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 20) (Quiet.Frag.of_placed hp 300 21) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) wait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hr : ∀ y ∈ waitRegs, y ∈ x.2.regs := fun y hy ↦
    Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy))
  have hreg := fun y hy ↦ hs.regs y (hr y hy)
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (Quiet.AV.ini r 0).Ok (waitCtx p m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (waitCtx p m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right hne]
  refine ⟨?_, hini nofun (hreg (.r15, .ini .r15 0) (by simp [waitRegs])),
    hini nofun (hreg (.rbx, .ini .rbx 0) (by simp [waitRegs])), hs.df⟩
  have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (waitCtx p m) .rsp + BitVec.ofNat 64 0 :=
    hreg (.rsp, .ini .rsp 0) (by simp [waitRegs])
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
  exact h

end

end

#guard_axioms open_check
#guard_axioms eo_quiet
#guard_axioms eo_out

end ProverX64V3Clmul.Execute.ExecOnce.Window
