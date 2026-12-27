module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate

/-!
# `source::replicate`'s dispatch from the opening to the end of its wait: the certificates (x86-64)

The window up to `drain`'s call is directives 95 to 108 of `replicate` and the wake loop (238 to 266), checked by
`Open.check`; the site
holds the pool in R14, the dispatch lock's address in RBX and has no slot of its own. The wait is directives 109 to 127:
the loop that closes `Pool::entry`, the spin on `Pool::exited`, and the locks' release, its `out` (`QuietWait`).
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code)

@[expose] public section

def openCert : Open.Cert := ⟨108, 249, [.rbx], [], [], [(".LSourceReplicate_27", 238), (".LSourceReplicate_28", 248),
  (".LSourceReplicate_29", 244), (".LSourceReplicate_30", 105), (".LSourceReplicate_61", 302)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def openHead : Open.St := Open.cutOf openCert code 60 95 (Open.openSt .r14 [] openCert)

/-- The callee-saved registers at `drain`'s call: R14 the pool, R12 the closing bit, RBX the lock, RBP the opening's. -/
def openFin : Open.Vals := Open.finalsOf openCert code 60 [] openHead

/-- The wait's directives. -/
def waitCode : List Directive := (code.drop 109).take 19

/-- The registers of known value: R12, the closing bit. -/
def waitKn : List (Reg64 × Nat) := [(.r12, 2 ^ 63)]

/-- The checker's states of the wait. -/
def waitTable : List (Nat × Quiet.AS) := Quiet.table .r14 [] waitCode 18 (Quiet.start waitKn)

/-- What the code after the wait uses, as at the call. -/
def waitRegs : List (Reg64 × Quiet.AV) :=
    [(.rsp, .ini .rsp 0), (.r14, .ini .r14 0), (.rbx, .ini .rbx 0), (.rbp, .ini .rbp 0)]

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .r14, []⟩

end

public section

theorem open_check : Open.check openCert openFin code openHead 60 95 (Open.openSt .r14 [] openCert) = true := by
  decide +kernel

theorem open_fixed : openFin.fixed openCert = true := by decide +kernel

theorem open_pool : openFin.regs.lookup .r14 = some (.var 1) := by decide +kernel

theorem open_bit : openFin.regs.lookup .r12 = some (.lit 9223372036854775808) := by decide +kernel

theorem open_rbx : openFin.regs.lookup .rbx = some (.bin .add .W64 (.var 1) (.lit 536)) := by decide +kernel

theorem open_rbp : openFin.regs.lookup .rbp = some (.var 27) := by decide +kernel

theorem wait_check : Quiet.check .r14 [] waitCode 18 (Quiet.start waitKn) = true := by decide +kernel

/-- At `out` the wait is over, and those registers are as at the call. -/
theorem wait_regs : waitTable.all (fun x ↦ decide (x.1 ≤ 18) && (decide (x.1 ≠ 18) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem wait_last : Quiet.isInstr waitCode[18 - 1]? = true := by decide +kernel

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in R14 and the closing bit in R12; `J` its
states before the call. -/
theorem repl_quiet (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (waitCtx p m).Ok)
    (h12 : m.regs.get64 .r12 = BitVec.ofNat 64 (2 ^ 63)) (hret : retOf m = Host.addrOf (k + 109)) :
    QuietWait Host.exe p (waitCtx p m).Slot m J (Host.addrOf (k + 127))
      (Quiet.Inv (waitCtx p m) (k + 109) waitTable) := by
  refine Quiet.quietWait_of (K := waitCtx p m) (o := 18) (kn := waitKn) (Quiet.Frag.of_placed hp 109 19) hK hJ
    (fun r n h ↦ ?_) hret wait_check
  have e : waitKn.lookup r = if r = .r12 then some (2 ^ 63) else none := by cases r <;> rfl
  rw [e] at h
  split at h
  · rename_i hr
    cases h
    rw [hr]
    exact h12
  · cases h

/-- **At `out`** the wait is over, and RSP, R14, RBX and RBP are as the call left them. -/
theorem repl_out (hp : Placed code k) {st : MachineState} (h : Quiet.Inv (waitCtx p m) (k + 109) waitTable st)
    (hpc : st.pc = Host.addrOf (k + 127)) :
    rspOf st.data = rspOf m + 8#64 ∧ reg st.data .r14 = reg m .r14 ∧ reg st.data .rbx = reg m .rbx ∧
      reg st.data .rbp = reg m .rbp ∧ st.data.df = false := by
  have hall := List.all_eq_true.mp wait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 18) (Quiet.Frag.of_placed hp 109 19) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) wait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hr : ∀ y ∈ waitRegs, y ∈ x.2.regs := fun y hy ↦
    Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy))
  have hreg := fun y hy ↦ hs.regs y (hr y hy)
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (Quiet.AV.ini r 0).Ok (waitCtx p m) t st.data.dmem (st.data.regs.get64 r) →
      reg st.data r = reg m r := by
    intro r hne h
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (waitCtx p m) r + BitVec.ofNat 64 0 := h
    show st.data.regs.get64 r = _
    rw [h, BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right hne]
  refine ⟨?_, hini nofun (hreg (.r14, .ini .r14 0) (by simp [waitRegs])),
    hini nofun (hreg (.rbx, .ini .rbx 0) (by simp [waitRegs])), hini nofun
        (hreg (.rbp, .ini .rbp 0) (by simp [waitRegs])), hs.df⟩
  have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (waitCtx p m) .rsp + BitVec.ofNat 64 0 :=
    hreg (.rsp, .ini .rsp 0) (by simp [waitRegs])
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
  exact h

end

end

#guard_axioms open_check
#guard_axioms repl_quiet
#guard_axioms repl_out

end ProverX64V3Clmul.Ntt.ReplicateFn
