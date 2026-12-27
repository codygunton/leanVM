module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun

/-!
# The fixups' dispatch in `segments::run`: the checks of its opening and of its wait (x86-64)

`finish`'s first pass opens its dispatch at directive `3763` (`movq $0, 256(%rbp)`). From there to `drain`'s call (`3775`), with the wake
loop (`4191` to `4219`), is the window: the certificate `openCert` (`open_check`). Directives `3776` to `3793` are the wait: `drain`'s return,
the loop that closes `Pool::entry` and the spin on `Pool::exited` (`wait_check`, `fix_quiet`, `fix_out`). The site holds the pool in RBP; it has
no slot of its own in either. The closing bit is not in a register at the call: each round of the loop loads it into RDX.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-! ## The window -/

/-- The window's certificate: `drain`'s call, the read of a worker's flag, the loop's counter R15, no own slot, the labels. -/
def openCert : Open.Cert := ⟨3775, 4201, [.r15], [], [], [(".LSegmentsRun_616", 4191), (".LSegmentsRun_617", 4196),
  (".LSegmentsRun_618", 4200), (".LSegmentsRun_591", 3772), (".LSegmentsRun_835", 5111)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def openHead : Open.St := Open.cutOf openCert code 60 3763 (Open.openSt .rbp [] openCert)

/-- The callee-saved registers at `drain`'s call: RBP the pool, R12 and R13 as at the opening. -/
def openFin : Open.Vals := Open.finalsOf openCert code 60 [] openHead

/-! ## The wait -/

/-- The wait's directives. -/
def waitCode : List Directive := (code.drop 3776).take 18

/-- The checker's states of the wait: no register of known value. -/
def waitTable : List (Nat × Quiet.AS) := Quiet.table .rbp [] waitCode 17 (Quiet.start [])

/-- What the code after the wait uses, as at the call: RSP, the pool in RBP, the dispatch lock's flag in R13. -/
def waitRegs : List (Reg64 × Quiet.AV) := [(.rsp, .ini .rsp 0), (.rbp, .ini .rbp 0), (.r13, .ini .r13 0)]

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .rbp, []⟩

end

public section

theorem open_check : Open.check openCert openFin code openHead 60 3763 (Open.openSt .rbp [] openCert) = true := by decide +kernel

theorem open_fixed : openFin.fixed openCert = true := by decide +kernel

theorem open_regs : openFin.regs.lookup .rbp = some (.var 1) ∧ openFin.regs.lookup .r13 = some (.var 33) := by decide +kernel

theorem wait_check : Quiet.check .rbp [] waitCode 17 (Quiet.start []) = true := by decide +kernel

/-- At `out` the wait is over, and those registers are as at the call. -/
theorem wait_regs : waitTable.all (fun x ↦ decide (x.1 ≤ 17) && (decide (x.1 ≠ 17) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem wait_last : Quiet.isInstr waitCode[17 - 1]? = true := by decide +kernel

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in RBP; `J` its states before the call. -/
theorem fix_quiet (hp : NativeRustcX64.Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (waitCtx p m).Ok)
    (hret : retOf m = Host.addrOf (k + 3776)) :
    QuietWait Host.exe p (waitCtx p m).Slot m J (Host.addrOf (k + 3793)) (Quiet.Inv (waitCtx p m) (k + 3776) waitTable) :=
  Quiet.quietWait_of (K := waitCtx p m) (o := 17) (kn := []) (Quiet.Frag.of_placed hp 3776 18) hK hJ (fun _ _ h ↦ nomatch h) hret wait_check

/-- **At `out`** the wait is over, and RSP, RBP and R13 are as the call left them. -/
theorem fix_out (hp : NativeRustcX64.Placed code k) {st : MachineState} (h : Quiet.Inv (waitCtx p m) (k + 3776) waitTable st)
    (hpc : st.pc = Host.addrOf (k + 3793)) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .rbp = m.regs.get64 .rbp ∧ st.data.regs.get64 .r13 = m.regs.get64 .r13 ∧
      st.data.df = false := by
  have hall := List.all_eq_true.mp wait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 17) (Quiet.Frag.of_placed hp 3776 18) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) wait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hreg := fun y (hy : y ∈ waitRegs) ↦ hs.regs y (Quiet.getR_mem (of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy)))
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (Quiet.AV.ini r 0).Ok (waitCtx p m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (waitCtx p m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right hne]
  refine ⟨?_, hini nofun (hreg (.rbp, .ini .rbp 0) (by simp [waitRegs])), hini nofun (hreg (.r13, .ini .r13 0) (by simp [waitRegs])), hs.df⟩
  have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (waitCtx p m) .rsp + BitVec.ofNat 64 0 := hreg (.rsp, .ini .rsp 0) (by simp [waitRegs])
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
  exact h

end

/-- Every stop entry is a stop that the pool's contract allows a claim: `resume_unwind` is one of them. -/
theorem atStop_ok [Kraken.Labels] : StopsOk AtStop :=
  ⟨fun _ h ↦ h, .inr fun _ h ↦ ⟨resumeUnwindLabel, by decide, h⟩⟩

#guard_axioms fix_quiet
#guard_axioms fix_out

end

end ProverX64V3Clmul.Pool.FinishCall
