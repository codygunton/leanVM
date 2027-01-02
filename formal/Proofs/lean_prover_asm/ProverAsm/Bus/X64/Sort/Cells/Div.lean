module

public import Elf.X64.Sym.Div
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics
import ProverAsm.Heavy

open Kraken.X64 (Operation)

/-!
# A division of 64 bits

`step_divq`: `div` by a register of a number of 64 bits changes RAX, RDX and the flags only.
-/

namespace ProverAsm.Bus.X64.Sort.Cells

open NativeRustcX64 NativeRustcX64.Sym

public section

variable [Host]

/-- **A division** of the 64 bits of RAX. -/
theorem step_divq {k : Nat} {r : Reg64} (hk : [divDir .W64 r].IsInfixAt Host.prog k) {d : MachineData} (h1 : d.regs.get64 .rdx = 0#64) (h2 : d.regs.get64 r ≠ 0#64) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ ∃ q rm fl, st.data = { d with regs := (d.regs.set64 .rax q).set64 .rdx rm, status := fl }) ⟨d, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  have hn : (d.regs.get64 .rax).toNat / (d.regs.get64 r).toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (d.regs.get64 .rax).isLt
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All, get_low, low_W64, h1]
  rw [ite_eq_right (by simp; exact ⟨h2, by simpa [Width.bits] using hn⟩)]
  intro st
  exact ⟨rfl, _, _, _, rfl⟩

end

#guard_axioms step_divq

end ProverAsm.Bus.X64.Sort.Cells
