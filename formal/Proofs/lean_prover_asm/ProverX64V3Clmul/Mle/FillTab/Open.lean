module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.MaskedHost
import ProverAsm.Witness.ImageSplit
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable

/-!
# `fill_eq_table`'s window from the opening to `drain`'s call: the certificate (x86-64)

Directives 189 to 201 of `fill_eq_table`, and the wake loop (298 to 310). It holds the pool in R14 and has no slot of its own.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Open
open ProverX64V3Clmul.Field.MultilinearFillEqTable (code)

@[expose] public section

def openCert : Cert := ⟨201, 310, [.rbx], [], [], [(".LMultilinearFillEqTable_62", 298), (".LMultilinearFillEqTable_63", 309),
  (".LMultilinearFillEqTable_64", 305), (".LMultilinearFillEqTable_65", 199), (".LMultilinearFillEqTable_96", 384)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def openHead : St := cutOf openCert code 60 189 (openSt .r14 [] openCert)

/-- The callee-saved registers at `drain`'s call: R14 the pool, R12 the closing bit. -/
def openFin : Vals := finalsOf openCert code 60 [] openHead

end

public section

theorem open_check : check openCert openFin code openHead 60 189 (openSt .r14 [] openCert) = true := by decide +kernel

/-- The instruction at the end of the wait, after its label (220). -/
theorem out_instr : (match code[220]?, code[221]? with | some (.label _), some (.instr _) => true | _, _ => false) = true := by decide +kernel

/-- The window does not come to the end of the wait (221): the check passes with data there. -/
theorem open_check_halt (n : Nat) : check openCert openFin (code.set 221 (dataOf n)) openHead 60 189 (openSt .r14 [] openCert) = true :=
  congrFun (show (fun n ↦ check openCert openFin (code.set 221 (dataOf n)) openHead 60 189 (openSt .r14 [] openCert)) = fun _ ↦ true from by kernel_rfl) n

theorem open_fixed : openFin.fixed openCert = true := by decide +kernel

theorem open_pool : openFin.regs.lookup .r14 = some (.var 1) := by decide +kernel

theorem open_bit : openFin.regs.lookup .r12 = some (.lit 9223372036854775808) := by decide +kernel

end

end ProverX64V3Clmul.Mle.FillTab
