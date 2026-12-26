module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate

/-!
# `replicate`'s window from the opening to `drain`'s call: the certificate (x86-64)

Directives 95 to 108 of `source::replicate`, and the wake loop (238 to 301). It holds the pool in R14 and has no slot of its own. The state at the loop's cut and the callee-saved
registers at the call are literals: `open_check` is the check of them against the code.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Open
open ProverX64V3Clmul.Ntt.SourceReplicate (code)

@[expose] public section

def openCert : Cert := ⟨108, 249, [.rbx], [], [], [(".LSourceReplicate_27", 238), (".LSourceReplicate_28", 248), (".LSourceReplicate_29", 244),
  (".LSourceReplicate_30", 105), (".LSourceReplicate_61", 302)]⟩

/-- `24 (T - 1)`. -/
def lastOff : Sym := .bin .add .W64 (.bin .mul .W64 (.var 2) (.lit 24)) (.lit 18446744073709551592)

/-- At the read of worker `t + 1`'s flag: RBX `24 t`, R13 the array, R15 `24 (T - 1)`. -/
def openHead : St where
  regs := [(.rbx, .bin .add .W64 (.bin .mul .W64 (.var 4) (.lit 24)) (.lit 0)), (.rsp, .var 0), (.rbp, .var 27), (.r12, .lit 9223372036854775808), (.r13, .var 3),
    (.r14, .var 1), (.r15, lastOff)]
  slots := []
  gen := .bin .add .W64 (.var 6) (.lit 1)
  zf := none
  started := false
  ph := .loop

/-- At `drain`'s call: RBX the dispatch lock, R12 the closing bit, R14 the pool, RBP as at the opening. -/
def openFin : Vals := ⟨[], [(.rbx, .bin .add .W64 (.var 1) (.lit 536)), (.rbp, .var 27), (.r12, .lit 9223372036854775808), (.r13, .var 3), (.r14, .var 1), (.r15, lastOff)]⟩

end

public section

theorem open_check : check openCert openFin code openHead 60 95 (openSt .r14 [] openCert) = true := by decide +kernel

theorem open_fixed : openFin.fixed openCert = true := by decide +kernel

end

end ProverX64V3Clmul.Ntt.ReplicateFn
