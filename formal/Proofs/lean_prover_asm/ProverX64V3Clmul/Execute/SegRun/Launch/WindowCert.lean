module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun

/-!
# `segments::run`'s segments' dispatch: the window's two certificates (x86-64)

- From the opening store (2054) to `drain`'s call (2065), with the wake loop (3642 to 3670): the state at the loop's cut and the
  callee-saved registers at the call are literals, and `open_check` is the check of them against the code. The pool is in RBP; no slot of
  the frame is used.
- The wait, from `drain`'s return (2066) to the release (2083, `segD`'s `un`): `wait_check`; `wait_regs`: RSP, and RBP and RBX, which the
  release and the code after it read, are as at the call.

The bridge from them to the kit's `Window` is `Runtime/DispKit`'s.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch.WindowCert

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-! ## To `drain`'s call -/

def openCert : Open.Cert := ⟨2065, 3652, [.r12], [], [], [(".LSegmentsRun_285", 2063), (".LSegmentsRun_571", 3642), (".LSegmentsRun_572", 3647),
  (".LSegmentsRun_573", 3651), (".LSegmentsRun_829", 5064)]⟩

/-- `24 (T - 1)`. -/
def lastOff : Sym := .bin .add .W64 (.bin .mul .W64 (.var 2) (.lit 24)) (.lit 18446744073709551592)

/-- At the read of worker `t + 1`'s flag: R12 `24 t`, R14 `24 (T - 1)`, R15 the array. -/
def openHead : Open.St where
  regs := [(.rbx, .var 21), (.rsp, .var 0), (.rbp, .var 1), (.r12, .bin .add .W64 (.bin .mul .W64 (.var 4) (.lit 24)) (.lit 0)),
    (.r13, .var 33), (.r14, lastOff), (.r15, .var 3)]
  slots := []
  gen := .bin .add .W64 (.var 6) (.lit 1)
  zf := none
  started := false
  ph := .loop

/-- At `drain`'s call: RBP the pool, R12 at the loop's end, RBX and R13 as at the opening. -/
def openFin : Open.Vals := ⟨[], [(.rbx, .var 21), (.rbp, .var 1), (.r12, lastOff), (.r13, .var 33), (.r14, lastOff), (.r15, .var 3)]⟩

/-! ## The wait -/

/-- The wait's directives. -/
def waitCode : List Directive := (code.drop 2066).take 18

/-- The checker's states of the wait: no register of known value at the call. -/
def waitTable : List (Nat × Quiet.AS) := Quiet.table .rbp [] waitCode 17 (Quiet.start [])

/-- What the code after the wait uses, as at the call. -/
def waitRegs : List (Reg64 × Quiet.AV) := [(.rsp, .ini .rsp 0), (.rbx, .ini .rbx 0), (.rbp, .ini .rbp 0)]

end

public section

theorem open_check : Open.check openCert openFin code openHead 60 2054 (Open.openSt .rbp [] openCert) = true := by decide +kernel

theorem open_fixed : openFin.fixed openCert = true := by decide +kernel

theorem wait_check : Quiet.check .rbp [] waitCode 17 (Quiet.start []) = true := by decide +kernel

/-- At the wait's end it is over, and those registers are as at the call. -/
theorem wait_regs : waitTable.all (fun x ↦ decide (x.1 ≤ 17) && (decide (x.1 ≠ 17) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem wait_last : Quiet.isInstr waitCode[17 - 1]? = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Launch.WindowCert
