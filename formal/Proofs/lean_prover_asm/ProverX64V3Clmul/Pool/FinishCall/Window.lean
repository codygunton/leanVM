module

public import ProverAsm.Runtime.OpenCheck
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun

/-!
# `finish`'s two windows from the opening to `drain`'s call: the certificates (x86-64)

From the store that opens `Pool::entry`, `segments::run` counts the generation up, wakes the parked workers and calls
`drain`. It holds the pool in RBP and has no slot of its own. The state at the wake loop's cut and the callee-saved
registers at the call are literals; `WindowCode.chk` is the shared check of them against the code.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-- **A window that the checker accepts**, from the opening store `opn` to `drain`'s call: no slot of its own, RBP the
pool and R13 (variable `33`) as at the opening. -/
structure WindowCode where
  opn : Nat
  cert : Open.Cert
  head : Open.St
  fin : Open.Vals
  rd0 : cert.rd = []
  wr0 : cert.wr = []
  chk : Open.check cert fin code head 60 opn (Open.openSt .rbp [] cert) = true
  /-- The registers at the call are values of the opening. -/
  pure : (Open.callee.all fun r ↦ (fin.regs.lookup r).any (Open.pureS [4, 5, 7])) = true
  rbp : fin.regs.lookup .rbp = some (.var 1)
  r13 : fin.regs.lookup .r13 = some (.var 33)

/-- `24 (T - 1)`. -/
def lastOff : Sym := .bin .add .W64 (.bin .mul .W64 (.var 2) (.lit 24)) (.lit 18446744073709551592)

/-- At the read of worker `t + 1`'s flag, in either window: R15 `24 t`, R14 the array, RBX `24 (T - 1)`, RBP the pool.
-/
def windowHead : Open.St where
  regs := [(.rbx, lastOff), (.rsp, .var 0), (.rbp, .var 1), (.r12, .var 32), (.r13, .var 33), (.r14, .var 3),
    (.r15, .bin .add .W64 (.bin .mul .W64 (.var 4) (.lit 24)) (.lit 0))]
  slots := []
  gen := .bin .add .W64 (.var 6) (.lit 1)
  zf := none
  started := false
  ph := .loop

/-- At `drain`'s call, in either window: RBP the pool, R12 and R13 as at the opening. -/
def windowFin : Open.Vals :=
  ⟨[], [(.rbx, lastOff), (.rbp, .var 1), (.r12, .var 32), (.r13, .var 33), (.r14, .var 3), (.r15, lastOff)]⟩

/-- The fixups' window: the opening at `3763`, `drain`'s call at `3775`, the wake loop from `4191`. -/
def fixWindow : WindowCode where
  opn := 3763
  cert := ⟨3775, 4201, [.r15], [], [], [(".LSegmentsRun_591", 3772), (".LSegmentsRun_616", 4191),
    (".LSegmentsRun_617", 4196), (".LSegmentsRun_618", 4200), (".LSegmentsRun_835", 5111)]⟩
  head := windowHead
  fin := windowFin
  rd0 := rfl
  wr0 := rfl
  chk := by decide +kernel
  pure := by decide +kernel
  rbp := by decide
  r13 := by decide

/-- The count pass's window: the opening at `3994`, `drain`'s call at `4006`, the wake loop from `4220`. -/
def cntWindow : WindowCode where
  opn := 3994
  cert := ⟨4006, 4230, [.r15], [], [], [(".LSegmentsRun_646", 4003), (".LSegmentsRun_683", 4220),
    (".LSegmentsRun_684", 4225), (".LSegmentsRun_685", 4229), (".LSegmentsRun_836", 5119)]⟩
  head := windowHead
  fin := windowFin
  rd0 := rfl
  wr0 := rfl
  chk := by decide +kernel
  pure := by decide +kernel
  rbp := by decide
  r13 := by decide

end

end ProverX64V3Clmul.Pool.FinishCall
