module

public import ProverX64V3Clmul.Runtime.DispKit.InitStep
public import ProverX64V3Clmul.Execute.ExecOnce.DispHead
public meta import ProverX64V3Clmul.Execute.ExecOnce.Disp
public meta import ProverX64V3Clmul.Runtime.DispKit.InitCall

/-!
# `execute_once` (x86-64): the walks through `POOL`'s setup

The first dispatch of a process with two threads or more finds `POOL` not initialized: at its test (259) the code calls
`OnceLock<&Pool>::initialize` (3129 to 3130, back at 3131), jumps to the lock (262) and goes on as with a pool.
`Disp.dIni`, `Disp.dIniB`: the walks from the test to the call and from its return to the lock, with their checks.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD eoI eoH eoRs lvOf pCuts stops)

set_option Elab.async false

namespace Disp

@[expose] public section

/-- The registers the walks through the setup keep: those the head's walk names. -/
def initKr : List Reg64 := [.rbx, .rbp, .r13, .r14]

/-- The cuts of the walk from `POOL`'s test to the setup's call: the slow paths but the call's
(3129), the lock (262), the wake loop's setup. -/
def iCuts : List Nat :=
  [3132, 3139, 3146, 3157, 3164, 3171, 3177, 3187, 3201, 3288, 3298, 369, 262, 418]

sym_walk dIni := run code jt iCuts 259 (onceS 2912)
sym_walk dIniB := run code jt [262] 3131 (callS 2912)

end

public section

/-- `POOL`'s test: the setup's call, or a leaf `PoolUninit` refutes. -/
theorem ok_dIni : initOk poolInitLabel initKr 3131
    (lvOf (run code jt iCuts 259 (onceS 2912))) = true := by
  rw [dIni]; decide +kernel

/-- The setup's return: the jump to the lock. -/
theorem ok_dIniB : jmpOk 262 initKr (lvOf (run code jt [262] 3131 (callS 2912))) = true := by
  rw [dIniB]; decide +kernel

theorem ok_initKr : setupKrOk eoK eoRs initKr = true := by decide

end

end Disp

end ProverX64V3Clmul.Execute.ExecOnce
