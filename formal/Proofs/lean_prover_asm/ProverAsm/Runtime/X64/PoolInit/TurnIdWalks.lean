module

public import ProverAsm.Runtime.X64.PoolInit.TurnRun
public import ProverAsm.Runtime.X64.PoolInit.Walks
public meta import ProverAsm.Runtime.X64.PoolInit.Walks
public meta import ProverAsm.Runtime.X64.PoolInit.TurnRun

/-!
# The walks from the least stack size to `Thread::new` (x86-64)

Region `0` the closure's frame, region `1` one of std's statics:

- `wI1`: the stack size (`var 0`, in R8) kept in `MIN`, one more than its value, directives `227` to `231`;
- `wI2`: the thread's id drawn from the counter, which holds `var 0`, to `Thread::new`'s call, or to `628` if the ids are
  used up. The sequential view has no other thread between the load and the `cmpxchg`, so it succeeds;
- `s628`: the ids used up.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

/-- At `227`: region `1` is `MIN`. -/
def minS : SState := init [744, 8] [(.rsp, .ptr 0 8), (.r8, .var 0)] [(spawnMinLabel, 1)]

/-- At `231`: region `1` is the counter of the thread ids, at `var 0`. -/
def counterS : SState :=
  (init [744, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 0 248)] [(threadIdCounterLabel, 1)]).withKnownBytes 1 0 8 (.var 0)

sym_walk wI1 := run code jumpTargets [231] 227 minS
sym_walk wI2 := run code jumpTargets [628] 231 counterS
sym_walk s628 := run code jumpTargets [] 628 frameS

end

public section

theorem wI1_ok : statesOk [8] [184, 656, 664, 672] [wI1.S0] = true := by decide +kernel
theorem wI1_regs : wI1.S0.reg .rsp = some (.ptr 0 8) ∧ wI1.S0.reg .r14 = some (.ptr 0 248) ∧
    wI1.S0.reg .r8 = some (.var 0) ∧ wI1.S0.reg .r13 = some (.reg .r13) := by decide +kernel

/-- `MIN` holds one more than the stack size. -/
theorem wI1_min : ∀ j < 8, findWrite 1 (0 + j) wI1.S0.mem = some (.bin .add .W64 (.var 0) (.lit 1), j) := by decide +kernel

theorem wI2_ok : statesOk [8] [184, 656, 664, 672] [wI2.S0, wI2.S1] = true := by decide +kernel
theorem wI2_rsp : wI2.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
/-- The walk to `628` leaves the counter. -/
theorem wI2_counter : ∀ j < 8, findWrite 1 (0 + j) wI2.S0.mem = none := by decide +kernel
theorem wI2_regs : wI2.S1.reg .rsp = some (.ptr 0 0) ∧ wI2.S1.reg .rsi = some (.ptr 0 656) ∧
    wI2.S1.reg .r14 = some (.ptr 0 248) ∧
    wI2.S1.reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) := by decide +kernel
theorem wI2_size : ∀ j < 8, findWrite 0 (168 + j) wI2.S1.mem = some (.reg .r8, j) := by decide +kernel

theorem s628_ok : statesOk [] [] [s628.S0] = true := by decide +kernel
theorem s628_rsp : s628.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

end

end ProverAsm.Runtime.X64.PoolInit
