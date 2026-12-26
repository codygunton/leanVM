module

public import ProverAsm.Layout.X64.Build.D3Walks
public import ProverAsm.Layout.X64.Build.D4Panic

/-!
# `write_committed`'s dispatch (D3): its panics are unreachable

D3's walks (`leafD3Ok`) take a stop call as a leaf. Decision 14(c) excludes internal panics: each stop leaf must
carry the conditions of a panic the proof refutes (`stopPanic`):

- the walk from `cD3` reaches none (`qD3_ok`);
- the pool path from its head with the pool (`poolOf cP3`), to the wake loop's setup (2301) or `drain`'s call (1930),
  reaches `slice_index_fail` at `7076`: the workers' array of the `Pool` empty (`n & n = 0`, `n` the workers' count
  `TOPOLOGY` gives), false with a thread (`noWorkers_false`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **D3's walk from `cD3` reaches no stop.** -/
theorem qD3_ok : leavesOk (run code jt cutsD3 cD3.i cD3.S) (stopPanic []) = true := by decide +kernel

/-- The pool path's walk's ends: the wake loop's setup, `drain`'s call, the stops. -/
def cutsPool3 : List Nat := [1930, 2301] ++ stopSites

/-- **The pool path of D3 from its head**, the pool ready: its one stop is the workers' array empty. -/
theorem qP3_ok : leavesOk (run code jt cutsPool3 (poolOf cP3).i (poolOf cP3).S) (stopPanic [pNoWorkers]) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
