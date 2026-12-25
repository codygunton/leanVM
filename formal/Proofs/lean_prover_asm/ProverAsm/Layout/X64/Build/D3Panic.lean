module

public import ProverAsm.Layout.X64.Build.D3Walks
public import ProverAsm.Layout.X64.Build.D4Panic

/-!
# `write_committed`'s dispatch (D3): its panics are unreachable

D3's walks (`leafD3Ok`) take a stop call as a leaf. Decision 14(c) excludes internal panics: each stop leaf must
carry the conditions of a panic the proof refutes. `panicOk3 A ps` checks that each stop leaf of the walk from `A`
carries the conditions of one of `ps` (`stopPanic`); `panicsD3` lists them per cut:

- from `cD3`, `slice_index_fail` at `7076`: the workers' array of the `Pool` empty (`n & n = 0`, `n` the workers'
  count `TOPOLOGY` gives) where the dispatch took the pool's path (`n` not below `2`), the conditions of D4's
  `pWorkers`, false (`workers_false`);
- from the other cuts, none: their walks reach no stop call.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **The panics a walk of D3 from `A` may reach**: the workers' array empty on the pool's path, from `cD3`; none
from the other cuts. -/
def panicsD3 (A : Cut2) : List (List (SBool × Bool)) := if A.i == cD3.i then [pWorkers] else []

/-- **Each stop leaf of the walk from `A` carries a panic's conditions** (one of `ps`). -/
def panicOk3 (A : Cut2) (ps : List (List (SBool × Bool))) : Bool :=
  match run code jt cutsD3 A.i A.S with
  | some lv => lv.all (stopPanic ps)
  | none => false

theorem qD3_ok : panicOk3 cD3 (panicsD3 cD3) = true := by decide +kernel
theorem qWH3_ok : panicOk3 cWH3 (panicsD3 cWH3) = true := by decide +kernel
theorem qWP3_ok : panicOk3 cWP3 (panicsD3 cWP3) = true := by decide +kernel
theorem qWF3_ok : panicOk3 cWF3 (panicsD3 cWF3) = true := by decide +kernel
theorem qS3_ok : panicOk3 cS3 (panicsD3 cS3) = true := by decide +kernel
theorem qJ3_ok : panicOk3 cJ3 (panicsD3 cJ3) = true := by decide +kernel

/-- **No panic of D3's is reached**: each of `panicsD3`'s conditions is false. -/
theorem panicsD3_false [Kraken.Labels] (A : Cut2) {env : Env} :
    ∀ p ∈ panicsD3 A, ¬ ∀ c ∈ p, c.1.eval env = c.2 := by
  intro p hp
  unfold panicsD3 at hp
  split at hp
  · rw [List.mem_singleton.mp hp]
    exact workers_false
  · cases hp

end

end ProverAsm.Layout.X64.Build
