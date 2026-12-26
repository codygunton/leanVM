module

public import ProverAsm.Layout.X64.Build.WalkFast
public import ProverAsm.Layout.X64.Build.Walks3
public import ProverAsm.Layout.X64.Build.D4Panic

/-!
# The pad tail's dispatch (D2): its panics are unreachable

D2's walks (`walkOkD`) take a stop call as a leaf. Decision 14(c) excludes internal panics: each stop leaf must carry
the conditions of a panic the proof refutes. `panicOkD A ps` checks that each stop leaf of the walk from `A`, the
walks on from its `div`s included, carries the conditions of one of `ps` (`stopPanic`):

- from D2's cuts, none: their walks reach no stop call;
- from the pool path's head with the pool (`poolOf cP2`), to the wake loop's setup (1227) or `drain`'s call (1104),
  `slice_index_fail` at `1504`: the workers' array of the `Pool` empty (`n & n = 0`, `n` the workers' count `TOPOLOGY`
  gives, ghosts 84 and 85), false with a thread (`noWorkers_false`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **Each stop leaf of the walk from `A` carries a panic's conditions** (one of `ps`), the walks on from its `div`s
(`leafOkD`) included. -/
def panicOkD (A : Cut2) (ps : List (List (SBool × Bool))) : Bool :=
  match run code jt cutsD2 A.i A.S with
  | some lv => lv.all fun lf => stopPanic ps lf &&
      match lf.stop with
      | .stuck i => match run code jt cutsD2 (i + 1) (afterDiv2 lf.S) with
        | some lv' => lv'.all (stopPanic ps)
        | none => false
      | _ => true
  | none => false

theorem p1038_ok : panicOkD c1038 [] = true := by decide +kernel
theorem pMS_ok : panicOkD cMS [] = true := by decide +kernel
theorem pMR_ok : panicOkD cMR [] = true := by decide +kernel

/-- The pool path's walk's ends: the wake loop's setup, `drain`'s call, the stops. -/
def cutsPool2 : List Nat := [1104, 1227] ++ stopSites

/-- **The pool path of D2 from its head**, the pool ready: its one stop is the workers' array empty. -/
theorem pP2_ok : leavesOk (run code jt cutsPool2 (poolOf cP2).i (poolOf cP2).S) (stopPanic [pNoWorkers]) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
