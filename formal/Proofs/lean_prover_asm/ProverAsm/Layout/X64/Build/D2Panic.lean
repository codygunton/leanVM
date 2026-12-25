module

public import ProverAsm.Layout.X64.Build.WalkFast
public import ProverAsm.Layout.X64.Build.D5Panic

/-!
# The pad tail's dispatch (D2): its panics are unreachable

D2's walks (`walkOkD`) take a stop call as a leaf. Decision 14(c) excludes internal panics: each stop leaf must carry
the conditions of a panic the proof refutes. `panicOkD A ps` checks that each stop leaf of the walk from `A`, the
walks on from its `div`s included, carries the conditions of one of `ps` (`stopPanic`); `panicsD2` lists them per
cut:

- from `c1038`, `slice_index_fail` at `1504`: the workers' array of the `Pool` empty (`n & n = 0`, `n` the workers'
  count `TOPOLOGY` gives, ghosts 84 and 85) where the dispatch took the pool's path (`n` neither below `1` nor
  `1`), the conditions of `pThreads5`, false (`threads5_false`);
- from the other cuts, none: their walks reach no stop call.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **The panics a walk of D2 from `A` may reach**, each by the conditions its leaf carries: the workers' array
empty on the pool's path, from `c1038`; none from the other cuts. -/
def panicsD2 (A : Cut2) : List (List (SBool × Bool)) := if A.i == 1038 then [pThreads5] else []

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

theorem p1038_ok : panicOkD c1038 (panicsD2 c1038) = true := by decide +kernel
theorem pMS_ok : panicOkD cMS (panicsD2 cMS) = true := by decide +kernel
theorem pMR_ok : panicOkD cMR (panicsD2 cMR) = true := by decide +kernel
theorem pS2_ok : panicOkD cS2 (panicsD2 cS2) = true := by decide +kernel
theorem pJ2_ok : panicOkD cJ2 (panicsD2 cJ2) = true := by decide +kernel
theorem pWH2_ok : panicOkD cWH2 (panicsD2 cWH2) = true := by decide +kernel
theorem pWP2_ok : panicOkD cWP2 (panicsD2 cWP2) = true := by decide +kernel
theorem pWF2_ok : panicOkD cWF2 (panicsD2 cWF2) = true := by decide +kernel

/-- **No panic of D2's is reached**: a stop leaf of a walk of D2 that `panicOkD` accepts, its conditions holding,
holds the conditions of a panic of `panicsD2`, each false. -/
theorem panicsD2_false [Kraken.Labels] (A : Cut2) {env : Env} :
    ∀ p ∈ panicsD2 A, ¬ ∀ c ∈ p, c.1.eval env = c.2 := by
  intro p hp
  unfold panicsD2 at hp
  split at hp
  · rw [List.mem_singleton.mp hp]
    exact threads5_false
  · cases hp

end

end ProverAsm.Layout.X64.Build
