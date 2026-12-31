module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1210

/-!
# The workers' numbers at `drain`'s entries (`PoolThere.vals`, `WorkerIdsSet`)

The proposed clause of `PoolThere` asks that each started worker `i` (its handle's `Once` word `0`) holds `i` in its `WORKER_ID`.
This row checks it at the dispatcher's first `nWorkerIdStops` entries of `drain` after `execute_once`'s head, each with
`workerIdsSet_of`. The dispatcher arrives at each, so `Stop.tbs 0` is its block and `Stop.tbs i` worker `i`'s.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-- The number of `drain` entries checked. -/
def nWorkerIdStops : Nat := 24

/-- The stop of the `k`-th entry. -/
def widStop (k : Nat) : String := s!"wid_drain_{k}"

def workerIdsRow : Row where
  id := "WID"
  thm := "ProverAsm.Runtime.WorkerIdsSet at drain's entries (PoolThere.vals)"
  stops := { id := "eo_head", sym := some executeOnceSym, directive := some 244 } ::
    (List.range nWorkerIdStops).map fun k ↦
      { id := widStop (k + 1), sym := some drainSym, directive := some 0, nth := k + 1, after := some "eo_head", sameThread := true }
  premises := (List.range nWorkerIdStops).map fun k ↦
    widPremise (widStop (k + 1)) s!"+ WorkerIdsSet at drain's entry {k + 1}"

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
