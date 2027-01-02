import ProverX64V3Clmul.Runtime.RefusalCause
import ProverAsm.Runtime.X64.PoolInit.SpawnSource
import ProverAsm.Heavy

/-!
# C12.18: why a thread was not made

`spawnBranchSource` is the statement that `spawnTurn_ends` proves.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit ProverX64V3Clmul.DispKit

/-- **No example of a state inside a turn of the loop (`SpawnInv` at directive `126`) is shown.** `Runtime.Witness.C12.spawnBranchSource_outer` shows the premises on the host and the library together.

**C12.18: a turn of the loop that makes the threads ends with the thread made, or at an end that names its cause on the possible runs from `s0`.** At `.L…_130` (directive `675`) a run from `s0` has a call of `pthread_create` that returned an error. At `.L…_135`
(directive `700`) it has the second call of `pthread_attr_setstacksize`, with the size rounded up to a page, that returned an error (`ThreadRefused`). The other ends are a failed allocation, a failed assertion on the thread's attributes with its refused call, used
up thread ids, an end of the new thread's start, and no memory for a destructor's record (`KnownEnd`). Or no run from `s0` comes to the end.

**The ends of a new thread's start are `Spawn.StartRefused`**, the ones its own code has: the thread could not make or set its thread-local key
(std's report of a failed `pthread_setspecific` or `pthread_key_delete`, or its message on the keys), or the process is at `abort`. The C library's
contracts of `pthread_create` and of the start (`SpawnExternal`) are taken for these ends, not for a set of the caller's choice: so a run that
stops anywhere else, outside the thread's start, does not meet the end as a start's.

**The cause is a call on a possible run from `s0` to the stop.** A trace of the program's own steps can not show it: the C library is outside the program, so such a trace stays at the entry of the call and never has its return (`not_observedGotReturn`).

**Premises.** The contracts of the C library. The answer of `sysconf`, a power of two, is one of them (`SpawnLibc`, in `SpawnExternal`).

**Not said:** that the first refusal was `EINVAL`, that the two calls have the same attributes, or what the error is. -/
def spawnBranchSource : Prop :=
  ∀ [Host] {k : Nat} {s0 : MachineState} {rt : Runtime} {tb : BitVec 64} {off Sc S0 : Nat} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat},
    LoopPlaced k → SpawnExternal rt Sc S0 off A K Sw lib ProverAsm.Runtime.Spawn.StartRefused → S0 + 400 ≤ Sc → 416 ≤ Sc →
    MallocSpec rt S0 → ReallocSpec rt S0 → MemcpySpec rt S0 → CxaThreadAtexitSpec rt S0 → CxaThreadAtexitLinked →
    (Kraken.label! ".LParallelPoolClosure02_130" = Host.addrOf (k + 675) ∧ Kraken.label! ".LParallelPoolClosure02_135" = Host.addrOf (k + 700)) ∧
      SpawnTurnOr rt Sc off k tb (OrUnmet (KnownEnd k ProverAsm.Runtime.Spawn.StartRefused s0) s0)

theorem spawnBranchSource_holds : Deployment.C12.Target.spawnBranchSource := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hp H hS hS' hmal hre hmc hcxa hln
  exact ⟨spawn_labels hp.closure, spawnTurn_ends hp H hS hS' hmal hre hmc hcxa hln⟩

end

#guard_axioms spawnBranchSource_holds

end Deployment.C12.Target
