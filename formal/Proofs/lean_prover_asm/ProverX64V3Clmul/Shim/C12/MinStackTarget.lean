import ProverAsm.Runtime.X64.PoolInit.MinStackLookup
import ProverAsm.Heavy

/-!
# C12.05: the lookup of `RUST_MIN_STACK`

`rustMinStackAbsent` is the corrected text: from the C library's `getenv` to std's wrapper of it, and to the first half of a turn of the loop that makes the threads.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.Pool.ParallelPoolClosure02 (code)

/-- **No example of a state inside a turn of the loop (`SpawnInv` at directive `126`) is shown.** `Runtime.Witness.C12.rustMinStackAbsent_outer` shows the premises on the host and the library together.

**C12.05: where `RUST_MIN_STACK` is not set, std's lookup of it gives "no value".** `GetenvUnsetSpec` is the premise on the C library: its `getenv` returns `0` at this name. Then std's placed wrapper of `getenv` answers "no value" with `48` more bytes of
stack, and the first half of a turn of the thread loop goes on to the call of `pthread_create`'s preparation, whether the word `MIN` is still zero or holds an earlier answer.

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** The first text states what the C library's `getenv` does, with no condition on the library. It is false of a host whose program is empty (`rustMinStackAbsent_not_provable`).

**Weaker**: that the variable is not set is a premise, no result. A process that sets it is not covered.

**Stronger**: it speaks of the prover's own code: the wrapper is placed and the turn uses its answer. The other facts of the turn (`FirstHalf`) are asked for only under the wrapper's contract, so that contract is proved here and not taken. -/
def rustMinStackAbsent : Prop :=
  ∀ [Host] {rt : Runtime} {Sc S0 kg : Nat}, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code kg →
    EnvLookup.Closure.GetenvUnsetSpec minStackKey rt S0 → S0 + 48 ≤ Sc →
    Getenv0UnsetSpec rt Sc minStackKey ∧
    ∀ {k : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat} {tbs : Nat → BitVec 64} {m : MachineData} {E : MachineState → Prop},
      (Getenv0UnsetSpec rt Sc minStackKey → FirstHalf k rt Sc σ c P tb off T m p wp E) → ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m → i + 1 < 2 ^ 64 →
      ∀ {st : MachineState}, st.pc = Host.addrOf (k + 126) → SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs st.data →
      Eventually (step1 Host.exe) (fun st' ↦ E st' ∨ Prepared k rt Sc σ c P tb off T m p wp i tbs st') st

theorem rustMinStackAbsent_holds : Deployment.C12.Target.rustMinStackAbsent := fun {_ _ _ _ _} hp hge hS ↦
  have hg := getenv0_unset hp hge hS
  ⟨hg, fun H h hs hi _ hpc hinv ↦ turn_first (H hg) h hs hi hpc hinv⟩

end

#guard_axioms rustMinStackAbsent_holds

end Deployment.C12.Target
