import ProverAsm.Runtime.X64.Spawn.ClaimBudget
import ProverAsm.Heavy

/-!
# C12.05: the stack of a worker for the jobs of a run up to `ood_sample`

`claimedStackBudgetAt` is the corrected text, from `worker_room` and the checks of the frames against the placed code.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.Spawn
open ProverAsm.Contract.Prove.EntryImage (ProveLibraryDf)

/-- **C12.05: a worker's stack holds each job that a run up to `ood_sample` dispatches.** `ProveLibraryDf` gives a job `Sw` bytes. Then:

- each entry of the table of frames (`claimTable`) agrees with the pinned code of its function, or is one of those of `outsideTable`;
- each of the 13 jobs needs at most `Sw` bytes, a call of the C library within it included;
- a thread whose stack has the nominal size `nominal` has room for `Sw`, `thread_start`'s `80` bytes, the `384` of the start closure, the pool's loop and `drain`, the job's trampoline and the return address, beside the host's guard, thread-local
  storage, descriptor and alignment.

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** In the first text the budget, the four frame sizes and the stack's place are free numbers that no premise ties to the code. It is false (`claimedStackBudgetAt_not_provable`).

**Weaker**: it speaks of sizes, not of the state at a job's entry; the contract of the pool has that state. It covers the jobs of a run up to `ood_sample` only: for the later job of `build_leaves` this bound is too small (`buildLeaves_too_small`), and that job's bound is
owed with its own contract. Taken and not checked by the kernel: the list of the 13 jobs, the frames in `outsideTable` and `thread_start`'s `80` bytes (functions of std that are read from the assembly), and that an indirect call needs no more.

**Changed**: in `ProveLibraryDf`, `LibDf` asks only that `bcmp` and the two setups return with the direction flag clear. It is in the place of `DfKept`, that no step of the process sets the flag, which is false for a C library that copies backwards.

**Stronger**: the frames are those of the pinned code, checked by the kernel, and each job has a number. -/
def claimedStackBudgetAt : Prop :=
  ∀ [Host] {rt : Runtime} {S Sw So : Nat} {tb cell : BitVec 64} {off : Nat}, ProveLibraryDf rt S Sw So tb cell off →
    ∀ {nominal guard tls desc align tramp : Nat}, Sw + 80 + 384 + tramp + 8 + guard + tls + desc + align ≤ nominal →
    claimTable.all entryOkAt = true ∧ chainTable.lookup workerShim = some 384 ∧
    (∀ c ∈ dispatchedClaims, ∃ n, claimNeed c rt.budget = some n ∧ n ≤ Sw) ∧
    ∃ usable, StackHost nominal guard tls desc align usable 80 ∧ Sw + 80 + 384 + tramp + 8 ≤ usable

theorem claimedStackBudgetAt_holds : Deployment.C12.Target.claimedStackBudgetAt := fun {_ _ _ _ _ _ _ _} L {_ _ _ _ _ _} hn ↦
  ⟨claimTable_ok, workerChain_frames, worker_room L hn⟩

end

#guard_axioms claimedStackBudgetAt_holds

end Deployment.C12.Target
