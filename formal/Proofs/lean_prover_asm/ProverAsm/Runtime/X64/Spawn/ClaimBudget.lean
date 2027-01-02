module

public import ProverAsm.Runtime.X64.Spawn.ClaimStackOk
public import ProverAsm.Runtime.X64.Spawn.WorkerChain
public import ProverAsm.Runtime.X64.Spawn.WorkerStack
public import ProverAsm.Contract.Prove.ProveToOod
import ProverAsm.Heavy
public meta import ProverAsm.Runtime.X64.Spawn.ClaimStackData

/-!
# C12.05: the worker's stack against what `ProveLibraryDf` asks

`ProveLibraryDf.worker` asks `rt.budget + 51888 ≤ Sw` of a worker's stack for a claim. With the frames that the kernel reads from
the placed code (`ClaimStackOk`, `WorkerChain`):

- `dispatched_claims_fit`: the bound suffices for each claim that a run up to `ood_sample` can dispatch (`dispatchedClaims`,
  thirteen shims: the build's `Table::fill` claims, `transform`, the deep pass, `replicate`, `mle_eval_par`, `fill_eq_table`).
  The largest is the `KECCAK` fill claim, `51736` of frames and `51744 + budget` with a library call.
- `buildLeaves_too_small`: for `prove_balance`'s `build_leaves` claim the bound is too small, by at least `16584` bytes at every
  budget: it needs `max 68736 (68472 + budget)`. `buildLeaves_sufficient` is the bound that suffices. The claim runs after
  `ood_sample` (`prove_balance`), so `prove_to_ood` does not ask for it; a theorem over the whole prover does.
- `worker_room`: the frames of a worker's start above a claim are `thread_start`'s `80` and the `384` of the start closure's
  shim, the pool's loop and `drain` (`WorkerChain`: no other function lies between), and with the host's costs the stack to ask for
  is `stackHost_of_nominal`'s.

Named premises: `thread_start`'s `80` (std's function, which the inventory has not; read from the assembly), the functions of
`offOutside` and `outsideTable` (std's, which the inventory has not), the list `dispatchedClaims` (read from the assembly's
vtables), the host's sizes (`StackHost`). Indirect calls are not followed (`indirectSites`); the stop entries (`stopLabels`) are
not counted.
-/

namespace ProverAsm.Runtime.X64.Spawn

@[expose] public section

/-- The bound of `ProveLibraryDf.worker` is at least each dispatched claim's need. -/
theorem dispatched_fit : dispatchedClaims.all (fun c ↦ match claimTable.find? (·.1 == c) with
    | some e => e.2.2.1 ≤ 51888 && e.2.2.2.getD 0 ≤ 51888
    | none => false) = true := by heavy_decide

/-- **A run up to `ood_sample` takes no claim that `ProveLibraryDf`'s worker stack does not hold**: the stack of a worker, for
the claims that `drain` calls at the dispatch sites that the run reaches. The list of the 13 claims comes from the vtables in
the assembly (`scripts/claim-stack-gen.py`) and is not checked by the kernel. -/
theorem dispatched_claims_fit {B Sw : Nat} (h : B + 51888 ≤ Sw) :
    ∀ c ∈ dispatchedClaims, ∃ n, claimNeed c B = some n ∧ n ≤ Sw := by
  intro c hc
  have h1 := List.all_eq_true.1 dispatched_fit c hc
  unfold claimNeed
  cases hf : claimTable.find? (·.1 == c) with
  | none => simp [hf] at h1
  | some e =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨max e.2.2.1 (e.2.2.2.getD 0 + B), by simp, by omega⟩

/-- `build_leaves`' claim: its frames, from the placed code. -/
theorem buildLeaves_entry :
    claimTable.find? (·.1 == buildLeavesClaim) = some (buildLeavesClaim, 16, 68736, some 68472) := by heavy_decide

/-- **`ProveLibraryDf.worker` is too small for `build_leaves`' claim**, at every budget. -/
theorem buildLeaves_too_small (B : Nat) : ∃ n, claimNeed buildLeavesClaim B = some n ∧ B + 51888 < n := by
  unfold claimNeed
  rw [buildLeaves_entry]
  exact ⟨_, rfl, by simp; omega⟩

/-- **The bound that suffices** for it. -/
theorem buildLeaves_sufficient {B Sw : Nat} (h : max 68736 (68472 + B) ≤ Sw) :
    ∃ n, claimNeed buildLeavesClaim B = some n ∧ n ≤ Sw := by
  unfold claimNeed
  rw [buildLeaves_entry]
  exact ⟨_, rfl, by simpa using h⟩

/-- The start closure's shim, the pool's loop and `drain`: `384` bytes. -/
theorem workerChain_frames : chainTable.lookup workerShim = some 384 := by heavy_decide

/-- **A worker's room**: the claims of a run to `ood_sample` fit the stack that `ProveLibraryDf` gives a worker, and the stack to ask
of the host for it is the claim's `Sw` with `thread_start`'s `80`, the chain's `384`, the return address and the host's costs
(`stackHost_of_nominal`). -/
theorem worker_room [Host] {rt : ProverAsm.Runtime.Runtime} {S Sw So : Nat} {tb cell : BitVec 64} {off : Nat}
    (L : ProverAsm.Contract.Prove.EntryImage.ProveLibraryDf rt S Sw So tb cell off)
    {nominal guard tls desc align tramp : Nat}
    (hn : Sw + 80 + 384 + tramp + 8 + guard + tls + desc + align ≤ nominal) :
    (∀ c ∈ dispatchedClaims, ∃ n, claimNeed c rt.budget = some n ∧ n ≤ Sw) ∧
      ∃ usable, StackHost nominal guard tls desc align usable 80 ∧ Sw + 80 + 384 + tramp + 8 ≤ usable :=
  ⟨dispatched_claims_fit L.worker, Sw + 80 + 384 + tramp + 8, ⟨by omega, rfl⟩, Nat.le_refl _⟩

end

#guard_axioms dispatched_fit
#guard_axioms dispatched_claims_fit
#guard_axioms buildLeaves_entry
#guard_axioms buildLeaves_too_small
#guard_axioms buildLeaves_sufficient
#guard_axioms workerChain_frames
#guard_axioms worker_room

end ProverAsm.Runtime.X64.Spawn
