module

public import ProverAsm.Contract.Prove.Assembly
public import ProverAsm.Contract.Prove.SetupsSet
public import ProverAsm.Contract.Prove.ReadyStateDef
import ProverAsm.Contract.Prove.EntryRest
import ProverX64V3Clmul.Execute.ExecOnce.SetupsKept
import ProverAsm.Heavy

/-!
# The pool of a later state is the pool of an earlier one (x86-64)

`ReadyState` allows any pool, or none. So a later ready state does not say by itself that its pool is the earlier one. Three places in memory name a pool: `TOPOLOGY` (the number of threads), `POOL` (its address) and the
word `Pool::workers` of its object (the address of the workers).

- **`ReadyState.pool_later`**: with two threads or more, if the three have the same bytes in a later ready state, the pool there is the same one, ready, and both setups are done;
- `ReadyState.pool_addr_later`: with the two statics alone, the number of threads and the pool's address are the same;
- `OodDoneAt.poolReady`: at 3748, the end of `ood_sample`, the pool is the one of 2656. Only the scratches' lines can differ.

**The premises are open for a run after 3748**: that the code there leaves a ready state, and that it keeps the three places. For one thread there is no pool, and nothing is said.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Statement.Commit.X64 (PoolReady Scratches)
open LeanVM.Protocol (Digest256)
open LeanVM.Parameters (K)

public section

variable [Host] {σ σ' : RtState} {T off : Nat} {pool wp cell cell' tb : BitVec 64} {sc : Scratches} {M : BitVec 64 → Prop} {d d' : DataMem}

/-- **Same statics, same pool address**: a later ready state `d'` with the bytes of `TOPOLOGY` and `POOL` of `d`, where the pool of `T` threads is at `pool`, has a pool of `T` threads at `pool`. -/
theorem ReadyState.pool_addr_later (h' : ReadyState σ' tb cell' off M d') (h : PoolReady σ T pool wp cell sc d) (hT : 2 ≤ T)
    (ht : ∀ q, InRange (addrOf topologyLabel) 24 q → d'.get? q = d.get? q) (hp : ∀ q, InRange (addrOf poolLabel) 16 q → d'.get? q = d.get? q) :
    SetupsSet d' ∧ ∃ wp' sc', sc'.tbs 0 = tb ∧ sc'.off = off ∧ PoolReady σ' T pool wp' cell' sc' d' := by
  have hu : ¬ PoolUninit d' := fun hu ↦ ready_not_uninit h hT (hu.of_same fun q hq ↦ (hp q hq).symm)
  refine ⟨h'.setupsSet hu, ?_⟩
  rcases h'.pool with h1 | ⟨T', pool', wp', sc', htb, hoff, hR, -⟩
  · exact absurd h1.once hu
  have h1 : TopologyAt T d' := ProverX64V3Clmul.Runtime.TopologyAt.of_agree h.1.1 fun i hi ↦ ht _ (inRange_offset (Nat.lt_of_lt_of_le hi (by decide)))
  obtain rfl := topology_one h1 hR.1.1
  have a := ((h.1.2.1 hT).pool.1.of_agree fun i hi ↦ hp _ (inRange_offset (by omega))).2.symm.trans (hR.1.2.1 hT).pool.1.2
  obtain rfl := BitVec.eq_of_toNat_eq a
  exact ⟨wp', sc', htb, hoff, hR⟩

/-- **The same pool later.** `d`: the pool of `T` threads at `pool`, its workers at `wp`. `h'`: a later ready state. `ht`, `hp`, `hw`: the bytes of `TOPOLOGY`, of `POOL` and of the pool's word `Pool::workers` are the same.
Then both setups are done there, and that pool is ready. -/
theorem ReadyState.pool_later (h' : ReadyState σ' tb cell' off M d') (h : PoolReady σ T pool wp cell sc d) (hT : 2 ≤ T)
    (ht : ∀ q, InRange (addrOf topologyLabel) 24 q → d'.get? q = d.get? q) (hp : ∀ q, InRange (addrOf poolLabel) 16 q → d'.get? q = d.get? q)
    (hw : ∀ q, InRange (pool + BitVec.ofNat 64 poolWorkers) 8 q → d'.get? q = d.get? q) :
    SetupsSet d' ∧ ∃ sc', sc'.tbs 0 = tb ∧ sc'.off = off ∧ PoolReady σ' T pool wp cell' sc' d' := by
  obtain ⟨hs, wp', sc', htb, hoff, hR⟩ := h'.pool_addr_later h hT ht hp
  obtain ⟨-, -, -, -, -, -, -, a, -⟩ := (h.1.2.1 hT).pool
  obtain ⟨-, -, -, -, -, -, -, b, -⟩ := (hR.1.2.1 hT).pool
  obtain rfl := BitVec.eq_of_toNat_eq ((a.of_agree fun i hi ↦ hw _ (inRange_offset hi)).2.symm.trans b.2)
  exact ⟨hs, sc', htb, hoff, hR⟩


/-- **At 3748 the pool is the one of 2656**, ready: the same number of threads, pool and workers. The scratches may have other lines. -/
theorem OodDoneAt.poolReady {rt : Runtime} {S : Nat} {iv pi : Digest256} {msg : List K} {m2 m' : MachineData}
    (h : OodDoneAt rt S σ T pool wp cell sc iv pi msg m2 m') : ∃ σe lines, PoolReady σe T pool wp cell { sc with lines := lines } m'.dmem := by
  obtain ⟨_, _, _, -, -, -, -, -, _, _, _, _, _, -, -, -, σe, lines', -, -, hD, -⟩ := h
  exact ⟨σe, lines', hD.2.2.1⟩

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.ReadyState.pool_addr_later
#guard_axioms ProverAsm.Contract.Prove.EntryImage.ReadyState.pool_later
#guard_axioms ProverAsm.Contract.Prove.EntryImage.OodDoneAt.poolReady
