module

public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Runtime.ThereOf

/-!
# The pool's environment of `segments::run` (x86-64)

`topoEnv`: the instance of `DispatchEnv` for the prover's pool. What `segments::run`'s own code reads of the pool without a dispatch is `TOPOLOGY`
(`parallel::num_threads()`), so that is all the environment holds; the pool itself is at each dispatch in `PoolSite`. `W` is what the dispatches of the
call may write, a set of addresses that the entry fixes: with a warm pool its memory, its threads' and the scratches', with a cold one the statics of
the setup too, and `IN_TASK`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (addr_of_sub')

@[expose] public section

/-- **`TOPOLOGY` with `T` threads**, none of its bytes the runtime's; the dispatches write in `W`. -/
def topoEnv [Kraken.Labels] (W : BitVec 64 → Prop) : DispatchEnv where
  Ok σ m T := TopologyAt T m.dmem ∧ ∀ q, InRange (addrOf topologyLabel) topoBytes q → ¬ σ.own q
  writes _ := W
  reads _ := InRange (addrOf topologyLabel) topoBytes
  needs _ _ := False
  fresh_ok _ := True
  one_le _ _ _ h := by
    obtain ⟨⟨_, _, -, -, -, -, h1⟩, -⟩ := h
    exact h1
  keep _ _ _ _ _ h _ _ hr _ _ ho _ := by
    refine ⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree h.1 fun i hi ↦ hr _ (inRange_ofLt hi), fun q hq hown ↦ ?_⟩
    rcases ho q hq hown with h1 | h1
    · exact h.2 q hq h1
    · obtain ⟨i, hi, rfl⟩ : ∃ i < topoBytes, q = addrOf topologyLabel + BitVec.ofNat 64 i := ⟨_, hq, (addr_of_sub' _ _).symm⟩
      have := ProverX64V3Clmul.Runtime.TopologyAt.mapped h.1 i hi
      rw [Option.isNone_iff_eq_none.1 h1] at this
      cases this
  reads_frame _ _ _ _ := Iff.rfl
  writes_frame _ _ _ _ := id
  fresh_ok_of _ _ _ _ _ _ _ _ := trivial
  needs_frame _ _ _ _ := id
  not_needs _ _ _ _ _ _ _ _ := id
  reads_own σ m T q h hq := by
    refine ⟨h.2 q hq, ?_⟩
    obtain ⟨i, hi, rfl⟩ : ∃ i < topoBytes, q = addrOf topologyLabel + BitVec.ofNat 64 i := ⟨_, hq, (addr_of_sub' _ _).symm⟩
    exact ProverX64V3Clmul.Runtime.TopologyAt.mapped h.1 i hi
  topo _ _ _ h := h.1
  topoReads _ _ _ _ _ hi := inRange_ofLt hi

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.topoEnv
