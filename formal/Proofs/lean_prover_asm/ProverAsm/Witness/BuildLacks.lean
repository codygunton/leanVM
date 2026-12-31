module

public import ProverAsm.Witness.LayoutBuild
public import ProverX64V3Clmul.Shim.PoolEntry.PlacementStatement
public import ProverAsm.Contract.Prove.ProgressTaus
import ProverAsm.Heavy

/-!
# The build's precondition does not give `ProgressLacks` (x86-64)

- **`build_pre_lacks`**: the state of `Witness/LayoutBuild.lean` has the build's precondition (`BuildPre`) and the pool's placement (`PoolPlacement`), and not the first clause of `ProgressLacks` (`TablesPlaced`): its second table has no placed column. By `hLack_false`
  (`ProverX64V3Clmul/Shim/PoolEntry/Build.lean`) it is false on each host with such a state that each entry of `P05BuildProgress` has `ProgressLacks`.

**Open**: such a host. The labels of this state are a table of addresses with no code. So this is not shown on a host with the prover's code, nor is `P05` shown false. The ends for one given execution (`p05_call`, `pool_at_prove_run`) do not need it.
-/

namespace ProverAsm.Witness.LayoutBuild

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.Progress
open ProverAsm.Witness.Commit (rt scr poolLay staticsLay statics_in regionsApart_of)
open Wave0.Runtime (PoolPlacement)
open LeanVM.Protocol.Verifier (tableWidths globalColumnBases)

public section

attribute [local instance high] labelsB

private theorem dispatch_in {q : BitVec 64} (h : DispatchReads 0x4000 0x5000 1 0x6000 dmB q ∨ WorkerMem σB 0x5000 1 scr.tbs dmB q) : InRegions (poolLay ++ staticsLay 0x6000 0x1000) q := by
  rcases h with (h | h) | h
  · exact ProverAsm.Witness.Commit.inRegions_append_left (poolMemB_in h)
  · exact ProverAsm.Witness.Commit.inRegions_append_right (statics_in addr_topology addr_pool (gp := 0x1000) (by decide +kernel) h)
  · exact workerMemB_in h

/-- The pool of the state is placed as `PoolPlacement` asks. -/
theorem placementB : PoolPlacement σB 1 0x4000 0x5000 0x6000 scr dmB where
  scratch := fun q h ↦ regionsApart_of (poolLay ++ staticsLay 0x6000 0x1000) (scr.regions 1) (by decide) q (dispatch_in h)
  starts := fun h ↦ absurd h (by decide)
  tables := fun i hi q h hq ↦ by
    obtain rfl : i = 0 := by omega
    rw [addr_gpt] at hq
    refine regionsApart_of [(0x37000, 40), (0x6000, 8)] [(0x7000, 56)] (by decide) q ?_ ⟨_, List.mem_singleton_self _, hq⟩
    rcases h with h | h | ⟨h, -⟩
    · exact ⟨_, List.mem_cons_self, h⟩
    · refine ⟨_, .tail _ List.mem_cons_self, ?_⟩
      rwa [workerCellB] at h
    · exact absurd h (Nat.lt_irrefl 0)
  buffers := fun q h ↦ by
    rw [gPowBlocksB] at h
    exact ⟨fun hx ↦ regionsApart_of [(0x1000000, 8 * 2 ^ 16), (0x2000000, 8 * 2 ^ 16)] (poolLay ++ staticsLay 0x6000 0x1000) (by decide +kernel) q h (dispatch_in hx),
      regionsApart_of [(0x1000000, 8 * 2 ^ 16), (0x2000000, 8 * 2 ^ 16)] (scr.regions 1) (by decide +kernel) q h⟩

/-- The state's second table has no placed column. -/
theorem not_placedB : ¬ TablesPlaced argsB.layout := fun h ↦ by
  obtain ⟨i, hi, p, hp⟩ := h 1 (by decide)
  have key : ∀ i < tableWidths.getD 1 0, argsB.layout.placements.getD (globalColumnBases.getD 1 0 + i) none = none := by decide +kernel
  rw [key i hi] at hp
  cases hp

/-- **The build's precondition and the pool's placement do not give `ProgressLacks`.** -/
theorem build_pre_lacks : BuildPre rt stackBytes σB 1 0x4000 0x5000 0x6000 0x37000 scr proveBuildLoc argsB sB ∧ PoolPlacement σB 1 0x4000 0x5000 0x6000 scr sB.dmem ∧ ¬ TablesPlaced argsB.layout :=
  ⟨build_pre, placementB, not_placedB⟩

end

#guard_axioms build_pre_lacks

end ProverAsm.Witness.LayoutBuild
