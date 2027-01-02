import ProverAsm.Witness.ModelLibrary
import ProverX64V3Clmul.Runtime.Witness.Joint.WarmState
import ProverX64V3Clmul.Shim.PoolEntry.FirstAtProver
import ProverX64V3Clmul.Shim.ExecuteJoin.Example
import ProverAsm.Heavy

/-!
# P.05: the clauses on one execution, at states with two threads (x86-64)

The host is `hostM` (`Witness/ModelLibrary.lean`): the pinned program beside a C library that answers as its contracts say and grants each `malloc` that has room. It has `LibraryAnswers`, and the linkage table's entry of `__tls_get_addr` passes no address (`StubOff`).

**`build_first_two`**: all premises of `P05BuildProgressFirst` hold at one state at directive 118, with a ready pool of two threads, on an execution that starts there.

**What the state does not show.** It is built, not reached. The library is a model on one thread: the second thread is in the runtime's state and in the pool's memory, and no step of it is shown.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64 (PoolReady Scratches)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Shim.PoolEntry
open ProverX64V3Clmul.Shim.ExecuteJoin (hostE sameM)
open Wave0.Runtime

public section

/-- The place of `SCRATCH` in a thread's block. -/
noncomputable abbrev offF : Nat := PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel

/-- The runtime of the examples: 1712 bytes of stack for the library. -/
abbrev rtF : Runtime := wrt (400 + 1312)

/-- `WORKER_ID` of the dispatcher. -/
noncomputable abbrev cellF : BitVec 64 := tbP + @addrOf (@instLabelsOfHost hostE) workerIdDtpoffLabel

/-- **The runtime's contracts on the host**: the two setups, `drain` and `Once::call` are the pinned code. -/
theorem runtimeF : @RuntimeContracts hostE rtF rtF.budget 0x20000 tbP cellF offF :=
  @RuntimeCode.contracts hostE _ _ _ _ _ _ (codeM (rt := wrt (400 + 1312)) (current2 _) (fun _ ↦ trivial) (DrainWalk.ownFixed_witness _) (Sl := 400) (lib := 0) (Sc := 400 + 416) (by omega) (by omega) (Nat.le_refl _) (by
    unfold ProverAsm.Runtime.Spawn.StackLeft ProverAsm.Runtime.Spawn.threadStack
    decide) offF) (answersM _)

/-- The entry of `__tls_get_addr` passes no address: the library answers there in one step. -/
theorem stubF (a : Int64) : @StubOff hostE a := @Meets.plt (@Host.mask hostE (@AtBad hostE fun q ↦ q = a ∨ q = @Kraken.label! (@instLabelsOfHost hostE) drainLabel) _) _ _ _ (@Meets.mask hostE _ _ _ meetsM _)

/-- **The clause on the build, with a pool of two threads**: all its premises hold at one state. -/
theorem build_first_two : ∃ (z : BuildSizes) (Sbuild k : Nat) (σ : RtState) (p wp : BitVec 64) (sc : Scratches) (a : BuildArgs) (m : MachineData) (r : Nat → MachineState),
    @BuildMetFirst hostE rtF z 0x20000 Sbuild k tbP cellF offF σ 2 p wp sc a m r 0 ∧ @TopologyAt (@instLabelsOfHost hostE) 2 m.dmem ∧ ¬ @PoolUninit (@instLabelsOfHost hostE) m.dmem := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hl : @ProverAsm.Contract.Prove.PlacedCode.ListPlaced hostE := listM
  obtain ⟨k, hk⟩ : ∃ k, @Placed hostE ProverX64V3Clmul.Prove.CpuProveExecution.code k :=
    @PlacedLists.proveFns_of hostE (fun _ h ↦ placedM h) (ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, _) (List.mem_of_getElem? (i := 1) rfl)
  have W := (letI : Host := host2; WarmState.warm_all_two (B := 400 + 1312) (S := 400 + 1312 + 124488) (default, default) hostFacts2 ColdFill.threads2 (by decide) (by decide))
  obtain ⟨σ, m, W, W1, -⟩ := W
  obtain ⟨r, hr, h0⟩ := traceG (B := 400 + 1312) (tb := tbP) ⟨m, @Host.addrOf hostE (k + 118)⟩
  have hτ : TausFit WarmState.argsS.layout := by
    have h := W.admitted
    rw [W.layout] at h ⊢
    exact ProverAsm.Layout.X64.Build.tausFit_of_layoutOf h
  letI : Host := host2
  have hpre := And.intro W.buildPre W1
  have hP : @PoolPlacement (@instLabelsOfHost host2) _ _ _ _ _ _ _ := ⟨W.placed.scratch, W.placed.starts, W.placed.tables, W.placed.buffers⟩
  have hT := W.ready.1.1
  have hU : ¬ @PoolUninit (@instLabelsOfHost host2) m.dmem := fun hu ↦ absurd (hu.2.symm.trans (W.ready.1.2.1 (Nat.le_refl 2)).pool.2.1.2) (by decide)
  have e : @instLabelsOfHost hostE = @instLabelsOfHost host2 := labelsM
  refine ⟨_, 400 + 1312 + 124488, k, σ, _, _, _, _, m, r, @buildMetFirst_of hostE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hk runtimeF (answersM _) (fun _ _ ↦ stubF _) (by decide) (Nat.le_refl _) W.tbs W.offEq ?_ ?_ hτ hr (by rw [h0]; exact W.base) h0, ?_, ?_⟩
  · rw [e]; exact hpre
  · rw [e]; exact hP
  · rw [e]; exact hT
  · rw [e]; exact hU

end

end ProverX64V3Clmul.Runtime.Witness.Joint

#guard_axioms ProverX64V3Clmul.Runtime.Witness.Joint.build_first_two
