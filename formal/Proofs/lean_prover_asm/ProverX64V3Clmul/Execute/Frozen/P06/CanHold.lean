import ProverX64V3Clmul.Execute.Frozen.P06.CompletedEvents
import ProverX64V3Clmul.Execute.Frozen.P06.EventsFixed
import ProverX64V3Clmul.Execute.Frozen.P06.ExecutionSeed
import ProverX64V3Clmul.Execute.Frozen.P06.Pinned
import ProverX64V3Clmul.Execute.Frozen.P06.SeedFixed
import ProverAsm.Witness.CallerCall

/-!
# The plain hypotheses of the frozen `executionSeed` and `completedEvents` can hold together (x86-64)

**`facts_hold`**: on the model host with all pinned functions (`ColdLib.host2`) the outer premises of both texts, without `StartEntropy`, hold together with the plain hypotheses, without `h_entropy`.
So these premises do not exclude each other. **`fixedFacts_hold`**: so do the outer premises of `P06EventsFixed` and `P06SeedFixed`. The host is a model with a model library, and this says nothing of a real process.

**Not shown**: `StartEntropy`, `h_entropy` and `SetupConditions` on this host; a state that meets all premises of a clause of the two fixed texts; and for each gap, that a call has its missing fact and all other premises of the frozen clause.
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverX64V3Clmul
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

section
open ProverAsm.Witness.CallerCall ProverAsm.Witness.ColdLib
open ProverAsm.Model.End.Repr (shimShape)

/-- **The outer premises of both frozen texts but `StartEntropy`, and the plain hypotheses but `h_entropy`, hold together on one host.** -/
theorem facts_hold : ∃ (_ : Host) (rt : Runtime) (libcStack workerStack off : Nat) (tls cell : BitVec 64),
    Given pinnedFns rt libcStack workerStack tls cell off ∧ PinnedCalleePlacement pinnedFns (startCode ++ seedCode) ∧
      (∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) ∧ NoWrap (addrOf topologyLabel) 20 ∧ addrOf gPowTablesLabel ≠ 0 ∧ libcStack + 8224 ≤ workerStack ∧
      ProverAsm.Runtime.GetenvDbgProfSpec rt libcStack := by
  let _ : Host := host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨_, _, Sw, P, -⟩ := call_premises shaped_shim
  have hw : 1312 + 51888 ≤ Sw := P.worker
  have hp : ∀ f ∈ pinnedFns, ∃ k, Placed f.2 k := fun f hf ↦ (List.mem_append.1 hf).elim (P.list f) (P.more f)
  have L := P.call.loaded
  refine ⟨_, _, 1312, Sw, _, _, _, ⟨P.runtime, L.align (by decide +kernel), L.tableAt, ⟨workerCode_sub, hp⟩, ProverAsm.Witness.ColdLib.dfKept2⟩, ⟨startCode_seedCode_sub, hp⟩, fun q hq ↦ ?_, topology_wrap2,
    ProverAsm.Witness.CallHost.tables_pos windows2, by omega, P.getenv⟩
  simp only [ExecOnce.runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> exact L.align (by decide +kernel)

/-- **The outer premises of `P06EventsFixed` and of `P06SeedFixed` hold together on one host**: the library's contracts, the facts of the linked file and the stacks. -/
theorem fixedFacts_hold : ∃ (_ : Host) (rt : Runtime) (startStack libcStack workerStack off : Nat) (tls cell : BitVec 64),
    RuntimeContracts rt libcStack workerStack tls cell off ∧ ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off ∧ EventsLinked pinnedFns off ∧ SeedLinked pinnedFns ∧ SeedStacks startStack libcStack workerStack ∧
      ProverAsm.Runtime.GetenvDbgProfSpec rt libcStack := by
  let _ : Host := host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨_, _, Sw, P, -⟩ := call_premises shaped_shim
  have hw : 1312 + 51888 ≤ Sw := P.worker
  have hp : ∀ f ∈ pinnedFns, ∃ k, Placed f.2 k := fun f hf ↦ (List.mem_append.1 hf).elim (P.list f) (P.more f)
  have L := P.call.loaded
  refine ⟨_, _, 1312 + 10608 + Shim.Start.fsz, 1312, Sw, _, _, _, P.runtime, P.df, ⟨⟨List.append_subset.2 ⟨workerCode_sub, extraCode_sub⟩, hp⟩, L.align (by decide +kernel), L.tableAt, fun q hq ↦ ?_, L.loader.scratch⟩,
    ⟨⟨List.append_subset.2 ⟨List.append_subset.2 ⟨startCode_seedCode_sub, seedExtraCode_sub⟩, randomCode_sub⟩, hp⟩, ProverAsm.Witness.CallHost.tables_pos windows2⟩, ⟨Nat.le_refl _, by omega⟩, P.getenv⟩
  simp only [ExecOnce.runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> exact L.align (by decide +kernel)

end

end Frozen.P06

#guard_axioms Frozen.P06.facts_hold
#guard_axioms Frozen.P06.fixedFacts_hold
