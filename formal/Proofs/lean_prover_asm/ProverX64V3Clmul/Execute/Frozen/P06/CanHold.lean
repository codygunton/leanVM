import ProverX64V3Clmul.Execute.Frozen.P06.CompletedEvents
import ProverX64V3Clmul.Execute.Frozen.P06.EventsFixed
import ProverX64V3Clmul.Execute.Frozen.P06.ExecutionSeed
import ProverX64V3Clmul.Execute.Frozen.P06.SeedFixed
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Witness.CallerCall

/-!
# The plain hypotheses of the frozen `executionSeed` and `completedEvents` can hold together (x86-64)

`pinnedFns` is the list of the ingested functions of the pinned prover. It has each body that the frozen lists name (`startCode_seedCode_sub`, `workerCode_sub`), and those that they do not name
(`seedExtraCode_sub`, `extraCode_sub`).

**`facts_hold`**: on the model host with all pinned functions (`ColdLib.host2`) the outer premises of both texts, without `StartEntropy`, hold together with the plain hypotheses, without `h_entropy`.
So these premises do not exclude each other. **`fixedFacts_hold`**: so do the outer premises of `P06EventsFixed` and `P06SeedFixed`, without `EntropyReturns`. The host is a model with a model library, and this says nothing of a real process.

**Not shown**: `StartEntropy`, `h_entropy` and `EntropyReturns` on this host; a state that meets all premises of a clause of the two fixed texts; and for each gap, that a call has its missing fact and all other premises of the frozen clause.
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverX64V3Clmul
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

/-- **The ingested functions of the pinned prover**, both lists. -/
def pinnedFns : List (String × Program) := proverFunctions ++ proverFunctionsMore

/-- The body at place `j` of the directory at place `i`. -/
private theorem body_at (i j : Nat) {F : List (String × Program)} {l : String} {B : Program} (hF : proverDirs[i]? = some F) (hB : F[j]? = some (l, B)) :
    B ∈ pinnedFns.map Prod.snd :=
  List.mem_map.2 ⟨(l, B), List.mem_append_left _ (List.mem_flatten.2 ⟨F, List.mem_of_getElem? hF, List.mem_of_getElem? hB⟩), rfl⟩

/-- `std::env::var`'s body is in the second list. -/
private theorem more_mem : Runtime.EnvVarInner.code ∈ pinnedFns.map Prod.snd :=
  List.mem_map.2 ⟨(Runtime.EnvVarInner.entryLabel, _), List.mem_append_right _ (List.mem_of_getElem? (i := 6) rfl), rfl⟩

private theorem errorFormatCode_sub : errorFormatCode ⊆ pinnedFns.map Prod.snd := by
  simp only [errorFormatCode, List.cons_subset]
  exact ⟨body_at 10 26 rfl rfl, body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 46 rfl rfl, body_at 10 17 rfl rfl, body_at 10 18 rfl rfl,
    body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl, body_at 10 22 rfl rfl,
    List.nil_subset _⟩

private theorem dispatchCode_sub : dispatchCode ⊆ pinnedFns.map Prod.snd := by
  simp only [dispatchCode, List.cons_subset]
  exact ⟨body_at 8 10 rfl rfl, body_at 8 11 rfl rfl, body_at 8 12 rfl rfl, body_at 8 17 rfl rfl, body_at 8 18 rfl rfl, List.nil_subset _⟩

private theorem mergeCode_sub : mergeCode ⊆ pinnedFns.map Prod.snd := by
  simp only [mergeCode, List.append_subset, List.cons_subset]
  exact ⟨⟨body_at 2 53 rfl rfl, body_at 2 54 rfl rfl, body_at 2 52 rfl rfl, body_at 2 55 rfl rfl, body_at 2 51 rfl rfl, body_at 2 1 rfl rfl,
    body_at 2 2 rfl rfl, body_at 2 3 rfl rfl, body_at 2 4 rfl rfl, body_at 2 0 rfl rfl, body_at 2 57 rfl rfl, body_at 2 33 rfl rfl, body_at 2 70 rfl rfl,
    body_at 2 76 rfl rfl, body_at 2 12 rfl rfl, body_at 4 42 rfl rfl, body_at 4 37 rfl rfl, body_at 10 47 rfl rfl, body_at 10 13 rfl rfl,
    body_at 11 30 rfl rfl, body_at 11 0 rfl rfl, body_at 2 6 rfl rfl, List.nil_subset _⟩, errorFormatCode_sub⟩

private theorem walkCode_sub : walkCode ⊆ pinnedFns.map Prod.snd := by
  simp only [walkCode, List.append_subset, List.cons_subset]
  exact ⟨mergeCode_sub, body_at 2 38 rfl rfl, body_at 2 39 rfl rfl, body_at 2 37 rfl rfl, body_at 2 41 rfl rfl, body_at 2 44 rfl rfl, body_at 2 42 rfl rfl,
    body_at 4 27 rfl rfl, body_at 2 71 rfl rfl, body_at 2 49 rfl rfl, body_at 2 50 rfl rfl, body_at 2 72 rfl rfl, body_at 2 74 rfl rfl,
    body_at 2 75 rfl rfl, body_at 2 84 rfl rfl, body_at 2 17 rfl rfl, body_at 2 34 rfl rfl, body_at 2 47 rfl rfl, body_at 2 48 rfl rfl,
    body_at 2 43 rfl rfl, body_at 11 25 rfl rfl, body_at 11 31 rfl rfl, body_at 3 5 rfl rfl, body_at 3 3 rfl rfl, body_at 3 8 rfl rfl, List.nil_subset _⟩

/-- **The ingested functions have each body of the frozen `workerCode`.** -/
theorem workerCode_sub : workerCode ⊆ pinnedFns.map Prod.snd := by
  simp only [workerCode, List.append_subset, List.cons_subset]
  exact ⟨⟨walkCode_sub, dispatchCode_sub⟩, body_at 2 16 rfl rfl, body_at 2 68 rfl rfl, body_at 2 27 rfl rfl, body_at 2 30 rfl rfl, body_at 2 58 rfl rfl, body_at 2 40 rfl rfl,
    body_at 2 61 rfl rfl, body_at 2 62 rfl rfl, body_at 2 63 rfl rfl, body_at 2 64 rfl rfl, body_at 2 65 rfl rfl, body_at 2 66 rfl rfl, List.nil_subset _⟩

private theorem startCode_sub : startCode ⊆ pinnedFns.map Prod.snd := by
  simp only [startCode, List.cons_subset]
  exact ⟨body_at 9 6 rfl rfl, body_at 9 7 rfl rfl, body_at 9 9 rfl rfl, body_at 4 30 rfl rfl, body_at 4 29 rfl rfl, body_at 4 27 rfl rfl,
    body_at 4 32 rfl rfl, body_at 4 25 rfl rfl, body_at 4 2 rfl rfl, body_at 4 17 rfl rfl, body_at 4 20 rfl rfl, body_at 4 34 rfl rfl,
    body_at 4 37 rfl rfl, body_at 4 42 rfl rfl, body_at 10 49 rfl rfl, body_at 4 35 rfl rfl, body_at 4 38 rfl rfl, body_at 4 12 rfl rfl,
    body_at 4 4 rfl rfl, body_at 4 8 rfl rfl, body_at 4 9 rfl rfl, body_at 4 11 rfl rfl, body_at 13 3 rfl rfl, List.nil_subset _⟩

private theorem seedCode_sub : seedCode ⊆ pinnedFns.map Prod.snd := by
  simp only [seedCode, List.append_subset, List.cons_subset]
  exact ⟨⟨dispatchCode_sub, ⟨body_at 2 23 rfl rfl, body_at 2 24 rfl rfl, body_at 2 26 rfl rfl, body_at 2 13 rfl rfl, body_at 2 40 rfl rfl, body_at 2 37 rfl rfl,
    body_at 2 53 rfl rfl, body_at 2 0 rfl rfl, body_at 2 32 rfl rfl, body_at 2 76 rfl rfl, body_at 10 47 rfl rfl, body_at 10 13 rfl rfl,
    body_at 2 11 rfl rfl, body_at 2 64 rfl rfl, body_at 2 72 rfl rfl, body_at 2 2 rfl rfl, body_at 2 48 rfl rfl, body_at 2 47 rfl rfl, more_mem,
    body_at 10 29 rfl rfl, body_at 10 30 rfl rfl, body_at 4 27 rfl rfl, body_at 4 2 rfl rfl, body_at 4 38 rfl rfl, body_at 0 44 rfl rfl,
    body_at 3 5 rfl rfl, body_at 11 0 rfl rfl, body_at 11 31 rfl rfl, List.nil_subset _⟩⟩, errorFormatCode_sub⟩

/-- **The ingested functions have each body of the frozen `startCode` and `seedCode`.** -/
theorem startCode_seedCode_sub : startCode ++ seedCode ⊆ pinnedFns.map Prod.snd := List.append_subset.2 ⟨startCode_sub, seedCode_sub⟩

/-- **`h_extraBodies` is true of the pinned prover's list.** -/
theorem seedExtraCode_sub : seedExtraCode ⊆ pinnedFns.map Prod.snd := by
  simp only [seedExtraCode, List.cons_subset]
  exact ⟨body_at 3 15 rfl rfl, body_at 3 16 rfl rfl, body_at 3 17 rfl rfl, body_at 3 20 rfl rfl, body_at 4 5 rfl rfl, body_at 4 6 rfl rfl,
    body_at 4 7 rfl rfl, body_at 4 15 rfl rfl, body_at 4 19 rfl rfl, body_at 4 21 rfl rfl, body_at 4 22 rfl rfl, body_at 4 23 rfl rfl,
    body_at 4 24 rfl rfl, body_at 4 39 rfl rfl, body_at 9 2 rfl rfl, body_at 9 3 rfl rfl, body_at 9 4 rfl rfl, body_at 9 11 rfl rfl,
    body_at 9 12 rfl rfl, body_at 10 15 rfl rfl, body_at 13 16 rfl rfl, body_at 2 43 rfl rfl, body_at 3 3 rfl rfl, body_at 3 8 rfl rfl, List.nil_subset _⟩

/-- **`h_extraCode` is true of the pinned prover's list.** -/
theorem extraCode_sub : extraCode ⊆ pinnedFns.map Prod.snd := fun _ h ↦ by
  rw [pinnedFns, List.map_append]
  exact List.mem_append_left _ ((List.append_subset.1 ExecOnce.execCode_sub).2 h)

section
open ProverAsm.Witness.CallerCall ProverAsm.Witness.ColdLib
open ProverAsm.Model.End.Repr (shimShape)

attribute [-instance] ProverAsm.Witness.Commit.labels
attribute [local instance high] instLabelsOfHost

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
  refine ⟨_, _, 1312, Sw, _, _, _, ⟨P.runtime, L.align (by decide +kernel), L.tableAt, ⟨workerCode_sub, hp⟩, P.df⟩, ⟨startCode_seedCode_sub, hp⟩, fun q hq ↦ ?_, topology_wrap2,
    ProverAsm.Witness.CallHost.tables_pos windows2, by omega, P.getenv⟩
  simp only [ExecOnce.runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> exact L.align (by decide +kernel)

/-- **The outer premises of `P06EventsFixed` and of `P06SeedFixed` but `EntropyReturns` hold together on one host**: the library's contracts, the facts of the linked file and the stacks. -/
theorem fixedFacts_hold : ∃ (_ : Host) (rt : Runtime) (startStack libcStack workerStack off : Nat) (tls cell : BitVec 64),
    RuntimeContracts rt libcStack workerStack tls cell off ∧ DfKept ∧ EventsLinked pinnedFns off ∧ SeedLinked pinnedFns ∧ SeedStacks startStack libcStack workerStack ∧
      ProverAsm.Runtime.GetenvDbgProfSpec rt libcStack := by
  let _ : Host := host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨_, _, Sw, P, -⟩ := call_premises shaped_shim
  have hw : 1312 + 51888 ≤ Sw := P.worker
  have hp : ∀ f ∈ pinnedFns, ∃ k, Placed f.2 k := fun f hf ↦ (List.mem_append.1 hf).elim (P.list f) (P.more f)
  have L := P.call.loaded
  refine ⟨_, _, 1312 + 10608 + Shim.Start.fsz, 1312, Sw, _, _, _, P.runtime, P.df, ⟨⟨List.append_subset.2 ⟨workerCode_sub, extraCode_sub⟩, hp⟩, L.align (by decide +kernel), L.tableAt, fun q hq ↦ ?_, L.loader.scratch⟩,
    ⟨⟨List.append_subset.2 ⟨startCode_seedCode_sub, seedExtraCode_sub⟩, hp⟩, ProverAsm.Witness.CallHost.tables_pos windows2⟩, ⟨Nat.le_refl _, by omega⟩, P.getenv⟩
  simp only [ExecOnce.runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> exact L.align (by decide +kernel)

end

end Frozen.P06

#guard_axioms Frozen.P06.workerCode_sub
#guard_axioms Frozen.P06.startCode_seedCode_sub
#guard_axioms Frozen.P06.seedExtraCode_sub
#guard_axioms Frozen.P06.extraCode_sub
#guard_axioms Frozen.P06.facts_hold
#guard_axioms Frozen.P06.fixedFacts_hold
