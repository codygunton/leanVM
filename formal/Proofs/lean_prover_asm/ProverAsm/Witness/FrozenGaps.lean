import ProverX64V3Clmul.Shim.P0910.Frozen
import ProverAsm.Witness.CallPremises
import ProverAsm.Witness.ColdHost
import ProverAsm.Witness.LinkPlaced
import ProverAsm.Witness.ColdFillState

/-!
# The gaps of the frozen P.09 and P.10 on a host

Witnesses that the clauses `P09Gaps` and `P10Gaps` name (`Shim/P0910/Frozen.lean`) are not false: those that speak of the
host hold on the host of all pinned functions (`Place.All.host`), and three that speak of a state hold at a concrete state of
that host (the cold state at Prove's call `mP`, the fill's state `dC`), not at a state at 118.

- `w_code`: `RunCode` at a place of `prove_execution` (`code`);
- `w_buildLink`, `w_imageLink`: `BuildLink`, `ImageLink proveImageAll` (`buildLink`, `imageLink`);
- `w_stacks`: the build's `ColdLibsDf` with all its stacks, from the runtime's contracts (`setupMin`, `worker`, `fill*`);
- `w_powers`: `ProgramPowersAt` at the fill's state (`powers`);
- `w_image`, `w_file`: the whole image mapped off the runtime, and its bytes, at the cold state (`imageMapped`, `imageFile`).

No concrete state shows `imageOffFrame`, `record`, `objs`, `setup`, `tables`, `layout`, `threads`.
-/

namespace ProverAsm.Witness.FrozenGaps
open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open LeanVM.Protocol.Verifier
open ProverAsm.Contract.Bus.Callees (LayoutAt)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove (RunRows rowCounts)
open ProverAsm.Contract.Prove.EntryImage (ColdAt FileAt ImageLink LoaderAt PoolPlaces proveImage)
open ProverAsm.Contract.Transcript (piBytes sizesOf)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)

open ProverX64V3Clmul


open ProverAsm.Wave0.Build.Frozen
open ProverAsm.Contract.Prove.Handoff (Entry WindowAt PacketAt AllocationStop ProgramPowersAt PowersKept shape stateBase stackBase
  PacketCuts packets_run BuildStopOf)
open ProverAsm.Contract.Prove.EntryImage (BuildRest WideImage BuildLink ColdLibsDf imageList warmList callerObjs PoolStopIn proveImageAll)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)

section W
attribute [local instance] ProverAsm.Witness.Place.All.host
attribute [local instance high] instLabelsOfHost
open ProverAsm.Witness

theorem w_code : ∃ k, RunCode k :=
  ProverAsm.Contract.Prove.PlacedCode.exists_runCode CallPremises.host_side.list CallPremises.host_side.more
theorem w_buildLink : BuildLink := EntryProve.build_link CallPremises.host_side.host
theorem w_imageLink : ImageLink proveImageAll EntryProve.tbP := (EntryProve.cold_premises CallPremises.host_side.host (S := 0) (by decide)).2.1
theorem w_stacks : ColdLibsDf (pooled (ProverAsm.Runtime.LibcWitness.wrt 1088)) (1088 + 124488) 1088 (1088 + 51888) (max 1088 39656) 1088 (1088 + 8) EntryProve.tbP
    (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) :=
  have R := (CallPremises.code_side_at (B := 1088) le_rfl).runtime (1088 + 51888) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)
  ColdLibsDf.of_contracts R (.of_contracts CallPremises.host_side.df R) le_rfl le_rfl
theorem w_powers : ProgramPowersAt ColdFill.σC (ColdFill.dC Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) := by
  obtain ⟨h1, h2, -⟩ := ColdFill.tables_at CallPremises.host_side.host
  refine ⟨h1, ?_⟩
  rcases h1.2.2.2.2 with h3 | ⟨h4, -⟩
  · exact absurd (h3.2.symm.trans h2) (by decide)
  · exact h4
theorem w_image : ∀ r ∈ imageList EntryProve.tbP, Mapped (EntryProve.mP Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ ProverAsm.Runtime.LibcWitness.σ0.own q ∧ ∀ b ∈ ProverAsm.Runtime.LibcWitness.σ0.live, ¬ InRange b.1 b.2 q :=
  (EntryProve.cold_premises CallPremises.host_side.host (S := 0) (by decide)).1.image
theorem w_file : FileAt proveImageAll (EntryProve.mP Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).dmem :=
  (EntryProve.cold_premises CallPremises.host_side.host (S := 0) (by decide)).1.file
end W

end ProverAsm.Witness.FrozenGaps
