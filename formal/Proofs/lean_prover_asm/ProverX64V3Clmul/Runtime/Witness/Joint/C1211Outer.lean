import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverX64V3Clmul.Runtime.Witness.Joint.RowsOnce
import ProverX64V3Clmul.Shim.C12.PublishedOpeningSitesTarget

/-!
# C12.11: the outer premises of its 23 clauses hold together on the joint host

`Deployment.C12.Target.publishedDispatchOpening` is a conjunction of 23 clauses, each the statement of a real site's
opening theorem. A clause's premises are of two kinds: its site's state at the opening (the caller's frame, the pool
at the publication, the job's words), and the premises that do not depend on that state: placed code, the runtime's
and the pool's contracts, stack bounds and the two facts of the linked image. `c1211_outer` shows the second kind for
all 23 clauses at once on `hostS`, for the runtime `wrt 64`:

- the 16 placements the clauses name (`RowsDisp`/`Transform`: `AdditiveNttF64Rows`, `AdditiveNttF64Transform`; the
  eleven `Trace.Append.Body` clauses: `RowSetAppend`; `ReplicateFn`: `SourceReplicate` and its closure; `FillTab`:
  `MultilinearFillEqTable` and its closure; `EvalPar`: `MultilinearMleEvalPar`; `SiteG`: `SegmentsRun`; `D1`:
  `CpuProveExecution` and `g_powers`' trampoline; `Grind`: `grind`, its closure, `first_nonce`; the three `KeccakGkr`
  clauses: `OpenOpen`, `WitnessProve`). `FnSite.disp_run` and `DispSite.disp_run` place a site's own code `C.code`;
  their outer premise is the placement of the function of that site, which is one of these or another placed function.
- the library contracts, each at a stack the clause can take: `FreeSpec` and `DrainSpecMachine` (`FillTab`: drain at 64
  bytes, `free` at 192), `MleDrain` at 216 and `free` at 344 (`EvalPar`), `TaskDrains` at `replStack 64` (`ReplicateFn`),
  `DrainSpecMachine` at 64 (`D1`) and at `144 + grindClaimStack` (`Grind`), with each clause's numeric bounds
  (`24 ≤ Sd`, `40 ≤ Sd`, `Sd + drainFrame ≤ Sc`, `rt.budget ≤ …`);
- `StaticsGot` and `IN_TASK` outside `ThreadRo` (`Grind`).

Left to the site's state, not shown here: the clauses' stack bounds against the caller's stack (`c.S`, `X.S`, `C.S`), and
the site parameters' code checks (`X.Ok`, `P.Ok`, `C.Ok`), which hold of each real site by its own module.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Statement.TranscriptTier

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- `f` is in the list `l`: by its position. -/
local macro "mem_tac" : tactic => `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

theorem placed_rows : ∃ k, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code k :=
  placedS (f := Place.Ntt1.fAdditiveNttF64Rows) (Place.Lists.in_Ntt1 (by mem_tac)) (by decide +kernel)

theorem placed_append : ∃ k, Placed ProverX64V3Clmul.Execute.RowSetAppend.code k :=
  placedS (f := Place.Execute3.fRowSetAppend) (Place.Lists.in_Execute3 (by mem_tac)) (by decide +kernel)

theorem placed_segments : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsRun.code k :=
  placedS (f := Place.Execute4.fSegmentsRun) (Place.Lists.in_Execute4 (by mem_tac)) (by decide +kernel)

theorem placed_gpowers : ∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure0.code k :=
  placedS (f := Place.Pool1.fClosure0Closure0) (Place.Lists.in_Pool1 (by mem_tac)) (by decide +kernel)

theorem placed_openOpen : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenOpen.code k :=
  placedS (f := Place.KeccakGkr1.fOpenOpen) (Place.Lists.in_KeccakGkr1 (by mem_tac)) (by decide +kernel)

theorem placed_witnessProve : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessProve.code k :=
  placedS (f := Place.KeccakGkr5.fWitnessProve) (Place.Lists.in_KeccakGkr5 (by mem_tac)) (by decide +kernel)

/-- A large stack for the workers: every drain contract below is at a stack between 64 bytes and it. -/
abbrev swA : Nat := 0x100000

/-- **The outer premises of C12.11's 23 clauses hold together on `hostS`.** -/
theorem c1211_outer :
    -- placements
    (∃ k, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Execute.RowSetAppend.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure02.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure0.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenOpen.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessProve.code k) ∧
    -- `FillTab.pool_path`: `free` at 192, drain at 64
    (FreeSpec (wrt 64) 192 ∧ DrainSpecMachine (wrt 64) 64 WarmProve.cellW (startOf cellsAt scratchDtpoffLabel) ∧
      64 + drainFrame ≤ 192 ∧ 24 ≤ 64 ∧ (wrt 64).budget ≤ 64) ∧
    -- `EvalPar.pool_path`: `free` at 344, `MleDrain` at 216
    (FreeSpec (wrt 64) 344 ∧ ProverX64V3Clmul.Pool.MleEvalPar.MleDrain (wrt 64) 216 WarmProve.cellW
      (startOf cellsAt scratchDtpoffLabel) ∧ (wrt 64).budget ≤ 216 ∧ 216 + drainFrame ≤ 344) ∧
    -- `ReplicateFn.pool_dispatch`: `TaskDrains` at `replStack 64`
    (TaskDrains (wrt 64) (ProverX64V3Clmul.Ntt.Replicate.replStack 64) WarmProve.cellW
      (startOf cellsAt scratchDtpoffLabel) ∧ (wrt 64).budget ≤ 64) ∧
    -- `D1.d1_core`: drain at 64, a caller's stack of 200
    (DrainSpecMachine (wrt 64) 64 WarmProve.cellW (startOf cellsAt scratchDtpoffLabel) ∧ 40 ≤ 64 ∧
      64 + drainFrame + 8 ≤ 200 ∧ (wrt 64).budget ≤ 64 + drainFrame) ∧
    -- `Grind.dispatch_spec_ns`: drain at `144 + grindClaimStack`, the image's two facts
    (DrainSpecMachine (wrt 64) (144 + grindClaimStack) WarmProve.cellW (startOf cellsAt scratchDtpoffLabel) ∧
      grindClaimStack ≤ 144 + grindClaimStack ∧ (wrt 64).budget ≤ 144 + grindClaimStack ∧
      ProverAsm.Transcript.X64Tier.Grind.StaticsGot ∧ ¬ ThreadRo (EntryProve.tbP + addrOf inTaskDtpoffLabel)) ∧
    -- the `Trace.Append.Body`, `SiteG`, `FnSite` and `DispSite` clauses: drain's budget at 64
    (wrt 64).budget ≤ 64 + drainFrame := by
  obtain ⟨-, -, ⟨_, hg⟩, -, ⟨_, hn⟩, ⟨_, hc⟩, -, -, -, -, -, -, hA, hB⟩ := joint (Nat.le_refl 64) swA
  obtain ⟨-, hD, -⟩ := stand_contracts (B := 64) (S := 64) le_rfl swA
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hF192, -⟩, -⟩ := stand_contracts (B := 64) (S := 192) (by decide) swA
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hF344, -⟩, -⟩ := stand_contracts (B := 64) (S := 344) (by decide) swA
  have hd64 := hD 64 le_rfl (by decide)
  have hdR := hD (ProverX64V3Clmul.Ntt.Replicate.replStack 64) (by decide) (by decide)
  have hdG := hD (144 + grindClaimStack) (by decide) (by decide)
  exact ⟨placed_rows, placedS_Ntt_AdditiveNttF64Transform, placed_append, placedS_Ntt_SourceReplicate,
    placedS_Ntt_ReplicateClosure1Closure0, placedS_Field_MultilinearFillEqTable, placedS_Pool_Closure0Closure02,
    placedS_Field_MultilinearMleEvalPar, placed_segments, placedS_Prove_CpuProveExecution, placed_gpowers, ⟨_, hg⟩,
    ⟨_, hc⟩, ⟨_, hn⟩, placed_openOpen, placed_witnessProve,
    ⟨hF192, hd64, by decide, by decide, le_rfl⟩, ⟨hF344, mleDrain_stand, by decide, by decide⟩,
    ⟨(DrainSpecMachine.claims hdR).tasks, le_rfl⟩, ⟨hd64, by decide, by decide, by decide⟩,
    ⟨hdG, by omega, by simp only [wrt]; omega, hA, hB⟩, by decide⟩

#guard_axioms c1211_outer

end ProverX64V3Clmul.Runtime.Witness.Joint
