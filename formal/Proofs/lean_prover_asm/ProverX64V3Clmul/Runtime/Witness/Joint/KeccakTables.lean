import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Commit.X64.Keep.SinkTarget
import ProverAsm.Witness.X64.Tramp.Slice.RoundZeroTarget
import ProverX64V3Clmul.KeccakGkr.PolyEval.SpecTarget
import ProverX64V3Clmul.KeccakGkr.Skip.Stage.RunTarget
import ProverX64V3Clmul.KeccakGkr.FoldGroup.StatementTarget

/-!
# C2.07, C9.02, C9.07, C9.08 and C9.10: the premises on the joint host

On `hostS` (`Joint/Host.lean`), with the runtime `wrt 64`, the code is placed and the library's contracts hold, so the contracts that the five statements conclude hold there. C9.01 has no premise on the host's code.

**No pre-state is shown**: no theorem here says that a state meets `CommitPre`, `StageIn` or the preconditions inside the concluded contracts.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.Stand
open ProverX64V3Clmul.KeccakGkr

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

private theorem placed_run : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code k :=
  placedS (f := Place.KeccakGkr4.fRunClosure1Closure0) (Place.Lists.in_KeccakGkr4 (List.mem_of_getElem? (show Place.KeccakGkr4.fns[8]? = some Place.KeccakGkr4.fRunClosure1Closure0 from rfl))) (by decide +kernel)
private theorem placed_skip : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.code k :=
  placedS (f := Place.KeccakGkr4.fSkipClmulSkipBlockClosure1) (Place.Lists.in_KeccakGkr4 (List.mem_of_getElem? (show Place.KeccakGkr4.fns[11]? = some Place.KeccakGkr4.fSkipClmulSkipBlockClosure1 from rfl))) (by decide +kernel)
private theorem placed_blockLanes : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k :=
  placedS (f := Place.KeccakGkr4.fWitnessBlockLanesInto) (Place.Lists.in_KeccakGkr4 (List.mem_of_getElem? (show Place.KeccakGkr4.fns[19]? = some Place.KeccakGkr4.fWitnessBlockLanesInto from rfl))) (by decide +kernel)
private theorem placed_polyEval : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.PolyEvalNew.code k :=
  placedS (f := Place.KeccakGkr2.fPolyEvalNew) (Place.Lists.in_KeccakGkr2 (List.mem_of_getElem? (show Place.KeccakGkr2.fns[8]? = some Place.KeccakGkr2.fPolyEvalNew from rfl))) (by decide +kernel)
private theorem placed_fold8 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.FoldGroup8.code k :=
  placedS (f := Place.KeccakGkr1.fFoldGroup8) (Place.Lists.in_KeccakGkr1 (List.mem_of_getElem? (show Place.KeccakGkr1.fns[7]? = some Place.KeccakGkr1.fFoldGroup8 from rfl))) (by decide +kernel)
private theorem placed_fold16 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.FoldGroup16.code k :=
  placedS (f := Place.KeccakGkr1.fFoldGroup16) (Place.Lists.in_KeccakGkr1 (List.mem_of_getElem? (show Place.KeccakGkr1.fns[4]? = some Place.KeccakGkr1.fFoldGroup16 from rfl))) (by decide +kernel)
private theorem placed_fold32 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.FoldGroup32.code k :=
  placedS (f := Place.KeccakGkr1.fFoldGroup32) (Place.Lists.in_KeccakGkr1 (List.mem_of_getElem? (show Place.KeccakGkr1.fns[5]? = some Place.KeccakGkr1.fFoldGroup32 from rfl))) (by decide +kernel)
private theorem placed_fold64 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.FoldGroup64.code k :=
  placedS (f := Place.KeccakGkr1.fFoldGroup64) (Place.Lists.in_KeccakGkr1 (List.mem_of_getElem? (show Place.KeccakGkr1.fns[6]? = some Place.KeccakGkr1.fFoldGroup64 from rfl))) (by decide +kernel)

/-- **C2.07 on the joint host**: the sink's code is placed and `calloc`, `memset` and `memcpy` meet their contracts. -/
example : ProverAsm.Commit.X64.Absorb.CodePlaced ProverAsm.Commit.X64.Absorb.absorbCode ∧
    CallocSpec (wrt 64) 64 ∧ MemsetSpec (wrt 64) 64 ∧ MemcpySpec (wrt 64) 64 ∧ (wrt 64).budget ≤ 64 := by
  obtain ⟨⟨-, -, hmc, -, hms, -, -, hcal, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  exact ⟨commit_placedS.mono (List.subset_append_left _ _), hcal, hms, hmc, Nat.le_refl _⟩

/-- **C9.02 on the joint host**: both functions are placed, so both transposes meet their contracts. -/
example (rt : Runtime) : ∃ kRun kPad, ProverAsm.Witness.X64.Tramp.SliceSpec rt kRun ∧ ProverAsm.Witness.X64.BlockLanes.Into.BlSliceSpec kPad := by
  obtain ⟨k, hk⟩ := placed_run
  obtain ⟨kp, hp⟩ := placed_blockLanes
  have h := Deployment.C9.Target.RoundZeroTranspose_holds (rt := rt) (kRun := k) (kPad := kp)
  exact ⟨k, kp, h.1 hk, h.2 hp⟩

/-- **C9.07 on the joint host**: `PolyEval::new` and `powers` are placed and the library's contracts hold at every stack `S`, so the constructor
returns or stops after one of its named calls of `malloc` answered null. -/
example (S : Nat) (σ : RtState) : ∃ k kp, ∀ s m0, PolyEval.PolyEvalPre (wrt S) S σ s m0 →
    Eventually (step1 Host.exe) (fun e ↦
      (e.pc = retOf m0 ∧ rspOf e.data = rspOf m0 + 8#64 ∧ PolyEval.PolyEvalPost (wrt S) S σ s m0 e.data) ∨
      ClaimNull (PolyEval.nullCalls k kp) e) ⟨m0, Kraken.label! PolyEvalNew.entryLabel⟩ := by
  obtain ⟨k, hk⟩ := placed_polyEval
  obtain ⟨kp, hp⟩ := placed_powers
  obtain ⟨⟨-, -, -, hmv, hms, -, hmal, -, -, -, hfr, -⟩, -⟩ := stand_contracts (Nat.le_refl S) 0
  exact ⟨k, kp, fun s ↦ Deployment.C9.Target.PolyEvalSetup_holds k kp σ s hk hp hmal hms hmv hfr⟩

/-- **C9.08 on the joint host**: the skip stage's closure is placed and meets its contract. -/
example : ∃ k, Skip.StageSpec k := placed_skip.imp fun _ h ↦ Deployment.C9.Target.SkipAccumulate_holds h

/-- **C9.10 on the joint host**: the four instances are placed and `memset` meets its contract, so each instance has the premises of its statement. -/
example : ∃ k8 k16 k32 k64, FoldGroup.PlacedN 8 k8 ∧ FoldGroup.PlacedN 16 k16 ∧ FoldGroup.PlacedN 32 k32 ∧ FoldGroup.PlacedN 64 k64 ∧ MemsetSpec (wrt 64) 64 := by
  obtain ⟨⟨-, -, -, -, hms, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  obtain ⟨_, h8⟩ := placed_fold8
  obtain ⟨_, h16⟩ := placed_fold16
  obtain ⟨_, h32⟩ := placed_fold32
  obtain ⟨_, h64⟩ := placed_fold64
  exact ⟨_, _, _, _, h8, h16, h32, h64, hms⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
