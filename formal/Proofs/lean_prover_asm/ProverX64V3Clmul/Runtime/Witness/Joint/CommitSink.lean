import ProverAsm.Witness.Place.Stand
import ProverAsm.Commit.X64.Keep.SinkTarget
import ProverAsm.Heavy

/-!
# C2.07 on the joint host

The premises of `C207Sink`, met together on `hostS` with two threads, in the state where the commitment starts.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Commit.X64.Keep
open ProverAsm.Commit.X64.Absorb (CodePlaced absorbCode absorbStack)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **C2.07 on the joint host**: two threads, a message of 1024 scalars, and a claim's stack of `absorbStack 64` bytes. -/
theorem c207_joint : ∃ (_ : Two.End) (m : MachineData), CodePlaced absorbCode ∧
    CallocSpec (wrt 64) 64 ∧ MemsetSpec (wrt 64) 64 ∧ MemcpySpec (wrt 64) 64 ∧
    CommitPre (wrt 64) (commitStack 64) TwoState.sT 2 Two.pE Two.wE WarmProve.cellW (WarmProve.scW (startOf cellsAt)) proveCommitLoc (Commit.zs 1024) m ∧
    ReadImage m ∧
    KeepSink (wrt 64) (absorbStack 64) 4 TwoState.sT 2 Two.pE Two.wE WarmProve.cellW (WarmProve.scW (startOf cellsAt)) (Commit.zs 1024) m := by
  obtain ⟨E⟩ := WarmProve.end_exists
  have hk : CodePlaced absorbCode := fun c hc ↦ commit_placedS c (by
    simp only [ProverAsm.Commit.X64.Keep.commitCode, List.mem_append] ; tauto)
  obtain ⟨⟨-, -, hmc, -, hms, -, -, hcal, -⟩, -, -⟩ := stand_contracts (Nat.le_refl 64) 0
  obtain ⟨hp, -, hi⟩ := TwoState.commit_premises_two factsS threadsS
  have hR := hi.readImage hp
  exact ⟨E, _, hk, hcal, hms, hmc, hp, hR, (Deployment.C2.C207Sink_holds _ _ _ _ _ _ _ _ _ _ _ _ hk hcal hms hmc (Nat.le_refl _) (Nat.le_refl _)
    hp (by decide) hR).1⟩

#guard_axioms c207_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
