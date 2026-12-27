module

public import ProverAsm.Commit.X64.Keep.KeepPlaced
public import ProverAsm.Commit.X64.Keep.TransformCode
import ProverAsm.Commit.X64.Keep.FinishPlaced
import ProverAsm.Commit.X64.Merkle.Spec
import ProverAsm.Commit.X64.StandardSpec
import ProverAsm.Keccak.X64.Scalar
import ProverX64V3Clmul.Field.Inv
import ProverAsm.Heavy

/-!
# The field `commit` of the trusted `Commit.X64.Theorems`, with the premises that it misses

`commit_field` holds for the placed code (`CodePlaced commitCode`) and `RuntimeContracts`, which has `drain`'s contract
at each stack up to the workers' `Sw` and `Once::call`'s. The trusted `Contracts` has `drain`'s contract at `S0` only.

It is `CommitSpec` with two more clauses in the precondition, `KeepTls` and `ImageSource`. `CommitPre` says nothing of
`IN_TASK`, of the message's null address, and of the loaded image. It takes `BcmpSpecDf`: `BcmpSpec` does not say that
the direction flag is clear at the return.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverX64V3Clmul.Field.Inv (invStack)

@[expose] public section

section
variable [Host] {rt : Runtime} {S0 Sw : Nat} {cell tb : BitVec 64} {off : Nat}

/-- `commit_field` for a runtime whose budget is the contracts' own. -/
theorem commit_field_budget (hP : CodePlaced commitCode) {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hbudget : rt.budget = S0) (hbc : BcmpSpecDf S0)
    (hSw : jobStack S0 ≤ Sw) {S : Nat} (hS : commitStack S0 ≤ S) :
    ∀ σ0 T pool wp (sc : Scratches) msg, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673))
        (fun m => CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m ∧
          KeepTls S σ0 T pool wp cell sc msg m ∧ ImageSource S σ0 T cell sc m)
        (CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg) := by
  have hC := CommitCode.of_placed hP
  have htr := transform_code hC hR hbudget hbc hSw
  obtain ⟨⟨⟨hb, -⟩, -, hmc, -, hms, -, hmal, hcal, hrea, -, hfree, -⟩, -, -⟩ := hR
  obtain ⟨hs, -, -, he⟩ := commit_fits hb hSw hS
  obtain ⟨_, hpN⟩ := hC.builderNew
  obtain ⟨_, hpK⟩ := hC.sink.keccakF
  obtain ⟨_, hpS⟩ := hC.standard
  obtain ⟨_, hpI⟩ := hC.f64Inv
  obtain ⟨_, hpG⟩ := hC.frobenius
  obtain ⟨_, hpF⟩ := hC.builderFinish
  obtain ⟨_, hpD⟩ := hC.progressDrop
  have hi : S0 ≤ max S0 invStack := Nat.le_max_left _ _
  have hs1 := he.standard
  exact keep_spec_placed (hP.mono (List.subset_append_left _ _)) hp he.new
    (Merkle.new_spec hpN (hpN.label (j := 0) rfl) le_rfl hmal hcal (ProverAsm.Keccak.X64.Scalar.keccakF_correct hpK))
    (by omega) (Standard.standard_specC hpS le_rfl (Nat.le_max_right _ _) (hmal.up hi) (hmc.up hi) (hms.up hi)
      (ProverX64V3Clmul.Field.Inv.inv_spec hpI hpG) (hfree.up (by omega)))
    he.runtime hmal he.runtime hfree he.runtime hmc he.finish (finishSpecH_placed hpF hpD hrea hfree) he.transform htr
    hcal hms hmc hb hs.absorb

/-- **`commit_keeping`'s field**, `prove_execution` placed at `k`, with the two clauses that `CommitPre` misses. -/
theorem commit_field (hP : CodePlaced commitCode) {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hbc : BcmpSpecDf S0)
    (hSw : jobStack S0 ≤ Sw) {S : Nat} (hS : commitStack S0 ≤ S) :
    ∀ σ0 T pool wp (sc : Scratches) msg, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673))
        (fun m => CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m ∧
          KeepTls S σ0 T pool wp cell sc msg m ∧ ImageSource S σ0 T cell sc m)
        (CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg) :=
  commit_field_budget (rt := rt.withBudget S0) hP hp hR.withBudget rfl hbc hSw hS

end

end

#guard_axioms commit_field

end ProverAsm.Commit.X64.Keep
