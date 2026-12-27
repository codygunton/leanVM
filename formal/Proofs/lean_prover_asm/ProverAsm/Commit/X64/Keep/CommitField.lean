module

public import ProverAsm.Commit.X64.Keep.KeepPlaced
public import ProverAsm.Commit.X64.Keep.TransformCode
public import ProverAsm.Contract.Commit.TransformDelta
import ProverAsm.Commit.X64.Keep.FinishPlaced
import ProverAsm.Commit.X64.Merkle.Spec
import ProverAsm.Commit.X64.StandardSpec
import ProverAsm.Keccak.X64.Scalar
import ProverX64V3Clmul.Field.Inv
import ProverAsm.Heavy

/-!
# The fields `transform` and `commit` of the trusted `Commit.X64.Theorems`, with the premises that they miss

Both hold for the placed code (`CodePlaced commitCode`) and `RuntimeContracts`, which has `drain`'s contract at each
stack up to the workers' `Sw` and `Once::call`'s. The trusted `Contracts` has `drain`'s contract at `S0` only.

- `transform_field`: `TransformSpec` with two more clauses in the precondition: `TransformMore InHole`, the facts that
  `TransformPre` does not say, and `SinkAdmissibleOnce InHole`, the sink's code with a split initializer. The trusted
  `TransformPre` at the sink's real stack has `SinkAdmissible`, which has no proof for the commitment's own sink. So
  the commitment uses `transform_code`, which takes `TransformPre` at any stack of the sink.
- `commit_field`: `CommitSpec` with two more clauses in the precondition, `KeepTls` and `ImageSource`. `CommitPre` says
  nothing of `IN_TASK`, of the message's null address, and of the loaded image.

Both take `BcmpSpecDf`: `BcmpSpec` does not say that the direction flag is clear at the return.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Contract.Commit (TransformMore SinkAdmissibleOnce dispatchRo)
open ProverX64V3Clmul.Field.Inv (invStack)

@[expose] public section

section
variable [Host] {rt : Runtime} {S0 Sw : Nat} {cell tb : BitVec 64} {off : Nat}

/-- **`transform`'s field**, with the clauses that the trusted precondition misses. A run may also end at a stop entry
(`SpecOrStop`). It is for a runtime whose budget is the contracts' own: `TransformPre` speaks of the sink's code,
whose calls of the library have the runtime's budget. -/
theorem transform_field (hP : CodePlaced commitCode) (hR : RuntimeContracts rt S0 Sw tb cell off)
    (hb : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw) :
    ∀ σ T pool wp (sc : Scratches) a (j : SinkJob) J H, sc.tbs 0 = tb → sc.off = off →
      SinkSpec rt (sinkStack S0) a.sink j J H →
      j.Steps → j.Composes J H → (∀ p, InRange a.w (8 * (a.windowRows * a.numNtts)) p → ¬ j.Fresh p) →
      SpecOrStop (Kraken.label! transformLabel)
        (fun m => TransformPre Host.exe rt (transformStack S0) (sinkStack S0) σ T pool wp cell sc a j J H m ∧
          TransformMore InHole (transformStack S0) σ T pool wp cell sc a j J H m ∧
          SinkAdmissibleOnce InHole (dispatchRo T) Host.exe rt (sinkStack S0) T a j J H)
        (TransformPost rt (transformStack S0) σ T pool wp cell sc a j H) :=
  fun σ T pool wp sc a j J H htb hoff hsink hst hC hfr m ⟨h1, h2, h3⟩ =>
    (transform_code (.of_placed hP) hR hb hbc hSw σ T pool wp sc a j J H htb hoff hsink hst hC hfr m
      (.of_more h1 h2 h3)).mono fun _ => Or.imp_left fun ⟨e1, e2, e3⟩ => ⟨e1, e2, e3.1⟩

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

#guard_axioms transform_field
#guard_axioms commit_field

end ProverAsm.Commit.X64.Keep
