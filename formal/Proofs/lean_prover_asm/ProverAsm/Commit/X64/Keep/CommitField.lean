module

public import ProverAsm.Commit.X64.Keep.KeepPlaced
public import ProverAsm.Commit.X64.Keep.TransformCode
import ProverAsm.Commit.X64.Keep.FinishPlaced
public import ProverAsm.Commit.X64.Merkle.Spec
public import ProverAsm.Commit.X64.StandardSpec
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

`commit_to_transformAt` is the part of the run up to the first call of `transform`, with its exact stops. It asks less
of the runtime. `commit_to_transform` is its form at one runtime.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverX64V3Clmul.Field.Inv (invStack)
open ProverAsm.Contract.Commit.Room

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
    (Merkle.new_specT hpN (hpN.label (j := 0) rfl) le_rfl hmal hcal (ProverAsm.Keccak.X64.Scalar.keccakF_correct hpK))
    (by omega) (Standard.standard_specT hpS le_rfl (Nat.le_max_right _ _) (hmal.up hi) (hmc.up hi) (hms.up hi)
      (ProverX64V3Clmul.Field.Inv.inv_spec hpI hpG) (hfree.up (by omega)))
    he.runtime hmal he.runtime hfree he.runtime hmc he.finish (finishSpecH_placed hpF hpD hrea hfree) he.transform htr
    hcal hms hmc hb hs.absorb

/-- **The room that the commitment takes from its start to its first call of `transform`**: `new`'s blocks, `standard`'s
tables and the first window. -/
def commitRoom (m : MachineData) : Nat :=
  Merkle.newRoom (2 ^ codeLogOf m) + (Standard.stdRoom (codeLogOf m) + blockRoom (8 * winWords m 0))

/-- **The callees up to the first window**, from the placed code: `new`, `standard` and the window's `malloc` take
`commitRoom` bytes of the room (`Rooms`), and `a` bytes are left. -/
theorem keepCallees_placed (hP : CodePlaced commitCode) {R : Nat → Runtime} {F : Prop} (hR : Rooms R F S0)
    (hb : rt.budget ≤ S0) (a : Nat) (hmc : MemcpySpec (R a) S0) (hms : MemsetSpec (R a) S0) (hfree : ∀ a, FreeSpec (R a) S0) {S : Nat}
    (hS : commitStack S0 ≤ S) {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K}
    {m : MachineData} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m) :
    KeepCallees (R (commitRoom m + a)) (R a) F S 4 m := by
  have hC := CommitCode.of_placed hP
  obtain ⟨-, -, -, he⟩ := commit_fits hb (Nat.le_refl _) hS
  obtain ⟨_, hpN⟩ := hC.builderNew
  obtain ⟨_, hpK⟩ := hC.sink.keccakF
  obtain ⟨_, hpS⟩ := hC.standard
  obtain ⟨_, hpI⟩ := hC.f64Inv
  obtain ⟨_, hpG⟩ := hC.frobenius
  have hi : S0 ≤ max S0 invStack := Nat.le_max_left _ _
  have hs1 := he.standard
  have hr1 := he.runtime
  have hwin : ∀ b, winWords m b ≤ winWords m 0 := fun b =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (Nat.zero_le _) _))
  rw [show commitRoom m + a = Merkle.newRoom (2 ^ codeLogOf m) + (Standard.stdRoom (codeLogOf m) +
    (blockRoom (8 * winWords m 0) + a)) by unfold commitRoom; omega]
  exact ⟨_, _, _, _, _, hR.weak (Nat.le_add_left _ _), hR.weak (Nat.le_add_left _ _), hR.weak (Nat.le_add_left _ _),
    ⟨he.new, Merkle.new_specAt hpN (hpN.label (j := 0) rfl) le_rfl hR
      (ProverAsm.Keccak.X64.Scalar.keccakF_correct hpK) _⟩,
    ⟨by omega, Standard.standard_specAt hpS le_rfl (Nat.le_max_right _ _) hR.weak
      (fun n a hn => (hR.malloc n a hn).up hi) _ (MemcpySpec.weak (hR.weak (Nat.le_add_left _ _)) (hmc.up hi))
      (MemsetSpec.weak (hR.weak (Nat.le_add_left _ _)) (hms.up hi))
      (ProverX64V3Clmul.Field.Inv.inv_spec hpI hpG) ((hfree _).up (by omega)) _⟩,
    hr1, fun b _ => (hR.malloc _ a (winWords_pos h b)).of_weak
      (hR.weak (by unfold blockRoom; have := hwin b; omega))⟩

/-- **The commitment's run to its first call of `transform`, with its exact stops**, for the placed code: from
`commit_field`'s start to the entry of `transform`, called at 3567, where all premises of `transform`'s contract hold
with the Merkle sink's placed code and the stacks of `StackBudget.lean` (`TransformCall`).

The heap has `commitRoom` more room at the start than at the call (`Rooms`). The facts at the call are at a runtime `rt`
that need not say how much room there is, and the invariant of `R a` holds there too. The run stops only if an
allocation fails,
where `F` lets it, or if the start's sizes are not `Sized`: `log_n < 16`, or a window of `2^63` bytes or more
(`KeepStop`). So with `F` false and `Sized`, the call is reached. The premises on the runtime are contracts of the C
library. `drain` and the pool's initializers are not among them. -/
theorem commit_to_transformAtTo {StpS : MachineState → Prop} (hsink : ∀ kf,
      NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf → ∀ st, ClaimNull (Once.boxCalls kf) st → StpS st)
    (hP : CodePlaced commitCode) {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {R : Nat → Runtime} {F : Prop}
      {a : Nat}
    (hR : Rooms R F S0) (hw : Weaker (R a) rt) (hb : rt.budget ≤ S0) (hmc : MemcpySpec rt S0) (hms : MemsetSpec rt S0)
    (hcal : CallocSpec rt S0) (hfree : ∀ a, FreeSpec (R a) S0) {S : Nat} (hS : commitStack S0 ≤ S) {σ0 : RtState}
    {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m : MachineData}
    (h : CommitPre (R (commitRoom m + a)) S σ0 T pool wp cell sc proveCommitLoc msg m)
    (ho : KeepTls S σ0 T pool wp cell sc msg m) (hI : ImageSource S σ0 T cell sc m) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Kraken.label! transformLabel ∧
      retOf s.data = Host.addrOf (k + 3568) ∧
        TransformCallTo StpS rt (transformStack S0) (sinkStack S0) 4 σ0 T pool wp cell sc msg m s.data ∧
          ∃ σ, (R a).Inv σ s.data.dmem) ∨ KeepStop F m s)
      ⟨m, Host.addrOf (k + 3267)⟩ := by
  obtain ⟨hs, -, -, he⟩ := commit_fits hb (Nat.le_refl _) hS
  have hr1 := he.runtime
  obtain ⟨_, hkf⟩ := (Absorb.AbsorbCode.of_placed (hP.mono (List.subset_append_left _ _))).onceClosure
  have hc := keepCallees_placed hP hR hb a (MemcpySpec.weak hw hmc) (MemsetSpec.weak hw hms) hfree hS (h.weak ((hR.weak (Nat.le_add_left _ _)).trans hw))
  exact transform_premises_at_commit hp hw hc he.transform (by decide) (by decide) h ho
    ((keepOpen_named hkf (hP.mono (List.subset_append_left _ _)) hcal hms hmc hb hs.absorb ((h.weak hc.weaker).weak hw)
      (by omega) hI).imp_right fun h => h.mono (hsink _ hkf))

/-- `commit_to_transformAtTo` with each stop entry as a stop of the sink. -/
theorem commit_to_transformAt (hP : CodePlaced commitCode) {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {R : Nat → Runtime} {F : Prop}
      {a : Nat}
    (hR : Rooms R F S0) (hw : Weaker (R a) rt) (hb : rt.budget ≤ S0) (hmc : MemcpySpec rt S0) (hms : MemsetSpec rt S0)
    (hcal : CallocSpec rt S0) (hfree : ∀ a, FreeSpec (R a) S0) {S : Nat} (hS : commitStack S0 ≤ S) {σ0 : RtState}
    {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m : MachineData}
    (h : CommitPre (R (commitRoom m + a)) S σ0 T pool wp cell sc proveCommitLoc msg m)
    (ho : KeepTls S σ0 T pool wp cell sc msg m) (hI : ImageSource S σ0 T cell sc m) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Kraken.label! transformLabel ∧
      retOf s.data = Host.addrOf (k + 3568) ∧
        TransformCall rt (transformStack S0) (sinkStack S0) 4 σ0 T pool wp cell sc msg m s.data ∧
          ∃ σ, (R a).Inv σ s.data.dmem) ∨ KeepStop F m s)
      ⟨m, Host.addrOf (k + 3267)⟩ :=
  commit_to_transformAtTo (fun _ _ _ h => (h.alloc Once.boxCalls_exits).atStop) hP hp hR hw hb hmc hms hcal hfree hS h ho hI

/-- **The commitment's run to its first call of `transform`** at one runtime, whose allocations can always fail
(`commit_to_transformAt`): `transform`'s entry with `TransformCall`, or a stop. -/
theorem commit_to_transform (hP : CodePlaced commitCode) {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hb : rt.budget ≤ S0)
    (hmc : MemcpySpec rt S0) (hms : MemsetSpec rt S0) (hmal : MallocSpec rt S0) (hcal : CallocSpec rt S0)
    (hfree : FreeSpec rt S0) {S : Nat} (hS : commitStack S0 ≤ S) {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
    {sc : Scratches} {msg : List K} {m : MachineData} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m)
    (ho : KeepTls S σ0 T pool wp cell sc msg m) (hI : ImageSource S σ0 T cell sc m) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Kraken.label! transformLabel ∧
      retOf s.data = Host.addrOf (k + 3568) ∧
        TransformCall rt (transformStack S0) (sinkStack S0) 4 σ0 T pool wp cell sc msg m s.data) ∨ AtStop s)
      ⟨m, Host.addrOf (k + 3267)⟩ :=
  (commit_to_transformAt (a := 0) hP hp (Rooms.const hmal hcal) .rfl hb hmc hms hcal (fun _ => hfree) hS h ho hI).mono
    fun _ => Or.imp (fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩) fun h => h.1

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

#guard_axioms commit_to_transformAtTo
#guard_axioms commit_to_transformAt
#guard_axioms commit_to_transform
#guard_axioms commit_field

end ProverAsm.Commit.X64.Keep
