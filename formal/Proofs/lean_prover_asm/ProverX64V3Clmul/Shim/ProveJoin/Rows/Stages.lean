import ProverX64V3Clmul.Shim.ProveJoin.Rows.Opening
import ProverAsm.Heavy

/-!
# C11.09: `prove_execution` from its entry to its return, from the rows

**`execution_return`**: on each execution that is at the entry of `prove_execution`, with what the executor left there, the function returns with the result of the specification (`ExecutionDone`), or the execution is at an end with a name. The proof goes through the rows, in the order of the code:

| from | to | premise | row |
|---|---|---|---|
| the entry | the call of `leaf::prove_balance` | `BusCallInputs` | C8.01 |
| that call | its return | `BytecodeShareReturn` | C8.07 |
| that return | the call of `table_sumcheck::prove` | `BusToTables`, proved (`busToTables`) | C8.08 |
| that call | its return | `TableReturn` | C8.10 |
| that return | the call of `Witness::from_committed` | `TablesToRebuild` | C9.11:toKeccak |
| that call | the call of `Witness::prove` | `RebuildToReduction` | C9.12:proveEntry |
| that call | its return | `KeccakReturn` | C9.17:wholeKeccak |
| that return | the call of `pcs::open` | `ReductionToOpening` | C9.17:pcsEntry |
| that call | its return | `PcsReturn` | C10.12:pcsOpen |
| that return | the return of `prove_execution` | `OpeningToReturn` | none |

Two premises are on values and not on the code: `OpeningAccepted` (C11.08) and `RunIsProof` (C11.10).

The cuts are the cuts of the rows: each premise names the same definition as the row does (`BusCall`, `TablesAt`, `RebuildAt`, `ReductionAt`, `OpeningAt`), and each return the one of the callee's row. So a changed row breaks this proof. `ToKeccak`, `ToKeccakProve` and `ToPcsOpen`, which go from the entry,
follow on the way.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Contract.Bus.Balance ProverAsm.Statement.Whir
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced RunCode)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Transcript (proveFrom)
open ProverX64V3Clmul.DispKit (Trace TopoOwn PoolOwn)
open ProverX64V3Clmul.Runtime (AllocAbort)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target

/-! ## The run that the stretches speak of -/

/-- **The execution `r` is at the entry of `prove_execution` at the place `i`**, with what the executor left there: the premises of the rows (`FromExecution`), and that the library's model has the hole unmapped. -/
def InExecution [Host] (cd : Nat) (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (off : Nat) (sc : Scratches) (ebl kbl : List HeapBlock) (mx : MachineData)
    (r : Nat → MachineState) (i : Nat) : Prop :=
  ∃ (Block : Type) (C : Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block) (b : ProverX64V3Clmul.Shim.Ctx) (Hm : DataMem → BitVec 64 → Prop) (Sw So : Nat) (σ0 : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (m : MachineData) (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks), (rt = b.rt ∧ S = b.S - 1024) ∧ RunCode cd ∧ ListPlaced ∧ MorePlaced ∧ ProveLink ∧ (∃ szs secs sp sq sv, LayoutSecs szs secs sp sq sv) ∧
    ProveLibraryDf b.rt b.S Sw So tb cell off ∧ b.rt.budget + 68736 ≤ Sw ∧ (HoleOff rt) ∧ ProveModel C Rel x ∧ AtProveExecution C b tb cell off Hm x σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc ∧
    Trace r ∧ r i = ⟨mx, Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel⟩

/-- **A stretch of `prove_execution`'s own code**, from directive `lo` to directive `hi`, on an execution from its entry: from a place `j` with `A` it comes to a place with `B`, or to a refused allocation of its own or of a function that it calls there. `A` may speak of the places before `j`. -/
def Stretch [Host] (lo hi : Nat)
    (A : (cd : Nat) → (x : ProverAsm.Statement.Input) → (rt : Runtime) → (S : Nat) → (σ : RtState) → (cold : Option Nat) → (T : Nat) → (pool wp tb cell : BitVec 64) → (off : Nat) → (sc : Scratches) →
      (ebl kbl : List HeapBlock) → (mx : MachineData) → (r : Nat → MachineState) → (i j : Nat) → Prop)
    (B : (cd : Nat) → (x : ProverAsm.Statement.Input) → (rt : Runtime) → (S : Nat) → (σ : RtState) → (cold : Option Nat) → (T : Nat) → (pool wp tb cell : BitVec 64) → (off : Nat) → (sc : Scratches) →
      (ebl kbl : List HeapBlock) → (mx : MachineData) → (r : Nat → MachineState) → (i j : Nat) → Prop) : Prop :=
  ∀ cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i, InExecution cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i → ∀ j, i ≤ j → A cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j →
    ∃ j', j ≤ j' ∧ (B cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j' ∨ StageStop (stageOf execCode cd lo hi) (r j) (r j'))

/-! ## The places at the callees' returns -/

section
variable [Host] (cd : Nat) (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (off : Nat) (sc : Scratches) (ebl kbl : List HeapBlock) (mx : MachineData)
  (r : Nat → MachineState) (i j : Nat)

/-- **`prove_balance` has returned at `j`**, from its call at the place `c`. -/
def BusReturned : Prop := ∃ W z ps σ' T' pool' wp' sc' own a q stack bufs zb c, i ≤ c ∧ c ≤ j ∧ BusCall cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx W z ps σ' T' pool' wp' sc' own a q stack bufs zb (r c) ∧
  BalanceBack rt (S - 2944) σ' T' pool' wp' tb cell sc' a (r c).data (r j)

/-- **`table_sumcheck::prove` is called at `j`.** -/
def TablesCalled : Prop := ∃ W z ps sp0 σ' T' pool' wp' sc' own a s xi sp bytes ta q stack bufs zb, TablesAt cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx W z ps sp0 σ' T' pool' wp' sc' own a s xi sp bytes ta q stack bufs zb (r j)

/-- **`table_sumcheck::prove` has returned at `j`**, from its call at the place `c`. -/
def TablesReturned : Prop := ∃ W z ps sp0 σ' T' pool' wp' sc' own a s xi sp bytes ta q stack bufs zb c, i ≤ c ∧ c ≤ j ∧
  TablesAt cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx W z ps sp0 σ' T' pool' wp' sc' own a s xi sp bytes ta q stack bufs zb (r c) ∧ TableBack rt (S - 2944) σ' T' pool' wp' tb cell sc' ta (r c).data (r j)

/-- **`Witness::from_committed` is called at `j`.** -/
def RebuildCalled : Prop := ∃ v e o σ' T' pool' wp' sc' own q stack bufs zb sp bytes b ptrs, RebuildAt cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx v e o σ' T' pool' wp' sc' own q stack bufs zb sp bytes b ptrs (r j)

/-- **`Witness::prove` is called at `j`.** -/
def ReductionCalled : Prop := ∃ v e o σ' T' pool' wp' sc' own q stack bufs zb sp bytes b ptrs c, ReductionAt cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx v e o σ' T' pool' wp' sc' own q stack bufs zb sp bytes b ptrs c (r j)

/-- **`Witness::prove` has returned at `j`**, from its call at the place `c'`. -/
def ReductionReturned : Prop := ∃ v e o σ' T' pool' wp' sc' own q stack bufs zb sp bytes b ptrs c c', i ≤ c' ∧ c' ≤ j ∧
  ReductionAt cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx v e o σ' T' pool' wp' sc' own q stack bufs zb sp bytes b ptrs c (r c') ∧ ReductionBack rt (S - 2944) tb cell off (keccakSteps v.W) (keccakColumn v.W) c (r j)

/-- **`pcs::open` is called at `j`.** -/
def OpeningCalled : Prop := ∃ v e o op σ' T' pool' wp' sc' own q stack bufs zb sp bytes a, OpeningAt cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx v e o op σ' T' pool' wp' sc' own q stack bufs zb sp bytes a (r j)

/-- **`pcs::open` has returned at `j`**, from its call at the place `c`, for a script that the verifier accepts. -/
def OpeningReturned : Prop := ∃ v e o op σ' T' pool' wp' sc' own q stack bufs zb sp bytes a c, i ≤ c ∧ c ≤ j ∧
  OpeningAt cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx v e o op σ' T' pool' wp' sc' own q stack bufs zb sp bytes a (r c) ∧ OpeningBack rt (S - 2944) σ' T' pool' wp' tb cell sc' a (r c).data (r j) ∧
  Accepts a.program (some a.script) a.sponge a.trees ∧ x.proof = (openingRun a).map ProverAsm.Model.Transcript.ProverState.intoProof

end

/-! ## The open stretches -/

/-- The directive after the call of `prove_balance`. -/
def busNext : Nat := balanceCall + 1

/-- **C8.08, the stretch**: from the bus's return to the call of the table sumcheck. It draws `ξ` and makes the six inputs. -/
def BusToTables [Host] : Prop := Stretch busNext tableCall (fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j ↦ BusReturned cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j)
  fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r _ j ↦ TablesCalled cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r j

/-- **C9.11:toKeccak, the stretch**: from the table sumcheck's return to the call of `from_committed`: the drops, the eight draws, the output claim, `finish_claims`. Its ends are those of `Stretch`, and a refused allocation in
`do_reserve_and_handle`: the code makes room for the claims by a call of it that stands after the function's last return, out of the directives from `lo` to `hi`. -/
def TablesToRebuild [Host] : Prop :=
  ∀ cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i, InExecution cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i → ∀ j, i ≤ j → TablesReturned cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j →
    ∃ j', j ≤ j' ∧ (RebuildCalled cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r j' ∨
      StageStop { stageOf execCode cd (tableCall + 1) fromCommittedCall with subs := (stageOf execCode cd (tableCall + 1) fromCommittedCall).subs ++ [SubSite.place ProverAsm.Statement.RawVec.coreReserveSym AllocAbort] } (r j) (r j'))

/-- **C9.12:proveEntry, the stretch**: from the call of `from_committed`, over that function, to the call of `Witness::prove`. `from_committed` has a proof (`fromCommitted_spec`), with `AtStop` as its end. Its job allocates, so the refused allocation can also be one of the job's. -/
def RebuildToReduction [Host] : Prop := ∀ cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i, InExecution cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i → ∀ j, i ≤ j → RebuildCalled cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r j →
  ∃ j', j ≤ j' ∧ (ReductionCalled cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r j' ∨
    ∃ calls, keccakJobAllocs calls ∧ StageStop { stageOf execCode cd fromCommittedCall keccakProveCall with disps := [⟨Kraken.label! fromCommittedLabel, calls⟩] } (r j) (r j'))

/-- **C9.17:pcsEntry, the stretch**: from the reduction's return to the call of `pcs::open`: the ring claim, the moves of the commitment and of the stack's `Vec`. -/
def ReductionToOpening [Host] : Prop := Stretch (keccakProveCall + 1) pcsOpenCall (fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j ↦ ReductionReturned cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j)
  fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r _ j ↦ OpeningCalled cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r j

/-- **The last stretch, in no row**: from the return of `pcs::open` to the return of `prove_execution`: `into_proof` or the error of a grind, and the drops. -/
def OpeningToReturn [Host] : Prop := Stretch (pcsOpenCall + 1) execCode.length (fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j ↦ OpeningReturned cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j)
  fun _ x rt S σ cold T pool wp tb cell off sc ebl kbl mx r _ j ↦ ExecutionDone x rt S σ cold T pool wp tb cell off sc ebl kbl mx (r j)

end ProverX64V3Clmul.Shim.ProveJoin.Rows
