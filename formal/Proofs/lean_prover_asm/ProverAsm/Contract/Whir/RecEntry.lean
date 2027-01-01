module

public import ProverAsm.Contract.Whir.X64
public import ProverAsm.Model.Whir.Recursive.LevelAt
public import ProverAsm.Model.Whir.StackOpen.OpenEq
public import ProverAsm.Model.Whir.StackOpen.SpecWeight
public import ProverAsm.Commit.X64.Keep.StackBudget

/-!
# The entry of the recursive prover

`RecEntry` is what a caller of `recursive_prover_with_prepared_basis` gives for the run from its entry: the precondition `RecPre`; what the jobs of the call read and no code writes
(`RecJobs`); and the basis as the opening builds it, for the weight table `W`. The rows of the recursive prover start at it.

`Witness/WhirPre.lean` has a state where all of it holds.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 Kraken.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Model.Whir.Recursive (LevelState)

/-- The bytes of the frame: six pushes and 7768 bytes. In the body RSP is this much below the entry's. -/
abbrev recFrame : Nat := 7816

/-- The stack that the recursive prover needs, `S0` for the library: its frame, a return address, and `transform`, the deepest of its callees and its pool jobs (`rec_jobs_fit`). -/
def recStack (S0 : Nat) : Nat := recFrame + 8 + ProverAsm.Commit.X64.Keep.transformStack S0

/-- What the jobs read and no code writes, besides the tables of `CalleesPre`: their jump tables, the `tls_index`es of `IN_TASK`, `SCRATCH` and `WORKER_ID`, the slot of the claim's `Once`
vtable, the GOT slot of `__errno_location`, and the jobs' vtables. (`openRo` without what only the opening reads.) -/
def recRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  jumpRegions openJumps ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++
    [claimOnceSlot, (gotAddr "__errno_location", 8)] ++
    vtableRegions (dispatchVtables (whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables))

/-- **What the jobs of the recursive prover need besides `RecPre`**, as `OpenPre` gives it: the jump tables, the `tls_index`es of `SCRATCH` and `WORKER_ID`, the `Once` vtable's slot and the
GOT slot of `__errno_location`, which a claim's `Once::call` reads, all read-only data off what the run writes, the scratches off the stack, and the thread's destructor function. -/
def RecJobs [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : RecArgs) (m : MachineData) : Prop :=
  RegionsRo σ m S (a.regions ++ a.owned ++ a.psBufs.blocks) recRo ∧ RodataSafe σ pool wp T m.dmem recRo ∧ ScratchPre T sc recRo ∧ (∀ r ∈ sc.regions T, OffStack m S r.1 r.2) ∧
    (∀ j ∈ openJumps, JumpTab m.dmem j.1 j.2.length fun i ↦ j.2.getD i "") ∧ TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel) ∧ TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel) ∧
    ClaimOnceVtableAt m.dmem ∧ OnceErrnoSlot S m ∧ ScratchDtpoff sc.off ∧ CxaThreadAtexitLinked

/-- **The call's entry**: the precondition, what the jobs read, and the basis the opening's (`BasisOf`) for the weight table `W`. `BasisOf` gives the shape of the terms, by which the jobs'
bounds checks hold: `low_vars = 10` as `16 ≤ μ`, the sizes of `gamma`, of the patterns' and of the rings' tables. -/
structure RecEntry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m : MachineData) : Prop where
  pre : RecPre rt S σ T pool wp tb cell sc a m
  jobs : RecJobs S σ T pool wp sc a m
  weight : W.size = 2 ^ a.μ ∧ a.B.Represents a.μ W
  basis : ∃ (layout : Layout) (point : List E) (rest : List ClaimDesc), ProverAsm.Model.Whir.StackOpen.BasisOf a.stack.toArray a.μ layout point rest a.B ∧
    point.length = (layout.placement qkeccak).variableCount ∧ point.length ≤ a.μ
  queries : ∀ level ∈ a.levels, 0 < level.queries

end ProverAsm.Contract.Whir

end
