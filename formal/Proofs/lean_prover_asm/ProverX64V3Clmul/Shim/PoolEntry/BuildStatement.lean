module

public import ProverX64V3Clmul.Shim.PoolEntry.FillStatement
public import ProverX64V3Clmul.Shim.PoolEntry.Rest
public import ProverAsm.Contract.Sort.Hole
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure0
public import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure3Closure0
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure5Closure2
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure5Closure3Closure0

/-!
# The pool over the build, the statement for each state, and P.05 as a whole

- `P05BuildProgress`: from each state at directive 118 of `cpu::prove_execution` that has `BuildPre` and the pool's placement, the run comes to 2656 with the pool after one
  `DispatchRt`, its placement and `IN_TASK` clear, or to a stop. It says nothing of the witness. A state with no pool and two threads or more does not have `BuildPre`.
- `P05BuildProgressWith X`: the same with one more fact `X` of the entry.
- `P05JoinedReturn`, `P05`: the three joined returns, and the twelve clauses.
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The functions that the build runs up to the committed columns, beside `cpu::prove_execution` and the fills. -/
def BuildBodies : List (List Directive) :=
  [ProverX64V3Clmul.Runtime.ReserveCore.code,
    ProverX64V3Clmul.Pool.Closure0Closure0.code,
    ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code,
    ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code,
    ProverX64V3Clmul.Witness.Closure5Closure2.code,
    ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code]

/-- The stacks up to the build's allocated window: `Sr` for the library, `Sd` for a worker, `Si` for a setup, `Ss` for the sort. -/
structure BuildWindowBudget (Sbuild Sr Sd Si Ss : Nat) : Prop where
  reserve : Sr + 136 ≤ Sbuild
  setup : Si + 8 ≤ Sbuild
  drain : Sd + drainFrame + 8 ≤ Sbuild
  sort : Ss + 8 ≤ Sbuild
  padding : ProverAsm.Statement.Keccak.linearStack + 1408 ≤ Sbuild

/-- The stacks up to 2656: `S2` for a linear call in a claim, `Sm` for the last copies. -/
structure BuildFullBudget (rt : Runtime) (Sbuild Sr Sd Si Ss S2 Sm : Nat) : Prop
    extends BuildWindowBudget Sbuild Sr Sd Si Ss where
  workerRuntime : rt.budget ≤ S2
  claim : S2 + 2728 ≤ Sd
  linear : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328
  inlineClaim : Sd + 768 ≤ Sbuild
  laterCopy : Sm + 488 ≤ Sbuild
  fillClaim : rt.budget + 4312 ≤ Sd
  fillDrain : 72464 + Sd + drainFrame + 8 ≤ Sbuild
  fillLibc : Sr + 72464 + 8 ≤ Sbuild
  fillSetup : Si + 72464 + 8 ≤ Sbuild

open ProverAsm.Contract.Layout in
/-- **The pool over the build**, from each state with `BuildPre` and the placement. -/
def P05BuildProgress [Host] (rt : Runtime) (S Sw Sbuild : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ BuildBodies ++ FillBodies) → RuntimeContracts rt S Sw tb cell off →
  ∀ k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm → S ≤ Sj → Sj ≤ Sw →
    S ≤ Si → PoolInitSpec rt Si tb off → P05BuildColdSetup rt Si tb off →
    MemcpySpec rt Sm → P05HoleWait rt S Sw cell off → P05ClaimLib rt tb cell off →
    Sb + 8 ≤ Sbuild → Sl + 8 ≤ Sbuild → Sp + 8 ≤ Sbuild → Sf + 8 ≤ Sbuild → Ss + 8 ≤ Sbuild →
    S ≤ SdFill → SdFill ≤ Sw → rt.budget + 4312 ≤ SdFill →
    S + 72464 ≤ Sf → Si + 72464 ≤ Sf → 72464 + SdFill + drainFrame ≤ Sf →
    RustAllocSpec rt S →
    ProverAsm.Statement.RawVec.ReserveSpecFor ProverAsm.Statement.RawVec.coreReserveSym 24 8 true rt S →
    MemSpecs rt rt.budget → (∀ kind, ProverAsm.Layout.TableFill.FillClaimIn rt SdFill kind) →
    GPowersJobSpec rt Sj off cell → PadTailJobSpec rt Sj off cell → MemoryImageJobSpec rt Sj off cell →
    BytecodeCountersJobSpec rt Sj off cell → ProverAsm.Witness.X64.Lanes.LanesSpec rt Sl →
    ProverAsm.Statement.Keccak.LinearSpec → BlockLanesIntoSpec rt Sb → NCommittedSpec → PaddingSpec rt Sp →
    P05TableFillReturn rt S Sw Sf SdFill cell tb off → IpnsortSpec rt Ss →
    ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 118)) (Host.addrOf (k + 2656))
        (fun m => BuildPre rt Sbuild σ T p wp cell tb sc proveBuildLoc a m ∧
          PoolPlacement σ T p wp cell sc m.dmem)
        (fun m m' => ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0)

open ProverAsm.Contract.Layout in
/-- `P05BuildProgress` with the fact `X` of the entry beside its precondition: `X Ss Sp a`, for the stacks of the sort and of the padding, and the arguments. -/
def P05BuildProgressWith [Host] (X : Nat → Nat → ProverAsm.Contract.Layout.BuildArgs → Prop) (rt : Runtime) (S Sw Sbuild : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ BuildBodies ++ FillBodies) → RuntimeContracts rt S Sw tb cell off →
  ∀ k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm → S ≤ Sj → Sj ≤ Sw →
    S ≤ Si → PoolInitSpec rt Si tb off → P05BuildColdSetup rt Si tb off →
    MemcpySpec rt Sm → P05HoleWait rt S Sw cell off → P05ClaimLib rt tb cell off →
    Sb + 8 ≤ Sbuild → Sl + 8 ≤ Sbuild → Sp + 8 ≤ Sbuild → Sf + 8 ≤ Sbuild → Ss + 8 ≤ Sbuild →
    S ≤ SdFill → SdFill ≤ Sw → rt.budget + 4312 ≤ SdFill →
    S + 72464 ≤ Sf → Si + 72464 ≤ Sf → 72464 + SdFill + drainFrame ≤ Sf →
    RustAllocSpec rt S →
    ProverAsm.Statement.RawVec.ReserveSpecFor ProverAsm.Statement.RawVec.coreReserveSym 24 8 true rt S →
    MemSpecs rt rt.budget → (∀ kind, ProverAsm.Layout.TableFill.FillClaimIn rt SdFill kind) →
    GPowersJobSpec rt Sj off cell → PadTailJobSpec rt Sj off cell → MemoryImageJobSpec rt Sj off cell →
    BytecodeCountersJobSpec rt Sj off cell → ProverAsm.Witness.X64.Lanes.LanesSpec rt Sl →
    ProverAsm.Statement.Keccak.LinearSpec → BlockLanesIntoSpec rt Sb → NCommittedSpec → PaddingSpec rt Sp →
    P05TableFillReturn rt S Sw Sf SdFill cell tb off → IpnsortSpec rt Ss →
    ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 118)) (Host.addrOf (k + 2656))
        (fun m => BuildPre rt Sbuild σ T p wp cell tb sc proveBuildLoc a m ∧
          PoolPlacement σ T p wp cell sc m.dmem ∧ X Ss Sp a)
        (fun m m' => ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0)

/-- The joined returns of `RowSet::append`, of a table's fill and of the build, up to a stop. -/
def P05JoinedReturn [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  P05AppendReturn rt S Sw tb cell off ∧
  (∀ Sf Sd, P05TableFillReturn rt S Sw Sf Sd cell tb off) ∧
  (∀ Sbuild, S + 8 ≤ Sbuild → P05BuildProgress rt S Sw Sbuild tb cell off)

/-- **P.05 for one runtime.** `S`: the stack of the runtime's calls; `Sw`: of a worker's claims. -/
def P05 [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  S ≤ Sw → cell = tb + addrOf workerIdDtpoffLabel → ScratchDtpoff off →
  RuntimeContracts rt S Sw tb cell off →
  P05Setup rt S tb off ∧ P05Wait rt S Sw cell off ∧ P05HoleWait rt S Sw cell off ∧
  P05ClaimLib rt tb cell off ∧ P05Dispatch rt S tb cell off ∧
  (∀ Sbuild, P05BuildEntry rt Sbuild tb off) ∧
  (∀ Si, S ≤ Si → P05BuildColdSetup rt Si tb off) ∧
  P05FreshPlacement rt S tb off ∧ P05PreservePlacement rt cell ∧
  P05JoinedReturn rt S Sw tb cell off

end

end Wave0.Runtime
