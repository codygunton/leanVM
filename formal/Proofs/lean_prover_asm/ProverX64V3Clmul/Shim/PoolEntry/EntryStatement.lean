module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverX64V3Clmul.Shim.PoolEntry.PlacementStatement
public import ProverAsm.Contract.Prove.ReadyState
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Runtime.X64.LoneClaim
public import ProverX64V3Clmul.Runtime.HoleRt
public import ProverX64V3Clmul.Runtime.SetupStopDef
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0

/-!
# The build's entry, the pool's first setup and the library of a claim, the statement

- `P05BuildEntry`: the runtime's part of the state at directive 118 of `cpu::prove_execution`, with a pool or without.
- `P05BuildColdSetup`: the first setup of `POOL` in the build, from the call of the initializer.
- `P05ClaimLib`: the contracts that a claim uses that runs on the dispatcher's thread alone.
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The contracts of the runtime that a claim uses alone on the dispatcher's thread, at `rt.budget`: for `rt` and
for the runtime that owns the hole. `LibDf`: `bcmp` and the two setups return with the direction flag clear. -/
def P05ClaimLib [Host] (rt : Runtime) (tb cell : BitVec 64) (off : Nat) : Prop :=
  ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off → Contracts rt rt.budget tb cell off →
  LoneLib rt tb ∧ ∀ (d₀ : DataMem), LoneLib (ProverX64V3Clmul.Runtime.holeRt rt d₀) tb

/-- Each body is placed, its leading label too. -/
def BodiesPlaced [Host] (bodies : List (List Directive)) : Prop :=
  ∀ body ∈ bodies, ∃ k, NativeRustcX64.Placed body k

/-- The bodies of the runtime that the setup and a dispatch use. -/
def RuntimeBodies : List (List Directive) :=
  [ProverX64V3Clmul.Pool.ParallelDrain.code,
    ProverX64V3Clmul.Pool.ParallelPoolClosure0.code,
    ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code,
    ProverX64V3Clmul.Isa.OnceCall.code,
    ProverX64V3Clmul.Execute.ExecuteRunClosure0.code]

/-- The state at directive 118. `TOPOLOGY` is detected; there may be no pool. `hold` is the list of blocks that
the caller keeps, `rs` the caller's other protected regions. Both cases use the same stack and frame. -/
def BuildDispatchAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (tb : BitVec 64) (off : Nat) (hold rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  let cell := tb + addrOf workerIdDtpoffLabel
  let low := rspOf m - BitVec.ofNat 64 S
  let guarded := (low, S + 2888) :: rs
  RtPre rt S σ m ∧ StackOffLive σ low (S + 8) ∧
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m.dmem, b ∈ hold) ∧
    ∃ T < 2 ^ 64, TopologyAt T m.dmem ∧
      ((∃ line, ColdAt proveImage rt σ tb off line m ∧
        RegionsApart [(scratchCell tb off, scratchCellBytes), lineBlock line] guarded) ∨
       ∃ p wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T p wp cell sc m.dmem ∧
         (2 ≤ T → PoolPlaces σ T p wp cell sc m.dmem) ∧
         PoolPlacement σ T p wp cell sc m.dmem ∧
         ScratchPre T sc guarded ∧
         ProverAsm.Contract.Layout.BlocksOffPool σ p wp T sc.tbs m.dmem guarded)

/-- The runtime's part of the entry at directive 118. The caller gives `LeftReady` on the same state, the detected
topology, the stack and the partition of the held bytes. The placement of a pool that is there already is a premise: the
setup or the last dispatch gives it. By `Still`, the buffers of `TABLES` may be in the held list and in `M`, and no
worker and no scratch may be there. -/
def P05BuildEntry [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ k σ (M : BitVec 64 → Prop) hold rs (st : MachineState),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 118) →
    let m := st.data
    let cell := tb + addrOf workerIdDtpoffLabel
    let low := rspOf m - BitVec.ofNat 64 S
    let guarded := (low, S + 2888) :: rs
    ImageLink proveImage tb → LeftReady proveImage rt σ tb cell off M m →
    (∃ T < 2 ^ 64, TopologyAt T m.dmem) →
    RtPre rt S σ m → StackOffLive σ low (S + 8) →
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m.dmem, b ∈ hold) →
    (∀ q, InRegions guarded q → ¬ StartStatic q ∧ (M q → Still tb m.dmem q)) →
    (∀ T p wp sc, sc.tbs 0 = tb → sc.off = off → PoolReady σ T p wp cell sc m.dmem →
      PoolPlacement σ T p wp cell sc m.dmem) →
    BuildDispatchAt rt S σ tb off hold rs m

/-- The first setup of `POOL` in the build, at the call of the initializer after a dispatch chose the pool.
`TOPOLOGY` is detected, so the count of threads comes from its words. The run returns with the new pool (`SetUp`), or it
is at a stop of a setup that a run from this same call can lead to. -/
def P05BuildColdSetup [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies → PoolInitSpec rt Si tb off → ImageLink proveImage tb →
  ∀ σ line T m,
    2 ≤ T → T < 2 ^ 64 → ColdAt proveImage rt σ tb off line m →
    SetupStack proveImage Si σ tb line m → TopologyAt T m.dmem →
    Eventually (step1 Host.exe) (fun last =>
      (last.pc = retOf m ∧ rspOf last.data = rspOf m + 8#64 ∧
        ∃ σ' p wp, SetUp proveImage rt Si σ σ' tb off line T p wp m last.data) ∨
      (ProverX64V3Clmul.DispKit.SetupStop last ∧
        ProverX64V3Clmul.DispKit.RunTo Host.exe ⟨m, Kraken.label! poolInitLabel⟩ last))
      ⟨m, Kraken.label! poolInitLabel⟩

end

end Wave0.Runtime
