module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.LaneA
public import ProverX64V3Clmul.Runtime.RealRun.BuildState
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1
public import Bridge.ProverX64V3Clmul.Code.Keccak.WitnessXor
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# C2.06:run on a record: the KECCAK witness's run, its dispatch and its claims

Two theorems (`Layout/X64/Build/D3/RunTarget.lean`).

**`runDispatch`**: `Placed CpuProveExecution.code k`, the three placements of the run's closures, `BuildPreAt none rt₀ S σ0 T pool wp
cell tb sc proveBuildLoc a m0` (the build's start), the stacks `rt.budget ≤ S'' ≤ …`, `DrainSpecMachine`, `LoneLib`, `HoleUnmapped
m0.dmem`, and at the cut `At3 none k rt S σ0 T pool wp cell sc a it m0 l fr Ex σ inp col pad nInputs nLog padLen s`.
- **Two stops** of one thread: `build`: directive 118 of `prove_execution` (the build's start, `m0`), the first arrival; `cut`:
  directive 1856 (the KECCAK stage's start, `s`), the first arrival after `build`, same thread.
- **Ghosts**: `k`, the closures' places: on the host. `tb`: `fs_base` of the thread. `T pool wp sc`: `TOPOLOGY`'s and `POOL`'s words
  and the threads' `fs_base`s and `SCRATCH` lines. `a : BuildArgs`: read through the build's arguments at `m0` (`proveBuildLoc`).
  `inp col pad nInputs nLog padLen`: the stage's buffers at `cut` (registers and frame words, `At3`'s layout). `rt₀ rt S S'' Sd σ0 σ l fr
  Ex`: the model's runtime, stacks, blocks and lines (σ from `stop.live`).

**`runJobClaims`**: at a claim of the run's job: `RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s`, `e.data = rspOf m0 + 928`,
`e.slots = 50`, RBX = `e.nBlocks`, the columns loose, `rt.budget ≤ S''`, `DrainSpecMachine`, `HoleUnmapped s.dmem`.
- **Stops**: `build` as above (`m0`), and `job`: the claim's entry, `RunClosure1Closure0`'s directive 0, the first arrival after
  `cut` of any thread (`s`).
- **Ghosts**: `e : RunEnv` from `m0`'s frame at `+928` and the stage's buffers; `i`: the site (`site3At i`).

Here the dispatch's row; the claims' row is the same pattern with the stop `job`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

def proveExecutionSym : String := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_execution"
def runClosureSym : String := "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3runs_0E0BG_"

/-- **C2.06:run**, the dispatch. -/
def c206Run : Row where
  id := "C2.06:run"
  thm := "Deployment.C2.Target.runDispatch"
  stops := [
    { id := "pe_build", sym := some proveExecutionSym, directive := some 118 },
    { id := "pe_cut", sym := some proveExecutionSym, directive := some 1856, after := some "pe_build", sameThread := true },
    { id := "pe_job", sym := some runClosureSym, directive := some 0, after := some "pe_cut" }]
  premises :=
    placedAt "Placed Prove.CpuProveExecution.code k" ProverX64V3Clmul.Prove.CpuProveExecution.code proveExecutionSym "pe_build" ++
    placedAt "Placed KeccakGkr.RunClosure1Closure0.code kR" ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code runClosureSym "pe_build" ++
    placedAt "Placed KeccakGkr.Closure1Closure1.code kL" ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code
      "_RNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness5blockNCNCNvB4_3runs_0s_0Es_0B6_" "pe_build" ++
    placedAt "Placed Keccak.WitnessXor.code kLin" ProverX64V3Clmul.Keccak.WitnessXor.code
      "_RINvNtCs98BHyqgxN8V_20keccak256_x86v3clmul9positions6linearAyj8_NvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3xorEB14_"
      "pe_build" ++ [
    buildPremise "BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0 (at build)" "pe_build",
    model "rt.budget ≤ S'', S'' + 2728 ≤ Sd, Sd + 768 ≤ S, linearStack ≤ S'' + 1328" "the model's stacks: chosen",
    contract "DrainSpecMachine rt Sd cell sc.off",
    contract "LoneLib rt (sc.tbs 0)",
    atStop "pe_build" "HoleUnmapped m0.dmem (at build)" (fun s ↦ fits s.dataRegions && holeB s) (fun _ ↦ "a data region in the hole"),
    needs "At3 none k … s (at cut): the stage's registers, frame, buffers, and the memory kept since m0"
      "cutGhosts/at2B for the cut's layout, sameOutsideB of build and cut"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
