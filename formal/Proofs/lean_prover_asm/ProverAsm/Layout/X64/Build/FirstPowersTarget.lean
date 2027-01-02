import ProverAsm.Contract.Layout.Build
import ProverAsm.Contract.Prove.ColdFirst
import ProverAsm.Contract.Prove.ColdEnv
import ProverAsm.Contract.Prove.LayoutPlaced
import ProverAsm.Contract.Prove.ProveLibraryDf
import ProverAsm.Contract.Prove.ProveToOod
import ProverAsm.Contract.Prove.RunCode
import ProverAsm.Layout.X64.Build.Cuts
import ProverAsm.Layout.X64.Build.Front
import ProverAsm.Layout.X64.Build.Stops
import ProverAsm.Layout.X64.Build.FirstPowersCold
import ProverAsm.Layout.X64.Build.FirstPowersReady
import ProverAsm.Runtime.X64.FailStop
import ProverAsm.Runtime.X64.LoneClaim
import ProverAsm.Heavy

/-!
# C7.02: the first powers on the build's route, 118 to 339

`FirstPowers`: from the build's start (directive 118 of `prove_execution`) the run reaches the powers' table at 339, or a failed
allocation, or on the cold route a named end inside `POOL`'s setup that this run calls. Its two routes are those of every real
run: `TOPOLOGY` is set at 118 on each path (`Handoff.Entry.dispatch`, `Contract/Prove/Handoff/Defs.lean`, which
`Handoff.entry_at118` and `Handoff.start118_pool` give at 118), with a ready pool (`BuildPre`) or with none (`ColdBuildPre`).

The statement is the text of `drafts/targets/C7.02.lean` with its bundles (`Bundles.lean`); `FirstPowers_holds` proves it from
main's `first_powers_ready` and `first_powers_cold_at`. The premises on the state at 118 are checked on real runs (row `C7.02`).
For the ready route `Runtime.Witness.Joint.WriterStart` (`build_pre_two`) has a state that meets `BuildPre`, and `Runtime.Witness.Joint.WarmState` one that
meets `WarmStart`, each with a pool of two threads. No run is shown to come to either. No example of a state is proved for the cold route.
-/

namespace Deployment.C7.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Witness.Columns
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

/-- **Every ingested function of the pinned prover is placed** (P.10's `ListPlaced` and `MorePlaced`). -/
structure ProverCode [Host] : Prop where
  list : ListPlaced
  more : MorePlaced

/-- **C7's build**: every ingested function placed (`ProverCode`), the runtime's contracts at `rt.budget` (`drain`'s up to the
workers' `Sw`), `bcmp` and the two setups returning with the direction flag clear (`LibDf`), the workers' stack, the read-only
data that the build and the pool's threads read kept apart (`BuildRunLink`), `drain`'s contract on the machine at each stack from
`rt.budget + 48` to the workers' (`DrainSpecMachine`), `__rust_alloc`'s (`RustAllocSpec`), the C library's on a lone claim's
thread (`LoneLib`), and `__cxa_thread_atexit_impl` linked (the build's jobs reach std's `linux_like::register`). -/
structure BuildCalls [Host] (rt : Runtime) (Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  code : ProverCode
  contracts : RuntimeContracts rt rt.budget Sw tb cell off
  df : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off
  worker : rt.budget + 51888 ≤ Sw
  link : ProverAsm.Contract.Prove.EntryImage.BuildRunLink
  drain : ∀ Sd, rt.budget + 48 ≤ Sd → Sd ≤ Sw → DrainSpecMachine rt Sd cell off
  rustAlloc : RustAllocSpec rt rt.budget
  lone : ProverAsm.Runtime.LoneLib rt tb
  cxa : CxaThreadAtexitLinked

/-- **The stack at the build's start** (`BuildPre`'s `S`, directive 118) that main's segment theorems ask of it, with the
library's stack, the drain's, the lanes', the sort's and D3's at their least values under `BuildCalls`:
- `drain`: `Sd + drainFrame + 8 ≤ S` at `Sd = rt.budget + 48` (`front_run`, `D2.d2_run`, `build_1856_fail`);
- `lanes`: `Sr + 8 ≤ S` with `Sl + 1400 ≤ Sr`, `744 ≤ Sl`, `linearStack ≤ Sl`, `rt.budget ≤ Sl` (`S3.s3_run`, `build_1856_fail`);
- `sort`: `Ss + 8 ≤ S` at `Ss = 13696` (`build_1856_fail`, `SortS.of_placed`);
- `site`: `Sd + 768 ≤ S` with `S'' + 2728 ≤ Sd`, `linearStack ≤ S'' + 1328`, `rt.budget ≤ S''` (`D3.run_site`). -/
structure BuildStack (rt : Runtime) (S : Nat) : Prop where
  drain : rt.budget + 48 + drainFrame + 8 ≤ S
  lanes : max rt.budget (max 744 ProverAsm.Statement.Keccak.linearStack) + 1400 + 8 ≤ S
  sort : 13696 + 8 ≤ S
  site : max rt.budget (ProverAsm.Statement.Keccak.linearStack - 1328) + 2728 + 768 ≤ S

local notation "code" => ProverX64V3Clmul.Prove.CpuProveExecution.code

/-- The premise of C7.02 at 118: the facts of both routes, and the route's own. The ready route: `BuildPre`. The cold route,
`TOPOLOGY` set to `n` threads and `POOL` not set up: `ColdAt` and main's start with no pool (`ColdBuildPre`, of a run of some
program over some memory and steps), in Prove's image. -/
def StartAt118 [Host] (I : Image) (rt : Runtime) (S : Nat) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (line : BitVec 64 × Nat) (σ : RtState) (a : BuildArgs) (n : Nat) (m : MachineData) : Prop :=
  a.At proveBuildLoc m m.dmem ∧ proveBuildLoc.liveIn m ∧ m.df = false ∧
    (rspOf m).toNat % 16 = 0 ∧ RtPre rt S σ m ∧
    FragmentFrame σ pool wp cell T sc S proveBuildLoc.frameBytes (proveBuildLoc.frame m) m
      (ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ∧
    (BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m ∨
      (ColdAt I rt σ tb sc.off line m ∧ I = proveImage ∧ ∃ (prog : LeanIsaProgram) (κ : Nat)
        (img : MemoryImage κ) (steps : Array Step),
        ProverAsm.Layout.X64.Build.ColdBuildPre rt S σ tb sc.off line prog img steps a n m))

/-- C7.02's state at 339 from the start `m`, with the arguments' clause `Args m m'`: RSP as at 118, R13 the powers'
table (`KsAt` of `gPowers`); the runtime after the ready route's dispatch (`DispatchRt`), or on the cold route the
process still with no pool (`ColdAt`, every live block kept) or the pool that this run set up (ready, for `n` threads,
every live block but the start's scratch line kept); the buffer live if it has a word. -/
def At339 [Host] (I : Image) (rt : Runtime) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (line : BitVec 64 × Nat)
    (σ : RtState) (a : BuildArgs) (n : Nat) (Args : MachineData → MachineData → Prop) (m m' : MachineData) : Prop :=
  rspOf m' = rspOf m ∧ KsAt m'.dmem (reg m' .r13) (gPowers a.run.span).toList ∧ Args m m' ∧ ∃ σ' lines,
    (DispatchRt rt σ σ' pool wp cell T sc [] lines m m' ∨
      (ColdAt I rt σ tb sc.off line m ∧ ((ColdAt I rt σ' tb sc.off line m' ∧ KeepsLive σ σ') ∨
        ∃ p wp' sc', RtAt rt σ' m'.dmem ∧ PoolReady σ' n p wp' cell sc' m'.dmem ∧
          ∀ b ∈ σ.live, b ≠ lineBlock line → b ∈ σ'.live))) ∧
    (a.run.span = 0 ∨ (reg m' .r13, 8 * a.run.span) ∈ σ'.live)

/-- **C7.02, `g_powers` at 118 → 339**, on the two routes of `StartAt118`: a ready pool, or none with `TOPOLOGY` set, which every
run has at 118 (`Handoff.Entry.dispatch`). The caller owns the build's objects and the ABI frame. `r13` is the live powers pointer
at 339, consumed by S2 and later fills. The host places `g_powers`, `TABLES`' init and the dispatch's code, under the runtime's
contracts (`BuildCalls`, with `Sw` bytes for a worker).
The ends: a failed allocation (`FailStop`); on the cold route also a named end inside the setup of `POOL` that this run calls,
at `Si` bytes of stack (`ColdEndStop`: one of the ends that `PoolInitEnd` names for that call, at `rt`, as main's route to 339,
`cold_339C`, runs at `rt`), with `rt.budget + 8 ≤ Si` (the setup's contract, `LibDf.pool`, is at `rt.budget`) and `Si + 8 ≤ S`.
`StopFacts` refutes the build's panics.
**Not said: first arrival.** A run may come to 339 before, in another state, and stop after that. That note comes from the end
theorem that uses this row, taken at the host whose code at the exits is data (P.08's `exitHost`). -/
def FirstPowers [Host] (I : Image) (rt : Runtime) (S Sw Si : Nat) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (line : BitVec 64 × Nat) : Prop :=
  ∀ k, Placed code k → BuildCalls rt Sw tb cell sc.off → BuildStack rt S →
    rt.budget + 8 ≤ Si → Si + 8 ≤ S → ∀ σ a,
    ProverAsm.Layout.X64.Build.StopFacts a → ∀ n m, StartAt118 I rt S T pool wp cell tb sc line σ a n m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 339) ∧
        At339 I rt T pool wp cell tb sc line σ a n (fun m m' ↦ a.At proveBuildLoc m m'.dmem) m st.data) ∨
      FailStop st ∨ (ColdAt I rt σ tb sc.off line m ∧ ColdEndStop rt Si tb sc.off ⟨m, Host.addrOf (k + 118)⟩ st))
      ⟨m, Host.addrOf (k + 118)⟩

/-- **`FirstPowers`**: the ready route from `first_powers_ready`, the cold route from `first_powers_cold_at`, each with the contracts
of `BuildCalls` and the stack of `BuildStack`. -/
theorem FirstPowers_holds [Host] (I : Image) (rt : Runtime) (S Sw Si : Nat) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (line : BitVec 64 × Nat) :
    FirstPowers I rt S Sw Si T pool wp cell tb sc line := by
  intro k hp B BS h1 h2 σ a hf n m ⟨_, _, _, _, _, _, hroute⟩
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, -⟩ :=
    (ProverAsm.Contract.Prove.PlacedCode.runCode B.code.list B.code.more hp).build
  have hw := B.worker
  have hs := BS.drain
  have e2 : drainFrame = 128 := rfl
  rcases hroute with hB | ⟨hc, hI, prog, κ, img, steps, C⟩
  · -- the ready route
    have : ProverAsm.Layout.X64.Build.StopOk FailStop a := ⟨fun _ h ↦ h, .inl hf⟩
    refine (ProverAsm.Layout.X64.Build.first_powers_ready (Stp := FailStop) hp hcb.gPowers hB (Sr := rt.budget)
      (by omega) B.lone.malloc B.lone.tls B.lone.plt (B.drain (rt.budget + 48) (by omega) (by omega)) (by omega) hs
      (by omega)).mono fun st h ↦ ?_
    rcases h with ⟨hpc, hrsp, hks, hat, σ', hD, hlive⟩ | hstop
    · exact .inl ⟨hpc, hrsp, hks, hat, σ', sc.lines, .inl hD, hlive⟩
    · exact .inr (.inl hstop)
  · -- the cold route
    subst hI
    refine (ProverAsm.Layout.X64.Build.first_powers_cold_at hf (B.df.pool.up (by omega)) hp hcb.gPowers C (by omega)
      h2 (B.drain (rt.budget + 48) (by omega) (by omega)) (by omega) hs (by omega) (Sr := rt.budget) (by omega)
      B.lone.malloc B.lone.tls B.lone.plt).mono fun st h ↦ ?_
    rcases h with ⟨hpc, hrsp, hks, hat, σ', hpost, hlive⟩ | hstop
    · exact .inl ⟨hpc, hrsp, hks, hat, σ', fun _ ↦ (0, 0), .inr ⟨hc, hpost⟩, hlive⟩
    · exact .inr (.inr ⟨hc, hstop⟩)

#guard_axioms FirstPowers_holds

end Deployment.C7.Target
