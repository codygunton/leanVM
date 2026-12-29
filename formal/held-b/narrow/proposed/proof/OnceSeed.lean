import ProverX64V3Clmul.Execute.Wave0.RealSeed

/-!
# PROPOSED form of `executionSeed`'s second conjunct, and its proof (x86-64)

`execute_once`, from the entries that the published run's call of `cpu::prove` makes (`PublishStart`, `ExecLoaded`, `ExecuteOncePre`: `once_closed`'s own premises), to the interpreter's call.
The frozen text describes the entry by separate facts, which are not enough (E27, E28, E30); its stop is too narrow for a setup of the pool (E29): here a caller's `Stp`. The conclusion gives
`segments::run`'s call with its OWN write set (`OwnCall`), from which the passes go on (`first_pass`, `pass_at_head`), and the bounds that P.06's second clause needs (`SeededCall.callBounds`).
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input SliceAt AtAllocFailure OutputWritten)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (Plan Mem Run WalkState ExecError maxCells planNew walk)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver mergeAll reach prep Walk
  segmentCount parLo)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.DispKit (ColdStop)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (ValidInput)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Execute.ExecOnce

/-- **The bounds of P.06's second clause hold at the real call.** -/
theorem SeededCall.callBounds [Host] {rt : Runtime} {S ks off Sd : Nat} {tls cell : BitVec 64} {x : Input} {program : ProverAsm.Model.Shim.Program} {c : SegRun.Top.Ctx}
    (h : SeededCall rt S ks tls cell off Sd x program c) : CallBounds c :=
  ⟨by rw [h.seed]; exact seed_sizes, h.own.rest.threads, h.own.pre.tabReads, h.own.pre.planOff⟩

/-- **P.06, the execution seed: `execute_once`** (proposed). -/
def OnceSeedProposed [Host] (rt : Runtime) (libcStack workerStack : Nat) (tls : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls (tls + addrOf workerIdDtpoffLabel) off → DfKept →
  ∀ (k ks ke S0 S Sc ρ : Nat) (seg : Bool) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl0 bl : List HeapBlock) (σ0 σ : RtState) (H0 H : BitVec 64 → Prop)
    (m0 m : MachineData) (Stp : MachineState → Prop),
    Placed ExecuteExecuteOnce.code k → Placed SegmentsRun.code ks → Placed ExecuteMem.code ke → OnceCode →
    PublishStart (rt.withBudget libcStack) tls off S0 x program bl0 ρ σ0 H0 m0 → ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tls off →
    Shim.StartProgram x program → ValidInput x → program.decoded.mainFrame < maxCells → EnvLookupSite (rt.withBudget libcStack) (S + segRunFrame) off →
    libcStack + 6128 ≤ Sc → Sc + SegRun.workerFrame ≤ workerStack → Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame →
    (∀ st, ColdStop st → Stp st) → StopsOk Stp →
    ExecuteOncePre (publishVocab tls off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr (rt.withBudget libcStack) (S + segRunFrame + frameSize)
      σ H x program bl seg m →
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨
      SeedReached (rt.withBudget libcStack) S k ks ke tls (tls + addrOf workerIdDtpoffLabel) off (Sc + SegRun.workerFrame) x program seg st) ⟨m, Host.addrOf k⟩

/-- **It holds**, from its own premises only. -/
theorem onceSeed_proposed [Host] {rt : Runtime} {libcStack workerStack off : Nat} {tls : BitVec 64} : OnceSeedProposed rt libcStack workerStack tls off :=
  fun hRC hdk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hps hke hcode hs loaded hsp hv hmf henv h1 h2 h3 hStp hst h ↦
    real_seed hp hps hke hcode hs loaded hsp hv hmf hRC hdk henv h1 h2 h3 hStp hst h

end Wave0.Execution

#guard_axioms Wave0.Execution.SeededCall.callBounds
#guard_axioms Wave0.Execution.onceSeed_proposed
