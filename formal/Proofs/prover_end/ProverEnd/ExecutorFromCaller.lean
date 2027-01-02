module

public import ProverEnd.FromProgram
public import ProverX64V3Clmul.Execute.ExecOnce.ExecutorAtProgram
public import ProverAsm.Contract.Prove.SetupsSet
public import ProverAsm.Model.End.CallerRepr
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# The executor in one given execution of a Rust caller's call of `cpu::prove` (x86-64)

**The premise on the caller** (`ProgramCall`): a `Program` is in memory, and `cpu::prove` is called on an input for which the statement's executor halts, with hints within the limit and a rate of 1 to 4. One modeled execution `r` of this call is given (`Trace`). `ExecutorAtProgram` says what the executor does in it: the first arrival at `execute_once`, the call of `segments::run`, each pass of the model's run with its walks, its launch and the join, and the whole call in order.

- **`executor_at_caller`**: `callerShape`, a program with function ranges and source lines. By reading, a compiled program has both tables. A stop inside a setup is in a call of it that `r` makes (`TopoOwn`, `PoolOwn`), at a named end of its contract (`TopologyInitEnd`, any stop entry among them; `PoolInitEnd`);
- **`executor_at_caller_warm`**: the same with the pool set up at the call. **A failed allocation is the only stop** (`ColdOrAbort.warm`). `executor_at_caller_set`: with both `TOPOLOGY` and `POOL` set up (`SetupsSet`), as a caller may know it;
- `executor_at_program_on`: for each layout `shape`, and any ends of the two setups, asked only where the pool is not set up.

The places of the single functions are no premise: `ListPlaced` gives them, and the conclusion names them (`ExecutorPlaced`). No instance picks the layout: `shimShape` is no instance in this file.

**Random bytes.** `start` does not run, so its request for random bytes is not in this call. By reading, the setup of `TOPOLOGY` (`perf_cores`) makes one itself, if it runs and the thread's `KEYS` are not drawn. Its contract (`TopologyInitSpec`), a premise, has a named end for a request that does not return (`TopologyInitEnd`).

**What is asked of the caller.** `ProgramCall`: the arguments, the `Program` in the layout, the shared memory, the image and the tables. `ProgramOf`, `Spelled`: the program in memory is the input's. `owned Lw`: the blocks that the witness's vectors own are live and apart. The stack `T`. No theorem gives this for a Rust caller. That they do not exclude each other: `caller_ends_together` (`CallerEndsTogether.lean`), on a model. That the pool is set up is a premise of the last two forms.

**Not said**: what `ExecutorAtProgram` does not say; that a warm run calls neither setup. `AllocAbort` speaks of addresses of labels: that no other stop entry has such an address is not proved and not a premise here.

**A premise that the release does not meet today.** `ListPlaced` is true of the linked test file of P.02 and false of the released library, which is another build (another allocator, compiler and link step). The theorems say nothing of the release.
-/

namespace ProverEnd

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (CallShape callerShape shimShape)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (OrOff PoolOwn SetupsEnd TopoOwn Trace)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Shim (CpuProvePreGot ProgramOf Spelled startProgram_iff)

attribute [-instance] shimShape

/-- **`ExecutorAtProgram`, with the places of the functions**: `prove_execution` at `cd`, `execute_with` at `kw`, `execute_once` at `k`, `segments::run` at `ks` and `walk::<Mem>` at `ke`, each with its code there. The facts on the replay are those of the halting execution `hex`. -/
@[expose] public def ExecutorPlaced [CallShape] [Host] (Et Ep : MachineState → Prop) (Block : Type) (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S kp : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (ex : Execution x.prog)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) : Prop :=
  ∃ cd kw k ks ke, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd ∧ Placed ExecuteExecuteWith.code kw ∧ Placed ExecuteExecuteOnce.code k ∧ Placed SegmentsRun.code ks ∧ Placed ExecuteMem.code ke ∧
    ExecutorAtProgram Et Ep Block r b tb off cd S kp kw k ks ke H x (replayFactsOf hex) program bl

public section

/-- The executor's functions and `prove_execution` are in the program. -/
private theorem places [Host] (h : ListPlaced) : (∃ k, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) ∧ (∃ k, Placed ExecuteExecuteWith.code k) ∧ (∃ k, Placed ExecuteExecuteOnce.code k) ∧ (∃ k, Placed SegmentsRun.code k) ∧
    ∃ k, Placed ExecuteMem.code k := by
  have key : ∀ (a b : Nat) {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun a b _ l F ha hb ↦ h (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  exact ⟨key 9 1 rfl rfl, key 2 9 rfl rfl, key 2 8 rfl rfl, key 2 67 rfl rfl, key 2 16 rfl rfl⟩

variable [Host] {rt : Runtime} {T kp : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl Lw : List HeapBlock} {tb : BitVec 64} {off Sw : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {r : Nat → MachineState} {ex : Execution x.prog}

/-- **The executor in one given execution of a Rust caller's call**, for the layout `shape` and any ends `Et`, `Ep` of the two setups. `T`: the stack below the call.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem executor_at_program_on (shape : CallShape) {Et Ep : MachineState → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (_hrule : CallRule m)
    -- The state at the call, and the program is the input's. `Lw`: the blocks that the witness's vectors own.
    (I : @ProgramCall shape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hpre : CpuProvePreGot (@owned shape Lw) rt T σ x program bl x.rho m)
    (hin : InputsOff (@owned shape Lw) H (fun _ ↦ False) T σ program bl m) (hLw : ∀ c ∈ Lw, c ∈ σ.live) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- Only where the pool is not set up at the call: the ends of the two setups that are allowed, or a state that is at no place of `r`.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    @ExecutorPlaced shape _ Et Ep Block r (progCtx kp rt T σ m) tb off (rt.budget + 5896) kp H x ex hex program bl := by
  let := shape
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hT hSw
  obtain ⟨⟨cd, hcd⟩, ⟨kw, hkw⟩, ⟨k, hpl⟩, ⟨ks, hks⟩, ⟨ke, hke⟩⟩ := places hl
  exact ⟨cd, kw, k, ks, ke, hcd, hkw, hpl, hks, hke, executor_at_program hfit hl hm hkp hcd hkw hpl hks hke L E B hge h1 h2 h3 I ((startProgram_iff hv).2 ⟨hsp, hP⟩) hpre hin hLw hv hρ hr hbase h0 hN hex _ (replayParts_of_execute hex _)⟩

/-- **The executor in one given execution of a Rust caller's call, for a program with function ranges and source lines.** A stop inside a setup is in a call of it that `r` makes.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem executor_at_caller
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (hrule : CallRule m)
    -- The state at the call, and the program is the input's. `Lw`: the blocks that the witness's vectors own.
    (I : @ProgramCall callerShape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hpre : CpuProvePreGot (@owned callerShape Lw) rt T σ x program bl x.rho m)
    (hin : InputsOff (@owned callerShape Lw) H (fun _ ↦ False) T σ program bl m) (hLw : ∀ c ∈ Lw, c ∈ σ.live) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    @ExecutorPlaced callerShape _ (TopoOwn r rt tb) (PoolOwn r rt tb off) Block r (progCtx kp rt T σ m) tb off (rt.budget + 5896) kp H x ex hex program bl := by
  obtain ⟨_, B, -⟩ := proveLibraryDf_of_stacks hRC hdk hT hSw
  exact executor_at_program_on callerShape hfit hl hm hkp L E hRC hdk hge hT hSw hrule I hP hsp hpre hin hLw hv hρ hr hbase h0 (fun _ ↦ setupsEnd_run (b := progCtx kp rt T σ m) hr hbase B) hex

/-- **The same with the pool set up at the call**: a failed allocation is the only stop.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem executor_at_caller_warm
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit m.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (hrule : CallRule m)
    -- The state at the call, and the program is the input's. `Lw`: the blocks that the witness's vectors own.
    (I : @ProgramCall callerShape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hpre : CpuProvePreGot (@owned callerShape Lw) rt T σ x program bl x.rho m)
    (hin : InputsOff (@owned callerShape Lw) H (fun _ ↦ False) T σ program bl m) (hLw : ∀ c ∈ Lw, c ∈ σ.live) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    @ExecutorPlaced callerShape _ (fun _ ↦ False) (fun _ ↦ False) Block r (progCtx kp rt T σ m) tb off (rt.budget + 5896) kp H x ex hex program bl :=
  executor_at_program_on callerShape hfit hl hm hkp L E hRC hdk hge hT hSw hrule I hP hsp hpre hin hLw hv hρ hr hbase h0 (fun hu ↦ absurd hu hpool) hex

/-- **The same with `TOPOLOGY` and `POOL` set up at the call**, in the form that a caller may know.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem executor_at_caller_set
    -- `TOPOLOGY` and `POOL` were set up before this call.
    (hset : SetupsSet m.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (hrule : CallRule m)
    -- The state at the call, and the program is the input's. `Lw`: the blocks that the witness's vectors own.
    (I : @ProgramCall callerShape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hpre : CpuProvePreGot (@owned callerShape Lw) rt T σ x program bl x.rho m)
    (hin : InputsOff (@owned callerShape Lw) H (fun _ ↦ False) T σ program bl m) (hLw : ∀ c ∈ Lw, c ∈ σ.live) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    @ExecutorPlaced callerShape _ (fun _ ↦ False) (fun _ ↦ False) Block r (progCtx kp rt T σ m) tb off (rt.budget + 5896) kp H x ex hex program bl :=
  executor_at_caller_warm hset.pool hfit hl hm hkp L E hRC hdk hge hT hSw hrule I hP hsp hpre hin hLw hv hρ hr hbase h0 hex

end

#guard_axioms executor_at_program_on
#guard_axioms executor_at_caller
#guard_axioms executor_at_caller_warm
#guard_axioms executor_at_caller_set

end ProverEnd
