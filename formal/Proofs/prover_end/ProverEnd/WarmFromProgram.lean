module

public import ProverEnd.FromProgram
public import ProverX64V3Clmul.Execute.ExecOnce.ProgramWarm
public import ProverAsm.Model.End.CallerRepr
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# A Rust caller's call of `cpu::prove` with `POOL` or `TOPOLOGY` set up, on each execution of it (x86-64)

**The premise on the caller** (`ProgramCall`): a `Program` is in memory, `POOL` is set up (`¬ PoolUninit`), and `cpu::prove` is called on an input for which the statement's executor halts, with hints within the limit and a rate of 1 to 4. One modeled execution `e` of this call is given (`Trace`). Its states up to a place `n` have
`prove_execution`'s entry, 118, 1856, 2656 and a state at 2658 that is ready for the commitment, in this order; or a return of `cpu::prove` with the error that the stack is too large; or a state at the entry of a failed allocation (`ProgramWarmEnd`). **No end is listed as a stop inside a setup.**

- **`warm_execution_from_program_on`**: for each layout `shape` of the program;
- **`warm_execution_from_caller`**: `callerShape`, a program with function ranges and source lines. By reading, a compiled program has both tables.

**`set_execution_from_program_on`**, **`set_execution_from_caller`**: only `TOPOLOGY` is set at the entry (`TopologySet`), which a process with one thread can meet too. The ends are those of `program_run_set_trace` (`ProgramRunEnd`): a stop inside `POOL`'s setup is listed, none inside `TOPOLOGY`'s. Nothing is asked of the hints' size, so an entry where `segments::run`
can stop is listed too.

`SetupsSet` (both are set) gives the premise of either form (`SetupsSet.pool`, `SetupsSet.topo`). No instance picks the layout: `shimShape` is no instance in this file.

**What is asked.** What `each_execution_from_program_on` asks of the caller (`ProgramCall`) and of the linked binary, and no theorem gives it for a Rust caller. Beside it: `POOL` is set up, the rate is 1 to 4, the hints fit (`eventsFit`) and the executor halts. That the caller has set the pool up is a premise here.
The library's contracts stay whole, with those of the two setups. **Not said**: that the run calls neither setup, and all that `program_warm_trace` and `each_execution_from_program_on` do not say.

**Random bytes.** `start` does not run, so its request for random bytes is not in this call. By reading, the setup of `TOPOLOGY` (`perf_cores`) makes one itself, if it runs and the thread's `KEYS` are not drawn. Its contract (`TopologyInitSpec`), a premise, has a named end for a request that does not return (`TopologyInitEnd`).

**A premise that the release does not meet today.** `ListPlaced` is true of the linked test file of P.02 and false of the released library, which is another build (another allocator, compiler and link step). The theorems say nothing of the release.
-/

namespace ProverEnd

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (CallShape callerShape shimShape)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Met Trace)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Shim (ProgramOf Spelled startProgram_iff)

attribute [-instance] shimShape

public section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {e : Nat → MachineState} {ex : Execution x.prog}

/-- **Where each execution of a call of `cpu::prove` with the pool set up comes to**, for a caller that has the program in memory with the layout `shape`. `T`: the stack below the call.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem warm_execution_from_program_on (shape : CallShape)
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit m.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (_hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : @ProgramCall shape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨m, Host.addrOf k⟩)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    ∃ n, Met e (@ProgramWarmEnd shape _ Block (progCtx k rt T σ m) tb off cd H x program bl) n := by
  let := shape
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hT hSw
  exact program_warm_trace hpool hfit hl hm hk hcd L E B hge h1 h2 h3 I ((startProgram_iff hv).2 ⟨hsp, hP⟩) hv hρ ht hbase h0 hex (replayFactsOf hex) (replayParts_of_execute hex _)

/-- **The same for a program with function ranges and source lines.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem warm_execution_from_caller
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit m.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : @ProgramCall callerShape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨m, Host.addrOf k⟩)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    ∃ n, Met e (@ProgramWarmEnd callerShape _ Block (progCtx k rt T σ m) tb off cd H x program bl) n :=
  warm_execution_from_program_on callerShape hpool hfit hl hm hk hcd L E hRC hdk hge hT hSw hrule I hP hsp hv hρ ht hbase h0 hex

/-- **Where each execution of a call of `cpu::prove` with `TOPOLOGY` set comes to**, for a caller that has the program in memory with the layout `shape`. `T`: the stack below the call.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem set_execution_from_program_on (shape : CallShape)
    -- `TOPOLOGY` is set at the entry. Nothing is asked of `POOL`.
    (htopo : TopologySet m.dmem)
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (_hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : @ProgramCall shape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨m, Host.addrOf k⟩)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    ∃ n, Met e (@ProgramRunEnd shape _ true (fun _ ↦ False) (ProverX64V3Clmul.Execute.ExecOnce.PoolStops (progCtx k rt T σ m) tb off) Block (progCtx k rt T σ m) tb off cd (rt.budget + 5896) H x program bl) n := by
  let := shape
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hT hSw
  exact program_run_set_trace htopo hl hm hk hcd L E B hge h1 h2 h3 I ((startProgram_iff hv).2 ⟨hsp, hP⟩) hv hρ ht hbase h0 hex (replayFactsOf hex) (replayParts_of_execute hex _)

/-- **The same for a program with function ranges and source lines.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem set_execution_from_caller
    -- `TOPOLOGY` is set at the entry. Nothing is asked of `POOL`.
    (htopo : TopologySet m.dmem)
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : @ProgramCall callerShape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨m, Host.addrOf k⟩)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    ∃ n, Met e (@ProgramRunEnd callerShape _ true (fun _ ↦ False) (ProverX64V3Clmul.Execute.ExecOnce.PoolStops (progCtx k rt T σ m) tb off) Block (progCtx k rt T σ m) tb off cd (rt.budget + 5896) H x program bl) n :=
  set_execution_from_program_on callerShape htopo hl hm hk hcd L E hRC hdk hge hT hSw hrule I hP hsp hv hρ ht hbase h0 hex

end

#guard_axioms warm_execution_from_program_on
#guard_axioms warm_execution_from_caller
#guard_axioms set_execution_from_program_on
#guard_axioms set_execution_from_caller

end ProverEnd
