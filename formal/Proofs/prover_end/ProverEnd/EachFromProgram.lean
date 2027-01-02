module

public import ProverEnd.FromProgram
public import ProverX64V3Clmul.Execute.ExecOnce.ProgramEach
public import ProverAsm.Model.End.CallerRepr
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# Each execution of a Rust caller's call of `cpu::prove` (x86-64)

**The premise on the caller** (`ProgramCall`): a `Program` is in memory, and `cpu::prove` is called with any valid input and any rate. One modeled execution `e` of this call is given (`Trace`). It has a place `n` up to which `ProgramCallEnd` holds of its own states: they have a state at 2658 that is ready
for the commitment; or `cpu::prove` has returned an error to the caller; or `e` is at a listed stop: a failed allocation, a stop inside a setup or in `layout_of`, or an entry where `segments::run` can stop.

The statement names the layout of the program (`CallShape`) in each case; no instance picks it, as `shimShape` is no instance in this file:

- **`each_execution_from_program_on`**: for each layout `shape`;
- **`each_execution_from_caller`**: `callerShape`, a program with function ranges and source lines. By reading, a compiled program has both tables;
- `each_execution_from_program`: `shimShape`, the program that the C entry makes, without both.

**Against the C entry.** `start` does not run: its contract, the bytes of the path's constant, the C input and the memory of an earlier call at Prove's entry are no premises. **The library's contracts stay**, with `drain` and
the setups of `TOPOLOGY` and `POOL`: `cpu::prove` calls them.

**Random bytes.** `start` does not run, so its request for random bytes is not in this call. By reading, the setup of `TOPOLOGY` (`perf_cores`) makes one itself, if it runs and the thread's `KEYS` are not drawn. Its contract (`TopologyInitSpec`), a premise, has a named end for a request that does not return (`TopologyInitEnd`).

**What is asked of the caller** (`ProgramCall`), and no theorem gives it for a Rust caller. For the C entry's own call `programCall_of_prove` gives it.

- `pre`: the arguments in the registers and in memory, and the `Program` at RSI in the layout `shape`, its blocks live and off the call's stack. `callerShape` allows any function ranges and source lines within its bounds: at most `2 ^ 32` functions, lines and bytes of names. The bounds are premises;
- `shared`: the thread, the pool's memory and the statics are as a call needs them, before a first call or after one;
- `apart`, `loaded`, `tables`: the objects are apart, the executor's image is in memory, `TABLES` is built.

**What is asked beside it.** `ProgramOf`: the program in memory is the input's, by its content. `Spelled`: areas in memory can spell the input. The library's contracts, the stacks, and that `DBG_PROF` is not set.

**The link to a release is open.** `ListPlaced`, `MorePlaced` and the two `Placed` say that the pinned instructions are at their places, those of Prove and `start` among them; `BuildRunLink` and `LayoutSecs` speak of the linked file. A Rust program that is built with other options has other code, and can have another allocator:
that its binary meets these premises is an assumption of its own.

**Not said**: that a call returns a proof. Nothing is said after 2658. That no earlier state is at the same address. A stop inside a setup, in `layout_of` or inside `segments::run` names its call by a possible run. The six fills on the way to 2658 are not named, and nothing is said of a later call.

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
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {e : Nat → MachineState}

/-- **Where each execution of a call of `cpu::prove` comes to**, for a caller that has the program in memory with the layout `shape`, any valid input and any rate. `T`: the stack below the call.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem each_execution_from_program_on (shape : CallShape)
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (_hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : @ProgramCall shape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨m, Host.addrOf k⟩) :
    ∃ n, Met e (@ProgramCallEnd shape _ Block (progCtx k rt T σ m) tb off cd (rt.budget + 5896) H x program bl) n := by
  let := shape
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hT hSw
  exact program_call_trace hl hm hk hcd L E B hge h1 h2 h3 I ((startProgram_iff hv).2 ⟨hsp, hP⟩) hv ht hbase h0 fun hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩

/-- **The same for a program with function ranges and source lines.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem each_execution_from_caller
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : @ProgramCall callerShape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨m, Host.addrOf k⟩) :
    ∃ n, Met e (@ProgramCallEnd callerShape _ Block (progCtx k rt T σ m) tb off cd (rt.budget + 5896) H x program bl) n :=
  each_execution_from_program_on callerShape hl hm hk hcd L E hRC hdk hge hT hSw hrule I hP hsp hv ht hbase h0

/-- **The same for the program that the C entry makes.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem each_execution_from_program
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : @ProgramCall shimShape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨m, Host.addrOf k⟩) :
    ∃ n, Met e (@ProgramCallEnd shimShape _ Block (progCtx k rt T σ m) tb off cd (rt.budget + 5896) H x program bl) n :=
  each_execution_from_program_on shimShape hl hm hk hcd L E hRC hdk hge hT hSw hrule I hP hsp hv ht hbase h0

end

#guard_axioms each_execution_from_program_on
#guard_axioms each_execution_from_caller
#guard_axioms each_execution_from_program

end ProverEnd
