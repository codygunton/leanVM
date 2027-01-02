module

public import ProverEnd.FromProgram
public import ProverX64V3Clmul.Execute.ExecOnce.PublicationProgram
public import ProverAsm.Model.End.CallerRepr
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# The published run in one given execution of a Rust caller's call of `cpu::prove` (x86-64)

**The premise on the caller** (`ProgramCall`): a `Program` is in memory, and `cpu::prove` is called on an input for which the statement's executor halts, with hints within the limit and a rate of 1 to 4. One modeled execution `r` of this call is given (`Trace`). `CallPublication` says what it came to: 23 with the published run, 69 of `prove_execution` with it, and 118 with the
build's arguments or 112 with the range error, with the way between them; or the first listed stop, a failed allocation or an end inside a setup of `TOPOLOGY` or `POOL`. The place of the call is 0.

- **`publication_own_caller`**: `callerShape`, a program with function ranges and source lines. By reading, a compiled program has both tables. A stop inside a setup is in a call of it that `r` makes (`TopoOwn`, `PoolOwn`);
- **`publication_own_caller_warm`**: the same with the pool set up at the call (`¬ PoolUninit`). The listed stops are failed allocations only (`listedStop_none`): **no end is listed as a stop inside a setup**;
- `publication_own_program_on`, `publication_own_program_warm_on`: for each layout `shape`. The first is for any ends of the two setups, asked only where the pool is not set up.

No instance picks the layout: `shimShape` is no instance in this file.

**What is asked.** What `each_execution_from_program_on` asks of the caller (`ProgramCall`) and of the linked binary: no theorem gives it for a Rust caller, and the link to a release is open. That the pool is set up is a premise of the warm form. The library's contracts stay whole, with those of the two setups.

**Not said**: what `CallPublication` does not say, above all that the arrivals are the first ones; the return address of the call; that a warm run calls neither setup. `AllocAbort` speaks of addresses of labels: that no other stop entry has such an address is not proved and not a premise here.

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
open ProverX64V3Clmul.DispKit (OrOff PoolOwn SetupsEnd TopoOwn Trace)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (ProgramOf Spelled startProgram_iff)

attribute [-instance] shimShape

public section

variable [Host] {rt : Runtime} {T kp ke : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {r : Nat → MachineState} {ex : Execution x.prog}

/-- With no end of a setup allowed, a listed stop is a failed allocation. -/
theorem listedStop_none {b : ProverX64V3Clmul.Shim.Ctx} {q : MachineState} : ListedStop (fun _ ↦ False) (fun _ ↦ False) b tb off q ↔ AllocAbort q :=
  or_iff_left fun h ↦ (h.ends.elim id id).elim

/-- **The published run in one given execution of a Rust caller's call**, for the layout `shape` and any ends `Et`, `Ep` of the two setups. `T`: the stack below the call.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem publication_own_program_on (shape : CallShape) {Et Ep : MachineState → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`, `prove_execution` at `ke`.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (_hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : @ProgramCall shape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- Only where the pool is not set up at the call: the ends of the two setups that are allowed, or a state that is at no place of `r`.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    @CallPublication shape _ r Block PagesOf Et Ep (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off x σ program bl m 0 := by
  let := shape
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hT hSw
  exact publication_own_program hfit hl hm hke hkp L E B hge h1 h2 h3 hv hρ I ((startProgram_iff hv).2 ⟨hsp, hP⟩) hr hbase h0 hN hex

/-- **The same with the pool set up at the call**: no end inside a setup is allowed.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem publication_own_program_warm_on (shape : CallShape)
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit m.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`, `prove_execution` at `ke`.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : @ProgramCall shape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    @CallPublication shape _ r Block PagesOf (fun _ ↦ False) (fun _ ↦ False) (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off x σ program bl m 0 :=
  publication_own_program_on shape hfit hl hm hkp hke L E hRC hdk hge hT hSw hrule I hP hsp hv hρ hr hbase h0 (fun hu ↦ absurd hu hpool) hex

/-- **The published run in one given execution of a Rust caller's call, for a program with function ranges and source lines.** A stop inside a setup is in a call of it that `r` makes.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem publication_own_caller
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`, `prove_execution` at `ke`.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : @ProgramCall callerShape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    @CallPublication callerShape _ r Block PagesOf (TopoOwn r rt tb) (PoolOwn r rt tb off) (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off x σ program bl m 0 := by
  obtain ⟨_, B, -⟩ := proveLibraryDf_of_stacks hRC hdk hT hSw
  exact publication_own_program_on callerShape hfit hl hm hkp hke L E hRC hdk hge hT hSw hrule I hP hsp hv hρ hr hbase h0 (fun _ ↦ setupsEnd_run (b := progCtx kp rt T σ m) hr hbase B) hex

/-- **The same with the pool set up at the call**: the published run, or a failed allocation.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem publication_own_caller_warm
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit m.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`, `prove_execution` at `ke`.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : @ProgramCall callerShape _ rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    @CallPublication callerShape _ r Block PagesOf (fun _ ↦ False) (fun _ ↦ False) (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off x σ program bl m 0 :=
  publication_own_program_warm_on callerShape hpool hfit hl hm hkp hke L E hRC hdk hge hT hSw hrule I hP hsp hv hρ hr hbase h0 hex

end

#guard_axioms publication_own_program_on
#guard_axioms publication_own_program_warm_on
#guard_axioms publication_own_caller
#guard_axioms publication_own_caller_warm

end ProverEnd
