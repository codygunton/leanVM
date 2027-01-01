module

public import ProverX64V3Clmul.Execute.ExecOnce.FromCaller
public import ProverX64V3Clmul.Shim.ProgramOf
public import ProverEnd.ReplayParts
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# `cpu::prove` from its entry, for a program with function ranges and source lines (x86-64)

**`prove_from_caller_of_execute`**: `prove_from_program_of_execute` for a program that may have function ranges and source lines (`callerShape`). By reading, a compiled program has both tables.
The C entry's layout is no instance in this file, so a statement that names no layout is an error here.

**Open**: all that is open in `prove_from_program_of_execute`. The first is the caller's state (`ProgramCall`): that the caller's memory has this layout. The bounds in it (functions, lines and the names' bytes, each at most `2 ^ 32`) are premises.

**Random bytes.** `start` does not run, so its request for random bytes is not in this call. By reading, the setup of `TOPOLOGY` (`perf_cores`) makes one itself, if it runs and the thread's `KEYS` are not drawn. Its contract (`TopologyInitSpec`), a premise, has a named end for a request that does not return (`TopologyInitEnd`).

**A premise that the release does not meet today.** `ListPlaced` is true of the linked test file of P.02 and false of the released library, which is another build (another allocator, compiler and link step). The theorems say nothing of the release.
-/

namespace ProverEnd

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.End.Repr (callerShape shimShape)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim (ProgramOf Spelled startProgram_iff)

attribute [-instance] shimShape

public section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`cpu::prove` from its entry to the cuts of `prove_execution`'s build**, or to a stop, for a caller that has the compiled program of `x` in memory, on an input for which the statement's executor halts.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_from_caller_of_execute
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (_hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall callerShape rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (@ProgramEnd callerShape _ Block (progCtx k rt T σ m) tb (tb + addrOf workerIdDtpoffLabel) off cd (rt.budget + 5896) (fun _ ↦ H) x _ (replayFactsOf hex)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hT hSw
  exact prove_from_caller hl hm hk hcd L E B hge h1 h2 h3 I ((startProgram_iff hv).2 ⟨hsp, hP⟩) hv hρ hex (replayFactsOf hex) (replayParts_of_execute hex _)

end

#guard_axioms prove_from_caller_of_execute

end ProverEnd
