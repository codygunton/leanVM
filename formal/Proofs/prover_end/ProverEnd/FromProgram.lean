module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
public import ProverX64V3Clmul.Shim.ProgramOf
public import ProverEnd.ReplayParts
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# `cpu::prove` from its entry, on the program's content (x86-64)

**`prove_from_program_of_execute`**: `prove_from_program` with the program given by its content (`ProgramOf`), and nothing asked of the replay but that the statement's executor halts (`hex`). It is `prove_published_of_execute` for a caller that has
the program in memory and calls `cpu::prove` itself.

**Open**, all in the statement: the caller's state (`ProgramCall`), that areas can spell the input (`Spelled`, on `x` alone), the placed code, the linked file, the library's contracts and the stacks, and that `DBG_PROF` is not set. The placed code is the
pinned one, and `ListPlaced` asks for all ingested functions, the C entry's among them: that a given binary has them is an assumption of its own.
-/

namespace ProverEnd

open ProverX64V3Clmul.DispKit (LibDf)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim (ProgramOf Spelled startProgram_iff)

public section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`cpu::prove` from its entry to the cuts of `prove_execution`'s build**, or to a stop, for a caller that has the program of `x` in memory, on an input for which the statement's executor halts.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_from_program_of_execute_libDf
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (_hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (ProgramEnd Block (progCtx k rt T σ m) tb (tb + addrOf workerIdDtpoffLabel) off cd (rt.budget + 5896) (fun _ ↦ H) x (replayFactsOf hex)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hT hSw
  exact prove_from_program hl hm hk hcd L E B hge h1 h2 h3 I ((startProgram_iff hv).2 ⟨hsp, hP⟩) hv hρ hex (replayFactsOf hex) (replayParts_of_execute hex _)

/-- `prove_from_program_of_execute_libDf`, on a host where every step keeps the direction flag.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_from_program_of_execute
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    (hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (ProgramEnd Block (progCtx k rt T σ m) tb (tb + addrOf workerIdDtpoffLabel) off cd (rt.budget + 5896) (fun _ ↦ H) x (replayFactsOf hex)) ⟨m, Host.addrOf k⟩ :=
  prove_from_program_of_execute_libDf hl hm hk hcd L E hRC (.of_contracts hdk hRC) hge hT hSw hrule I hP hsp hv hρ hex

end

#guard_axioms prove_from_program_of_execute_libDf
#guard_axioms prove_from_program_of_execute

end ProverEnd
