module

public import ProverGuest.Input
import ProverGuest.SpelledScope
public import ProverEnd.FromProgram
public import Security.Corollaries
import LeanVM.Guest.EndExecFinal

/-!
# `cpu::prove` on the aggregation guest, from its entry (x86-64)

**`prove_guest_from_program`**: `prove_from_program_of_execute` where the input is the guest's (`guestInput`), for each node in scope (`GuestChoice.Valid`). The input is valid (`validInput_guest`) and its execution completes (`GuestExecutionComplete`, proved in
`lean_vm`), and areas can spell it (`spelled_scope`), so none of these is a premise. This is the kind of call that the aggregation makes: it has a `Program` in memory and never uses the C entry.

**Open**, all in the statement:

- **the program in memory is the guest's** (`hP : ProgramOf`): the aggregation compiles it at run time, and no theorem speaks of the compiler;
- the caller's state (`ProgramCall`) and the premises on the process, as in `prove_from_program_of_execute`;
- the placed code is the pinned one. The aggregation's binary is another one: its compilation, its allocator and its tier selection differ. That the pinned code speaks for it is an assumption of its own.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim (ProgramOf)
open LeanVM.Guest.Completeness (GuestChoice)
open ProverEnd (replayFactsOf)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

public section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`cpu::prove` on the aggregation guest from its entry**, for each node in scope, with no premise that the input is valid or that its execution completes. -/
theorem prove_guest_from_program
    -- The node, its witness and the rate.
    {c : GuestChoice} (hc : c.Valid)
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    -- The state at the call, and the program is the guest's with this node's witness and input.
    (I : ProgramCall rt T σ (guestInput c.statement c.witness c.ρ) program bl tb off H m) (hP : ProgramOf (guestInput c.statement c.witness c.ρ) program) :
    ∃ (ex : Execution (guestInput c.statement c.witness c.ρ).prog)
      (hex : Exec.execute (guestInput c.statement c.witness c.ρ).prog (guestInput c.statement c.witness c.ρ).input (guestInput c.statement c.witness c.ρ).adv = .ok ex),
      Eventually (step1 Host.exe) (ProgramEnd Block (progCtx k rt T σ m) tb (tb + addrOf workerIdDtpoffLabel) off cd (rt.budget + 5896) (fun _ ↦ H) (guestInput c.statement c.witness c.ρ) (replayFactsOf hex)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨ex, hex, -, -⟩ := LeanVM.Guest.EndExec.guestExecution_complete_holds c.statement c.witness hc.1 hc.2.1
  exact ⟨ex, hex, ProverEnd.prove_from_program_of_execute hl hm hk hcd L E hRC hdk hge hT hSw I hP (spelled_scope hc hP) (validInput_guest hex) hc.2.2 hex⟩

end

#guard_axioms prove_guest_from_program

end ProverGuest
