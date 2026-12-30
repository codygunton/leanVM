module

public import ProverGuest.Input
import ProverGuest.SpelledScope
import ProverGuest.EventsFitGuest
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks
public import ProverX64V3Clmul.Execute.ExecOnce.ProgramRun
public import ProverX64V3Clmul.Shim.ProgramOf
public import ProverEnd.ReplayParts
public import Security.Corollaries
import LeanVM.Guest.EndExecFinal

/-!
# One call of `cpu::prove` on the aggregation guest: each stop is at the entry of a failed allocation or inside a setup (x86-64)

**`prove_guest_program_allocOnly`**: `prove_from_program_allocOnly` where the input is the guest's (`guestInput`), for each node in scope (`GuestChoice.Valid`). The input is valid (`validInput_guest`), its execution completes (`GuestExecutionComplete`, proved in
`lean_vm`), its hints fit (`eventsFit_guest`), and areas can spell it (`spelled_scope`), so none of these is a premise. This is the kind of call that the aggregation makes: it has a `Program` in memory and does not use the C entry.

**`AllocAbort` speaks of addresses of labels.** That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.

**Open**, all in the statement:

- **the program in memory is the guest's** (`hP : ProgramOf`): the aggregation compiles it at run time, and no theorem speaks of the compiler;
- the caller's state (`ProgramCall`), the linked file, the library's contracts and the stacks. No contract of `start` or of the random keys is a premise. The setup of
  `TOPOLOGY` can ask for random bytes too (by reading); its contract allows a return or a stop entry;
- the placed code is the pinned one. The aggregation's binary is another one: its compilation, its allocator and its tier selection differ. That the pinned code speaks for it is an assumption of its own.

Nothing is said after 2658.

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
open ProverX64V3Clmul.Shim (ProgramOf startProgram_iff)
open LeanVM.Guest.Completeness (GuestChoice)
open ProverEnd (replayFactsOf replayParts_of_execute)
open ProverX64V3Clmul.DispKit (Runs Steps SetupStopOf)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

public section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`cpu::prove` on the aggregation guest from its entry, with the entries of a failed allocation as the only stops outside the two setups**, for each node in scope.
`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here. -/
theorem prove_guest_program_allocOnly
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
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨m, Host.addrOf k⟩ l st ∧
        ProgramOut AtStop AtStop AllocCause Block (progCtx k rt T σ m) tb off cd H (guestInput c.statement c.witness c.ρ) (replayFactsOf hex) program bl (⟨m, Host.addrOf k⟩ :: l) ∧
        ∀ q, RunStop .alloc AtStop AtStop AllocCause (Runs Host.exe ⟨m, Host.addrOf k⟩) (progCtx k rt T σ m) tb off cd q → AllocAbort q ∨ SetupStopOf AtStop AtStop rt tb off ⟨m, Host.addrOf k⟩ q ∨
          ∃ (m' : MachineData) (Si : Nat), Runs Host.exe ⟨m, Host.addrOf k⟩ ⟨m', Host.addrOf (cd + 118)⟩ ∧ PoolStopInOf AtStop (holeRt rt m'.dmem) Si tb off ⟨m', Host.addrOf (cd + 118)⟩ q) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨ex, hex, -, -⟩ := LeanVM.Guest.EndExec.guestExecution_complete_holds c.statement c.witness hc.1 hc.2.1
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibrary_of_stacks hRC hdk hT hSw
  exact ⟨ex, hex, prove_from_program_allocOnly (ProverAsm.Model.Segments.eventsFit_guest rfl) hl hm hk hcd L E B hge h1 h2 h3 I ((startProgram_iff (validInput_guest hex)).2 ⟨spelled_scope hc hP, hP⟩)
    (validInput_guest hex) hc.2.2 hex (replayFactsOf hex) (replayParts_of_execute hex _)⟩

end

#guard_axioms prove_guest_program_allocOnly

end ProverGuest
