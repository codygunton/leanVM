module

public import ProverGuest.Input
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunLimit
public import ProverEnd.ReplayParts
public import Security.Corollaries
import ProverGuest.EventsFitGuest
import LeanVM.Guest.EndExecFinal

/-!
# One call of Prove on the aggregation guest: each stop is at the entry of a failed allocation or inside a setup (x86-64)

**`prove_guest_allocOnly`**: `prove_run_allocOnly` where the input is the guest's (`guestInput`), for each node in scope (`GuestChoice.Valid`). No premise on the input's values is left: it is valid, its execution completes, and its hints fit (`eventsFit_guest`).

**`AllocAbort` speaks of addresses of labels.** That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.

**Open**, all in the statement: the caller's struct spells `guestInput` (`I`), the linked and loaded program, the library's contracts, the stacks and the contract of `start`. `hstart` excludes a refused request for random bytes; coverage of a real process is not established.
Nothing is said after 2658.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Layout.X64.Build.S4 (FillsTo)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs SetupStopOf Steps Can namedLeg firstLeg SetupsEnd setupsEnd_of)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open scoped List
open ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute
open LeanVM.Guest.Completeness (GuestChoice)
open ProverEnd (replayFactsOf replayParts_of_execute)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **One call of Prove on the guest, with the entries of a failed allocation as the only stops outside the two setups**, for each node in scope.
`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here. -/
theorem prove_guest_allocOnly
    -- The node, its witness and the rate.
    {c : GuestChoice} (hc : c.Valid)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, the caller's struct spelling `guestInput` (`I.hyp`). `hMx`: the memory of an earlier call.
    (I : LegalCall b (guestInput c.statement c.witness c.ρ) R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    -- `start`: excludes a refused request for random bytes; coverage of a real process is not established.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb) :
    ∃ (ex : Execution (guestInput c.statement c.witness c.ρ).prog) (hex : Exec.execute (guestInput c.statement c.witness c.ρ).prog (guestInput c.statement c.witness c.ρ).input (guestInput c.statement c.witness c.ρ).adv = .ok ex),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .alloc AtStop AtStop AtStop AllocCause C₀ b tb off cd S k ks ke M t (guestInput c.statement c.witness c.ρ) (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
        ∀ q, RunStop .alloc AtStop AtStop AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocAbort q ∨ SetupStopOf AtStop AtStop b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
          ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ PoolStopInOf AtStop (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨ex, hex, -, -⟩ := LeanVM.Guest.EndExec.guestExecution_complete_holds c.statement c.witness hc.1 hc.2.1
  exact ⟨ex, hex, prove_run_allocOnly (ProverAsm.Model.Segments.eventsFit_guest rfl) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx (validInput_guest hex) hc.2.2 hstart hex (replayFactsOf hex) (replayParts_of_execute hex _)⟩

end

#guard_axioms prove_guest_allocOnly

end ProverGuest
