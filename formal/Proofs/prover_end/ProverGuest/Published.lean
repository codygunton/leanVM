module

public import ProverGuest.Input
public import ProverEnd.Published
public import Security.Corollaries
import LeanVM.Guest.EndExecFinal

/-!
# The prover on the aggregation guest, from its C entry (x86-64)

**`prove_guest`**: `prove_published_of_execute` where the input is the guest's (`guestInput`), for each node in scope (`GuestChoice.Valid`: the node's relation, the deployed limits, a rate of `1` to `4`). The premises
on the input are gone: the input is valid (`validInput_guest`), and the statement's executor completes the run (`GuestExecutionComplete`, proved in `lean_vm`). The execution is the specification's (`guestExecution`).

**Open**, all named in the statement:

- **the caller's memory**: at the entry, the struct at RDI spells `guestInput` (`LegalCall`, its field `hyp`, has `InputAt`). The aggregation calls the prover in Rust and not by this entry, so it is not such a caller;
- the linked and loaded program, the library's contracts, the bounds on the stacks and the contract of the random keys, as in `prove_published_of_execute`.

**The ends are those of `PublishedEnd`**: the run gets into the build of `prove_execution` with the retained facts, or it has another end that is listed there, among them a failed allocation, and any stop entry inside the
two setups of the pool and inside `segments::run`. That the run ends with the proof's bytes is not said.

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
open ProverX64V3Clmul.Shim.StartK (RandomStateSpec startWrites startSpec_of_library)

open LeanVM.Guest.Completeness (GuestChoice)
open ProverEnd (replayFactsOf)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`leanvm_prover_prove` on the aggregation guest**, for each node in scope, with no premise on the program, the hints, the streams or the execution. -/
theorem prove_guest
    -- The node, its witness and the rate.
    {c : GuestChoice} (hc : c.Valid)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call. Among it: the caller's struct spells `guestInput` (`I.hyp`). `hMx`: the memory of an earlier call.
    (I : LegalCall b (guestInput c.statement c.witness c.ρ) R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) :
    ∃ (ex : Execution (guestInput c.statement c.witness c.ρ).prog)
      (hex : Exec.execute (guestInput c.statement c.witness c.ρ).prog (guestInput c.statement c.witness c.ρ).input (guestInput c.statement c.witness c.ρ).adv = .ok ex),
      Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) (guestInput c.statement c.witness c.ρ) (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨ex, hex, -, -⟩ := LeanVM.Guest.EndExec.guestExecution_complete_holds c.statement c.witness hc.1 hc.2.1
  exact ⟨ex, hex, ProverEnd.prove_published_of_execute hl hm hp hcd L E hlk hxo hT0 hRC hdk hge hrk hS hSw I hMx (validInput_guest hex) hc.2.2 hex⟩

end

#guard_axioms prove_guest

end ProverGuest
