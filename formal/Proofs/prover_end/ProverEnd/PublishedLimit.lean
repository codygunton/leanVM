module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePacketsLimit
public import ProverEnd.Published
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# The end theorem, where an internal stop of the segments has a cause in the input

`prove_published_of_execute_limit`: `prove_published_of_execute` with the ends `PublishedEndLimit`. A stop inside `segments::run` that is no failed allocation occurs only if some instruction's hints look at
more than `2 ^ 30 - 8` cells (`eventsFit x.adv = false`). **The premises are the same.** `PublishedEndLimit.wide` gives the ends of `prove_published_of_execute`.

**Open**: as in `Published.lean`. Not said: whether such an input gets to such a stop.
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
open ProverX64V3Clmul.Shim.StartK (RandomStateSpec RandomStateMasked startWrites startSpec_of_library startEnds_masked)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_published_of_execute` with the cause of the segments' internal stops.**
Limit: the contract of `start` (`RandomStateSpec`) is a premise. It excludes a refused request for random bytes; by reading, no real process meets it for every state.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_published_of_execute_limit_libDf
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (PublishedEndLimit AtStop AtStop AtStop C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  exact prove_published_limit hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (startSpec_of_library hl B hT0 hrk) hex (replayFactsOf hex) (replayParts_of_execute hex _)

/-- `prove_published_of_execute_limit_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_published_of_execute_limit
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (PublishedEndLimit AtStop AtStop AtStop C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_published_of_execute_limit_libDf hl hm hp hcd L E hlk hxo hT0 hRC (.of_contracts hdk hRC) hge hrk hS hSw I hMx hv hρ hex

/-- **`prove_published_of_execute_limit` with the contract of the random keys for memory with the path's constant** (`RandomStateMasked`, `startEnds_masked`). -/
theorem prove_published_of_execute_limit_masked
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (PublishedEndLimit AtStop AtStop AtStop C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC (.of_contracts hdk hRC) hS hSw
  exact (prove_published_limit_ends (E := fun _ ↦ False) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) .wide hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_masked hl B hT0 hrk I.image)
    hex (replayFactsOf hex) (replayParts_of_execute hex _)).mono fun _ h ↦ h.resolve_right (·.1)

end

#guard_axioms prove_published_of_execute_limit_libDf
#guard_axioms prove_published_of_execute_limit
#guard_axioms prove_published_of_execute_limit_masked

end ProverEnd
