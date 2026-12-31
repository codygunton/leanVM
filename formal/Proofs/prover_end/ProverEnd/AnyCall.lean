module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
public import ProverX64V3Clmul.Shim.StartK.OfLibrary
public import ProverX64V3Clmul.Shim.StartK.RandomStateMasked
public import ProverX64V3Clmul.Execute.ExecOnce.CallOr
import ProverEnd.ReplayParts
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# One call of Prove, for any valid input

**`prove_any_call`**: `prove_call` (`ProverX64V3Clmul/Execute/ExecOnce/AnyCall.lean`) with no premise on how the statement's executor ends, nor on its replay (`replayFactsOf`, `replayParts_of_execute`).
`start`'s contract comes from the library (`startSpec_of_library`), and the stacks from two bounds in the library's budget (`proveLibrary_of_stacks`).

Each state of the run is on the list `l`. `CallEnd` says what is on it: a return with a status that `ProveOutcome` allows (`CallEnd.outcome`), or all steps to 2658, or a named stop, or one of the two open
ends `frame` and `lost`. **`prove_any_call_closed`** has neither: for a fault too each path ends in a return, or at a named stop (`CallEndClosed.outcome`). The docstring of `AnyCall.lean` says what is not said. For the first call of a process, `legalCall_first` and `execOnlyAt_first` give the premises on its state.

**Open**: the linked and loaded program, the library's contracts, the two bounds on the stacks, and `RandomStateSpec`, the contract of the random keys.
**By reading the source, `RandomStateSpec` asks more than the pinned code gives**: it has no end for a refused request, and it speaks of states with other bytes at the constant `.LCPI1124_0`,
where the code can panic. No theorem has a complete state for this. So this theorem does not cover a real process. `CallEnd` has no end for a stop where the random keys fail.
-/

namespace ProverEnd

open ProverX64V3Clmul.DispKit (LibDf)
open NativeRustcX64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Shim.StartK (RandomStateSpec RandomStateMasked startWrites startSpec_of_library startEnds_masked)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **A legal call of `leanvm_prover_prove` with any valid input**, at any rate below `2 ^ 32`, comes to an end of `CallEnd`.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_any_call_libDf
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      CallEnd Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  exact prove_call hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate (startSpec_of_library hl B hT0 hrk) fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩

/-- `prove_any_call_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_any_call
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      CallEnd Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_any_call_libDf hl hm hp hcd hpl hks hke L E hlk hxo hT0 hRC (.of_contracts hdk hRC) hge hrk hS hSw I hMx hv hrate

/-- **`prove_any_call` with no open end** (`CallEndClosed`), from the same premises: a return with a status that the statement allows, or all steps to 2658, or a stop that has a name.
Limit: the contract of `start` (`RandomStateSpec`) is a premise. It excludes a refused request for random bytes; by reading, no real process meets it for every state.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_any_call_closed_libDf
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  exact prove_call_closed hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate (startSpec_of_library hl B hT0 hrk) fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩

/-- `prove_any_call_closed_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_any_call_closed
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_any_call_closed_libDf hl hm hp hcd hpl hks hke L E hlk hxo hT0 hRC (.of_contracts hdk hRC) hge hrk hS hSw I hMx hv hrate

/-- **`prove_any_call` with the contract of the random keys for memory with the path's constant** (`RandomStateMasked`). `RandomStateSpec` asks the keys also of memory without it, where the
pinned code panics (`RandomStateFalse.not_randomStateSpec`); `start`'s contract is asked here at Prove's one call (`startEnds_masked`). -/
theorem prove_any_call_masked
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      CallEnd Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC (.of_contracts hdk hRC) hS hSw
  exact (prove_call_or (E' := fun _ ↦ False) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate (startEnds_masked hl B hT0 hrk I.image)
    fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.resolve_right fun ⟨_, _, h⟩ ↦ h⟩

/-- **`prove_any_call_closed` with the contract of the random keys for memory with the path's constant** (`RandomStateMasked`, `startEnds_masked`). -/
theorem prove_any_call_closed_masked
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC (.of_contracts hdk hRC) hS hSw
  exact (prove_call_closed_or (E' := fun _ ↦ False) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate (startEnds_masked hl B hT0 hrk I.image)
    fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.resolve_right fun ⟨_, _, h⟩ ↦ h⟩

end

#guard_axioms prove_any_call_libDf
#guard_axioms prove_any_call
#guard_axioms prove_any_call_closed_libDf
#guard_axioms prove_any_call_closed
#guard_axioms prove_any_call_masked
#guard_axioms prove_any_call_closed_masked

end ProverEnd
