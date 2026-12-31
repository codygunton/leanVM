module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverX64V3Clmul.Execute.ExecOnce.CallAllocOnly
public import ProverX64V3Clmul.Shim.StartK.OfLibrary
public import ProverX64V3Clmul.Shim.StartK.RandomStateMasked
public import ProverX64V3Clmul.Execute.ExecOnce.AllocOnlyOr
import ProverEnd.ReplayParts
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# A call of `leanvm_prover_prove` with any valid input whose hints look at few cells: which stops are left (x86-64)

**`prove_any_call_closed_allocOnly`**: `prove_any_call_closed` with a premise more, `eventsFit x.adv = true`, and with fewer stops (`CallEndAlloc`). At any rate below `2 ^ 32`, each path ends in a return with a status that the statement allows, at 2658, or at a stop: at the entry of a
failed allocation (`AllocAbort`), or inside a call of a setup. So it is for an input on which the statement's executor fails too.

`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.

**Open**: the premises of `prove_any_call_closed`, among them `RandomStateSpec`, which excludes a refused request for random bytes; and `eventsFit x.adv = true`, which no premise of the statement gives. Coverage of a real process is not established.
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

/-- **`prove_any_call_closed` with fewer stops**, for hints that look at few cells (`hfit`): a stop is at the entry of a failed allocation, or inside a call of the setup of `TOPOLOGY` or `POOL`.
`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.
Limit: `RandomStateSpec` is a premise. It excludes a refused request for random bytes; coverage of a real process is not established.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_any_call_closed_allocOnly_libDf
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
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
      CallEndAlloc Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  exact prove_call_allocOnly hfit hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate (startSpec_of_library hl B hT0 hrk) fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩

/-- `prove_any_call_closed_allocOnly_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_any_call_closed_allocOnly
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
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
      CallEndAlloc Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_any_call_closed_allocOnly_libDf hfit hl hm hp hcd hpl hks hke L E hlk hxo hT0 hRC (.of_contracts hdk hRC) hge hrk hS hSw I hMx hv hrate

/-- **`prove_any_call_closed_allocOnly` with the contract of the random keys for memory with the path's constant** (`RandomStateMasked`). `RandomStateSpec` asks the keys also of memory
without it, where the pinned code panics (`RandomStateFalse.not_randomStateSpec`); `start`'s contract is asked here at Prove's one call (`startEnds_masked`). -/
theorem prove_any_call_closed_allocOnly_masked
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys, for memory with the path's constant.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      CallEndAlloc Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC (.of_contracts hdk hRC) hS hSw
  exact (prove_call_allocOnly_or (E' := fun _ ↦ False) hfit hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate (startEnds_masked hl B hT0 hrk I.image)
    fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.resolve_right fun ⟨_, _, h⟩ ↦ h⟩

end

#guard_axioms prove_any_call_closed_allocOnly_libDf
#guard_axioms prove_any_call_closed_allocOnly
#guard_axioms prove_any_call_closed_allocOnly_masked

end ProverEnd
