module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePacketsAlloc
public import ProverEnd.Published
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# The end theorem, where the segments stop only at a failed allocation

`prove_published_of_execute_alloc`: `prove_published_of_execute` with the ends `PublishedEndAlloc`. A stop inside `segments::run` is a failed allocation. **The premises are the same.**
`PublishedEndAlloc.wide` gives the ends of `prove_published_of_execute`.

**An assumption on the system**: it never hands out one block of `2 ^ 61` bytes or more. It stands in the runtime's contracts (`LiveMapped`). Without it a program whose hints look at very many cells
could make a list of events overflow.

**Open**: as in `Published.lean`.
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
open ProverX64V3Clmul.Shim.StartK (RandomStateMasked startWrites startEnds_of_keys startEnds_of_keys_or)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_published_of_execute`, where the segments stop only at a failed allocation.**
An assumption on the system, in the runtime's contracts (`hRC`): it never hands out one block of `2 ^ 61` bytes or more (`LiveMapped`).
Limit: the contract of the random keys (`RandomStateMasked`) is a premise. It excludes a refused request for random bytes.
`LibDf`: `bcmp` and the two setups return with the direction flag clear. An assumption on the process.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_published_of_execute_alloc
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set. `hrk`: the random keys.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (PublishedEndAlloc (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  exact (prove_published_alloc_ends (E := fun _ ↦ False) StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨b.m0, Host.addrOf b.k⟩)) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_of_keys_or hl B hT0 hrk I.image)
    hex (replayFactsOf hex) (replayParts_of_execute hex _)).mono fun _ h ↦ h.resolve_right (·.1)

end

#guard_axioms prove_published_of_execute_alloc

end ProverEnd
