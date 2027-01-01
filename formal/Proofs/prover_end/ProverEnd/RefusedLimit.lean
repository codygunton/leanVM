module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePacketsLimit
public import ProverEnd.Refused
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# The published run, where an internal stop of the segments has a cause in the input and the system may refuse random bytes

`prove_published_of_execute_limit_refused`: `prove_published_of_execute_refused` with the ends `PublishedEndLimit`. A stop inside `segments::run` that is no failed allocation occurs only if `eventsFit x.adv = false`. The premises are
those of `prove_published_of_execute_refused`: no contract of `start` or of `RandomState::new` is among them.

**Which run.** The list in `StartRefusedOn` is one of some run of the machine to the state at the end. A given execution at that state may have come another way.

**Open**: as in `Refused.lean`; a correct library that gives `EINTR` twice in a row with nothing else changed does not meet `Retries`. Not said: whether an input past the limit gets to such a stop.
-/

namespace ProverEnd

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Shim.StartK (StartRefused StartRefusedOn StartRefused.on startEnds_of_library)
open ProverX64V3Clmul.DispKit (Runs RunsBy Steps)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **`prove_published_of_execute_limit`, where the system may refuse random bytes to `start`.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_published_of_execute_limit_refused {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : ProverAsm.Runtime.Hrk.PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ PublishedEndLimit (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex) st ∨
      (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st) ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  exact (prove_published_limit_ends (E := fun st ↦ StartRefused b V eno st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨b.m0, Host.addrOf b.k⟩)) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ
    (startEnds_of_library hl B hT0 hL I.image hmask) hex (replayFactsOf hex) (replayParts_of_execute hex _)).mono fun _ h ↦ h.imp_right fun h ↦ ⟨(h.1.resolve_right fun hn ↦ hn (h.2.mono fun _ h ↦ h.elim)).on (.refl _), h.2⟩

end

#guard_axioms prove_published_of_execute_limit_refused

end ProverEnd
