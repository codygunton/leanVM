module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverEnd.Refused
import ProverX64V3Clmul.Shim.StartK.PathMaskImage

/-!
# The published run and one call of Prove, where the system may refuse random bytes, with the path's constant from Prove's image

`prove_published_of_execute_refused` and `prove_run_of_execute_refused` take the 16 bytes of `.LCPI1124_0` at Prove's entry as a premise (`hmask`). A legal call has them already: its image
`proveImageAll` is in memory (`LegalCall.image.file`), and that image's tables have the constant with its bytes (`pathMask_of_image`). Here they come so:

- **`prove_published_of_execute_refused_image`**, **`prove_run_of_execute_refused_image`**: the two ends without `hmask`.

**Open**: as in `Refused.lean` but `hmask`.
-/

namespace ProverEnd

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Shim.StartK (StartRefusedOn pathMask_of_image)
open ProverX64V3Clmul.DispKit (RunsBy Steps)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)

-- a witness in the imports has a concrete `Host`; these theorems are for every host
set_option linter.concreteInstances false

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **`leanvm_prover_prove` to the cuts of the build, where the system may refuse random bytes to `start`**, with the path's constant from Prove's image.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_published_of_execute_refused_image {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- `hT0`: `TABLES` is not at address 0.
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex) st ∨
      (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st) ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_published_of_execute_refused (Q := Q) hl hm hp hcd L E hlk hxo hRC hdk hge hL (pathMask_of_image I.image.file) hT0 hS hSw hrule I hMx hv hρ hex

/-- **One call of Prove, where the system may refuse random bytes to `start`**, with the path's constant from Prove's image.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_run_of_execute_refused_image {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- `hT0`: `TABLES` is not at address 0.
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      (RunOut md (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) ProverAsm.Contract.Prove.EntryImage.LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_of_execute_refused (Q := Q) hmd hl hm hp hcd hpl hks hke L E hlk hxo hRC hdk hge hL (pathMask_of_image I.image.file) hT0 hS hSw hrule I hMx hv hρ hex

end

#guard_axioms prove_published_of_execute_refused_image
#guard_axioms prove_run_of_execute_refused_image

end ProverEnd
