module

public import ProverX64V3Clmul.Execute.ExecOnce.CallRefused
public import ProverX64V3Clmul.Shim.StartK.RandomStateMasked
import ProverEnd.ReplayParts
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# A call of `leanvm_prover_prove` with any valid input, where the system may refuse random bytes (x86-64)

`prove_any_call_refused`, `prove_any_call_closed_refused`: `prove_any_call` and `prove_any_call_closed` with the contracts of the five functions that ask for random bytes (`HrkLibc`) in the place of the contract of the random keys.
They allow a refusal, so there is one more end, `StartRefusedOn`: on the list there are, in order, `start`'s entry, the entry of `hashmap_random_keys`, the request, its return with the failure, and one of the two stops.

**Which run.** The list is one of some run of the machine to the state at the end. A given execution at that state may have come another way. `RowsAt.lean` and `RunAt.lean` speak of a given one.

**Open**: the linked and loaded program, the library's contracts, the two bounds on the stacks, `HrkLibc` with `Retries` (a correct library that gives `EINTR` twice in a row with nothing else changed does not meet it), and `hmask`, 16 bytes of the file at the entry.
-/

namespace ProverEnd

open NativeRustcX64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.Shim.StartK (StartRefusedOn)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_any_call`, where the system may refuse random bytes to `start`**: or the request that failed, its return and the stop are on the list (`StartRefusedOn`). No premise is a contract of `start` or of the random keys.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_any_call_refused {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      (CallEnd Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  exact prove_call_refused hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate hL hmask hT0 fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩

/-- **`prove_any_call_closed`, where the system may refuse random bytes to `start`**: or the request that failed, its return and the stop are on the list (`StartRefusedOn`). No premise is a contract of `start` or of the random keys.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_any_call_closed_refused {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      (CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  exact prove_call_closed_refused hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate hL hmask hT0 fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩

end

#guard_axioms prove_any_call_refused
#guard_axioms prove_any_call_closed_refused

end ProverEnd
