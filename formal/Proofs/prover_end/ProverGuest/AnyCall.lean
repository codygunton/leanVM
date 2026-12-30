module

public import ProverEnd.AnyCallNarrow
public import Spec.Data.AdviceHints
import ProverGuest.EventsFitGuest

/-!
# A call of `leanvm_prover_prove` with the aggregation guest's hint table: which stops are left (x86-64)

**`prove_guest_any_call_allocOnly`**: `ProverEnd.prove_any_call_allocOnly` where the premise `eventsFit x.adv = true` is replaced by a fact of the input: its advice has the guest's hint table. The witness streams are any, and it holds also where the
statement's executor fails. `ValidInput` stays a premise. The theorem is about the C entry, which the aggregation does not call.

`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.

**Open**: the other premises of `prove_any_call_allocOnly`. That the aggregation passes this table is not said.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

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

/-- **A call with the guest's hint table, with a failed allocation as the only stop outside the two setups.** No premise is left on what the hints read.
`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here. -/
theorem prove_guest_any_call_allocOnly {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- The advice has the guest's hint table. The witness streams, the public input and the program are any.
    (hh : x.adv.hints = LeanVM.Guest.Data.adviceHints)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      (CallEndAlloc Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  ProverEnd.prove_any_call_allocOnly (ProverAsm.Model.Segments.eventsFit_guest hh) hl hm hp hcd hpl hks hke L E hlk hxo hT0 hRC hdk hge hL hmask hS hSw I hMx hv hrate

end

end ProverGuest

#guard_axioms ProverGuest.prove_guest_any_call_allocOnly
