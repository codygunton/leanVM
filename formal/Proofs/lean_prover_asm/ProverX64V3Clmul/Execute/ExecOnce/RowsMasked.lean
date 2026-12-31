module

public import ProverX64V3Clmul.Execute.ExecOnce.RowsOr
public import ProverX64V3Clmul.Shim.StartK.RandomStateMasked

/-!
# The pool and the links of a legal call of Prove, with the random keys for memory with the path's constant (x86-64)

`pool_at_run` and `prove_links` ask of `start` that it returns or fails to allocate at every call (`StartSpecAlloc`). Its source, `RandomStateSpec`, asks the keys also of memory without
the 16 bytes at `.LCPI1124_0`, where the pinned code panics (`RandomStateFalse.not_randomStateSpec`). Here, with the same conclusions:

- **`pool_at_run_masked`**: `pool_at_run`;
- **`prove_links_masked`**: `prove_links`;

from Prove's library, the placed code and `RandomStateMasked`, the keys for memory with those bytes. `start`'s contract is asked at Prove's one call (`startEnds_masked`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (OnPath Runs SetupStopIn namedLeg)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegRun.Top (LinkedOn)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Shim.StartK (RandomStateMasked startWrites startEnds_masked)
open Wave0.Runtime
open scoped List

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`pool_at_run` with the random keys for memory with the path's constant**: the same conclusion, with `hT0` and `hrk` in place of `start`'s contract at every call. -/
theorem pool_at_run_masked
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The random keys, for memory with the path's constant.
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ :=
  let ⟨h0, h⟩ := pool_at_run_or (E' := fun _ ↦ False) (C₀ := C₀) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_masked hl B hT0 hrk I.image) hex Rp hparts
  ⟨h0, h.mono fun _ ↦ Or.imp_right (Or.imp_right (Or.imp_right fun h ↦ h.resolve_left (·.1)))⟩

/-- **`prove_links` with the random keys for memory with the path's constant**: the same conclusion, with `hT0` and `hrk` in place of `start`'s contract at every call. -/
theorem prove_links_masked
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The random keys, for memory with the path's constant.
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ((∃ q ∈ l, AllocAbort q ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
          ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
          LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_links_or (E' := fun _ ↦ False) (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_masked hl B hT0 hrk I.image) hex Rp hparts).mono
    fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h.imp_left fun ⟨q, hq, h⟩ ↦ ⟨q, hq, h.imp_left (·.resolve_right id)⟩⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_masked
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_links_masked
