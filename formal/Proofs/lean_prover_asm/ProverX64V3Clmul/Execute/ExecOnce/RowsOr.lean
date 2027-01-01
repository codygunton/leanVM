module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.LinksAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.PoolAtRun
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# The pool and the links, where `start` may stop in a further set `E'` (x86-64)

`pool_at_run_causes` and `prove_links` ask of `start`, at the one call that Prove makes, that it returns or fails to allocate (`StartEnds AllocAbort`); `pool_at_run` asks it at every call
(`StartSpecAlloc`). Here `start` may also stop in `E'`, as a refused request for random bytes needs:

- `pool_at_run_causes_or`, **`pool_at_run_or`**: the ends of `pool_at_run`, or a state in `E'` that the run reaches before `cpu::prove`'s entry;
- **`prove_links_or`**: the ends of `prove_links`, where a stop of `start` on the path may also be in `E'`;
- `cpu_prove_of_started`: from `start`'s return, `cpu::prove`'s call or Prove's return with an error of the input.

`pool_at_run` and `prove_links` keep their own proofs.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (OnPath Runs RunsBy SetupStopIn namedLeg)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegRun.Top (LinkedOn)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open Wave0.Runtime
open scoped List

public section

variable [Host] {E' : MachineState → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **From `start`'s return `r` to `cpu::prove`'s call**, or to Prove's return with an error of the input. -/
theorem cpu_prove_of_started {So : Nat}
    -- The placed code.
    (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks.
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    Eventually (step1 Host.exe) (fun st ↦ AtCpuProve b tb cell off (callMem tb M t) x st ∨ ReturnK C₀ b tb x st) r := by
  obtain ⟨-, -, c3⟩ := execCode_of_listPlaced hl
  have b1 := B.build
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  refine (started_to_cpu_prove (C := C₀) (G := fun PR' _ ↦ PR' = shimRepr) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp
    I.keys I.inputMapped (fun _ _ _ _ _ _ ↦ ⟨shimRepr, hdrop, rfl, fun _ _ h ↦ h⟩) I.live hlib'.2.2.2.2.2.2.2.2.1 hr).mono fun _ h ↦ h.imp_left fun ⟨hpc, PR', σ, program, bl, a0, a1, a2, a3, a4, a5, a6, a7, a8, _⟩ ↦ ?_
  subst a0
  exact ⟨hpc, σ, program, bl, ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩, publish_start a2 a3 a7 hρ L.path, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3, a4.2⟩

/-- **`pool_at_run_causes`, where `start` may also stop in `E'`**, before `cpu::prove`'s entry. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem pool_at_run_causes_or
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStartOf Lc C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨ (E' st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ∨
        ∃ σ m, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
          (SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)) ⟨b.m0, Host.addrOf b.k⟩ := by
  refine ⟨fun _ h1 h2 ↦ poolParts_of_library hl B h1 h2, (prove_to_published_entry_ends (E := E') (Block := Block) (C₀ := C₀) (S := S) StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨b.m0, Host.addrOf b.k⟩))
    hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex).bind fun st ⟨h, hr⟩ ↦ ?_⟩
  replace hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st := hr.mono fun _ h ↦ h.elim
  rcases h with h | ⟨h, he⟩ | ⟨σ, _, _, m, _, _, hi, h⟩
  rotate_left
  · exact .done _ (.inr (h.imp_right (Or.imp_right fun h ↦ .inl ⟨h, he⟩)))
  · exact .done _ (.inr (.inr (h.imp_right fun h ↦ .inr ⟨σ, m, hi.called, h⟩)))
  · exact (pool_of_entry hLc hl hm hcd L E B I hv hex Rp hparts h hr).mono fun _ h ↦ .inl h

/-- **`pool_at_run`, where `start` may also stop in `E'`**, before `cpu::prove`'s entry. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem pool_at_run_or
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨ (E' st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨h0, h⟩ := pool_at_run_causes_or (E' := E') (Block := Block) (C₀ := C₀) ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts
  exact ⟨h0, h.mono fun _ ↦ Or.imp (fun ⟨mx, C, r, h⟩ ↦ ⟨mx, C, r, h.main⟩) (Or.imp_right (Or.imp_right (Or.imp_right fun ⟨σ, m, _, h⟩ ↦ ⟨σ, m, h⟩)))⟩

/-- **`prove_links`, where `start` may also stop in `E'`.** `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_links_or
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ((∃ q ∈ l, (AllocAbort q ∨ E' q) ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
          ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
          LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_passes_of (Sp := fun st ↦ AllocAbort st ∨ E' st) (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, links_of_passes h⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.cpu_prove_of_started
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_causes_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_links_or
