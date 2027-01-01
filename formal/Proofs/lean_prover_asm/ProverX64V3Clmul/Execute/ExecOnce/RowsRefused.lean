module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.RowsOr
public import ProverX64V3Clmul.Shim.StartK.StartRefusedOn
import ProverAsm.Heavy

/-!
# The pool and the links in the calls that Prove makes, where the system may refuse random bytes (x86-64)

`pool_at_run` and `prove_links` take a contract by which each call of `start` returns or fails to allocate. A library that can refuse random bytes does not meet it. Here the contracts of the five functions that ask for these bytes
(`HrkLibc`) are in its place. They allow a refusal, so there is one more end, `StartRefusedOn`: on the list of the states there are, in order, `start`'s entry, the entry of `hashmap_random_keys`, the request, its return with the failure, and the stop
(`EntropyArm`: `fatal`, `getrandom` with no fallback; `device`, `getrandom` not available and `/dev/urandom` gave nothing).

- **`pool_at_run_refused`**: `pool_at_run` with this end, before `cpu::prove`'s entry;
- **`prove_links_refused`**: `prove_links` with this end on the path.

Nothing is asked of the bytes of the path's constant: they come from the file's read-only tables (`hT`) and the loader's rule (`hF`), and stay as they are up to the call (`pathMask_start`).

**Which run.** The list is one of some run of the machine to the state at the end. A given execution at that state may have come another way. `RowsAt.lean` and `RunAt.lean` speak of a given one.

**Open**: the premises of `pool_at_run` and `prove_links` but the contract of `start`; `HrkLibc` with `Retries` (the five functions return, and only finitely many results ask for the same call again; a correct library that gives `EINTR` twice in a row with nothing else changed does not meet it); `hT`, a fact of the linked file, and
`hF`, the loader's rule.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall CallArgs kindOf)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy Steps Steps.onPath SetupStopIn)
open ProverX64V3Clmul.Shim.StartK (StartRefused StartRefusedOn StartRefused.on startEnds_of_file)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open Wave0.Runtime
open ProverX64V3Clmul.DispKit (OnPath namedLeg)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Execute.SegRun.Top (LinkedOn PassesOn.linked)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open scoped List

public section

/-- **`pool_at_run`, where the system may refuse random bytes to `start`.** -/
theorem pool_at_run_refused [Host] {b : ProverX64V3Clmul.Shim.Ctx} {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64} {f : NativeRustc.Binary.Elf64.File} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
    {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The file `f` has the statement's read-only tables, and its read-only bytes are in memory at the entry. `hT0`: `TABLES` is not at address 0.
    (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨ ((∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st) ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨g, h⟩ := pool_at_run_or (E' := fun st ↦ StartRefused b V eno st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (Block := Block) (C₀ := C₀) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_of_file hl B hT0 hL I.image hT hF) hex Rp hparts
  exact ⟨g, h.mono fun _ h ↦ h.imp_right (Or.imp_right (Or.imp_right (Or.imp_left fun h ↦ ⟨(h.1.resolve_right fun hn ↦ hn (h.2.mono fun _ h ↦ h.elim)).on (.refl _), h.2⟩)))⟩

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_links`, where the system may refuse random bytes to `start`.** -/
theorem prove_links_refused {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64} {f : NativeRustc.Binary.Elf64.File}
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
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The file `f` has the statement's read-only tables, and its read-only bytes are in memory at the entry. `hT0`: `TABLES` is not at address 0.
    (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ((∃ q ∈ l, AllocAbort q ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨ (∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
          ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
          LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_links_or (E' := fun st ↦ StartRefused b V eno st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_of_file hl B hT0 hL I.image hT hF) hex Rp hparts).mono
    fun st ⟨l, hl, h⟩ ↦ by
      rcases h with ⟨q, hq, (h | h) | h⟩ | h
      · exact ⟨l, hl, .inl ⟨q, hq, .inl h⟩⟩
      · -- the list with the request and its return
        have hm := hl.mem (List.mem_cons_of_mem _ hq)
        obtain ⟨l', h1, h2⟩ := (h.resolve_right fun hn ↦ hn hm.1).on hm.2
        exact ⟨l', h1.onPath, .inr (.inl ⟨q, h2⟩)⟩
      · exact ⟨l, hl, .inl ⟨q, hq, .inr h⟩⟩
      · exact ⟨l, hl, .inr (.inr h)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_refused
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_links_refused
