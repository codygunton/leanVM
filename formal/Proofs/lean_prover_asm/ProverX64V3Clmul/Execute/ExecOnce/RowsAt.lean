module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.RowsTrace
public import ProverX64V3Clmul.Shim.StartK.StartAt
import ProverAsm.Heavy

/-!
# The pool and the links on each given execution, where the system may refuse random bytes (x86-64)

`t'` is one modeled execution from Prove's entry (`Trace`), given before all else. These are `pool_at_run` and `prove_links` with no contract of `start`: the premise is `HrkLibc`, the contracts of the five functions that ask for random bytes, which allow
a refusal.

- **`pool_at_run_at`**, **`prove_links_at`**: on each such execution there is a place `k` with an end of the landed theorem, or with `StartRefusedAt`: this execution called `start`, came to `hashmap_random_keys`, made a request at a place `i`, had the failed return
  at `j`, and is at the stop at `k`, `i < j < k`.

`StartRefusedAt` is said of the given execution itself, not of a path that some run could take. The other ends speak of the state at `k` and of a possible run to it: the entry of `prove_execution` in `AtBuildStart`'s end, the call in a stop inside a
setup or inside `segments::run`, and the path `l` of `prove_links`. What is not said: which end a given execution has, and that there is an execution. `Trace` says that it steps while the model can step; its states are those of one thread.

**Open**: the file's read-only tables (`TablesIn`). `HrkLibc` with `Retries`: the five functions return, and only finitely many results ask for the same call again, and a correct library that gives `EINTR` twice in a row with nothing else changed does not meet it. `ReadOnlyLoaded`, the loader's rule. That `TABLES` is not at address `0`. The other premises of the landed theorems.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open LeanVM LeanVM.Prover LeanVM.Semantics NativeRustcX64 ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff ProverAsm.Runtime ProverAsm.Statement.Commit.X64 Wave0.Runtime
open NativeRustc.ElfWitness (FlatSec Sizes)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Layout.X64.Build.S4 (CallArgs ColdCall WarmCall kindOf)
open ProverAsm.Model.End (EntryTypes HeapBlock ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverX64V3Clmul.DispKit (Later OnPath Runs RunsBy SetupStopIn Trace later_of_eventually namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (LinkedOn PassesOn.linked)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open scoped List
open ProverAsm.Runtime.Hrk (HrkLibc)
open ProverAsm.Runtime.X64 (ReadOnlyLoaded TablesIn)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt start_later_of_file)

public section

variable [Host] {t' : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64} {f : NativeRustc.Binary.Elf64.File}

/-- `start`'s contract on the execution `t'`, from the library that may refuse. -/
theorem startOnTrace_of_file {So : Nat} (hl : ListPlaced) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf gPowTablesLabel ≠ 0) (hL : HrkLibc Q b.rt.budget eno V)
    (himg : CallImage proveImageAll b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) :
    StartOnTrace t' (StartRefusedAt b V eno t') shimRepr b tb x R :=
  fun _ hR hA _ hat hpre K ↦ .done _ (start_later_of_file hl B hT0 hL himg hT hF ht hbase (fun k _ h ↦ hA k h) hR hat hpre K)

/-- **`pool_at_run` on each given execution, where the system may refuse random bytes**: a place `k` with an end of the landed theorem, or with a refusal at its places in `t'`. -/
theorem pool_at_run_at
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `t'` is one execution from Prove's entry.
    (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The file `f` has the statement's read-only tables, and its read-only bytes are in memory at the entry. `hT0`: `TABLES` is not at address 0.
    (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧ ∃ k,
      ((∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx (t' k)) ∨
        ReturnK C₀ b tb x (t' k) ∨ AllocAbort (t' k) ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (t' k) ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ (t' k)) ∨ StartRefusedAt b V eno t' k :=
  pool_at_run_trace (C₀ := C₀) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ ht hbase h0 (startOnTrace_of_file hl B hT0 hL I.image hT hF ht hbase) hex Rp hparts

/-- **`prove_links` on each given execution, where the system may refuse random bytes**: a place `k` with an end of the landed theorem, or with a refusal at its places in `t'`. -/
theorem prove_links_at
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
    -- `t'` is one execution from Prove's entry.
    (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The file `f` has the statement's read-only tables, and its read-only bytes are in memory at the entry. `hT0`: `TABLES` is not at address 0.
    (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ k, (∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l (t' k) ∧
      ((∃ q ∈ l, AllocAbort q ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
            ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
            LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ∨ StartRefusedAt b V eno t' k :=
  prove_links_trace (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ ht hbase h0 (startOnTrace_of_file hl B hT0 hL I.image hT hF ht hbase) hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_at
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_links_at
