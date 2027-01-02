module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.RunAt
import ProverAsm.Heavy

/-!
# The pool, the links and one call of Prove on each given execution, with no bound on how often the system may be asked again (x86-64)

`pool_at_run_at`, `prove_links_at` and `prove_run_at` take `HrkLibc`, by which the library's state bounds the results that std answers by the same call again. A correct library that gives `EINTR` twice with nothing else changed has no such bound. Here
`HrkCalls` is in its place: each single call of the five functions returns, and nothing is said of how often a result may ask again. So there is one more end:

- **`StartEndlessAt b eno t' k`**: at `k` this execution enters `hashmap_random_keys`, after its entry of `start`, and after each place there is one more request from this code, on the stack frame of this entry, with a result that asks for the same call again.
- **`pool_at_run_calls`**, **`prove_links_calls`**, **`prove_run_calls`**: on each modeled execution from Prove's entry there is a place `k` with an end of the landed theorem, or with `StartRefusedAt`, or with `StartEndlessAt`;
- `pool_at_run_fair`, `prove_links_fair`, `prove_run_fair`: the same for an execution that is given not to be asked again for ever (`hfair`). It has the ends of the `_at` theorems only. An execution with three `EINTR` and then success is one (`EntropyEndless.not_of_last`).

**The ends of the landed theorems speak of a possible run** to the state at `k`: a list of states, or the entry of `prove_execution` in `pool_at_run`, that some run has. A given execution there may have come another way.

**Not said**: in `StartEndlessAt`, that nothing else comes between the requests, and that the invocation entered at `k` has not returned before one of them. The contracts say nothing of the states inside a library call.

**Open**: `HrkCalls`: each single call returns (`read` and `open64` may block), with its count in the bound. `ReadOnlyLoaded`, the loader's rule. That `TABLES` is not at address `0`. The other premises of the landed theorems.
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
open ProverAsm.Runtime.Hrk (HrkCalls)
open ProverAsm.Runtime.X64 (ReadOnlyLoaded TablesIn)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt start_ends_of_file)
open ProverX64V3Clmul.DispKit (Steps)

public section

variable [Host] {t' : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k k0 ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {V : Hrk.Seen} {eno : BitVec 64} {f : NativeRustc.Binary.Elf64.File}

/-- `start`'s contract on the execution `t'`, from the library that may refuse, and may ask again. -/
theorem startOnTrace_ends {So : Nat} (hl : ListPlaced) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf gPowTablesLabel ≠ 0) (hL : HrkCalls b.rt b.rt.budget eno V)
    (himg : CallImage proveImageAll b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) :
    StartOnTrace t' (fun k ↦ StartRefusedAt b V eno t' k ∨ StartEndlessAt b eno t' k) shimRepr b tb x R :=
  fun _ hR hA _ hat hpre K ↦ .done _ (start_ends_of_file hl B hT0 hL himg hT hF ht hbase (fun k _ h ↦ hA k h) (fun k h ↦ hR k (.inl h)) (fun k h ↦ hR k (.inr h)) hat hpre K)

/-- **`pool_at_run` on each given execution, with no bound on how often a request is asked again.** -/
theorem pool_at_run_calls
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
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal, and they say nothing of how often a result may ask for the same call again.
    (hL : HrkCalls b.rt b.rt.budget eno V)
    -- The file `f` has the statement's read-only tables, and its read-only bytes are in memory at the entry. `hT0`: `TABLES` is not at address 0.
    (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧ ∃ k,
      ((∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx (t' k)) ∨
        ReturnK C₀ b tb x (t' k) ∨ AllocAbort (t' k) ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (t' k) ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ (t' k)) ∨ StartRefusedAt b V eno t' k ∨ StartEndlessAt b eno t' k :=
  pool_at_run_trace (C₀ := C₀) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ ht hbase h0 (startOnTrace_ends hl B hT0 hL I.image hT hF ht hbase) hex Rp hparts

/-- **The same for an execution whose requests are not asked again for ever.** -/
theorem pool_at_run_fair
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
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal, and they say nothing of how often a result may ask for the same call again.
    (hL : HrkCalls b.rt b.rt.budget eno V)
    -- The requests of this execution are not asked again for ever.
    (hfair : ∀ k, ¬ StartEndlessAt b eno t' k)
    -- The file `f` has the statement's read-only tables, and its read-only bytes are in memory at the entry. `hT0`: `TABLES` is not at address 0.
    (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧ ∃ k,
      ((∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx (t' k)) ∨
        ReturnK C₀ b tb x (t' k) ∨ AllocAbort (t' k) ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (t' k) ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ (t' k)) ∨ StartRefusedAt b V eno t' k :=
  have h := pool_at_run_calls (C₀ := C₀) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ ht hbase h0 hL hT hF hT0 hex Rp hparts
  ⟨h.1, h.2.imp fun k h ↦ h.imp_right fun h ↦ h.resolve_right (hfair k)⟩

/-- **`prove_links` on each given execution, with no bound on how often a request is asked again.** -/
theorem prove_links_calls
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
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal, and they say nothing of how often a result may ask for the same call again.
    (hL : HrkCalls b.rt b.rt.budget eno V)
    -- The file `f` has the statement's read-only tables, and its read-only bytes are in memory at the entry. `hT0`: `TABLES` is not at address 0.
    (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ k, (∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l (t' k) ∧
      ((∃ q ∈ l, AllocAbort q ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
            ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
            LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ∨ StartRefusedAt b V eno t' k ∨ StartEndlessAt b eno t' k :=
  prove_links_trace (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ ht hbase h0 (startOnTrace_ends hl B hT0 hL I.image hT hF ht hbase) hex Rp hparts

/-- **The same for an execution whose requests are not asked again for ever.** -/
theorem prove_links_fair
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
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal, and they say nothing of how often a result may ask for the same call again.
    (hL : HrkCalls b.rt b.rt.budget eno V)
    -- The requests of this execution are not asked again for ever.
    (hfair : ∀ k, ¬ StartEndlessAt b eno t' k)
    -- The file `f` has the statement's read-only tables, and its read-only bytes are in memory at the entry. `hT0`: `TABLES` is not at address 0.
    (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ k, (∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l (t' k) ∧
      ((∃ q ∈ l, AllocAbort q ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
            ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
            LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ∨ StartRefusedAt b V eno t' k :=
  (prove_links_calls (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ ht hbase h0 hL hT hF hT0 hex Rp hparts).imp fun k h ↦ h.imp_right fun h ↦ h.resolve_right (hfair k)

/-- **`prove_run` on each given execution, with no bound on how often a request is asked again.** -/
theorem prove_run_calls
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k0) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `t'` is one execution from Prove's entry.
    (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal, and they say nothing of how often a result may ask for the same call again.
    (hL : HrkCalls b.rt b.rt.budget eno V)
    -- The file `f` has the statement's read-only tables, and its read-only bytes are in memory at the entry. `hT0`: `TABLES` is not at address 0.
    (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ k, (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l (t' k) ∧ RunOut .any (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause C₀ b tb off cd S k0 ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∨ StartRefusedAt b V eno t' k ∨ StartEndlessAt b eno t' k :=
  prove_run_trace (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ ht hbase h0 (startOnTrace_ends hl B hT0 hL I.image hT hF ht hbase) hex Rp hparts

/-- **The same for an execution whose requests are not asked again for ever.** -/
theorem prove_run_fair
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k0) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `t'` is one execution from Prove's entry.
    (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal, and they say nothing of how often a result may ask for the same call again.
    (hL : HrkCalls b.rt b.rt.budget eno V)
    -- The requests of this execution are not asked again for ever.
    (hfair : ∀ k, ¬ StartEndlessAt b eno t' k)
    -- The file `f` has the statement's read-only tables, and its read-only bytes are in memory at the entry. `hT0`: `TABLES` is not at address 0.
    (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ k, (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l (t' k) ∧ RunOut .any (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause C₀ b tb off cd S k0 ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∨ StartRefusedAt b V eno t' k :=
  (prove_run_calls (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ ht hbase h0 hL hT hF hT0 hex Rp hparts).imp fun k h ↦ h.imp_right fun h ↦ h.resolve_right (hfair k)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_calls
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_fair
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_links_calls
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_links_fair
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_calls
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_fair
