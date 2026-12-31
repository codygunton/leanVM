module

public import ProverX64V3Clmul.Execute.ExecOnce.AfterError
public import ProverX64V3Clmul.Execute.ExecOnce.CallOr
public import ProverX64V3Clmul.Execute.ExecOnce.LateProve
public import ProverX64V3Clmul.Execute.ExecOnce.UnwrittenProve
public import ProverX64V3Clmul.Shim.StartK.StartRefusedOn
import ProverAsm.Heavy

/-!
# A call of Prove on any input, where the system may refuse random bytes (x86-64)

The theorems on a whole call take a contract by which each call of `start` returns or fails to allocate. A library that can refuse random bytes does not meet it. Here the contracts of the five functions that ask for these bytes (`HrkLibc`)
are in its place. They allow a refusal, so there is one more end, `StartRefusedOn`: on the list of the states there are, in order, `start`'s entry, the entry of `hashmap_random_keys`, the request, its return with the failure, and one of the two stops.

**Which run.** The list is one of some run of the machine to the state at the end. A given execution at that state may have come another way. For the pool, the links and `prove_run`, `RowsAt.lean` and `RunAt.lean` speak of a given one.

- `prove_call_refused`, `prove_call_closed_refused`: any valid input;
- `prove_fault_refused`, `prove_fault_closed_refused`, `prove_reads_unwritten_refused`, `prove_late_error_refused`: the faults and the late errors;
- `prove_after_error_refused`: the state after an error return.

**Open**: the premises of the theorems without `_refused`, but the contract of `start`; `HrkLibc` with `Retries` (the five functions return, and only finitely many results ask for the same call again; a correct library that gives `EINTR` twice in a row with nothing else changed does not meet it); `hmask`, where no file is named.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts EntryPost)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim (EntryBase RunOk Hyp Ended Reported prove_back afterProve_ended)
open ProverAsm.Statement (OutRegion)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites keysCell)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

open ProverAsm.Model.Execute (ExecError)
open ProverAsm.Statement (faultStatus)

open ProverAsm.Model.Trace (RowSet record)
open ProverX64V3Clmul.DispKit (Steps runs_steps namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassHead)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open scoped List
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (faultStatus)
open ProverX64V3Clmul.DispKit (Runs RunsBy Steps eventually_runsBy)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (StartRefused StartRefusedOn StartRefused.on startEnds_of_library)

public section

/-- An end of the run, with that the run reaches it. -/
private theorem runs_eventually [Host] {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) P s) : Eventually (step1 Host.exe) (fun st ↦ P st ∧ Runs Host.exe s st) s :=
  eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h

/-- **`prove_after_error`, where the system may refuse random bytes to `start`**, before `cpu::prove`'s call. -/
theorem prove_after_error_refused [Host] {b : ProverX64V3Clmul.Shim.Ctx} {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw So : Nat} {t : Option GPowHdr} {Block : Type}
    {C₀ : Callees (EntryTypes RunTrace Block)} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (B : ProveLibraryDf b.rt b.S Sw So tb cell off)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (I : LegalCall b x R tb cell off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hlk : ExecLink)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) :
    Eventually (step1 Host.exe) (fun st ↦ RunsBy Host.exe (CallsCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st ∧
      (CallsCpuProve b tb cell off (callMem tb M t) x st ∨ (AllocAbort st ∨ (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st)) ∨ (ReturnK C₀ b tb x st ∧
      ∃ σ t', RtAt b.rt σ st.data.dmem ∧ (∀ q, σ.own q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone) ∧ KeptState σ tb off (withTables M st.data.dmem) t' st.data ∧
        (∀ c ∈ b.σ₀.live, c ∈ σ.live ∧ ((∃ q, InRange c.1 c.2 q ∧ CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q) →
          ∀ q, InRange c.1 c.2 q → ¬ KeptByte σ tb (withTables M st.data.dmem) t' q ∧ ¬ InRegions execOnly.readOnly q)) ∧
        (∀ c ∈ σ.live, c ∈ b.σ₀.live ∨ ∀ q, InRange c.1 c.2 q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone) ∧
        ∀ (b' : ProverX64V3Clmul.Shim.Ctx) (x' : ProverAsm.Statement.Input) (R' : BitVec 64 → Prop), b'.rt = b.rt →
        CallerKeeps b.rt σ tb (withTables M st.data.dmem) t' st.data b'.σ₀ b'.m0 → Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b'.k → CallerInput b' x' R' →
        (∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 R' b'.buf b'.cap b'.m0 q →
          ¬ KeptByte σ tb (withTables M st.data.dmem) t' q ∧ ¬ InRegions execOnly.readOnly q) →
        ∃ t'', LegalCall b' x' (InMem R' b'.m0.dmem) tb cell off (withTables M st.data.dmem) t'' ∧
          ExecOnlyAt b'.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 (InMem R' b'.m0.dmem) b'.buf b'.cap b'.m0 ∧
          ∀ q, withTables M st.data.dmem q → ¬ InRegions execOnly.readOnly q))) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_after_error_or (E' := fun st ↦ StartRefused b V eno st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hl hp B hpath I hxo hMx hlk (startEnds_of_library hl B hT0 hL I.image hmask)).mono
    fun _ ⟨h1, h⟩ ↦ ⟨h1, h.imp_right (Or.imp_left (Or.imp_right fun h ↦ (h.resolve_right fun hn ↦ hn (h1.mono fun _ h ↦ h.elim)).on (.refl _)))⟩

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr}
  {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog} {pc : Nat} {f : Exec.Fault} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_fault`, where the system may refuse random bytes to `start`**: one more end, `StartRefusedOn`: the request that failed, its return and the stop are on a list of all states of the run. -/
theorem prove_fault_refused {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64} {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ FaultEnd C₀ b tb off S M t x pc f st ∨ (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (runs_eventually ((prove_fault_or (E' := fun st ↦ StartRefused b V eno st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_of_library hl B hT0 hL I.image hmask) hx))).mono
    fun _ ⟨h, hr⟩ ↦ h.imp_right fun h ↦ (h.resolve_right fun hn ↦ hn hr).on (.refl _)

/-- **`prove_fault_closed`, where the system may refuse random bytes to `start`**: one more end, `StartRefusedOn`: the request that failed, its return and the stop are on a list of all states of the run. -/
theorem prove_fault_closed_refused {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64} {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ FaultEndClosed C₀ b tb off S M t x pc f st ∨ (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (runs_eventually ((prove_fault_closed_or (E' := fun st ↦ StartRefused b V eno st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_of_library hl B hT0 hL I.image hmask) hx))).mono
    fun _ ⟨h, hr⟩ ↦ h.imp_right fun h ↦ (h.resolve_right fun hn ↦ hn hr).on (.refl _)

/-- **`prove_late_error`, where the system may refuse random bytes to `start`**: one more end, `StartRefusedOn`: the request that failed, its return and the stop are on a list of all states of the run. -/
theorem prove_late_error_refused {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ LateEnd C₀ b tb off cd S M t x st ∨ (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (runs_eventually ((prove_late_error_or (E' := fun st ↦ StartRefused b V eno st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_of_library hl B hT0 hL I.image hmask) hex Rp hparts))).mono
    fun _ ⟨h, hr⟩ ↦ h.imp_right fun h ↦ (h.resolve_right fun hn ↦ hn hr).on (.refl _)

/-- **`prove_reads_unwritten`, where the system may refuse random bytes to `start`**: one more end, `StartRefusedOn`: the request that failed, its return and the stop are on a list of all states of the run. -/
theorem prove_reads_unwritten_refused {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor fails on a cell that was never written.
    (hR : x.ReadsUnwritten) :
    Eventually (step1 Host.exe) (fun st ↦ UnwrittenEnd C₀ b tb off S M t x st ∨ (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (runs_eventually ((prove_reads_unwritten_or (E' := fun st ↦ StartRefused b V eno st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_of_library hl B hT0 hL I.image hmask) hR))).mono
    fun _ ⟨h, hr⟩ ↦ h.imp_right fun h ↦ (h.resolve_right fun hn ↦ hn hr).on (.refl _)

/-- **`prove_call`, where the system may refuse random bytes to `start`**: or the request that failed, its return and the stop are on the list (`StartRefusedOn`). -/
theorem prove_call_refused {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_call_or (Block := Block) (E' := fun st ↦ StartRefused b V eno st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate (startEnds_of_library hl B hT0 hL I.image hmask) hrep).mono
    fun _ ⟨l, hs, h⟩ ↦ by
      rcases h with h | ⟨q, hq, h⟩
      · exact ⟨l, hs, .inl h⟩
      · -- the list with the request and its return
        have hm := hs.onPath.mem (List.mem_cons_of_mem _ hq)
        obtain ⟨l', h1, h2⟩ := (h.resolve_right fun hn ↦ hn hm.1).on hm.2
        exact ⟨l', h1, .inr ⟨q, h2⟩⟩

/-- **`prove_call_closed`, where the system may refuse random bytes to `start`**: or the request that failed, its return and the stop are on the list (`StartRefusedOn`). -/
theorem prove_call_closed_refused {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_call_closed_or (Block := Block) (E' := fun st ↦ StartRefused b V eno st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate (startEnds_of_library hl B hT0 hL I.image hmask) hrep).mono
    fun _ ⟨l, hs, h⟩ ↦ by
      rcases h with h | ⟨q, hq, h⟩
      · exact ⟨l, hs, .inl h⟩
      · -- the list with the request and its return
        have hm := hs.onPath.mem (List.mem_cons_of_mem _ hq)
        obtain ⟨l', h1, h2⟩ := (h.resolve_right fun hn ↦ hn hm.1).on hm.2
        exact ⟨l', h1, .inr ⟨q, h2⟩⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_after_error_refused
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_refused
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_closed_refused
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_late_error_refused
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_reads_unwritten_refused
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_refused
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_closed_refused
