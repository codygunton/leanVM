module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.ExecutorFits
public import ProverX64V3Clmul.Shim.StartK.StartRefusedOn
import ProverX64V3Clmul.Execute.ExecOnce.SegJoinNarrow
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOr
import ProverAsm.Heavy

/-!
# The executor in the calls that Prove makes, where the system may refuse random bytes (x86-64)

**`executor_fits_refused`**: `executor_fits` with the contracts of the five functions that ask for random bytes (`HrkLibc`) in the place of a contract of `start`. They allow a refusal, so each part has one more end, `StartRefusedOn`: on a list of all
states of some run there are `start`'s entry, the entry of `hashmap_random_keys`, the request, its return with the failure, and the stop. In `seed`, `walk` and `join` that is before `execute_once`'s call (`AtOwnOnce`); in `run` it is the list of the run. `executor_fits_or`: for any further end of `start`.

As in `executor_fits`, the four parts are separate statements, and `eventsFit x.adv = true` is a premise.

**Which run.** The list is one of some run of the machine to the state at the end. A given execution at that state may have come another way. `RowsAt.lean` and `RunAt.lean` speak of a given one.

**Open**: the premises of `executor_fits` but the contract of `start`; `HrkLibc` with `Retries` (a correct library that gives `EINTR` twice in a row with nothing else changed does not meet it); `hmask`, where no file is named.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.TranscriptTier (Region)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs Steps Can SetupStops SetupStopIn setupStops_abort)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOn)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)
open scoped List

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64
open ProverX64V3Clmul.DispKit (RunsBy)
open ProverX64V3Clmul.Shim.StartK (StartRefused StartRefusedOn StartRefused.on startEnds_of_library)

public section

/-- **`ExecutorFits`, where `start` may also stop in `E'`**, before `execute_once`'s call. `El`: the same on the list of the states after the first, for the whole call. Each says that the run comes to one of its ends, and each end speaks of the state where the run is, but `El` in `run`: it speaks of a state of the list, which may be an earlier one. -/
structure ExecutorFitsOr [Host] (E' : MachineState → Prop) (El : List MachineState → Prop) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (M : BitVec 64 → Prop)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) : Prop where
  /-- The call of `segments::run` or of the interpreter. -/
  seed : Eventually (step1 Host.exe) (fun st ↦ SeedOwnEnd C₀ b tb off S k ks ke (callMem tb M t) x st ∨ E' st ∧ RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩
  /-- The first walk. -/
  walk : Eventually (step1 Host.exe) (fun st ↦ FirstWalkEnd C₀ b tb off S k ks ke (callMem tb M t) x st ∨ E' st ∧ RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩
  /-- The first dispatch, from its launch to its join, in a call of `segments::run` with few shared reads (`FirstLaunchTight`: `tightKit R`, `NoLong R`). "No launch came before" is said of the launches of such calls. -/
  join : Eventually (step1 Host.exe) (fun st ↦ SegJoinEndIn AllocAbort C₀ b tb off S k ks ke (callMem tb M t) x st ∨ E' st ∧ RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩
  /-- The whole call, on the list of all states of the run up to `st`. -/
  run : Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (RunOut .alloc (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) ProverAsm.Contract.Prove.EntryImage.LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ El l)) ⟨b.m0, Host.addrOf b.k⟩

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`executor_fits`, where `start` may also stop in `E'`**. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem executor_fits_or {E' : MachineState → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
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
    ExecutorFitsOr E' (fun l ↦ ∃ q ∈ l, E' q) C₀ b tb off cd S k ks ke M t x Rp where
  seed := prove_to_seed_own_ends_or .wide hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex
  walk := prove_to_walk_ends_or .wide hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex
  join := prove_to_segjoin_narrow_or hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex hf
  run := prove_run_or (md := .alloc) hf StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (fun _ ↦ .wide) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **`executor_fits`, where the system may refuse random bytes to `start`.** -/
theorem executor_fits_refused {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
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
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ExecutorFitsOr (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st) (fun l ↦ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q) C₀ b tb off cd S k ks ke M t x Rp :=
  have h := executor_fits_or (E' := fun st ↦ StartRefused b V eno st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (C₀ := C₀) (k := k) (ks := ks) (ke := ke) (cd := cd) hf hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_of_library hl B hT0 hL I.image hmask) hex Rp hparts
  { seed := h.seed.mono fun _ h ↦ h.imp_right fun h ↦ ⟨(h.1.resolve_right fun hn ↦ hn (h.2.mono fun _ h ↦ h.elim)).on (.refl _), h.2⟩
    walk := h.walk.mono fun _ h ↦ h.imp_right fun h ↦ ⟨(h.1.resolve_right fun hn ↦ hn (h.2.mono fun _ h ↦ h.elim)).on (.refl _), h.2⟩
    join := h.join.mono fun _ h ↦ h.imp_right fun h ↦ ⟨(h.1.resolve_right fun hn ↦ hn (h.2.mono fun _ h ↦ h.elim)).on (.refl _), h.2⟩
    run := h.run.mono fun _ ⟨l, hs, h⟩ ↦ by
      rcases h with h | ⟨q, hq, h⟩
      · exact ⟨l, hs, .inl h⟩
      · -- the list with the request and its return
        have hm := hs.onPath.mem (List.mem_cons_of_mem _ hq)
        obtain ⟨l', h1, h2⟩ := (h.resolve_right fun hn ↦ hn hm.1).on hm.2
        exact ⟨l', h1, .inr ⟨q, h2⟩⟩ }

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.executor_fits_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.executor_fits_refused
