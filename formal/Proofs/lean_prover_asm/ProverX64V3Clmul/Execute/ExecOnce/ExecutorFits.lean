module

public import ProverAsm.Model.Segments.EventsFit
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
public import ProverX64V3Clmul.Execute.ExecOnce.SerialWalk
public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinIn
public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwnProve
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunLimit
import ProverX64V3Clmul.Execute.ExecOnce.SegJoinNarrow
import ProverAsm.Heavy

/-!
# The executor in the calls that Prove makes, for inputs within the limit of the events (x86-64)

**`executor_fits`**: a legal call of Prove, on a valid input for which the statement's executor halts and with `eventsFit x.adv = true` (no instruction's hints look at more than `2 ^ 30 - 8` cells), comes to an end of each of four
parts (`ExecutorFits`). No list of events overflows, so a stop inside `segments::run` is a failed allocation: no capacity overflow and no `resume_unwind` is an end of the run there.

- `seed`: the first call of `segments::run` or of the interpreter, with the model's plan and first state;
- `walk`: the end of the first walk. Both are before the first dispatch;
- `join`: the first dispatch, from the launch of the workers to their join. The workers stop only at a failed allocation. The call of `segments::run` has the kit `tightKit R` for bytes `R` with `NoLong R` (`FirstLaunchTight`):
  the shared reads are few enough that each stream's name is short, and the plan is read without function names and line numbers;
- `run`: the whole call on one path (`RunOut`), with each pass, launch and join.

The four parts are separate statements on the same run from Prove's entry. Nothing says that the states that `seed`, `walk` and `join` name are on the path of `run`; only `run` is one path.

**Not said**: anything of an input outside the premise. A stop inside a setup of the pool, and one inside `layout_of`, can still be any stop entry.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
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

public section

/-- **The parts of the executor, in the run from Prove's entry `b`, with a failed allocation as the only stop inside `segments::run`.** Each says that the run comes to one of its ends, and each end speaks of the state where the run is. -/
structure ExecutorFits [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (M : BitVec 64 → Prop)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) : Prop where
  /-- The call of `segments::run` or of the interpreter. -/
  seed : Eventually (step1 Host.exe) (SeedOwnEnd C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩
  /-- The first walk. -/
  walk : Eventually (step1 Host.exe) (FirstWalkEnd C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩
  /-- The first dispatch, from its launch to its join, in a call of `segments::run` with few shared reads (`FirstLaunchTight`: `tightKit R`, `NoLong R`). "No launch came before" is said of the launches of such calls. -/
  join : Eventually (step1 Host.exe) (SegJoinEndIn AllocAbort C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩
  /-- The whole call, on a list of all states of a run from the entry to `st`. -/
  run : Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .alloc AtStop AtStop AtStop LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **The executor's parts in a legal call of Prove**, the first of a process or a later one, on a valid input for which the statement's executor halts.
Limit: the contract of `start` (`hstart`) is a premise. It excludes a refused request for random bytes; coverage of a real process is not established. -/
theorem executor_fits
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ExecutorFits C₀ b tb off cd S k ks ke M t x Rp where
  seed := prove_to_seed_own hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex
  walk := prove_to_walk hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex
  join := prove_to_segjoin_narrow hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex hf
  run := prove_run_fit hf hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.executor_fits
