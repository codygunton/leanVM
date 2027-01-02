module

public import ProverX64V3Clmul.Execute.ExecOnce.PoolItemAtRun
public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
public import ProverX64V3Clmul.Execute.ExecOnce.CallEnds
import ProverAsm.Contract.Prove.Handoff.LateError
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# The pool from the build's start on, in one given execution (x86-64)

- `PoolStartAt r … z`: the place `z` of `r` is the build's start at 118, for the statement's execution and its replay: the pool's state there, for each run from there the six fills with their returns (`PoolBuildStart`), a place of `r` at 2656 with the pool after the build, or at a stop of the build (`PoolThrough`), and the ready state of the process. This is what the steps after it need. **What `r` itself does from 118 to 2656, in its order and up to its first stop, is `PoolSetupStartAt`** (`PoolSetupAtBuild`);
- **`poolStart_of_known`**: from what the leg to 118 gives (`BuildKnown`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit (Trace)

@[expose] public section

/-- **The pool over the build on `r`**, from its place `z` at 118 with the state `m`: at a place `n` after it `r` is at 2656, or at a stop. That no stop came before `n`, and that a stop at `n` did not come after 2656, is not said here. With a pool at the start, or with one thread: one `DispatchRt` that frees the blocks of `a.taken`, the pool's placement kept and `IN_TASK` clear; or a failed
allocation (`ProgressCut`). With no pool and two threads or more: some pool that is ready and placed, and `IN_TASK` clear; or a stop of the build (`PoolCut`). -/
def PoolThrough [Host] (r : Nat → MachineState) (rt : Runtime) (k : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (a : BuildArgs) (m : MachineData) (z : Nat) : Prop :=
  (∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolPlacementAt σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem ∧
    ∃ n, z ≤ n ∧ ProgressCut rt k σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m (r n)) ∨
  (PoolUninit m.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T m.dmem) ∧ ∃ n, z ≤ n ∧ PoolCut rt k tb off m (r n))

/-- **The place `z` of `r` is the build's start at 118**, with the pool's state there, the build's calls of the six fills, the pool after the build, and the ready state of the process with its memory `M`. The runtime state `σ`, the public input's address `pi`, the kept blocks `hold`, the arguments `a` and `M` are the caller's of this record. The arguments are those of the statement's execution `ex` of the input, with the steps of its replay. -/
def PoolStartAt [Host] (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (ke : Nat) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (z : Nat)
    (σ : RtState) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (M : BitVec 64 → Prop) : Prop :=
  ∃ (ex : Execution x.prog) (Rp : ReplayFacts x.prog x.input ex) (m : MachineData), x.execution = .ok ex ∧
    PoolBuildStart b.rt (execStack b + 8) (b.rt.budget + 8) ke σ tb off x pi ex.memory Rp.steps hold a m (r z) ∧ PoolThrough r b.rt ke σ tb off a m z ∧ ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) off M m.dmem ∧ MemSafe proveImageAll σ M

end

public section

/-- **The pool from the build's start of `r` on**, from the build's precondition and the ready state there. -/
theorem poolStart_of_known [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw So ke z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}
    (K : RunCode ke) (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hz : (r z).pc = Host.addrOf (ke + 118)) (h : BuildKnown b tb off x σB pi hold a (r z).data)
    (hR : ReadyState σB tb (tb + addrOf workerIdDtpoffLabel) off M (r z).data.dmem) (hM : MemSafe proveImageAll σB M) : PoolStartAt r b ke tb off x z σB pi hold a M := by
  obtain ⟨ex, Rp, hx, F, R, hpow⟩ := h
  have b1 := B.build
  have hS : execStack b = b.S - 3968 := rfl
  have hB := ColdLibsDf.of_contracts (S := execStack b + 8) B.contracts B.df (by omega) B.worker
  have hrz : r z = ⟨(r z).data, Host.addrOf (ke + 118)⟩ := by rw [← hz]
  have hprog := progress_run K F hB hpow R
  refine ⟨ex, Rp, (r z).data, hx, ⟨buildDispatch_of_entry F, { start := { state := hrz, entry := F, rest := R, powers := hpow, progress := hprog }, fills := fillCalls_run K F hB hpow R }⟩, ?_, hR, hM⟩
  rcases hprog with ⟨T, pool, wp, sc, h1, h2, -, h3, h4⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨T, pool, wp, sc, h1, h2, h3, h4.along_trace hr hbase hrz⟩
  · exact .inr ⟨h1, h2, h3.along_trace hr hbase hrz⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.poolStart_of_known
