module

public import ProverX64V3Clmul.Execute.ExecOnce.CallPath
public import ProverX64V3Clmul.Execute.ExecOnce.PoolSetupAtBuild
public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
import ProverX64V3Clmul.Execute.ExecOnce.StartHistory
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# A Rust caller's call of `cpu::prove` in one given execution, on one path (x86-64)

A Rust caller has a `Program` in memory and calls `cpu::prove` (`ProgramCall`); `r` is one execution from its entry. There is no `start`, so no random bytes.

- **`program_execution_path_ends`**: `CallPath` for any ends that the setups' contracts allow, asked only where the pool is not set up at the call: with `TopologyInitEnd AtStop` for `TOPOLOGY`'s and `PoolStopFrom` for `POOL`'s each stop is a stop entry or a named end of a setup;
- **`program_execution_path`**: with no premise on the ends. A stop in a setup has its call on `r` (`TopoOwn`, `PoolOwn`).
- **`program_execution_path_ends_on`, `program_execution_path_on`**: the same for the program in each layout `shape` (P.06, `DECIDE.md` question 3).
  The forms without `_on` are the case `shimShape`, the C entry's layout (no function ranges, no source lines); they follow from the `_on` forms.

**The layout parameter.** `shape : CallShape` is the memory layout of the caller's `Program` at `cpu::prove`'s entry: how its 216 bytes and its
heap blocks hold the instructions, hints, function ranges and source lines, with the laws the proofs read by (`CallShape`). It adds no trust: no
contract and no trusted file changes, and each layout needs its premise `ProgramCall shape` at the call. It does not say that the released
binary's `Program` has any layout, or that the release runs the pinned code.

At the build's start `Y` is `PoolSetupStartAt`: the build to 2656 on `r`, or its first stop. After an error nothing is said of the caller.

**Not said**: that some caller is a `ProgramCall`; what `CallPath.lean` does not say.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverX64V3Clmul.DispKit (OrOff SetupsEnd Trace TopoOwn PoolOwn)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open scoped List

public section

variable [Host] {r : Nat → MachineState} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke k ks kw : Nat} {Block : Type} {Et Ep : MachineState → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **For any ends of the setups** that their contracts allow (`hN`): one given execution of a Rust caller's call of `cpu::prove` from its entry, with a program in memory (`ProgramCall`) in the layout `shape`, on one path. -/
theorem program_execution_path_ends_on [shape : ProverAsm.Model.End.Repr.CallShape] {rt : Runtime} {T : Nat} {H : BitVec 64 → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hkw : Placed ExecuteMem.code kw) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed, where the pool is not set up at the call: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off) :
    CallPath r Block Et Et Ep kp ke k ks kw (progCtx kp rt T σ m) tb off S (fun _ ↦ H) (fun _ _ ↦ True) (PoolSetupStartAt Ep r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  (call_path_on (b := progCtx kp rt T σ m) (Hm := fun _ ↦ H) (Y := PoolStartAt r (progCtx kp rt T σ m) ke tb off x) hf hN hN hl hm hke hkp hk hks hkw L E B hge h1 h2 h3 hv hρ hr hbase (h0.trans (by rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hkp.label (j := 0) rfl]))
    (fun n _ ↦ (show r 0 = ⟨(progCtx kp rt T σ m).m0, Host.addrOf (progCtx kp rt T σ m).k⟩ from h0) ▸ hr.runs (Nat.zero_le n)) (I.atProve hM kp) (publish_start I.pre I.shared I.apart hρ L.path) I.loaded I.tables
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    hrep fun hz h hR hM' ↦ poolStart_of_known (b := progCtx kp rt T σ m) (runCode hl hm hke) B hr hbase hz h hR hM').at_start
      fun hd h ↦ h.setup (runCode hl hm hke) B hr hbase fun hu ↦ hN (hd hu)

/-- **One given execution of a Rust caller's call of `cpu::prove`** from its entry, with a program in memory (`ProgramCall`) in the layout `shape`, on one path. -/
theorem program_execution_path_on [shape : ProverAsm.Model.End.Repr.CallShape] {rt : Runtime} {T : Nat} {H : BitVec 64 → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hkw : Placed ExecuteMem.code kw) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩) :
    CallPath r Block (TopoOwn r rt tb) (TopoOwn r rt tb) (PoolOwn r rt tb off) kp ke k ks kw (progCtx kp rt T σ m) tb off S (fun _ ↦ H) (fun _ _ ↦ True) (PoolSetupStartAt (PoolOwn r rt tb off) r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  program_execution_path_ends_on hf hl hm hke hkp hk hks hkw L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0 fun _ ↦ setupsEnd_run (b := progCtx kp rt T σ m) hr hbase B

/-- **For any ends of the setups** that their contracts allow (`hN`): `program_execution_path_ends_on` for the C entry's layout (`shimShape`). -/
theorem program_execution_path_ends {rt : Runtime} {T : Nat} {H : BitVec 64 → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hkw : Placed ExecuteMem.code kw) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed, where the pool is not set up at the call: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off) :
    CallPath r Block Et Et Ep kp ke k ks kw (progCtx kp rt T σ m) tb off S (fun _ ↦ H) (fun _ _ ↦ True) (PoolSetupStartAt Ep r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  program_execution_path_ends_on hf hl hm hke hkp hk hks hkw L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0 hN

/-- **One given execution of a Rust caller's call of `cpu::prove`** from its entry, with a program in memory (`ProgramCall`), on one path: `program_execution_path_on` for the C entry's layout (`shimShape`).
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem program_execution_path {rt : Runtime} {T : Nat} {H : BitVec 64 → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hkw : Placed ExecuteMem.code kw) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (_hrule : CallRule m)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩) :
    CallPath r Block (TopoOwn r rt tb) (TopoOwn r rt tb) (PoolOwn r rt tb off) kp ke k ks kw (progCtx kp rt T σ m) tb off S (fun _ ↦ H) (fun _ _ ↦ True) (PoolSetupStartAt (PoolOwn r rt tb off) r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  program_execution_path_on hf hl hm hke hkp hk hks hkw L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_execution_path_ends_on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_execution_path_on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_execution_path_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_execution_path
