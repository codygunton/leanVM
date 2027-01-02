module

public import ProverX64V3Clmul.Execute.ExecOnce.CallRow
public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# A Rust caller's call of `cpu::prove` in one given execution, with the build's pool (x86-64)

**`program_call_row`**: `CallRow` for one execution from `cpu::prove`'s entry, with a program in memory (`ProgramCall`). At the build's start `Y` is `PoolStartRow`: each pool at 2656 was there at this 118 or was made by the setup in the build. `program_call_row_ends` is for any ends that the setups' contracts allow.

**Not said**: that some caller is a `ProgramCall`; what `CallRow.lean` does not say.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverX64V3Clmul.DispKit (OrOff SetupsEnd Trace TopoOwn PoolOwn PoolSet)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open scoped List

public section

variable [Host] {r : Nat → MachineState} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke k ks kw : Nat} {Block : Type} {Et Ep : MachineState → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **For any ends of the setups** that their contracts allow (`hN`), asked only where the pool is not set up at the call: one given execution of a Rust caller's call of `cpu::prove` from its entry, with a program in memory (`ProgramCall`), with the executor's path and the pools from one 23. A setup of `PoolSet` is one that `r` calls; it is not said that it is before the place where the pool is seen. -/
theorem program_call_row_ends {rt : Runtime} {T : Nat} {H : BitVec 64 → Prop}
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
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off) :
    CallRow r Block Et Ep (PoolSet r rt tb off m.dmem) kp ke k ks kw (progCtx kp rt T σ m) tb off S (fun _ ↦ H) (fun _ _ ↦ True) (PoolStartRow Ep r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  call_row (b := progCtx kp rt T σ m) (Hm := fun _ ↦ H) hf hN hl hm hke hkp hk hks hkw L E B hge h1 h2 h3 hv hρ hr hbase (h0.trans (by rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hkp.label (j := 0) rfl]))
    (fun n _ ↦ (show r 0 = ⟨(progCtx kp rt T σ m).m0, Host.addrOf (progCtx kp rt T σ m).k⟩ from h0) ▸ hr.runs (Nat.zero_le n)) I.pre.2.1 (I.atProve hM kp) (publish_start I.pre I.shared I.apart hρ L.path) I.loaded I.tables
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    hrep fun hb hz h hR hM' ↦ (poolStart_of_known (b := progCtx kp rt T σ m) (runCode hl hm hke) B hr hbase hz h hR hM').setup (runCode hl hm hke) B hr hbase (fun hu ↦ hN (hb hu)) |>.row

/-- **One given execution of a Rust caller's call of `cpu::prove`** from its entry, with a program in memory (`ProgramCall`), with the executor's path and the pools from one 23. A stop in a setup has its call on `r`. A setup of `PoolSet` is one that `r` calls; it is not said that it is before the place where the pool is seen.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem program_call_row {rt : Runtime} {T : Nat} {H : BitVec 64 → Prop}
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
    CallRow r Block (TopoOwn r rt tb) (PoolOwn r rt tb off) (PoolSet r rt tb off m.dmem) kp ke k ks kw (progCtx kp rt T σ m) tb off S (fun _ ↦ H) (fun _ _ ↦ True) (PoolStartRow (PoolOwn r rt tb off) r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  program_call_row_ends hf hl hm hke hkp hk hks hkw L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0 fun _ ↦ setupsEnd_run (b := progCtx kp rt T σ m) hr hbase B

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_call_row_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_call_row
