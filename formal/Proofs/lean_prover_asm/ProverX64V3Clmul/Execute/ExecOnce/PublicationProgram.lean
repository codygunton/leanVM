module

public import ProverX64V3Clmul.Execute.ExecOnce.CallPublication
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverAsm.Heavy

/-!
# The published run in one given execution of a Rust caller's call of `cpu::prove` (x86-64)

**`publication_own_program`**: the premise on the caller is `ProgramCall`: a `Program` is in memory, and `cpu::prove` is called; `r` is one execution from its entry. It is `publication_own_ends` without the C entry: the place of the call is 0. `CallPublication` is the same predicate.

No premise is on `start`. `TOPOLOGY`'s setup asks for random bytes if the thread's keys are not drawn. Its contract (`TopologyInitSpec`) has a named end for a request that never returns (`TopologyInitEnd`).

**Not said**: the return address of the call. That a real caller's state is a `ProgramCall`. The layout of the program is a parameter (`CallShape`); where a statement names none, it is the one of the C entry's program (`shimShape`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Contract.Prove.Handoff (ProgramPowersAt)
open ProverAsm.Contract.Layout (LayoutOfFragErr TablesBuilt proveLayoutOfLoc)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (OrOff SetupsEnd Trace)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverX64V3Clmul.Shim (cpuProveLabel)


public section

variable [Host] {x : Input} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : LeanVM.Semantics.Execution x.prog} {Et Ep : MachineState → Prop}

/-- **The published run in one given execution of a Rust caller's call of `cpu::prove`**, for any ends `Et`, `Ep` of the two setups. `T`: the stack below the call. -/
theorem publication_own_program [shape : CallShape] {rt : Runtime} {T : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {H : BitVec 64 → Prop} {m : MachineData}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- `r` is one execution from `cpu::prove`'s entry.
    {r : Nat → MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- Only where the pool is not set up at the call: the ends of the two setups that are allowed, `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. `setupsEnd_run` gives them with no premise, `setupsEnd_known` with named ends for `POOL`.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex) :
    CallPublication r Block PagesOf Et Ep (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off x σ program bl m 0 :=
  call_publication (b := progCtx kp rt T σ m) (Hm := fun _ ↦ H) hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ hr hbase hex (fun n _ ↦ (show r 0 = ⟨(progCtx kp rt T σ m).m0, Host.addrOf (progCtx kp rt T σ m).k⟩ from h0) ▸ hr.runs (Nat.zero_le n)) (I.atProve hM kp) I.apart I.loaded I.tables
    (h0.trans (by rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hkp.label (j := 0) rfl])) hN

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_own_program
