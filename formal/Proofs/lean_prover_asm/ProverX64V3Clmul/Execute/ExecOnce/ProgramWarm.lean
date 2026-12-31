module

public import ProverX64V3Clmul.Execute.ExecOnce.ProgramSet
public import ProverX64V3Clmul.Execute.ExecOnce.ProveWarm
import ProverAsm.Heavy

/-!
# One call of `cpu::prove` with the pool set up, on each given execution of it (x86-64)

**`program_warm_trace`** is `prove_warm` on each given execution, for a Rust caller that calls `cpu::prove` with a `Program` that it has in memory. `POOL` is set up at `cpu::prove`'s entry (`¬ PoolUninit`), the hints are within the limit, and the statement's executor halts. One modeled execution `e` is given. Its states up to a place `n` have `prove_execution`'s
entry, 118, 1856, 2656 and a state at 2658 that is ready for the commitment, in this order; or a return of `cpu::prove` with the error that the stack is too large; or a state at the entry of a failed allocation (`AllocAbort`). **No end is listed as a stop inside a setup.** `SetupsSet` gives the premise on the pool (`SetupsSet.pool`); `program_run_ready_trace` is the theorem for it that keeps the other listed stops.

**Random bytes.** `start` does not run, so its request for random bytes is not in this call. By reading, the setup of `TOPOLOGY` (`perf_cores`) makes one itself, if it runs and the thread's `KEYS` are not drawn. Its contract (`TopologyInitSpec`), a premise, asks for a return or a stop entry: it excludes a request that does not return, so coverage of a real process is not established.

**`AllocAbort` speaks of addresses of labels.** That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here. Nor is it said that the run calls neither setup.

**Not said**: anything after 2658; that only one case holds, that an execution exists, or that no earlier state is at the same address. An input on which the executor fails is not covered.

**Open**: that the caller has set the pool up, and the premises of `prove_from_program`, the caller's state (`ProgramCall`) first of all. A process with one thread never sets the pool up, so this does not speak of it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Execute (ExecError WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Runtime (AllocAbort)
open scoped List
open ProverX64V3Clmul.DispKit (Met Runs Trace)
open ProverX64V3Clmul.Shim (StartProgram)

@[expose] public section

/-- **What a call of `cpu::prove` with the pool set up came to**, from the context `b`, on the states `L` from its entry. -/
inductive ProgramWarmEnd [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (L : List MachineState) : Prop
  /-- The entry, `prove_execution`'s entry, 118, 1856, 2656 and 2658 with all that the next stage gets, in this order. -/
  | built {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (halts : Exec.execute x.prog x.input x.adv = .ok ex) (serial : SerialRun x program m1 y es) (fits : ¬ StackTooLarge Block program y es)
      (ready : ∃ f, CommitReadyOn Block b H tb off cd (fun _ ↦ H) x Rp program y es bl b.σ₀ b.m0 [⟨b.m0, Host.addrOf b.k⟩] L f)
  /-- The stack of the run's layout is too large: the return with that error. -/
  | late {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {f : MachineState} (mem : f ∈ L) (serial : SerialRun x program m1 y es) (large : StackTooLarge Block program y es)
      (ret : CpuLateReturn (publishVocab tb off b.σ₀ b.m0 b.m0.dmem) b.rt b.S b.σ₀ H x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ b.m0 f)
  /-- A failed allocation. -/
  | stopped {f : MachineState} (mem : f ∈ L) (stop : AllocAbort f)

end

public section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw S Sc cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {e : Nat → MachineState}

/-- **`cpu::prove` on each execution, with the pool set up at its entry.** -/
theorem program_warm_trace [shape : CallShape]
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit m.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (h0 : e 0 = ⟨m, Host.addrOf k⟩)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ n, Met e (ProgramWarmEnd Block (progCtx k rt T σ m) tb off cd H x program bl) n :=
  (program_run_from_trace (tp := false) (W := AtStop) (Et := fun _ ↦ False) (Ep := fun _ ↦ False) (fun _ h ↦ h) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) ⟨fun _ hu ↦ absurd hu hpool, fun hu ↦ absurd hu hpool⟩ (fun h ↦ Bool.noConfusion h) hl hm hk hcd L E B hge h1 h2 h3 I hM hv hρ ht h0 hex Rp hparts).imp
    fun _ h ↦ h.mono fun _ _ h ↦ by
    cases h with
    | built h1 h2 h3 h4 _ => exact .built h1 h2 h3 h4
    | late h1 h2 h3 h4 => exact .late h1 h2 h3 h4
    | stopped h1 h2 =>
      refine .stopped h1 (RunStop.warm (b := progCtx k rt T σ m) (tb := tb) (off := off) (cd := cd) ?_)
      cases h2 with
      | alloc h => exact .alloc h
      | setup h => exact .setup h
      | pool h0 h => exact .pool h0 h
      | segment h => exact .segment (h.resolve_right fun h ↦ absurd (h.1.symm.trans hfit) (by decide))
      | layout h0 h => exact .layout h0 h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_warm_trace
