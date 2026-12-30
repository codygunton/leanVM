module

public import ProverAsm.Model.End.CallerRepr
public import ProverGuest.Input
public import ProverEnd.ReplayParts
public import ProverX64V3Clmul.Execute.ExecOnce.CallOnEach
public import ProverX64V3Clmul.Shim.ProgramOf
public import Security.Corollaries
import LeanVM.Guest.EndExecFinal
import LeanVM.Prover.Witness
import ProverGuest.EventsFitGuest
import ProverGuest.SpelledScope
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf

/-!
# One call of `cpu::prove` on the aggregation guest, in one given execution (x86-64)

The aggregation has the compiled guest in memory and calls `cpu::prove` with a node's witness streams and statement digest. **`guest_call_each`**: for each node in scope (`GuestChoice.Valid`), a caller that meets `CallerOk`, and one modeled execution `r` of the call, `CallEach` holds: on the states of `r`, in order, the executor's parts, the published run at 23, 69 and 118 and the end at 2658 with all that the next stage gets; or a stop.

**No premise is on the input's values.** From `Valid` alone:

- the input is valid (`validInput_guest`), areas can spell it (`spelled_scope`) and its hints fit (`eventsFit_guest`);
- the statement's executor halts, so `cpu::prove` returns neither a fault nor the error of an unwritten read;
- its execution has a committed size of at most `2 ^ 30`, so the stack is in range and the error of a stack that is too large (112) is excluded (`guest_stack_in_range`);
- the rate is in `1..=4`.

So before 2658 no error return of `cpu::prove` is left. **The ends are**: 2658, a failed allocation, or a stop inside a setup of `TOPOLOGY` or `POOL` that `r` itself calls, the last only if the pool was not set up at the call (`CallHalt.warm`).

**The random keys.** `start` does not run. If the thread has no keys yet, `TOPOLOGY`'s setup draws them. A refused request is then a stop inside that setup, and not an end of its own. A request that never returns is excluded by the setup's trusted contract, which asks for a return or a stop.

**`AllocAbort` speaks of addresses of labels.** That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.

**Open**: `CallerOk`, the placed code, the linked file, the library's contracts and the stacks. The program is in memory in the layout `callerShape`: with function ranges and source lines, as the compiler makes them, at most `2 ^ 32` of each and of the names' bytes. That the aggregation's memory has this layout is a part of `CallerOk` and is not proved. The aggregation's binary is another one than the pinned code's. Nothing is said after 2658.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (callerShape shimShape)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Trace)
open ProverX64V3Clmul.Shim (CpuProvePreGot ProgramOf StartProgram startProgram_iff)
open LeanVM.Guest.Completeness (GuestChoice)
open ProverEnd (replayFactsOf replayParts_of_execute)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

-- the layout of the program in memory is the caller's in this file, never the C entry's
attribute [-instance] shimShape
attribute [local instance] callerShape

@[expose] public section

/-- The input of the statement for the node `c`: the guest, its witness streams, its statement digest and its rate. -/
abbrev inputOf (c : GuestChoice) : ProverAsm.Statement.Input := guestInput c.statement c.witness c.ρ

/-- **What the Rust caller of `cpu::prove` has to give**, at the call's state `m` with `T` bytes of stack and the runtime at `σ`, for the input `x`. `H`: the memory that the process's calls share. -/
structure CallerOk [Host] (rt : Runtime) (T : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl Lw : List HeapBlock) (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (m : MachineData) : Prop where
  /-- The compiled program is the input's: its instructions, the hint table up to its order, the main frame, the stacked bytecode; the witness streams and the public input are the input's. -/
  content : ProgramOf x program
  /-- The memory and the machine at the call: the arguments, with the program in the layout `callerShape` (any function ranges and source lines within its bounds), the shared memory, the image, the tables of `g`'s powers. The caller may have used the thread pool before: `TOPOLOGY` and `POOL` may each be set up or not. With `POOL` set up no stop inside a setup is an end (`CallHalt.warm`). -/
  call : @ProgramCall callerShape _ rt T σ x program bl tb off H m
  /-- `Lw` names the blocks that the witness's inner vectors own, for the arguments and for the shared memory. -/
  pre : CpuProvePreGot (@owned callerShape Lw) rt T σ x program bl x.rho m
  inputs : InputsOff (@owned callerShape Lw) H (fun _ ↦ False) T σ program bl m
  /-- These blocks are live. -/
  live : ∀ b ∈ Lw, b ∈ σ.live

end

public section

/-- **The stack of a guest run is in range**, for each node in scope: status 18 and the error at 112 do not occur. -/
theorem guest_stack_in_range {Block : Type} {c : GuestChoice} (hc : c.Valid) {program : ProverAsm.Model.Shim.Program} (hP : ProgramOf (inputOf c) program) {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}
    (hser : SerialRun (inputOf c) program m1 y es) : ¬ StackTooLarge Block program y es := by
  obtain ⟨ex, hex, hval, hsize⟩ := LeanVM.Guest.EndExec.guestExecution_complete_holds c.statement c.witness hc.1 hc.2.1
  exact not_stackTooLarge ((LeanVM.Prover.isSome_witness?_iff _ _ ex).2 ⟨hval, hsize⟩) (validInput_guest hex) ((startProgram_iff (validInput_guest hex)).2 ⟨spelled_scope hc hP, hP⟩) hser hex (replayFactsOf hex) (replayParts_of_execute hex _)

variable [Host] {rt : Runtime} {T kp : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl Lw : List HeapBlock} {tb : BitVec 64} {off Sw cd k ks ke : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {r : Nat → MachineState}

/-- **One call of `cpu::prove` on the aggregation guest in one given execution**, for each node in scope. -/
theorem guest_call_each
    -- The node, its witness and the rate.
    {c : GuestChoice} (hc : c.Valid)
    -- The placed code: `cpu::prove` at `kp`, `prove_execution` at `cd`, and the executor's three functions.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    -- The caller.
    (C : CallerOk rt T σ (inputOf c) program bl Lw tb off H m)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (h0 : r 0 = ⟨m, Host.addrOf kp⟩) :
    ∃ (ex : Execution (inputOf c).prog) (hex : Exec.execute (inputOf c).prog (inputOf c).input (inputOf c).adv = .ok ex),
      CallEach Block r kp (progCtx kp rt T σ m) tb off cd (rt.budget + 5896) k ks ke H (inputOf c) (replayFactsOf hex) program bl := by
  obtain ⟨ex, hex, -, -⟩ := LeanVM.Guest.EndExec.guestExecution_complete_holds c.statement c.witness hc.1 hc.2.1
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibrary_of_stacks hRC hdk hT hSw
  have hM := (startProgram_iff (validInput_guest hex)).2 ⟨spelled_scope hc C.content, C.content⟩
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute (validInput_guest hex) hM hex
  exact ⟨ex, hex, call_each (ProverAsm.Model.Segments.eventsFit_guest rfl) hl hm hkp hcd hpl hks hke L E B hge h1 h2 h3 C.call hM C.pre C.inputs C.live (validInput_guest hex) hc.2.2 hr h0 hex (replayFactsOf hex) (replayParts_of_execute hex _) hser
    (guest_stack_in_range hc C.content hser)⟩

end

#guard_axioms guest_stack_in_range
#guard_axioms guest_call_each

end ProverGuest
