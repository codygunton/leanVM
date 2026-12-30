module

public import ProverGuest.ApiReach
public import ProverGuest.CallEach
public import ProverX64V3Clmul.Execute.ExecOnce.CallAny
import ProverAsm.Model.Execute.GInj
import ProverGuest.EventsFitGuest
import ProverGuest.PushesCount
import ProverGuest.Spelled
import ProverGuest.StreamsSize
import ProverGuest.Table
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# One call of `cpu::prove` on the aggregation guest with any witness streams, in one given execution (x86-64)

`guest_call_each` is for a node whose relation holds (`GuestChoice.Valid`). The public API lets more through: `aggregate` replays a child's proof without checking its equations, so it calls `cpu::prove` also for a node with an invalid child, and then the guest's run fails.

**The input of such a call is not `guestInput`.** For a child that the deferring verifier rejects, the specification's `childHints` is empty, and the Rust pushes what its replay read. So the scope here is the input itself (`apiInput`): the canonical guest with its hint table and main frame, the witness streams of **any** list of pushes, any public input and a rate. `PushesFit` bounds the size of the pushes and the rate; `ApiReach.fits` gives it from the numbers that `aggregate` checks. `guestInput` is a case (`guestInput_eq`), and a node in scope of `guest_call_each` is in this scope (`pushesFit_of_valid`).

**`guest_call_each_any`**: for each such input, a caller that meets `CallerOk` and one modeled execution `r` of the call, one of three:

1. the statement's executor halts and the stack is in range: `CallEach`, as in `guest_call_each`;
2. it halts and the stack is too large: `r` returns with this error, or is at a stop;
3. it fails, as it can for an invalid child: `r` returns with an error that the statement allows, or with the error of a read of a cell that nothing wrote, or is at a stop.

**With the pool set up at the call** (`guest_call_each_any_warm`) each stop is a failed allocation, and no stop inside a setup is left.

**What still holds without the node's relation**, for each such input: it is valid (`validInput_api`), since each instruction decodes by `ProgramOf` alone, the hints are the table's and the streams' names are distinct; its hints fit (`eventsFit_guest`, a fact of the table); areas can spell it (`spelled_api`). **What does not**: that the executor halts, that the stack is in range, and that each cell that the run reads was written.

**Open**: `CallerOk` and the premises of `guest_call_each`. For a call of `aggregate`: that its pushes are within the table of `ApiReach`, which is read from the Rust. Which of the three cases a node is in. Nothing is said after 2658.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Model.End.Repr (callerShape shimShape)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement (ValidInput)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Trace)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (ProgramOf Spelled StreamsCount startProgram_iff)
open LeanVM.Guest (guestProgram)
open LeanVM.Guest.Completeness (GuestChoice)
open LeanVM.Guest.Prover (Entry group honestPushes)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node
open ProverEnd (replayFactsOf replayParts_of_execute)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

-- the layout of the program in memory is the caller's in this file, never the C entry's
attribute [-instance] shimShape
attribute [local instance] callerShape

@[expose] public section

/-- **The input of a call of `cpu::prove` on the canonical guest**: its program, main frame and hint table; the streams of the pushes `ps`, grouped by name in the order of their first push; the public input and the rate. -/
def apiInput (ps : List (String × Entry)) (pub : PublicInput) (ρ : Nat) : ProverAsm.Statement.Input :=
  ⟨guestProgram, ⟨LeanVM.Guest.Data.adviceMainFrame, LeanVM.Guest.Data.adviceHints, group ps⟩, pub, ρ⟩

end

public section

theorem guestInput_eq (s : NodeStatement) (w : NodeWitness) (ρ : Nat) :
    guestInput s w ρ = apiInput (honestPushes (bytecodeWords guestProgram) (deployedIv guestProgram) s w) (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) s)) ρ := rfl

/-- **A node in scope of `guest_call_each` is in this scope.** -/
theorem pushesFit_of_valid {c : GuestChoice} (hc : c.Valid) : PushesFit (honestPushes (bytecodeWords guestProgram) (deployedIv guestProgram) c.statement c.witness) c.ρ :=
  ⟨honestPushes_size hc.1 hc.2.1, hc.2.2⟩

variable {ps : List (String × Entry)} {pub : PublicInput} {ρ : Nat} {program : ProverAsm.Model.Shim.Program}

/-- **The input is valid, whether or not its run halts.** The program in memory gives that each instruction decodes. -/
theorem validInput_api (hP : ProgramOf (apiInput ps pub ρ) program) : ValidInput (apiInput ps pub ρ) := by
  have hl : (apiInput ps pub ρ).prog.logSize = 19 := rfl
  refine ⟨by omega, fun i ↦ ?_, fun e he ↦ ⟨by rw [hl]; exact guestHints_pc e he, guestHints_shaped e he⟩, guestHints_nodup, group_nodup _⟩
  have hi : (apiInput ps pub ρ).prog.instructions i ∈ program.decoded.prog.map ProverAsm.Model.Execute.Op.toIsa := by
    rw [hP.prog]
    exact List.mem_map_of_mem (List.mem_finRange i)
  obtain ⟨op, hop, h⟩ := List.mem_map.1 hi
  obtain ⟨_, hd, -⟩ := ProverAsm.Model.Execute.decode_toIsa ProverAsm.Model.Execute.gInj (hP.fits op hop)
  rw [← h, hd]
  rfl

/-- **Areas can spell the input**, for pushes of bounded size. -/
theorem spelled_api (hs : popsSize ps < 2 ^ 31) (hP : ProgramOf (apiInput ps pub ρ) program) : Spelled (apiInput ps pub ρ) :=
  spelled_guest_of rfl rfl (validInput_api hP) hP (streamsCount_group hs)

variable [Host] {rt : Runtime} {T kp : Nat} {σ : RtState} {bl Lw : List HeapBlock} {tb : BitVec 64} {off Sw cd k ks ke : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {r : Nat → MachineState}

/-- **One call of `cpu::prove` on the canonical guest in one given execution, for each input with the guest's program and pushes of bounded size.** -/
theorem guest_call_each_any (hA : PushesFit ps ρ)
    -- The placed code: `cpu::prove` at `kp`, `prove_execution` at `cd`, and the executor's three functions.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    -- The caller.
    (C : CallerOk rt T σ (apiInput ps pub ρ) program bl Lw tb off H m)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (h0 : r 0 = ⟨m, Host.addrOf kp⟩) :
    CallAny Block r kp (progCtx kp rt T σ m) tb off cd (rt.budget + 5896) k ks ke H (apiInput ps pub ρ) program bl := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibrary_of_stacks hRC hdk hT hSw
  have hv := validInput_api C.content
  exact call_any (ProverAsm.Model.Segments.eventsFit_guest rfl) hl hm hkp hcd hpl hks hke L E B hge h1 h2 h3 C.call ((startProgram_iff hv).2 ⟨spelled_api hA.size C.content, C.content⟩) C.pre C.inputs C.live hv hA.rate hr h0
    fun hex ↦ ⟨replayFactsOf hex, replayParts_of_execute hex _⟩

/-- **The same with the pool set up before the call**: then no end is a stop inside a setup, of `TOPOLOGY` neither. Each stop is a failed allocation. -/
theorem guest_call_each_any_warm
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit m.dmem) (hA : PushesFit ps ρ)
    -- The placed code: `cpu::prove` at `kp`, `prove_execution` at `cd`, and the executor's three functions.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    -- The caller.
    (C : CallerOk rt T σ (apiInput ps pub ρ) program bl Lw tb off H m)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (h0 : r 0 = ⟨m, Host.addrOf kp⟩) :
    CallAny Block r kp (progCtx kp rt T σ m) tb off cd (rt.budget + 5896) k ks ke H (apiInput ps pub ρ) program bl ∧
      ∀ q, CallHalt r (progCtx kp rt T σ m) tb off cd q → AllocAbort q :=
  ⟨guest_call_each_any hA hl hm hkp hcd hpl hks hke L E hRC hdk hge hT hSw C hr h0, fun _ ↦ CallHalt.warm hpool⟩

end

#guard_axioms pushesFit_of_valid
#guard_axioms validInput_api
#guard_axioms spelled_api
#guard_axioms guest_call_each_any
#guard_axioms guest_call_each_any_warm

end ProverGuest
