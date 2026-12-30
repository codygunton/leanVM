module

public import ProverEnd.FromProgram
public import ProverX64V3Clmul.Execute.ExecOnce.ProgramEach
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# Each execution of a Rust caller's call of `cpu::prove` (x86-64)

**`each_execution_from_program`**: a Rust caller has a `Program` in memory and calls `cpu::prove` with any valid input and any rate. One modeled execution `e` of this call is given (`Trace`). It has a place `n` up to which `ProgramCallEnd` holds of its own states: the state at 2658 is ready
for the commitment; or `cpu::prove` has returned an error to the caller; or `e` is at a listed stop: a failed allocation, a stop inside a setup or in `layout_of`, or an entry where `segments::run` can stop. It is `prove_each_execution` for a caller that does not use the C entry.

**Against the C entry.** `start` does not run: the contracts of the calls for random bytes, the bytes of the path's constant, the C input and the memory of an earlier call at Prove's entry are no premises, and no end speaks of a refused request. **The library's contracts stay**, with `drain` and
the setups of `TOPOLOGY` and `POOL`: `cpu::prove` calls them.

**A real Rust caller's call is not such a `ProgramCall`.** It asks that the program has no function ranges and no source lines (`shimRepr`: `fn_ranges` and `src_lines` are empty, as `start` makes them). The aggregation's compiled guest has both, so this theorem does not cover the aggregation's call.

**Open.** `Spelled x`: areas in memory can spell the input. No theorem gives the caller's state (`ProgramCall`) for a caller but Prove, among it that `TABLES` is built and that the program is in memory; the other premises are those of `prove_from_program_of_execute`. The placed code is the pinned one: that the binary of a Rust caller has it is an
assumption of its own. **Not said**: that a call returns a proof. Nothing is said after 2658. That no earlier state is at the same address. A stop inside a setup, in `layout_of` or inside `segments::run` names its call by a possible run. The six fills on the way to 2658 are not named, and nothing is said of a later call.
-/

namespace ProverEnd

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Met Trace)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Shim (ProgramOf Spelled startProgram_iff)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

public section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {e : Nat → MachineState}

/-- **Where each execution of a call of `cpu::prove` comes to**, for a caller that has the program in memory, any valid input and any rate. `T`: the stack below the call. -/
theorem each_execution_from_program
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (hge : GetenvDbgProfSpec rt rt.budget)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hSw : rt.budget + 51888 ≤ Sw)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall rt T σ x program bl tb off H m) (hP : ProgramOf x program) (hsp : Spelled x) (hv : ProverAsm.Statement.ValidInput x)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (h0 : e 0 = ⟨m, Host.addrOf k⟩) :
    ∃ n, Met e (ProgramCallEnd Block (progCtx k rt T σ m) tb off cd (rt.budget + 5896) H x program bl) n := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibrary_of_stacks hRC hdk hT hSw
  exact program_call_trace hl hm hk hcd L E B hge h1 h2 h3 I ((startProgram_iff hv).2 ⟨hsp, hP⟩) hv ht h0 fun hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩

end

#guard_axioms each_execution_from_program

end ProverEnd
