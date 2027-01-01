import ProverX64V3Clmul.Shim.P08.PublicationFixed
import ProverAsm.Heavy

/-!
# P.08: the corrected text of the publication, written out

The `def` has the words of `Frozen.P08.P08Fixed`. It is that text by definition (`p08ExecutionPublication_eq`), so `Frozen.P08.p08_fixed` proves it (`p08ExecutionPublication_holds`).
-/

namespace Deployment.P08.Target

open Frozen.P08
open ProverX64V3Clmul
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn
open ProverAsm.Statement (Input AtAllocFailure)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove (withPages)
open ProverAsm.Contract.Layout (LayoutOfFragErr proveLayoutOfLoc)

/-- **P.08b: the publication of the run, and the inputs of the build.** The text was corrected on 31 December 2026. The old text is `Frozen.P08.P08ExecutionPublication`.

**Reason.** The old text lacks facts that the machine code needs. It asks at the entry that all constants are apart, which a linker that merges equal ones can make false. It also asks for the serial run's page count, and a run in segments can have one page more. `Frozen.P08.frozen_p08_of` has each missing fact as a
named hypothesis.

**Weaker than the old text.**
- An assumption on the C library and two open obligations on our own code. `LibraryPassesNoExit`: while the C library runs, it passes none of the exits. `ThreadsPassNoExit`: the same for the pool's dispatch and the start of a new thread. The old text asks "for the first time" too, and has no premise for it.
- `EnvironmentUnset`: the variables `DBG_PROF` and `RUST_MIN_STACK` are not set. The first limit was approved on 25 December 2026. The second is not approved yet.
- More facts of the call (`FirstPremises`): the return address is in none of the functions, more bodies in the placed code, more stack, no hint looks at more than `2 ^ 30 - 8` cells, and with no pool the conditions `SetupSystem` on the system.
- One page more is allowed, if the cells of the serial run fill its last page. No cell of it is written.
- The buffer of the instructions' counts is at a multiple of 4, not of 8.

**Stronger than the old text.**
- `DfKept`, that no step of the process sets the direction flag, is gone. It is false for a C library that copies backwards. Of the library only `bcmp` is asked to return with the flag clear (in `LibraryPassesNoExit`).
- The state at the call is `ProgramCall`, which does not ask that all constants are apart. Prove's own call has it (`Frozen.P08.prove_call`).
- The two contracts of `layout_of` are no premises, nor are those of our other functions but the ones above.
- The stops have names: a stop inside a setup is at a `TopoEnd` or a `PoolSetupEnd`, and a stop in `layout_of` is a failed allocation. The old text allows any stop entry at both, but for `POOL`'s setup, whose ends are those of its contract (`PoolInitEnd`). In both texts `TOPOLOGY`'s setup has ends that are no stops too (`TopologyInitEnd`): a request to the system that gets no answer, or for ever one that asks for the same request again; a search of the mounts that reads for ever; or a cgroup mount whose path has no name.

So neither text gives the other.

**The caller** follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`CallRule m`). `FirstPremises` has the same two facts; the premise is stated here so that a reader sees it.

**Not said**: that the page more leaves the bytes of the proof as they are. -/
def p08ExecutionPublication [Host] : Prop :=
  ∀ (kp ke kl S Sl Sb Sc Sw : Nat) (rt : Runtime) (σ : RtState) (At : Attrs) (Ks : PthreadKeys) (tb : BitVec 64) (off : Nat) (W : MachineState → Prop) (H : BitVec 64 → Prop) (x : Input) (program : Frozen.P08.Program) (bl : List HeapBlock) (y : WalkState GPow) (es : List Emit) (m : MachineData),
    -- While the C library runs, it passes none of the exits. An assumption on the C library.
    LibraryPassesNoExit (exitAddrs kp ke (retOf m)) rt Sb Sc Sw At Ks tb off →
    -- `DBG_PROF` and `RUST_MIN_STACK` are not set. The first is an approved limit, the second is not approved yet.
    EnvironmentUnset (exitAddrs kp ke (retOf m)) rt Sb →
    -- Nor do the pool's dispatch and the start of a new thread. Two open obligations, to be proved.
    ThreadsPassNoExit (exitAddrs kp ke (retOf m)) rt Sc Sw Ks tb off W →
    -- The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear.
    CallRule m →
    -- The linked file, the stacks, the system, the state at the call, and the input.
    FirstPremises kp ke kl S Sl Sw rt σ tb off H x program bl y es m →
    let e₀ := Wave0.publishedRun program y es
    let ks : ProverAsm.Model.Orch.Blocks := ⟨y.2.2.toList⟩
    let exits := [retOf m, Host.addrOf (kp + 67)]
    -- From the call of `cpu::prove` to 23, with the run in memory.
    Before [retOf m, Host.addrOf (kp + 23)] (fun out ↦ NamedStop (exitAddrs kp ke (retOf m)) rt tb off kl W ⟨m, Host.addrOf kp⟩ out ∨
      ∃ P ebl kbl, OneMorePage e₀ P ∧ let e := withPages e₀ P
        Wave0.PublishedWords kp rt σ x bl m e ks ebl kbl out ∧
        -- From there to 69 of `prove_execution`, if each cell that was read is written.
        (e.unconstrainedReads = [] → Before (Host.addrOf (ke + 69) :: exits) (fun layout ↦
          ∃ σL, Wave0.LayoutWords ke Sl rt σ x program m e ks ebl kbl σL layout ∧
            -- From there to 118 with the build's inputs, or to 112 with the range error.
            Before (Host.addrOf (ke + 118) :: Host.addrOf (ke + 112) :: exits) (fun next ↦
              Wave0.BuildWords ke Sl rt σ tb off x program bl m e ks ebl kbl σL layout next ∨
                (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr rt (Sl + 8) σL proveLayoutOfLoc layout.data next.data) ∨ AtAllocFailure next) layout) out)) ⟨m, Host.addrOf kp⟩

theorem p08ExecutionPublication_eq [Host] : Deployment.P08.Target.p08ExecutionPublication = Frozen.P08.P08Fixed := rfl

theorem p08ExecutionPublication_holds [Host] : Deployment.P08.Target.p08ExecutionPublication := Frozen.P08.p08_fixed

#guard_axioms p08ExecutionPublication_eq
#guard_axioms p08ExecutionPublication_holds

end Deployment.P08.Target
