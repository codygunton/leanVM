import ProverX64V3Clmul.Shim.P08.PublicationFirst

/-!
# The publication for each valid program, each place reached for the first time (x86-64)

**`P08Fixed`** is the text of the publication with what its fixed form lacks, and **`p08_fixed`** proves it, with no premise. It is for each valid program and for each state that meets `FirstPremises`.

**It claims "for the first time"**: no state before 23, 69, 118 or 112 is at an exit of its stretch, at a stop entry or at the entry of a failed allocation. For the C library, `drain` and the two setups this is the premise `LibraryOff`.

**Against the fixed form** (`Frozen.P08.P08ExecutionPublication`):

- *the page count*: a run in segments can have one page more than the serial run, if the cells of the serial run fill its last page. No cell of the new page is written (`OneMorePage`). The fixed form asks for the serial run's count. `ProverEnd/Guest/PublicationFixed.lean` has that count for the pinned guest;
- *left out*: the two contracts of `layout_of` from the premises after 69. The proof has them. The contracts of our own functions, which the fixed form also asks, are left out too;
- *in the place of the entry and the precondition*: `ProgramCall`, which Prove's own call has. The fixed entry asks that all objects of a group are apart, and a linker that merges equal constants can make that false;
- *in the place of the library's contracts at three stacks*: `LibraryOff`, at one stack `rt.budget`, with four contracts more: `posix_memalign`, `log10`, `__cxa_thread_atexit_impl`, and `getenv` for `DBG_PROF`;
- *new*: `ReturnOff`, `eventsFit`, the facts of the linked file, and the bounds of the stacks;
- *named ends*: a stop inside a setup is a `TopoEnd` or a `PoolSetupEnd`, under `SetupConditions`, which is asked only where the pool is not set up at the call. A stop in `layout_of` is a failed allocation. The fixed form allows any stop entry at both;
- *weaker words*: the buffer of the instructions' counts is at a multiple of 4. The fixed form says 8, and the allocator is asked for 4 only.

**Not said**: that the page more leaves the bytes of the proof as they are; that a call which meets all premises exists (`first_premises_example` has all but two together, for a small program on a model host); that the C library of a release meets `LibraryOff` or `DfKept`.
-/

namespace Frozen.P08

open ProverX64V3Clmul
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)

/-- **The publication**: for each call of `cpu::prove` that meets `FirstPremises`, 23, 69 and 118 or 112 are reached with the words of the text, each for the first time. The run in memory has the serial run's pages, or one more with no written cell. -/
def P08Fixed [Host] : Prop :=
  ∀ (kp ke S Sl Sw : Nat) (rt : Runtime) (σ : RtState) (tb : BitVec 64) (off kl : Nat) (W : MachineState → Prop) (H : BitVec 64 → Prop) (x : Input) (program : Program) (bl : List HeapBlock) (y : WalkState GPow) (es : List Emit) (m : MachineData),
    FirstPremises kp ke S Sl Sw rt σ tb off kl W H x program bl y es m → FirstPublication OneMorePage kp ke Sl rt σ tb off kl W x program bl y es m

/-- **The text holds**, on each host. -/
theorem p08_fixed [Host] : P08Fixed := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P ↦ publication_each P

end Frozen.P08

#guard_axioms Frozen.P08.p08_fixed
