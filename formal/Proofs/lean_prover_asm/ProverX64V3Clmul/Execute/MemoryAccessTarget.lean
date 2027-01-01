import ProverX64V3Clmul.Execute.WalkRows
import ProverAsm.Heavy

/-!
# C6.11: the memory of the walks

`ExecutionMemoryAccess`: each function that the walks call for the memory meets its contract from its placed code, and both walks interpret the actual memory.

`Runtime.Witness.Joint.walkRows_joint` shows the premises on one host together, with a claim's table in a state at the entry of `segments::run`; no state at a handler is shown.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

/-- C6.11 (`execute.rs::Mem`, `segments.rs::Segment`, `hints.rs`). The callees of the memory, each from its placed code and the C library: page growth, conflicting
writes, link spread, the growth of the unwritten reads, cached powers and the bounded dlog's table at its first use. The walks interpret the actual memory.
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def ExecutionMemoryAccess [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : Prop :=
  (WalkLib rt S → WalkMem.MemGrowSpec rt S ∧ WalkMem.MemSpreadSpec rt S ∧ WalkMem.MemConflictSpec rt S ∧ WalkMem.MemLinkSpec rt S ∧
    WalkMem.ReadsGrowOneSpec rt S ∧ WalkMem.MemExtendSpec rt S ∧ WalkMem.MemLogMissSpec rt S ∧ WalkMem.MemNoteSpec rt S ∧ ProverX64V3Clmul.Hints.DlogSpec rt S) ∧
  BothWalks K rt S T

theorem ExecutionMemoryAccess_holds [Host] K rt S T : ExecutionMemoryAccess K rt S T :=
  ⟨fun h ↦ have C := h.callees
    ⟨C.memGrow, C.memSpread, C.memConflict, C.memLink, C.readsGrowOne, C.memExtend, C.memLogMiss, C.memNote, C.dlog.elim fun _ ⟨h1, h2⟩ ↦ h2.up (by omega)⟩, bothWalks K rt S T⟩


#guard_axioms ExecutionMemoryAccess_holds

end Deployment.C6.Target
