module

public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Segments.Bisim
public import ProverAsm.Model.Execute.EmitM
public import ProverAsm.Model.Execute.MemFacts
public import ProverAsm.Model.Execute.EmitMatch
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.SerialClean
public import ProverAsm.Model.Segments.Sim.Assemble
public import ProverAsm.Model.Trace.CountRows
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Execute.EmitCount

/-!
# A segment's counts made serial

A serial pass pushes its row with its reads' counts from memory's and its pc's bytecode count
(`serialRow`). A segment's pass pushes its row with the counts the segment's `bump` returns and
the segment's own bytecode counts (`segPassRow`); `finish` adds to each count read on a cell that is
not the segment's own its overlay entry's `delta`, which the merge set, and to the bytecode count
its pc's offset, the serial count before the segment (`fixRow`, `segments.rs:448`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStepM walkStep walkStepM_steps maxSteps maxIndex Simulates walkStepE passEmit walkStep_eq_M walkStepE_of_M stepEmit Adds PresS Preserves)
open ProverAsm.Model.Trace (CountRow readCountsN)

@[expose] public section

variable {T : Type}

/-! ## The rows -/

section Rows

variable [GPowTable T] [SharedGPowTable T]

/-- **The row a serial pass pushes**, over `Nat`: its emit, its reads' counts from memory's, its pc's
bytecode count. -/
def serialRow (plan : Plan) (prog : LeanIsaProgram) (u : WalkState T) : CountRow :=
  let e := memEmit plan prog u
  ⟨e, readCountsN e.cells u.1.cnt, u.2.1.bytecodeCount e.pc.toNat⟩

/-- **A segment's row made serial** (`finish`, `segments.rs:448`): each count read on cell `k` plus
`D k` (the fixups' deltas, zero on the segment's own cells), the bytecode count plus the offset
`off` at its pc. -/
def fixRow (D off : Nat → Nat) (pr : Execute.PassRow) : CountRow :=
  ⟨pr.emit, List.zipWith (· + ·) (readCountsN pr.emit.cells pr.mc) (pr.emit.cells.map D),
    pr.bc pr.emit.pc.toNat + off pr.emit.pc.toNat⟩

/-- **The fixup of a count read on cell `k`** of segment `g` merged into `m` (`finish`'s
`seg.overlay[&f.cell].delta`): its overlay entry's `delta` as the merge set it
(`segments.rs:398`), zero on the segment's own cells. -/
def mergeFix (m : WalkState T) (g : SegOut) (last : Bool) (k : Nat) : Nat :=
  if g.2.1.ownIn k then 0 else ((mergeOverlay m.1 g.2.1 (mergeSkip g.2.1 last) k).map (·.delta)).getD 0

end Rows

/-! ## A pass's counts -/

variable [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]

variable [LawfulSharedGPowTable T]

end

end ProverAsm.Model.Segments
